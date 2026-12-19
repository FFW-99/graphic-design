// Pixel Studio: картинки, GIF и карты на логических дисплеях

var LB = Packages.mindustry.world.blocks.logic.LogicBlock;
var Schem = Packages.mindustry.game.Schematic;

var MAX_FRAMES = 20;    // кадров из GIF и видео
var VIDEO_SIDE = 256;   // самая длинная сторона кадра видео
// дисплей принимает не больше 1024 команд за кадр, остальные теряются,
// поэтому рисуем порциями и перед каждой ждём, пока в очереди дисплея появится место
var CHUNK = 120;        // команд в одной порции (буфер процессора вмещает 256)
var WAIT_LEVEL = 750;   // порцию отправляем, только когда в очереди дисплея не больше этого
var DISPLAY_RATE = 400; // сколько команд в тик дисплей осиливает на деле
var MAX_LINES = 998;    // строк кода в одном процессоре
var MAX_PROCS = 600;

var QUALITY = [
    {name: "Низкое", px: 4, levels: 4},
    {name: "Среднее", px: 3, levels: 6},
    {name: "Высокое", px: 2, levels: 8},
    {name: "Макс", px: 1, levels: 16}
];
var TYPES = [
    {name: "Обычный", block: "logic-display"},
    {name: "Большой", block: "large-logic-display"},
    {name: "Бесшовный", block: "tile-logic-display"}
];

var PROCS = [
    {name: "Авто", block: null},
    {name: "Микро", block: "micro-processor"},
    {name: "Логич.", block: "logic-processor"},
    {name: "Гипер", block: "hyper-processor"}
];

var opt = {type: 0, quality: 1, tiles: 6, fill: false, rot: 0, flip: false, proc: 0};
var sourceId = 0;
var want = 0, current = 0;      // номер последнего запроса и номер того, что считается сейчас
var CANCEL = "pixel-studio-cancelled";
var texKey = null;              // для какого расчёта сейчас показаны картинки в окне
var cache = null;       // последний расчёт кадров и кода: не повторяем, когда меняется только процессор
var source = null;      // {name, frames: [{w, h, data, delay}]}
var result = null;      // {schematic, ...}
var errorText = null;
var dialog = null, previewTex = null;

// ---------- отмена ----------

// если настройки поменяли, пока шёл расчёт, бросаем его: считать старое незачем
function check(){
    if(want != current) throw CANCEL;
}

// ---------- чтение GIF ----------

function decodeGif(bytes){
    var p = 0;
    function u8(){
        if(p >= bytes.length) throw new Error("GIF повреждён");
        return bytes[p++] & 255;
    }
    function u16(){ var a = u8(); return a | (u8() << 8); }
    function table(n){
        var t = [];
        for(var i = 0; i < n; i++){
            var r = u8(), g = u8(), b = u8();
            t.push((r << 16) | (g << 8) | b);
        }
        return t;
    }
    function blocks(){
        var out = [], n;
        while((n = u8()) != 0){
            for(var i = 0; i < n; i++) out.push(u8());
        }
        return out;
    }
    function lzw(min, data, count){
        var clear = 1 << min, end = clear + 1;
        var prefix = [], suffix = [], first = [], stack = [], out = [];
        var size = min + 1, next = end + 1, old = -1;
        var bits = 0, have = 0, pos = 0, i;
        for(i = 0; i < clear; i++){ prefix[i] = -1; suffix[i] = i; first[i] = i; }
        while(out.length < count){
            while(have < size){
                if(pos >= data.length) return out;
                bits |= data[pos++] << have;
                have += 8;
            }
            var code = bits & ((1 << size) - 1);
            bits >>>= size;
            have -= size;
            if(code == clear){ size = min + 1; next = end + 1; old = -1; continue; }
            if(code == end) break;
            if(code > next || (old == -1 && code >= clear)) throw new Error("GIF повреждён");
            if(old != -1 && next < 4096){
                prefix[next] = old;
                first[next] = first[old];
                suffix[next] = code == next ? first[old] : first[code];
                next++;
                if(next == (1 << size) && size < 12) size++;
            }
            old = code;
            var c = code;
            while(c != -1){ stack.push(suffix[c]); c = prefix[c]; }
            while(stack.length > 0) out.push(stack.pop());
        }
        return out;
    }

    // уменьшенная копия кадра: больше 480 точек по стороне экрану не нужно
    function shrink(canvas, W, H){
        var k = Math.max(1, Math.max(W, H) / 480);
        if(k == 1) return {w: W, h: H, data: canvas.slice()};
        var nw = Math.max(1, Math.floor(W / k)), nh = Math.max(1, Math.floor(H / k)), out = [];
        for(var y = 0; y < nh; y++){
            var row = Math.min(H - 1, Math.floor(y * k)) * W;
            for(var x = 0; x < nw; x++) out.push(canvas[row + Math.min(W - 1, Math.floor(x * k))]);
        }
        return {w: nw, h: nh, data: out};
    }

    p = 6;
    var W = u16(), H = u16(), flags = u8();
    u8(); u8();
    if(W * H > 1500000) throw new Error("GIF слишком большой, уменьши его до 800x800");
    var global = (flags & 128) ? table(2 << (flags & 7)) : null;

    var canvas = [], i;
    for(i = 0; i < W * H; i++) canvas[i] = 0;
    var frames = [], delay = 100, trans = -1, disposal = 0;

    while(p < bytes.length && frames.length < 150){
        var tag = u8();
        if(tag == 0x3B) break;
        if(tag == 0x21){
            var label = u8();
            var ext = blocks();
            if(label == 0xF9){
                disposal = (ext[0] >> 2) & 7;
                delay = (ext[1] | (ext[2] << 8)) * 10;
                if(delay < 20) delay = 100;
                trans = (ext[0] & 1) ? ext[3] : -1;
            }
            continue;
        }
        if(tag != 0x2C) break;

        var x = u16(), y = u16(), w = u16(), h = u16(), f = u8();
        var colors = (f & 128) ? table(2 << (f & 7)) : global;
        var min = u8();
        var idx = lzw(min, blocks(), w * h);

        var rows = [], r;
        if(f & 64){
            var starts = [0, 4, 2, 1], steps = [8, 8, 4, 2];
            for(var s = 0; s < 4; s++){
                for(r = starts[s]; r < h; r += steps[s]) rows.push(r);
            }
        }else{
            for(r = 0; r < h; r++) rows.push(r);
        }

        var backup = disposal == 3 ? canvas.slice() : null;
        for(var row = 0; row < h; row++){
            var cy = y + rows[row];
            for(var col = 0; col < w; col++){
                var v = idx[row * w + col];
                if(v === undefined || v == trans || x + col >= W || cy >= H) continue;
                canvas[cy * W + x + col] = colors[v];
            }
        }
        var small = shrink(canvas, W, H);
        small.delay = delay;
        frames.push(small);

        if(disposal == 2){
            for(var a = y; a < Math.min(H, y + h); a++){
                for(var b = x; b < Math.min(W, x + w); b++) canvas[a * W + b] = 0;
            }
        }else if(disposal == 3){
            canvas = backup;
        }
        delay = 100; trans = -1; disposal = 0;
    }
    if(frames.length == 0) throw new Error("В GIF нет кадров");

    // прореживаем до MAX_FRAMES, сохраняя общую длительность
    if(frames.length > MAX_FRAMES){
        var picked = [], step = frames.length / MAX_FRAMES;
        for(i = 0; i < MAX_FRAMES; i++){
            var from = Math.floor(i * step), to = Math.floor((i + 1) * step), sum = 0;
            for(var k = from; k < to; k++) sum += frames[k].delay;
            picked.push({w: frames[from].w, h: frames[from].h, data: frames[from].data, delay: sum});
        }
        frames = picked;
    }
    return frames;
}

// ---------- загрузка файла ----------

function fromPixmap(pix){
    var w = pix.width, h = pix.height;
    var k = Math.max(1, Math.max(w, h) / 512);
    var nw = Math.max(1, Math.floor(w / k)), nh = Math.max(1, Math.floor(h / k));
    var data = [];
    for(var y = 0; y < nh; y++){
        for(var x = 0; x < nw; x++){
            var c = pix.get(Math.floor(x * k), Math.floor(y * k));
            var a = c & 255;
            var r = ((c >>> 24) & 255) * a / 255, g = ((c >>> 16) & 255) * a / 255, b = ((c >>> 8) & 255) * a / 255;
            data.push((Math.round(r) << 16) | (Math.round(g) << 8) | Math.round(b));
        }
    }
    return {w: nw, h: nh, data: data, delay: 100};
}

// формат по первым байтам: на Android у файлов из галереи нет расширения
function sniff(b){
    function at(i){ return i < b.length ? b[i] & 255 : -1; }
    if(at(0) == 71 && at(1) == 73 && at(2) == 70) return "gif";
    if(at(0) == 77 && at(1) == 83 && at(2) == 65 && at(3) == 86) return "msav";
    if(at(4) == 102 && at(5) == 116 && at(6) == 121 && at(7) == 112) return "video";
    if(at(0) == 0x1A && at(1) == 0x45 && at(2) == 0xDF && at(3) == 0xA3) return "video";
    return "image";
}

// видео: кадры достаются системой Android (на других системах не работает)
function decodeVideo(bytes){
    var R;
    try{
        R = new Packages.android.media.MediaMetadataRetriever();
    }catch(e){
        throw new Error("Видео открывается только на Android. Сделай из него GIF");
    }
    var tmp = Vars.tmpDirectory.child("pixel-studio-video");
    tmp.writeBytes(bytes, false);
    try{
        R.setDataSource(tmp.absolutePath());
        var dur = parseInt(R.extractMetadata(9));      // длительность, мс
        if(!(dur > 0)) throw new Error("Не удалось прочитать видео");
        var vw = parseInt(R.extractMetadata(18)), vh = parseInt(R.extractMetadata(19));
        var rot = parseInt(R.extractMetadata(24)) || 0;
        if(rot == 90 || rot == 270){ var t = vw; vw = vh; vh = t; }
        // кадры сразу просим маленькими: так декодер работает в разы быстрее
        var k = Math.min(1, VIDEO_SIDE / Math.max(vw, vh));
        var w = Math.max(1, Math.round(vw * k)), h = Math.max(1, Math.round(vh * k));
        var n = Math.min(MAX_FRAMES, Math.max(2, Math.floor(dur / 250)));
        var frames = [], scaled = true;
        for(var i = 0; i < n; i++){
            var at = Math.floor(dur * 1000 * i / n);
            var bmp = null;
            if(scaled){
                try{
                    bmp = R.getScaledFrameAtTime(at, 2, w, h);     // Android 8.1 и новее
                }catch(e){
                    scaled = false;
                }
            }
            if(!scaled) bmp = R.getFrameAtTime(at, 2);             // ближайший ключевой кадр, это быстро
            if(bmp == null) continue;
            var bw = bmp.getWidth(), bh = bmp.getHeight();
            if(bw > w * 1.5){
                bmp = Packages.android.graphics.Bitmap.createScaledBitmap(bmp, w, h, true);
                bw = w; bh = h;
            }
            var px = java.lang.reflect.Array.newInstance(java.lang.Integer.TYPE, bw * bh);
            bmp.getPixels(px, 0, bw, 0, 0, bw, bh);
            // массив Java берём как есть: копировать его в JS по одному числу долго
            frames.push({w: bw, h: bh, data: px, delay: Math.round(dur / n)});
        }
        if(frames.length == 0) throw new Error("Не удалось достать кадры из видео");
        return frames;
    }finally{
        try{ R.release(); }catch(e){}
        tmp.delete();
    }
}

function loadFile(file){
    var bytes = file.readBytes();
    var kind = sniff(bytes);
    var frames, pix;
    if(kind == "gif"){
        frames = decodeGif(bytes);
    }else if(kind == "video"){
        frames = decodeVideo(bytes);
    }else if(kind == "msav"){
        var MapIO = Packages.mindustry.io.MapIO;
        pix = MapIO.generatePreview(MapIO.createMap(file, true));
        frames = [fromPixmap(pix)];
        pix.dispose();
    }else{
        try{
            pix = new Pixmap(bytes, 0, bytes.length);
        }catch(e){
            throw new Error("такой формат не поддерживается. Подходят PNG, JPG, BMP, GIF, MP4 и карты .msav");
        }
        frames = [fromPixmap(pix)];
        pix.dispose();
    }
    source = {id: ++sourceId, name: String(file.nameWithoutExtension()), frames: frames};
}

// ---------- картинка -> код ----------

// поворот по часовой (rot * 90 градусов), потом отражение слева направо
function turn(frame, rot, flip){
    if(rot == 0 && !flip) return frame;
    var w = rot % 2 == 0 ? frame.w : frame.h;
    var h = rot % 2 == 0 ? frame.h : frame.w;
    var out = [];
    for(var y = 0; y < h; y++){
        for(var x = 0; x < w; x++){
            var u = flip ? w - 1 - x : x;
            var sx = u, sy = y;
            if(rot == 1){ sx = y; sy = frame.h - 1 - u; }
            if(rot == 2){ sx = frame.w - 1 - u; sy = frame.h - 1 - y; }
            if(rot == 3){ sx = frame.w - 1 - y; sy = u; }
            out.push(frame.data[sy * frame.w + sx]);
        }
    }
    return {w: w, h: h, data: out, delay: frame.delay};
}

// масштабирует кадр в сетку с сохранением пропорций
// fill: заполнить экран с обрезкой краёв, иначе вписать целиком
function scale(frame, dw, dh, px, levels, fill){
    var gw = Math.ceil(dw / px), gh = Math.ceil(dh / px);
    var kx = dw / frame.w, ky = dh / frame.h;
    var k = fill ? Math.max(kx, ky) : Math.min(kx, ky);
    var ox = (dw - frame.w * k) / 2, oy = (dh - frame.h * k) / 2;
    var step = 255 / (levels - 1);
    // сколько проб на клетку по каждой оси: если исходник почти не крупнее экрана, хватит одной
    var n = 1 / k <= 1.5 ? 1 : (px >= 3 ? 3 : 2), cnt = n * n;

    var q = [], v;
    for(v = 0; v < 256; v++) q.push(Math.round(Math.round(v / step) * step));

    var xs = [], ys = [], i, x, y;
    for(x = 0; x < gw; x++){
        for(i = 0; i < n; i++){
            var sx = Math.floor(((x + (i + 0.5) / n) * px - ox) / k);
            xs.push(sx < 0 || sx >= frame.w ? -1 : sx);
        }
    }
    for(y = 0; y < gh; y++){
        for(i = 0; i < n; i++){
            var sy = Math.floor(((y + (i + 0.5) / n) * px - oy) / k);
            ys.push(sy < 0 || sy >= frame.h ? -1 : sy * frame.w);
        }
    }

    var data = frame.data, out = [];
    for(y = 0; y < gh; y++){
        if((y & 15) == 0) check();
        for(x = 0; x < gw; x++){
            var r = 0, g = 0, b = 0;
            for(var j = 0; j < n; j++){
                var row = ys[y * n + j];
                if(row < 0) continue;
                for(i = 0; i < n; i++){
                    var col = xs[x * n + i];
                    if(col < 0) continue;
                    var c = data[row + col];
                    r += (c >> 16) & 255; g += (c >> 8) & 255; b += c & 255;
                }
            }
            out.push((q[Math.round(r / cnt)] << 16) | (q[Math.round(g / cnt)] << 8) | q[Math.round(b / cnt)]);
        }
    }
    return {w: gw, h: gh, data: out};
}

// объединяет одинаковые пиксели в прямоугольники
function rects(img, x0, y0, w, h){
    var used = [], list = [];
    for(var y = 0; y < h; y++){
        for(var x = 0; x < w; x++){
            if(used[y * w + x]) continue;
            var c = img.data[(y0 + y) * img.w + x0 + x];
            var rw = 1, rh = 1;
            while(x + rw < w && !used[y * w + x + rw] && img.data[(y0 + y) * img.w + x0 + x + rw] == c) rw++;
            var grow = true;
            while(grow && y + rh < h){
                for(var i = 0; i < rw; i++){
                    if(used[(y + rh) * w + x + i] || img.data[(y0 + y + rh) * img.w + x0 + x + i] != c){
                        grow = false;
                        break;
                    }
                }
                if(grow) rh++;
            }
            for(var b = 0; b < rh; b++){
                for(var a = 0; a < rw; a++) used[(y + b) * w + x + a] = true;
            }
            list.push({x: x0 + x, y: y0 + y, w: rw, h: rh, c: c});
        }
    }
    list.sort((m, n) => m.c - n.c);
    return list;
}

function flushLines(lines){
    lines.push("sensor b display1 @bufferSize");
    lines.push("op greaterThan w b " + WAIT_LEVEL);
    lines.push("op mul w w 4");
    lines.push("op sub @counter @counter w");     // очередь полна: возвращаемся к sensor и ждём
    lines.push("drawflush display1");
}

function drawLines(list, dh, px){
    var lines = [], n = 0, last = -1;
    for(var i = 0; i < list.length; i++){
        var r = list[i];
        if(n >= CHUNK){
            flushLines(lines);
            n = 0;
            last = -1;
        }
        if(r.c != last){
            last = r.c;
            lines.push("draw color " + (r.c >> 16) + " " + ((r.c >> 8) & 255) + " " + (r.c & 255) + " 255 0 0");
            n++;
        }
        lines.push("draw rect " + (r.x * px) + " " + (dh - (r.y + r.h) * px) + " " + (r.w * px) + " " + (r.h * px) + " 0 0");
        n++;
    }
    flushLines(lines);
    return lines;
}

// делит экран на области, пока код каждой не влезет в один процессор
function programs(images, dh, px, delay){
    var out = [];
    var longest = 0;    // самый длинный кадр среди всех процессоров
    var maxStatic = 0;  // самая длинная неподвижная часть
    var frameLines = []; // сколько команд суммарно у всех процессоров на каждый кадр
    for(var fi = 0; fi < images.length; fi++) frameLines.push(0);
    function split(x, y, w, h){
        check();
        if(out.length > MAX_PROCS) return;
        var parts = [], same = true, total = 0, i;
        var area = w * h;
        // заведомо не влезет: не считаем зря
        if(area <= 4000){
            for(i = 0; i < images.length; i++){
                parts.push(drawLines(rects(images[i], x, y, w, h), dh, px));
                if(i > 0 && parts[i].join("\n") != parts[0].join("\n")) same = false;
            }
            var n = same ? 1 : parts.length;
            for(i = 0; i < n; i++) total += parts[i].length + 1;
            if(n > 1) total += 5 + n;

            if(total <= MAX_LINES){
                if(n == 1){
                    // картинка здесь не меняется: рисуем один раз и останавливаемся,
                    // иначе процессор гонял бы одни и те же команды без конца
                    maxStatic = Math.max(maxStatic, parts[0].length + 1);
                    out.push(parts[0].join("\n") + "\nstop");
                }else{
                    for(i = 0; i < n; i++) frameLines[i] += parts[i].length;
                    var code = ["op idiv f @time DELAY", "op mod f f " + n, "jump 0 strictEqual f last", "set last f", "op add @counter @counter f"];
                    var at = 5 + n;
                    for(i = 0; i < n; i++) longest = Math.max(longest, parts[i].length + 1);
                    for(i = 0; i < n; i++){
                        code.push("jump " + at + " always 0 0");
                        at += parts[i].length + 1;
                    }
                    for(i = 0; i < n; i++){
                        code = code.concat(parts[i]);
                        code.push("end");
                    }
                    out.push(code.join("\n"));
                }
                return;
            }
        }
        if(w >= h && w > 1){
            var a = Math.floor(w / 2);
            split(x, y, a, h);
            split(x + a, y, w - a, h);
        }else if(h > 1){
            var b = Math.floor(h / 2);
            split(x, y, w, b);
            split(x, y + b, w, h - b);
        }else{
            throw new Error("Слишком много кадров для одного процессора");
        }
    }
    split(0, 0, images[0].w, images[0].h);
    if(out.length > MAX_PROCS) throw new Error("Слишком сложно: уменьши качество или размер");
    return {codes: out, longest: longest, maxStatic: maxStatic, busiest: Math.max.apply(null, frameLines), delay: delay};
}

// ---------- расстановка блоков ----------

// свободные места для процессоров вокруг дисплея, откуда достаёт связь
function places(bw, bh, tiled, proc){
    var s = proc.size, range = proc.range / Vars.tilesize;
    var R = Math.ceil(range) + 2;
    var list = [];
    for(var y = -Math.ceil(R / s) * s; y < bh + R; y += s){
        for(var x = -Math.ceil(R / s) * s; x < bw + R; x += s){
            if(x + s > 0 && x < bw && y + s > 0 && y < bh) continue;
            var cx = x + s / 2, cy = y + s / 2;
            var tx = 0, ty = 0, mx = bw / 2, my = bh / 2, size = bw;
            if(tiled){
                tx = Math.max(0, Math.min(bw - 1, Math.floor(cx)));
                ty = Math.max(0, Math.min(bh - 1, Math.floor(cy)));
                mx = tx + 0.5; my = ty + 0.5; size = 1;
            }
            var dist = Math.sqrt((cx - mx) * (cx - mx) + (cy - my) * (cy - my));
            if(dist > range + size / 2 - 0.5) continue;
            var gap = Math.max(-x - s, x - bw, -y - s, y - bh);
            list.push({x: x, y: y, tx: tx, ty: ty, order: gap * 1000 + dist});
        }
    }
    list.sort((a, b) => a.order - b.order);
    return list;
}

// гиперпроцессорам нужна криожидкость: ряды над дисплеем,
// между каждой парой рядов дорожка из жидкостных маршрутизаторов
function hyperPlaces(bw, bh, tiled, proc, count){
    var s = proc.size, range = proc.range / Vars.tilesize;
    var cols = Math.max(Math.ceil(bw / s), Math.min(20, Math.ceil(Math.sqrt(count * 1.2))));
    var list = [];
    for(var k = 0; list.length < count && bh + k * (s * 2 + 1) < 64; k++){
        var base = bh + k * (s * 2 + 1);
        for(var half = 0; half < 2; half++){
            var y = base + half * (s + 1);
            for(var i = 0; i < cols && list.length < count; i++){
                var x = i * s;
                var cx = x + s / 2, cy = y + s / 2;
                var tx = 0, ty = 0, mx = bw / 2, my = bh / 2, size = bw;
                if(tiled){
                    tx = Math.max(0, Math.min(bw - 1, Math.floor(cx)));
                    ty = bh - 1;
                    mx = tx + 0.5; my = ty + 0.5; size = 1;
                }
                var dist = Math.sqrt((cx - mx) * (cx - mx) + (cy - my) * (cy - my));
                if(dist > range + size / 2 - 0.5) continue;
                list.push({x: x, y: y, tx: tx, ty: ty, lane: base + s});
            }
        }
    }
    return list;
}

// маршрутизаторы: колонна слева (x = -1) и дорожки вправо
function pipes(spots, size){
    var lanes = {}, first = 1000, last = 0, out = [];
    spots.forEach(p => {
        lanes[p.lane] = Math.max(lanes[p.lane] || 0, p.x + size);
        first = Math.min(first, p.lane);
        last = Math.max(last, p.lane);
    });
    for(var y = first; y <= last; y++) out.push({x: -1, y: y});
    for(var key in lanes){
        for(var x = 0; x < lanes[key]; x++) out.push({x: x, y: Number(key)});
    }
    return out;
}

function build(o, hook){
    var type = TYPES[o.type], q = QUALITY[o.quality];
    var block = Vars.content.block(type.block);
    if(block == null) throw new Error("В этой версии игры нет такого дисплея");
    var tiled = o.type == 2;
    var frames = source.frames.map(f => turn(f, o.rot, o.flip));
    var first = frames[0];

    var bw, bh, dw, dh;
    if(tiled){
        var aspect = first.w / first.h;
        bw = aspect >= 1 ? o.tiles : Math.max(2, Math.round(o.tiles * aspect));
        bh = aspect >= 1 ? Math.max(2, Math.round(o.tiles / aspect)) : o.tiles;
        dw = 32 * bw - 12;
        dh = 32 * bh - 12;
    }else{
        bw = bh = block.size;
        dw = dh = block.displaySize;
    }

    var key = [source.id, o.type, tiled ? o.tiles : 0, o.quality, o.fill ? 1 : 0, o.rot, o.flip ? 1 : 0].join("|");
    var images, program, shown = false;
    if(cache != null && cache.key == key){
        images = cache.images;
        program = cache.program;
    }else{
        images = frames.map(f => scale(f, dw, dh, q.px, q.levels, o.fill));
        var sum = 0;
        source.frames.forEach(f => sum += f.delay);
        var delay = Math.max(200, Math.round(sum / source.frames.length));
        // картинки готовы: сразу показываем их в окне, пока считается код
        if(hook != null && texKey != key){
            hook(originalPixmap(frames[0]), previewPixmap(images[0], q.px, dw, dh), key);
            shown = true;
        }
        program = programs(images, dh, q.px, delay);
        cache = {key: key, images: images, program: program};
    }
    if(!shown && hook != null && texKey != key) hook(originalPixmap(frames[0]), previewPixmap(images[0], q.px, dw, dh), key);
    var codes = program.codes;

    var wanted = PROCS[o.proc].block;
    var proc = Vars.content.block(wanted || "micro-processor");
    var hyper = wanted == "hyper-processor";
    var spots = hyper ? hyperPlaces(bw, bh, tiled, proc, codes.length) : places(bw, bh, tiled, proc);
    // микропроцессор делает 2 команды в тик: на длинной программе картинка рисовалась бы секундами
    var slow = Math.max(program.longest, program.maxStatic) > 300;
    if(wanted == null && (images.length > 1 || slow || spots.length < codes.length)){
        proc = Vars.content.block("logic-processor");
        spots = places(bw, bh, tiled, proc);
    }
    if(spots.length < codes.length) throw new Error("Процессоры не помещаются: нужно " + codes.length + ", мест " + spots.length + ". Уменьши качество или выбери другой процессор");
    spots = spots.slice(0, codes.length);
    var water = hyper ? pipes(spots, proc.size) : [];

    // кадр должен успеть нарисоваться: упираемся либо в скорость процессора, либо в дисплей
    var ticks = Math.max(program.longest / proc.instructionsPerTick, program.busiest / DISPLAY_RATE);
    var frameTime = Math.max(program.delay, Math.ceil(ticks * 1000 / 60) + 50);
    codes = codes.map(c => c.replace("@time DELAY", "@time " + frameTime));

    var minX = 0, minY = 0, maxX = bw, maxY = bh;
    spots.forEach(s => {
        minX = Math.min(minX, s.x); minY = Math.min(minY, s.y);
        maxX = Math.max(maxX, s.x + proc.size); maxY = Math.max(maxY, s.y + proc.size);
    });
    water.forEach(w => {
        minX = Math.min(minX, w.x); maxX = Math.max(maxX, w.x + 1); maxY = Math.max(maxY, w.y + 1);
    });
    var width = maxX - minX, height = maxY - minY;
    if(width > 64 || height > 64) throw new Error("Схема больше 64x64. Уменьши качество или размер");

    var tiles = new Seq();
    var off = Math.floor((block.size - 1) / 2);
    if(tiled){
        for(var y = 0; y < bh; y++){
            for(var x = 0; x < bw; x++) tiles.add(new Schem.Stile(block, x - minX, y - minY, null, 0));
        }
    }else{
        tiles.add(new Schem.Stile(block, off - minX, off - minY, null, 0));
    }

    var pOff = Math.floor((proc.size - 1) / 2);
    for(var i = 0; i < codes.length; i++){
        var s = spots[i];
        var px = s.x + pOff - minX, py = s.y + pOff - minY;
        var lx = (tiled ? s.tx : off) - minX, ly = (tiled ? s.ty : off) - minY;
        var links = new Seq();
        links.add(new LB.LogicLink(lx - px, ly - py, "display1", true));
        tiles.add(new Schem.Stile(proc, px, py, LB.compress(codes[i], links), 0));
    }

    if(water.length > 0){
        var router = Vars.content.block("liquid-router");
        water.forEach(w => tiles.add(new Schem.Stile(router, w.x - minX, w.y - minY, null, 0)));
    }

    var tags = new StringMap();
    tags.put("name", source.name);
    tags.put("description", "Pixel Studio: " + type.name + " дисплей, " + proc.localizedName + ", процессоров " + codes.length +
        (images.length > 1 ? ", кадров " + images.length : ""));
    var schematic = new Schem(tiles, tags, width, height);

    // теги схемы: иконка-гора (картинки и видео), каким дисплеем показывается и на каком процессоре
    var Iconc = Packages.mindustry.gen.Iconc;
    var mountain = Iconc.codes.get("terrain", 0);
    if(mountain > 0) schematic.labels.add(String.fromCharCode(mountain));
    [block, proc].forEach(b => {
        if(b.hasEmoji()) schematic.labels.add(String(b.emoji()));
    });

    return {
        schematic: schematic, bw: bw, bh: bh, dw: dw, dh: dh, px: q.px,
        procs: codes.length, width: width, height: height, frames: images.length,
        proc: proc, hyper: hyper, frameTime: frameTime
    };
}

// ---------- ресурсы ----------

// блоки схемы, запрещённые правилами сервера или карты
function bannedText(schematic){
    var rules = Vars.state.rules, names = [], seen = {};
    schematic.tiles.each(t => {
        if(rules.isBanned(t.block) && !seen[t.block.name]){
            seen[t.block.name] = true;
            names.push(t.block.localizedName);
        }
    });
    return names.length == 0 ? null : "Сервер запретил блоки: " + names.join(", ") + ". Схему не построить";
}

function missing(schematic){
    var st = Vars.state;
    if(!st.isGame() || st.rules.infiniteResources || st.rules.editor) return null;
    var core = Vars.player.team().core();
    if(core == null) return "Нет ядра у твоей команды";
    var need = schematic.requirements(), lines = [];
    Vars.content.items().each(item => {
        var n = need.get(item), have = core.items.get(item);
        if(n > have) lines.push(item.localizedName + ": нужно " + n + ", есть " + have);
    });
    return lines.length == 0 ? null : "Не хватает ресурсов!\n" + lines.join("\n");
}

function costText(schematic){
    var need = schematic.requirements(), lines = [];
    Vars.content.items().each(item => {
        var n = need.get(item);
        if(n > 0) lines.push(item.localizedName + " " + n);
    });
    return lines.join(", ");
}

// ---------- окно ----------

var busy = null;                 // что сейчас делается, пока считаем в фоне
var running = false, dirty = false, pendingFile = null;
var origTex = null, prevTex = null;

// картинка кадра для окна, не больше 300 точек по стороне
function originalPixmap(frame){
    var k = Math.min(1, 300 / Math.max(frame.w, frame.h));
    var w = Math.max(1, Math.floor(frame.w * k)), h = Math.max(1, Math.floor(frame.h * k));
    var pix = new Pixmap(w, h);
    for(var y = 0; y < h; y++){
        var row = Math.min(frame.h - 1, Math.floor(y / k)) * frame.w;
        for(var x = 0; x < w; x++){
            pix.setRaw(x, y, (frame.data[row + Math.min(frame.w - 1, Math.floor(x / k))] << 8) | 255);
        }
    }
    return pix;
}

// как картинка будет выглядеть на дисплее (тоже не больше 300 точек)
function previewPixmap(img, px, dw, dh){
    var k = Math.min(1, 300 / Math.max(dw, dh));
    var w = Math.max(1, Math.floor(dw * k)), h = Math.max(1, Math.floor(dh * k));
    var pix = new Pixmap(w, h);
    for(var y = 0; y < h; y++){
        var row = Math.min(img.h - 1, Math.floor(Math.floor(y / k) / px)) * img.w;
        for(var x = 0; x < w; x++){
            pix.setRaw(x, y, (img.data[row + Math.min(img.w - 1, Math.floor(Math.floor(x / k) / px))] << 8) | 255);
        }
    }
    return pix;
}

function makeTexture(pix){
    var tex = new Texture(pix);
    tex.setFilter(Texture.TextureFilter.nearest);
    pix.dispose();
    return tex;
}

// картинки пришли из фонового расчёта: показываем их, пока считается код
function setImages(origPix, prevPix, key){
    if(origTex != null) origTex.dispose();
    if(prevTex != null) prevTex.dispose();
    origTex = makeTexture(origPix);
    prevTex = makeTexture(prevPix);
    texKey = key;
    result = null;
    refresh();
}

// просим пересчитать. Расчёт стартует через треть секунды после последнего нажатия,
// а если настройки поменяли во время расчёта, он сразу бросается
function schedule(file){
    want++;
    if(file != null){
        pendingFile = file;
        opt.rot = 0;
        opt.flip = false;
    }
    busy = file != null ? "Загружаю файл..." : "Считаю...";
    refresh();
    if(file != null){
        kick();
        return;
    }
    var mine = want;
    Time.runTask(18, run(() => { if(mine == want) kick(); }));
}

function kick(){
    if(running || (want == current && pendingFile == null)) return;
    running = true;
    current = want;
    var load = pendingFile;
    pendingFile = null;
    var o = {type: opt.type, quality: opt.quality, tiles: opt.tiles, fill: opt.fill, rot: opt.rot, flip: opt.flip, proc: opt.proc};

    var thread = Threads.daemon(run(() => {
        var r = null, loadErr = null, buildErr = null;
        try{
            if(load != null) loadFile(load);
        }catch(e){
            loadErr = String(e.message || e);
            Log.err("[graphic-design] " + e);
        }
        if(loadErr == null && source != null){
            try{
                check();
                r = build(o, (op, pp, key) => Core.app.post(run(() => setImages(op, pp, key))));
            }catch(e){
                if(e !== CANCEL){
                    buildErr = String(e.message || e);
                    Log.err("[graphic-design] " + e);
                }
            }
        }
        Core.app.post(run(() => {
            running = false;
            if(want != current){      // пока считали, настройки поменялись
                kick();
                return;
            }
            busy = null;
            if(loadErr != null){
                errorText = "Не открылся файл: " + loadErr;
            }else{
                errorText = buildErr;
                result = r;
            }
            refresh();
        }));
    }));
    thread.setPriority(1);     // расчёт не должен отнимать время у картинки на экране
}

function choose(){
    var done = file => Core.app.post(run(() => schedule(file)));
    var p = Vars.platform;
    if(typeof p.showMultiFileChooser === "function"){
        p.showMultiFileChooser(done, "png", "jpg", "jpeg", "bmp", "gif", "mp4", "webm", "msav");
    }else{
        Packages.mindustry.ui.FileChooser.open("png", "jpg", "jpeg", "bmp", "gif", "mp4", "webm", "msav").submit(done);
    }
}

function place(){
    Vars.schematics.add(result.schematic);
    if(Vars.state.isGame()){
        dialog.hide();
        Vars.ui.schematics.hide();
        Vars.control.input.useSchematic(result.schematic);
    }else{
        Vars.ui.showInfo("Схема сохранена");
        dialog.hide();
    }
}

function choice(row, names, selected, w, set, hint){
    names.forEach((name, i) => {
        var cell = row.button(name, Styles.togglet, () => { set(i); schedule(null); })
            .size(w, 46).pad(2).checked(selected == i);
        if(hint != null) cell.tooltip(hint);
    });
}

function refresh(){
    var c = dialog.cont;
    c.clear();
    var W = Core.graphics.getWidth(), H = Core.graphics.getHeight();
    var side = Math.max(160, Math.min(H * 0.40, W * 0.30));

    // сверху: добавить файл
    c.button("Добавить файл", Icon.upload, () => choose()).size(320, 56).padBottom(6).row();

    // посередине: оригинал, рядом предпросмотр, справа сведения
    c.table(cons(m => {
        if(origTex == null){
            var hint = busy != null ? busy : (source == null ? "Добавь картинку, GIF, видео или карту" : "");
            m.add(hint).pad(50);
        }else{
            m.table(cons(t => {
                t.add("Оригинал").padBottom(4).row();
                var k = side / Math.max(origTex.width, origTex.height);
                t.image(new TextureRegionDrawable(new TextureRegion(origTex))).size(origTex.width * k, origTex.height * k);
            })).pad(8);
            m.table(cons(t => {
                t.add("Так будет на дисплее").padBottom(4).row();
                var k = side / Math.max(prevTex.width, prevTex.height);
                t.image(new TextureRegionDrawable(new TextureRegion(prevTex))).size(prevTex.width * k, prevTex.height * k);
            })).pad(8);
            m.table(cons(t => {
                t.defaults().left().width(Math.min(380, W * 0.26)).wrap().padBottom(4);
                if(busy != null) t.add("[accent]" + busy).row();
                if(result != null){
                    t.add("Процессоров: " + result.procs + "\nСхема: " + result.width + "x" + result.height +
                        "\nКадров: " + result.frames + "\nСтавятся: " + result.proc.localizedName +
                        (result.frames > 1 ? "\nКадр: " + result.frameTime + " мс" : "")).row();
                    t.add(costText(result.schematic)).row();
                    if(result.procs > 100) t.add("[scarlet]Очень много процессоров! Уменьши качество или размер, иначе стройка будет долгой").row();
                    if(result.hyper) t.add("[scarlet]Гиперпроцессорам нужна криожидкость! Подведи её к маршрутизаторам слева").row();
                    var banned = Vars.state.isGame() ? bannedText(result.schematic) : null;
                    if(banned != null) t.add("[scarlet]" + banned).row();
                    var lack = missing(result.schematic);
                    if(lack != null) t.add("[scarlet]" + lack).row();
                }
            })).pad(8).top();
        }
    })).growY().row();

    if(errorText != null) c.add("[scarlet]" + errorText).width(Math.min(900, W * 0.7)).wrap().padBottom(4).row();

    // снизу: настройки, у каждой строки есть подпись, у кнопок подсказка при удержании
    c.table(cons(t => {
        t.table(cons(row => {
            row.add("Дисплей:").padRight(6);
            choice(row, TYPES.map(x => x.name), opt.type, 120, i => opt.type = i, "Какой дисплей показывает картинку");
            if(opt.type == 2){
                var sizeText = result != null ? result.bw + "x" + result.bh + " блоков" : opt.tiles + " блоков";
                row.button("-", () => { opt.tiles = Math.max(2, opt.tiles - 1); schedule(null); }).size(46).pad(2);
                row.add("Размер: " + sizeText).pad(4);
                row.button("+", () => { opt.tiles = Math.min(16, opt.tiles + 1); schedule(null); }).size(46).pad(2);
            }
            row.add("   Качество:").padRight(6);
            choice(row, QUALITY.map(x => x.name), opt.quality, 95, i => opt.quality = i, "Чем выше, тем чётче картинка, но больше процессоров и дольше расчёт");
        })).row();
        t.table(cons(row => {
            row.add("Картинка:").padRight(6);
            choice(row, ["Вписать", "Заполнить"], opt.fill ? 1 : 0, 115, i => opt.fill = i == 1, "Вписать: картинка целиком. Заполнить: на весь экран, края обрезаются");
            row.button("Повернуть", () => { opt.rot = (opt.rot + 1) % 4; schedule(null); }).size(115, 46).pad(2);
            row.button("Отразить", Styles.togglet, () => { opt.flip = !opt.flip; schedule(null); })
                .size(115, 46).pad(2).checked(opt.flip);
            row.add("   Процессор:").padRight(6);
            choice(row, PROCS.map(x => x.name), opt.proc, 85, i => opt.proc = i, "Какой процессор рисует. Лучше процессор, быстрее кадры, но дороже");
        }));
    })).padTop(4);
}

function open(){
    if(dialog == null){
        dialog = new BaseDialog("Pixel Studio");
        dialog.addCloseButton();
        var b = dialog.buttons.button("Создать схему", Icon.ok, () => place()).size(240, 64);
        b.get().setDisabled(boolp(() => result == null || busy != null));
    }
    refresh();
    dialog.show();
}

Events.on(ClientLoadEvent, e => {
    Vars.ui.schematics.buttons.button("Графика", Icon.image, () => open());
});
