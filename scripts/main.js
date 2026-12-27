// Pixel Studio: картинки, GIF и карты на логических дисплеях

var LB = Packages.mindustry.world.blocks.logic.LogicBlock;
var Schem = Packages.mindustry.game.Schematic;

var MAX_FRAMES = 30;    // кадров в готовой схеме
var MAX_SRC = 48;       // кадров, которые читаем из GIF и видео
var VIDEO_SIDE = 256;   // самая длинная сторона кадра видео
// дисплей принимает не больше 1024 команд за кадр, остальные теряются,
// поэтому рисуем порциями и перед каждой ждём, пока в очереди дисплея появится место
var CHUNK = 120;        // команд в одной порции (буфер процессора вмещает 256)
var WAIT_LEVEL = 750;   // порцию отправляем, только когда в очереди дисплея не больше этого
var DISPLAY_RATE = 500;  // команд за тик, которые дисплей успевает нарисовать (на телефоне кадров бывает меньше 60)
var DRAW_SECONDS = 0.4;  // за сколько секунд должна дорисоваться неподвижная картинка
var ATOMIC_LIMIT = 900; // сколько команд за кадр можно отправить в дисплей разом, чтобы кадр сменился целиком
var STATIC_GROUP = 6;  // сколько процессоров статичной картинки стартуют одновременно
var ATOMIC_PART = 250;  // команд в буфере процессора до отправки (в игре лимит 256)
var MAX_LINES = 998;    // строк кода в одном процессоре
var MAX_PROCS = 900;
var MAX_SIDE = 128;     // схему больше 128x128 игра не загрузит

var QUALITY = [
    {name: "Низкое", px: 4, levels: 4},
    {name: "Среднее", px: 3, levels: 6},
    {name: "Высокое", px: 2, levels: 8},
    {name: "Макс", px: 1, levels: 64},
    {name: "Авто", auto: true}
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

var opt = {type: 0, quality: 4, tiles: 6, fill: true, rot: 0, flip: false, proc: 0, fps: 0};
var emojiText = "";
var fpsText = "";
var sourceId = 0;
var want = 0, current = 0;      // номер последнего запроса и номер того, что считается сейчас
var CANCEL = "pixel-studio-cancelled";
var texKey = null;              // для какого расчёта сейчас показаны картинки в окне
var cache = null, cacheMap = {};       // последний расчёт кадров и кода: не повторяем, когда меняется только процессор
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
    if(frames.length > MAX_SRC){
        var picked = [], step = frames.length / MAX_SRC;
        for(i = 0; i < MAX_SRC; i++){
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
        // кадры берём с родным шагом видео, чтобы потом выбирать любой FPS
        var rate = parseFloat(R.extractMetadata(25));
        if(!(rate >= 1 && rate <= 120)) rate = 30;
        var stepMs = 1000 / rate;
        var n = Math.min(MAX_SRC, Math.max(2, Math.floor(dur / stepMs)));
        var frames = [], scaled = true;
        for(var i = 0; i < n; i++){
            var at = Math.floor(stepMs * 1000 * i);
            var shown = "Читаю видео: кадр " + (i + 1) + " из " + n;
            Core.app.post(run(() => { busy = shown; if(dialog != null) refresh(); }));
            var bmp = null;
            if(scaled){
                try{
                    bmp = R.getScaledFrameAtTime(at, 3, w, h);     // Android 8.1 и новее, точный кадр
                }catch(e){
                    scaled = false;
                }
            }
            if(!scaled) bmp = R.getFrameAtTime(at, 3);
            if(bmp == null) continue;
            var bw = bmp.getWidth(), bh = bmp.getHeight();
            if(bw > w * 1.5){
                bmp = Packages.android.graphics.Bitmap.createScaledBitmap(bmp, w, h, true);
                bw = w; bh = h;
            }
            var px = java.lang.reflect.Array.newInstance(java.lang.Integer.TYPE, bw * bh);
            bmp.getPixels(px, 0, bw, 0, 0, bw, bh);
            // массив Java берём как есть: копировать его в JS по одному числу долго
            frames.push({w: bw, h: bh, data: px, delay: stepMs});
        }
        if(frames.length == 0) throw new Error("Не удалось достать кадры из видео");
        return frames;
    }finally{
        try{ R.release(); }catch(e){}
        tmp.delete();
    }
}

// эмодзи игры по имени (:alphachan:, :copper:, :duo:...): картинка берётся из атласа игры
var emojiTex = null;
function emojiFrame(name){
    if(emojiTex == null){
        emojiTex = {};
        try{
            var lines = String(Core.files.internal("icons/icons.properties").readString()).split("\n");
            for(var i = 0; i < lines.length; i++){
                var eq = lines[i].indexOf("=");
                if(eq < 0) continue;
                var nt = lines[i].substring(eq + 1).trim().split("|");
                if(nt.length >= 2) emojiTex[nt[0]] = nt[1];
            }
        }catch(e){
            Log.err("[graphic-design] icons.properties: " + e);
        }
        if(emojiTex.alphaaaa) emojiTex.alphachan = emojiTex.alphaaaa;
    }
    var region = null, tries = [emojiTex[name], emojiTex[name.toLowerCase()], name, name.toLowerCase()];
    for(var t = 0; t < tries.length && region == null; t++){
        if(tries[t] == null) continue;
        var found = Core.atlas.find(String(tries[t]));
        if(found.found()) region = found;
    }
    if(region == null) throw new Error("эмодзи :" + name + ": не найден");
    var pr = null;
    try{
        var page = Packages.mindustry.ui.UI.packer.getPages().first();
        if(region.texture == page.getTexture()){
            pr = new Packages.arc.graphics.g2d.PixmapRegion(page.getPixmap(), region.getX(), region.getY(), region.width, region.height);
        }
    }catch(e){
        pr = null;
    }
    if(pr == null) pr = Core.atlas.getPixmap(region);
    var w = region.width, h = region.height, data = [];
    for(var y = 0; y < h; y++){
        for(var x = 0; x < w; x++){
            var c = pr.get(x, y), a = c & 255;
            var r = ((c >>> 24) & 255) * a / 255, g = ((c >>> 16) & 255) * a / 255, b = ((c >>> 8) & 255) * a / 255;
            data.push((Math.round(r) << 16) | (Math.round(g) << 8) | Math.round(b));
        }
    }
    return {w: w, h: h, data: data, delay: 100};
}

function loadFile(file){
    if(typeof file.emoji === "string"){
        source = {id: ++sourceId, name: file.emoji, frames: [emojiFrame(file.emoji)]};
        return;
    }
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
            r = Math.round(r / cnt); g = Math.round(g / cnt); b = Math.round(b / cnt);
            out.push((q[r] << 16) | (q[g] << 8) | q[b]);
        }
    }
    return {w: gw, h: gh, data: out};
}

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

// сколько строк кода займёт список прямоугольников (как у drawLines)
function lineCount(list){
    var lines = 0, chunk = 0, last = -1;
    for(var i = 0; i < list.length; i++){
        if(chunk >= CHUNK){ lines += 5; chunk = 0; last = -1; }
        if(list[i].c != last){ last = list[i].c; lines++; chunk++; }
        lines++; chunk++;
    }
    return lines + 5;
}

// только цвета и прямоугольники, без отправки на дисплей
function colorLine(c){
    return "draw color " + (c >> 16) + " " + ((c >> 8) & 255) + " " + (c & 255) + " 255 0 0";
}

function rawLines(list, dh, px){
    var lines = [], last = -1;
    for(var i = 0; i < list.length; i++){
        var r = list[i];
        if(r.c != last){
            last = r.c;
            lines.push(colorLine(r.c));
        }
        lines.push("draw rect " + (r.x * px) + " " + (dh - (r.y + r.h) * px) + " " + (r.w * px) + " " + (r.h * px) + " 0 0");
    }
    return lines;
}

function rawCount(list){
    var n = 0, last = -1;
    for(var i = 0; i < list.length; i++){
        if(list[i].c != last){ last = list[i].c; n++; }
        n++;
    }
    return n;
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
            lines.push(colorLine(r.c));
            n++;
        }
        lines.push("draw rect " + (r.x * px) + " " + (dh - (r.y + r.h) * px) + " " + (r.w * px) + " " + (r.h * px) + " 0 0");
        n++;
    }
    flushLines(lines);
    return lines;
}

// делит экран на области, пока код каждой не влезет в один процессор
function sameList(a, b){
    if(a.length != b.length) return false;
    for(var i = 0; i < a.length; i++){
        var m = a[i], n = b[i];
        if(m.x != n.x || m.y != n.y || m.w != n.w || m.h != n.h || m.c != n.c) return false;
    }
    return true;
}

// одна картинка: список режем подряд на куски по cap строк, на каждый свой процессор
function staticPrograms(list, dh, px, cap){
    var out = [], from = 0, longest = 0;
    while(from < list.length){
        check();
        var lines = 12, chunk = 0, last = -1, to = from;
        while(to < list.length){
            var cost = 1;
            if(chunk >= CHUNK) cost += 5;
            var fresh = chunk >= CHUNK || list[to].c != last;
            if(fresh) cost++;
            if(lines + cost > cap && to > from) break;
            if(chunk >= CHUNK){ chunk = 0; }
            if(fresh){ last = list[to].c; chunk++; }
            chunk++;
            lines += cost;
            to++;
        }
        var part = drawLines(list.slice(from, to), dh, px);
        longest = Math.max(longest, part.length + 8);
        // процессоры стартуют группами с задержкой, чтобы не переполнить общую очередь дисплея (лишние команды игра
        // выбрасывает). Рисуем 3 прохода: что потерялось, дорисуется. Заливки экрана нет: процессоры строятся
        // по очереди, и поздняя заливка стёрла бы уже нарисованное
        var n = out.length;
        var head = n == 0 ? ["set pass 0"]
                          : ["wait " + (0.05 + Math.floor(n / STATIC_GROUP) * 0.03).toFixed(2), "set pass 0"];
        var tail = ["op add pass pass 1", "wait 0.7", "jump " + head.length + " lessThan pass 3", "stop"];
        out.push(head.concat(part, tail).join("\n"));
        from = to;
        if(out.length > MAX_PROCS) throw new Error("Слишком сложно: уменьши качество или размер");
    }
    return {codes: out, longest: longest, maxStatic: longest, busiest: list.length, frames: 1};
}

// видео и GIF: экран делится на области, у каждой процессора свой набор кадров.
// lists[i] - прямоугольники кадра i, cap - сколько строк на кадр, staticCap - для области, где ничего не меняется
function videoPrograms(lists, dh, px, cap, staticCap, W, H, atomic){
    var out = [], n = lists.length, busiest = new Array(n), longest = 0, maxStatic = 0, i;
    for(i = 0; i < n; i++) busiest[i] = 0;
    function split(x, y, w, h, ls){
        check();
        if(out.length > MAX_PROCS) return;
        var counts = [], any = false, same = true;
        for(i = 0; i < n; i++){
            counts.push(ls[i].length == 0 ? 0 : (atomic ? rawCount(ls[i]) : lineCount(ls[i])));
            if(ls[i].length > 0) any = true;
            if(i > 0 && same && !sameList(ls[i], ls[0])) same = false;
        }
        if(!any) return;
        var total = 0, worst = 0;
        for(i = 0; i < n; i++){ total += counts[i] + 1; worst = Math.max(worst, counts[i]); }
        total += (atomic ? 10 : 5) + n;
        if(same){
            if(counts[0] + 1 <= staticCap){
                var part = drawLines(ls[0], dh, px);
                maxStatic = Math.max(maxStatic, part.length + 1);
                out.push(part.join("\n") + "\nstop");
                return;
            }
        }else if(worst <= cap && total <= MAX_LINES){
            var parts = [];
            for(i = 0; i < n; i++){
                parts.push(ls[i].length == 0 ? [] : (atomic ? rawLines(ls[i], dh, px) : drawLines(ls[i], dh, px)));
                busiest[i] += parts[i].length;
                longest = Math.max(longest, parts[i].length + 1);
            }
            if(atomic){
                // сначала готовим следующий кадр в буфере, а в нужный момент все процессоры отправляют его разом
                var wait = 5 + n, pos = wait + 5;
                var ac = ["op idiv last @time DELAY", "op sub last last 1", "op add g last 1", "op mod g g " + n, "op add @counter @counter g"];
                for(i = 0; i < n; i++){
                    ac.push("jump " + pos + " always 0 0");
                    pos += parts[i].length + 1;
                }
                ac.push("op idiv f @time DELAY", "jump " + wait + " equal f last", "drawflush display1", "set last f", "jump 2 always 0 0");
                for(i = 0; i < n; i++){
                    ac = ac.concat(parts[i]);
                    ac.push("jump " + wait + " always 0 0");
                }
                out.push(ac.join("\n"));
                return;
            }
            var code = ["op idiv f @time DELAY", "op mod f f " + n, "jump 0 strictEqual f last", "set last f", "op add @counter @counter f"];
            var at = 5 + n;
            for(i = 0; i < n; i++){
                code.push("jump " + at + " always 0 0");
                at += parts[i].length + 1;
            }
            for(i = 0; i < n; i++){
                code = code.concat(parts[i]);
                code.push("end");
            }
            out.push(code.join("\n"));
            return;
        }
        if(w <= 1 && h <= 1) throw new Error("FPS слишком высокий для этого процессора: поставь меньше");
        var horizontal = w >= h && w > 1, a = horizontal ? Math.floor(w / 2) : Math.floor(h / 2);
        var lo = [], hi = [];
        for(i = 0; i < n; i++){
            var l1 = [], l2 = [];
            for(var k = 0; k < ls[i].length; k++){
                var q = ls[i][k];
                if((horizontal ? q.x - x : q.y - y) < a) l1.push(q); else l2.push(q);
            }
            lo.push(l1); hi.push(l2);
        }
        if(horizontal){
            split(x, y, a, h, lo);
            split(x + a, y, w - a, h, hi);
        }else{
            split(x, y, w, a, lo);
            split(x, y + a, w, h - a, hi);
        }
    }
    split(0, 0, W, H, lists);
    if(out.length > MAX_PROCS) throw new Error("Слишком сложно: уменьши качество или размер");
    return {codes: out, longest: longest, maxStatic: maxStatic, busiest: Math.max.apply(null, busiest), frames: n};
}

// ---------- расстановка блоков ----------

// свободные места для процессоров вокруг дисплея, откуда достаёт связь
function places(bw, bh, tiled, proc){
    var s = proc.size, range = proc.range / Vars.tilesize;
    var R = Math.ceil(range) + 2, n = Math.ceil(R / s) + 1;
    var list = [];
    function add(x, y){
        var cx = x + s / 2, cy = y + s / 2;
        var tx = 0, ty = 0, mx = bw / 2, my = bh / 2, size = bw;
        if(tiled){
            tx = Math.max(0, Math.min(bw - 1, Math.floor(cx)));
            ty = Math.max(0, Math.min(bh - 1, Math.floor(cy)));
            mx = tx + 0.5; my = ty + 0.5; size = 1;
        }
        var dist = Math.sqrt((cx - mx) * (cx - mx) + (cy - my) * (cy - my));
        if(dist > range + size / 2 - 0.1) return;
        var gap = Math.max(-x - s, x - bw, -y - s, y - bh);
        list.push({x: x, y: y, tx: tx, ty: ty, order: gap * 1000 + dist});
    }
    // каждая сторона начинается вплотную к дисплею, без зазоров
    var i, j;
    for(i = -n; i <= n; i++){
        for(j = 0; j < n; j++){
            add(i * s, bh + j * s);              // сверху
            add(i * s, -(j + 1) * s);            // снизу
        }
    }
    for(j = 0; j * s + s <= bh; j++){
        for(i = 0; i < n; i++){
            add(-(i + 1) * s, j * s);            // слева
            add(bw + i * s, j * s);              // справа
        }
    }
    list.sort((a, b) => a.order - b.order);
    return list;
}

// гиперпроцессорам нужна криожидкость: ряды процессоров с дорожкой из жидкостных маршрутизаторов
// между каждой парой рядов. Дисплей стоит у правого края, слева от него тоже ряды, без пустых полос
function hyperLayout(bw, bh, tiled, proc, count, cols){
    var s = proc.size, range = proc.range / Vars.tilesize;
    var groupH = s * 2 + 1;
    var G = Math.ceil((range + bh) / groupH) + 1;
    var cand = [];
    for(var g = -G; g <= G; g++){
        var base = g * groupH;
        for(var half = 0; half < 2; half++){
            var y = base + half * (s + 1);
            for(var i = 0; i < cols; i++){
                var x = bw - (i + 1) * s;                      // правый край ряда вровень с дисплеем
                if(x < bw && x + s > 0 && y < bh && y + s > 0) continue;   // это место дисплея
                if(base + s >= 0 && base + s < bh && x + s > 0) continue;       // дорожка не должна пересекать дисплей
                var cx = x + s / 2, cy = y + s / 2;
                var tx = 0, ty = 0, mx = bw / 2, my = bh / 2, size = bw;
                if(tiled){
                    tx = Math.max(0, Math.min(bw - 1, Math.floor(cx)));
                    ty = Math.max(0, Math.min(bh - 1, Math.floor(cy)));
                    mx = tx + 0.5; my = ty + 0.5; size = 1;
                }
                var dist = Math.sqrt((cx - mx) * (cx - mx) + (cy - my) * (cy - my));
                if(dist > range + size / 2 - 0.1) continue;
                cand.push({x: x, y: y, tx: tx, ty: ty, lane: base + s, dist: dist,
                    key: Math.max((bw - cx) / 2, Math.abs(cy - bh / 2)) + dist / 1000});
            }
        }
    }
    cand.sort((m, n) => m.key - n.key);     // набираем почти квадрат
    var list = cand.slice(0, count);
    var y1 = 0, y2 = bh;
    list.forEach(p => { y1 = Math.min(y1, p.y); y2 = Math.max(y2, p.y + s); });
    if(y2 - y1 > MAX_SIDE) list = [];
    return list;
}

// перебираем ширину и берём самую компактную схему
function hyperPlaces(bw, bh, tiled, proc, count){
    var s = proc.size, maxCols = Math.floor(MAX_SIDE / s);
    var best = null, bestArea = 1e9;
    for(var c = Math.max(2, Math.ceil(bw / s)); c <= maxCols; c++){
        var list = hyperLayout(bw, bh, tiled, proc, count, c);
        if(list.length < count && c < maxCols) continue;
        var x1 = 1e9, x2 = -1e9, y1 = 0, y2 = bh;
        list.forEach(p => { x1 = Math.min(x1, p.x); x2 = Math.max(x2, p.x + s); y1 = Math.min(y1, p.y); y2 = Math.max(y2, p.y + s); });
        var w = Math.max(x2, bw) - Math.min(x1, 0) + 1, h = y2 - y1;
        var area = Math.max(w, h) * 10000 + w * h;     // сначала почти квадрат, потом меньше площадь
        if(list.length > (best == null ? -1 : best.length) || (list.length == best.length && area < bestArea)){
            best = list;
            bestArea = area;
        }
    }
    return best || [];
}

// маршрутизаторы: колонна слева и дорожки вправо
function pipes(spots, size){
    var lanes = {}, first = 1000, last = -1000, out = [], left = 1000;
    spots.forEach(p => {
        lanes[p.lane] = lanes[p.lane] === undefined ? p.x + size : Math.max(lanes[p.lane], p.x + size);
        left = Math.min(left, p.x);
        first = Math.min(first, p.lane);
        last = Math.max(last, p.lane);
    });
    for(var y = first; y <= last; y++) out.push({x: left - 1, y: y});
    for(var key in lanes){
        for(var x = left; x < lanes[key]; x++) out.push({x: x, y: Number(key)});
    }
    return out;
}

// какие кадры брать, чтобы получился нужный FPS (индексы кадров источника)
function pick(fps){
    var fr = source.frames;
    if(fr.length == 1) return [0];
    var step = 1000 / fps, total = 0, starts = [], i;
    for(i = 0; i < fr.length; i++){ starts.push(total); total += fr[i].delay; }
    var out = [], j = 0;
    for(var k = 0; k < MAX_FRAMES; k++){
        var t = k * step;
        if(k > 0 && t >= total) break;
        while(j + 1 < fr.length && starts[j + 1] <= t + 0.5) j++;
        out.push(j);
    }
    return out;
}

// сколько кадров в секунду в самом файле
function sourceFps(){
    var fr = source.frames, total = 0;
    if(fr.length == 1) return 0;
    fr.forEach(f => total += f.delay);
    return Math.max(1, Math.min(60, Math.round(1000 * fr.length / total)));
}

var MIN_CAP = 14;       // меньше строк на кадр нет смысла: один прямоугольник это уже 7 строк

// сколько строк процессор успевает выполнить за кадр
function capFor(fps, n, ipt){
    return Math.min(Math.floor(ipt * 60 / fps * 0.7) - 8, Math.floor((MAX_LINES - 6 - n) / n));
}

// самый высокий FPS, который потянет процессор: по скорости, по числу мест и по очереди дисплея
function fpsMax(ipt, spots, maxLines, top){
    for(var f = top; f >= 1; f--){
        var n = pick(f).length, cap = capFor(f, n, ipt);
        if(cap < MIN_CAP) continue;
        if(maxLines * 1.35 / cap > spots) continue;
        if(maxLines > DISPLAY_RATE * 60 / f) continue;
        return f;
    }
    return 0;
}

function spotCount(proc, bw, bh, tiled){
    return proc.name == "hyper-processor" ? hyperPlaces(bw, bh, tiled, proc, MAX_PROCS).length : places(bw, bh, tiled, proc).length;
}

function buildInner(o, hook, lv, dry, pxo){
    var type = TYPES[o.type], q = QUALITY[o.quality];
    var block = Vars.content.block(type.block);
    if(block == null) throw new Error("В этой версии игры нет такого дисплея");
    var tiled = o.type == 2;
    var f0 = source.frames[0];
    var odd = o.rot % 2 == 1;
    var fw = odd ? f0.h : f0.w, fh = odd ? f0.w : f0.h;

    var bw, bh, dw, dh;
    if(tiled){
        var aspect = fw / fh;
        bw = aspect >= 1 ? o.tiles : Math.max(2, Math.round(o.tiles * aspect));
        bh = aspect >= 1 ? Math.max(2, Math.round(o.tiles / aspect)) : o.tiles;
        dw = 32 * bw - 12;
        dh = 32 * bh - 12;
    }else{
        bw = bh = block.size;
        dw = dh = block.displaySize;
    }

    var qpx = pxo || q.px;
    var key = [source.id, o.type, tiled ? o.tiles : 0, o.quality, lv, qpx, o.fill ? 1 : 0, o.rot, o.flip ? 1 : 0].join("|");
    if(cache == null || cache.key != key){
        cache = cacheMap[key] || (cacheMap[key] = {key: key, scaled: {}, rects: {}, progKey: null, program: null});
        var keys = Object.keys(cacheMap);
        if(keys.length > 5) delete cacheMap[keys[0]];
    }
    var C = cache;
    function image(idx){
        check();
        if(C.scaled[idx] == null) C.scaled[idx] = scale(turn(source.frames[idx], o.rot, o.flip), dw, dh, qpx, lv, o.fill);
        return C.scaled[idx];
    }
    function rectsOf(idx){
        if(C.rects[idx] == null){
            var im = image(idx);
            C.rects[idx] = rects(im, 0, 0, im.w, im.h);
        }
        return C.rects[idx];
    }
    // первая картинка готова: сразу показываем её в окне, пока считается код
    var first = image(0);
    if(hook != null && texKey != key) hook(originalPixmap(turn(f0, o.rot, o.flip)), previewPixmap(first, qpx, dw, dh), key);

    var wanted = PROCS[o.proc].block;
    function info(name){
        var pr = Vars.content.block(name);
        return {proc: pr, name: name, ipt: pr.instructionsPerTick, spots: spotCount(pr, bw, bh, tiled)};
    }
    var multi = source.frames.length > 1;
    var notes = [], program, proc, fps = 0, fpsTop = 0, hyperTop = 0, frameTime = 0, sel = [0];
    var cap, staticCap;

    if(multi){
        var srcFps = sourceFps();
        var wantFps = o.fps > 0 ? o.fps : Math.min(60, srcFps);
        if(wantFps > srcFps){
            notes.push("В файле всего " + srcFps + " FPS: больше ставить нет смысла, будут только лишние процессоры. Поставил " + srcFps);
            wantFps = srcFps;
        }
        wantFps = Math.max(1, Math.min(60, wantFps));
        var maxLines = 0;
        pick(wantFps).forEach(idx => { maxLines = Math.max(maxLines, lineCount(rectsOf(idx))); });
        var names = wanted == null ? ["micro-processor", "logic-processor"] : [wanted];
        var infos = names.map(info), best = null, i;
        var top = Math.min(60, srcFps);
        for(i = 0; i < infos.length; i++){
            infos[i].max = fpsMax(infos[i].ipt, infos[i].spots, maxLines, top);
            if(best == null) best = infos[i];
            if(infos[i].max >= wantFps){ best = infos[i]; break; }
            if(infos[i].max > best.max) best = infos[i];
        }
        var hyp = info("hyper-processor");
        hyperTop = fpsMax(hyp.ipt, hyp.spots, maxLines, top);
        proc = best.proc;
        fpsTop = best.max;
        if(fpsTop < 1) throw new Error("Такое видео не потянет этот процессор даже на 1 FPS. Уменьши качество или выбери процессор получше");
        fps = Math.min(wantFps, fpsTop);
        if(wantFps > fpsTop){
            notes.push("Максимум для этого процессора: " + fpsTop + " FPS, поставил " + fps +
                (hyperTop > fpsTop && best.name != "hyper-processor" ? ". Гипер даст до " + hyperTop + " FPS" : ""));
        }
        // если по расчёту процессоров не хватило, снижаем FPS и пробуем снова
        var asked = fps, tries = 0;
        while(true){
            sel = pick(fps);
            var lists = sel.map(rectsOf);
            cap = capFor(fps, sel.length, best.ipt);
            staticCap = Math.max(cap, Math.min(MAX_LINES - 1, Math.max(60, Math.round(best.ipt * 60 * DRAW_SECONDS))));
            var progKey = [fps, best.name, sel.join(",")].join("|");
            try{
                if(C.progKey != progKey){
                    C.program = null;
                    var prog = null;
                    // кадры меняются разом, если все команды кадра влезают в очередь дисплея
                    if(maxLines <= ATOMIC_LIMIT * 3){
                        try{
                            prog = videoPrograms(lists, dh, qpx, Math.min(cap, ATOMIC_PART), staticCap, first.w, first.h, true);
                            if(prog.busiest > ATOMIC_LIMIT) prog = null;
                        }catch(e){
                            if(e === CANCEL) throw e;
                            prog = null;
                        }
                    }
                    if(prog != null) prog.atomic = true;
                    else prog = videoPrograms(lists, dh, qpx, cap, staticCap, first.w, first.h, false);
                    C.program = prog;
                    C.progKey = progKey;
                }
                var room = best.name == "hyper-processor" ? hyperPlaces(bw, bh, tiled, best.proc, C.program.codes.length).length : best.spots;
                if(C.program.codes.length > room) throw new Error("Процессоры не помещаются");
                break;
            }catch(e){
                if(e === CANCEL) throw e;
                if(fps <= 1 || tries++ >= 8) throw new Error("Не хватает процессоров или мест даже на 1 FPS: выбери качество ниже или другой дисплей");
                fps = Math.max(1, Math.floor(fps * 0.8));
            }
        }
        if(fps < asked) notes.push("Процессоров не хватило, FPS снижен до " + fps);
        program = C.program;
        frameTime = Math.round(1000 / fps);
    }else{
        var list = rectsOf(0), total = lineCount(list) + 1;
        var order = wanted == null ? ["micro-processor", "logic-processor"] : [wanted], chosen = null;
        for(var c = 0; c < order.length && chosen == null; c++){
            var inf = info(order[c]);
            var cp = Math.min(MAX_LINES - 1, Math.max(60, Math.round(inf.ipt * 60 * DRAW_SECONDS)) + 1);
            var need = Math.ceil(total / cp);
            if(need > inf.spots){ cp = MAX_LINES - 1; need = Math.ceil(total / cp); }
            var last = c == order.length - 1;
            if(need <= inf.spots && (wanted != null || last || need <= 6)) chosen = {inf: inf, cap: cp};
            else if(last) throw new Error("Процессоры не помещаются: нужно " + need + ", мест " + inf.spots + ". Уменьши качество или выбери другой процессор");
        }
        proc = chosen.inf.proc;
        cap = chosen.cap;
        var progKey1 = ["s", chosen.inf.name, cap].join("|");
        if(C.progKey != progKey1){
            C.program = staticPrograms(list, dh, qpx, cap);
            C.progKey = progKey1;
        }
        program = C.program;
    }
    if(dry) return {atomic: program.atomic === true, busiest: program.busiest, fps: fps, want: multi ? wantFps : 0};
    var hyper = proc.name == "hyper-processor";
    var codes = program.codes;
    var spots = hyper ? hyperPlaces(bw, bh, tiled, proc, codes.length) : places(bw, bh, tiled, proc);
    if(spots.length < codes.length) throw new Error("Процессоры не помещаются: нужно " + codes.length + ", мест " + spots.length + ". Уменьши качество или FPS");
    spots = spots.slice(0, codes.length);
    var water = hyper ? pipes(spots, proc.size) : [];
    codes = codes.map(c => c.split("@time DELAY").join("@time " + frameTime));
    var images = {length: program.frames};

    var minX = 0, minY = 0, maxX = bw, maxY = bh;
    spots.forEach(s => {
        minX = Math.min(minX, s.x); minY = Math.min(minY, s.y);
        maxX = Math.max(maxX, s.x + proc.size); maxY = Math.max(maxY, s.y + proc.size);
    });
    water.forEach(w => {
        minX = Math.min(minX, w.x); minY = Math.min(minY, w.y); maxX = Math.max(maxX, w.x + 1); maxY = Math.max(maxY, w.y + 1);
    });
    var width = maxX - minX, height = maxY - minY;
    if(width > MAX_SIDE || height > MAX_SIDE) throw new Error("Схема больше " + MAX_SIDE + "x" + MAX_SIDE + ". Уменьши качество или размер");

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
        (images.length > 1 ? ", кадров " + images.length + ", " + fps + " FPS" : ""));
    var schematic = new Schem(tiles, tags, width, height);

    // теги схемы: иконка-гора (картинки и видео), каким дисплеем показывается и на каком процессоре
    var Iconc = Packages.mindustry.gen.Iconc;
    var mountain = Iconc.codes.get("terrain", 0);
    if(mountain > 0) schematic.labels.add(String.fromCharCode(mountain));
    [block, proc].forEach(b => {
        if(b.hasEmoji()) schematic.labels.add(String(b.emoji()));
    });

    return {
        schematic: schematic, bw: bw, bh: bh, dw: dw, dh: dh, px: qpx,
        procs: codes.length, width: width, height: height, frames: images.length,
        proc: proc, hyper: hyper, frameTime: frameTime,
        fps: fps, fpsMax: fpsTop, hyperMax: hyperTop, srcFps: multi ? sourceFps() : 0, notes: notes,
        seconds: multi ? images.length / fps : 0, sel: sel, atomic: program.atomic === true
    };
}

// для видео: если кадры не влезают в очередь дисплея, уменьшаем число цветов, чтобы кадр менялся целиком
function buildFixed(o, hook, reduce){
    var lv0 = QUALITY[o.quality].levels, px0 = QUALITY[o.quality].px, lv = lv0, px = px0;
    if(source.frames.length > 1 && reduce){
        try{
            var probe = buildInner(o, hook, lv, true, px);
            var cur = lv, i;
            // сначала уменьшаем число цветов
            for(i = 0; i < 3 && !probe.atomic && cur > 3; i++){
                var next = Math.max(3, Math.floor(cur * Math.pow(ATOMIC_LIMIT / Math.max(1, probe.busiest), 0.8) * (i == 0 ? 1 : 0.9)));
                if(next >= cur) next = cur - 1;
                cur = next;
                probe = buildInner(o, null, cur, true, px);
                if(probe.atomic) lv = cur;     // меньше цветов оставляем только если это помогло
            }
            // не помогло: делаем пиксели крупнее
            for(var q2 = px0 + 1; q2 <= 4 && !probe.atomic; q2++){
                probe = buildInner(o, null, Math.min(lv0, 16), true, q2);
                if(probe.atomic){ px = q2; lv = Math.min(lv0, 16); }
            }
        }catch(e){
            if(e === CANCEL) throw e;
        }
    }
    var res = buildInner(o, hook, lv, false, px);
    res.levels = lv;
    res.reduced = lv < lv0;
    res.coarser = px > px0 ? px : 0;
    return res;
}

function copyOpt(o, quality){
    var c = {};
    for(var k in o) c[k] = o[k];
    c.quality = quality;
    return c;
}

// "Авто": самое высокое качество, которое не хуже самого простого по FPS и разрывам (и по месту)
function build(o, hook){
    if(!QUALITY[o.quality].auto) return buildFixed(o, hook, false);
    function probe(i){
        try{
            return buildInner(copyOpt(o, i), null, QUALITY[i].levels, true, QUALITY[i].px);
        }catch(e){
            if(e === CANCEL) throw e;
            return null;
        }
    }
    var base = probe(0), pick = 0;
    if(base != null){
        for(var i = 3; i >= 1; i--){
            var pr = probe(i);
            if(pr != null && pr.fps >= base.fps && (pr.atomic || !base.atomic)){
                pick = i;
                break;
            }
        }
    }
    var res = buildFixed(copyOpt(o, pick), hook, base == null);
    res.qualityName = QUALITY[pick].name;
    return res;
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
        opt.fps = 0;
        fpsText = "";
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
    var o = {type: opt.type, quality: opt.quality, tiles: opt.tiles, fill: opt.fill, rot: opt.rot, flip: opt.flip, proc: opt.proc, fps: opt.fps};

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

// схема сама никуда не сохраняется: либо берём в руку, либо сохраняем кнопкой
function place(){
    dialog.hide();
    Vars.ui.schematics.hide();
    Vars.control.input.useSchematic(result.schematic);
}

function save(){
    Vars.schematics.add(result.schematic);
    Vars.ui.showInfo("Схема сохранена в «Схемах»");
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
    c.table(cons(row => {
        var go = () => {
            var name = String(emojiText).trim().replace(/^:+|:+$/g, "");
            if(name.length == 0) return;
            schedule({emoji: name});
        };
        row.add("Эмодзи:").padRight(6);
        var f = row.field(emojiText, cons(x => emojiText = x)).width(220).pad(2);
        f.get().setMessageText(":alphachan:");
        row.button("Нарисовать", () => go()).size(150, 46).pad(2);
    })).padBottom(6).row();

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
                        (result.frames > 1 ? "\nFPS: " + result.fps + ", длительность: " + result.seconds.toFixed(1) + " с" : "")).row();
                    result.notes.forEach(n => t.add("[scarlet]" + n).row());
                    if(result.qualityName) t.add("[accent]Авто: выбрано качество «" + result.qualityName + "»").row();
                    if(result.coarser) t.add("[accent]Пиксели крупнее в " + result.coarser + " раза ради кадров без разрывов").row();
                    if(result.reduced) t.add("[accent]Цветов уменьшено до " + result.levels + " уровней ради кадров без разрывов").row();
                    if(result.frames > 1) t.add(result.atomic ? "[accent]Кадры меняются целиком, без разрывов" : "[scarlet]Кадры тяжёлые для дисплея: возможны разрывы. Уменьши качество или размер").row();
                    t.add(costText(result.schematic)).row();
                    if(result.procs > 100) t.add("[scarlet]Очень много процессоров! Уменьши качество или размер, иначе стройка будет долгой").row();
                    if(result.hyper){
                        var cryo = (result.procs * 0.08 * 60).toFixed(0);
                        t.add("[scarlet]Гиперпроцессорам нужна криожидкость: " + cryo + "/с на все " + result.procs + " шт. (по 4.8/с на каждый)").row();
                        t.add("[scarlet]Если жидкости не хватает, процессоры замедляются, а картинка рвётся. Подведи её к колонне маршрутизаторов слева в нескольких местах").row();
                    }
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
        })).row();
        if(source != null && source.frames.length > 1){
            t.table(cons(row => {
                var applyFps = () => {
                    var v = parseInt(fpsText);
                    opt.fps = v > 0 ? Math.min(60, v) : 0;
                    schedule(null);
                };
                row.add("FPS:").padRight(6);
                var f = row.field(fpsText, cons(x => fpsText = x)).width(80).pad(2);
                f.get().setFilter(TextField.TextFieldFilter.digitsOnly);
                f.get().setMessageText("авто");
                row.button("Применить", () => applyFps()).size(130, 46).pad(2);
                row.button("Авто", () => { fpsText = ""; opt.fps = 0; schedule(null); }).size(90, 46).pad(2);
            })).left().row();
            if(result != null && result.fpsMax > 0){
                t.add("В файле: " + result.srcFps + " FPS. Макс. на этом процессоре: " + result.fpsMax +
                    (result.hyperMax > result.fpsMax && result.proc.name != "hyper-processor" ? ", на гипере: " + result.hyperMax : "")).left().padTop(2).row();
            }
        }
    })).padTop(4);
}

function open(){
    if(dialog == null){
        dialog = new BaseDialog("Pixel Studio");
        dialog.addCloseButton();
        var hand = dialog.buttons.button("Взять в руку", Icon.ok, () => place()).size(220, 64);
        hand.get().setDisabled(boolp(() => result == null || busy != null || !Vars.state.isGame()));
        var keep = dialog.buttons.button("Сохранить", Icon.save, () => save()).size(200, 64);
        keep.get().setDisabled(boolp(() => result == null || busy != null));
    }
    refresh();
    dialog.show();
}

Events.on(ClientLoadEvent, e => {
    Vars.ui.schematics.buttons.button("Графика", Icon.image, () => open());
});
