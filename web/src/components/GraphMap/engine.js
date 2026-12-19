/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
/* Modified for the ATLAS website from atlas-lean 190c90124f62 (Apache-2.0, see LICENSE and README.md). */
/* The Graph page's map: one continuous, zoomable map of every result.
 *
 * Regions hold the mathematical parts inside them, and parts hold their results; zooming in opens a part in place, so
 * its boundary and its neighbours stay on screen. Data arrives one level at a time: index.json (regions),
 * overview.json (the regions' and their parts' files, which the whole project draws), parts/<shard>.json (a part's
 * children, and its results when it holds them), search.json (titles and Lean names, loaded on first search) and
 * relations.json (every result's uses, loaded when a result's local graph first opens).
 *
 * Geometry comes from layout.js: world units are stage pixels at the opening pose, a part's children are packed when
 * its file loads, prerequisites come first, and routes run only through the gaps between boxes. A result's local graph,
 * what it builds on, comes from localGraph.js. This file is the controller: camera, drawing, search, selection, history
 * and the reading pane.
 */
import L from './layout';
import LG from './localGraph';
import texPlain from './texPlain';
import { FUZZY, PREFIX, match, wordIndex } from '../../search/fuzzy.mjs';
import { movedTo } from './moved';

// Draws the map in `host`, an empty element, and returns the function that takes it down again.
// options:
// - loadJSON(name): a Promise of one data file's JSON, by its name under the data folder ("index.json",
//   "overview.json", "parts/<shard>.json", "search.json", "relations.json");
// - typeset(node): sets the formulas in node's spans of class arithmatex, and returns a Promise (optional);
// - history and location: the page's address as the map reads and writes it (#result=<id>, #part=<id>, or the page
//   itself for the whole graph), with the shape of window.history (state, pushState, replaceState) and
//   window.location (href, pathname, search, hash);
// - rootTitle: the whole graph's name;
// - onHover(info) and onHoverMove(x, y): what the pointer is over (a part or a result, as describe() gives it, with the
//   pointer's client coordinates), null when it leaves; then its moves while over the same one;
// - display: {bands, edges}, the Display options.
// Returns the map's controls for the page (see the end of this function).
export default function createGraphMap(host, options) {
  var history = options.history, location = options.location, typesetter = options.typeset || null;
  var rootTitle = options.rootTitle || null, display = Object.assign({bands: false, edges: false, syllabus: false}, options.display);
  // The stage's edges the page covers (its bar, open panels and sheets), in px, read at each fit: every fit and zoom
  // step frames what stays visible, as in the prototype.
  var insetOf = typeof options.inset === "function" ? options.inset : function () { return options.inset; };
  // What the map leaves outside its host, undone when it is taken down.
  var dead = false, cleanups = [];
  function on(target, type, listener, settings) {
    target.addEventListener(type, listener, settings);
    cleanups.push(function () { target.removeEventListener(type, listener, settings); });
  }
  function nextFrame(callback) {
    return dead ? 0 : requestAnimationFrame(function (time) { if (!dead) callback(time); });
  }
  var reduceMotion = window.matchMedia && matchMedia("(prefers-reduced-motion: reduce)").matches;
  var SVGNS = "http://www.w3.org/2000/svg";
  var ROOT = "#root";
  var RETRY_MS = 5000;              // a part whose file failed to load is asked for again on its own after this long
  var OPEN_W = 140, OPEN_H = 90;   // a part shows its children (as tiles at first) once its box is this big on screen (px)
  var LABEL_MIN_W = 60;            // boxes narrower than this on screen never get a label
  var KID_LABEL_W = 90;            // a part with parts inside opens once its median child is this wide on screen (px)
  var CARD_TEXT_W = 120;           // result cards carry their titles, and their links, once this wide on screen (px)
  var CARD_PAD = 10, CARD_TOP = 12.5;  // a result card's padding around its text, and above it (px)
  var COMPACT_EM = 7.3, META_EM = 6.6, CARD_EM = 7.2, CARD_META_EM = 6.2;  // mean character advances of the label fonts (px)
  var SOURCES_W = 46, SOURCES_MIN = 130;  // Display › Sources: the room a box's share takes from its title lines, and the title width it needs (px)

  // ---------------------------------------------------------------- small helpers
  function el(tag, cls, text) {
    var node = document.createElement(tag);
    if (cls) node.className = cls;
    if (text != null) node.textContent = text;
    return node;
  }
  function svg(tag, attrs) {
    var node = document.createElementNS(SVGNS, tag);
    if (attrs) for (var key in attrs) node.setAttribute(key, attrs[key]);
    return node;
  }
  function num(value) { return Number(value || 0).toLocaleString("en-US"); }
  function clamp(value, low, high) { return Math.max(low, Math.min(high, value)); }
  // A label for places that cannot typeset (map text): split by withMath's MARKUP tokens, code as typed and each
  // formula as tex-plain.js reduces it, never shown with its dollar signs.
  function plain(text) {
    text = String(text || "");
    var out = "", last = 0, match;
    MARKUP.lastIndex = 0;
    while ((match = MARKUP.exec(text))) {
      out += text.slice(last, match.index) + (match[1] !== undefined ? match[1] : match[2] !== undefined ? match[3].trim() :
        texPlain.math(match[4] !== undefined ? match[4] : match[5]));
      last = MARKUP.lastIndex;
    }
    return out + text.slice(last);
  }
  var DONE = {fully_proved: 1, proved: 1, defined: 1, mathlib: 1};
  var PROGRESS = {can_prove: 1, stated: 1, can_state: 1, conditional: 1, statement_formalized: 1};
  var WAITING = {not_ready: 1};
  // A project that tracks no Lean says so in its index: every result then looks alike, and the map shows no progress.
  function tracked() { return !model.index || model.index.tracks_lean !== false; }
  function group(status) {
    return !tracked() ? "planned" : DONE[status] ? "done" : PROGRESS[status] ? "progress" : WAITING[status] ? "waiting" : "planned";
  }
  var STATUS_WORDS = {fully_proved: "fully proved", proved: "proved", defined: "defined", mathlib: "in Mathlib",
    can_prove: "ready to prove", stated: "stated", can_state: "ready to state", conditional: "conditional",
    not_ready: "not ready", planned: "planned"};
  function statusWords(status) { return STATUS_WORDS[status] || String(status || "").replace(/_/g, " "); }
  // What a card says of its result: its status, or where the project tracks no Lean, its kind if it has one.
  function standing(row) { return tracked() ? statusWords(row.status) : row.caption || ""; }
  function mix(status) {
    var out = {done: 0, progress: 0, waiting: 0, planned: 0};
    for (var key in status || {}) out[group(key)] += status[key];
    return out;
  }
  // The percentage the home page's "Fully proved" figure shows, as blueprint-dag.js has it: 0 and 100 only when exact,
  // and between them Python's round, which takes a half to the even neighbour.
  function percentage(done, total) {
    if (!total || !done) return 0;
    if (done === total) return 100;
    var exact = 100 * done / total, low = Math.floor(exact);
    return Math.max(1, Math.min(99, exact - low === 0.5 ? low + low % 2 : Math.round(exact)));
  }
  // How much of a part is fully proved, as the wiki says it of a topic, and of how many results; none where the project
  // tracks no Lean, the part holds no results, or its data does not count them.
  function share(summary) {
    var done = summary.fully_proved, total = summary.results;
    if (!tracked() || typeof done !== "number" || !(total > 0)) return null;
    return {text: percentage(done, total) + "% fully proved", of: num(done) + " of " + num(total) + (total === 1 ? " result" : " results")};
  }
  // Display › Sources: how many of each part's results come from each other project (sources.json, which
  // scripts/refresh-sources.py writes), loaded the first time the option draws: zeros, as an empty list, for a part with
  // none from another project; none where the build has no such file, the project tracks no Lean or the part holds no
  // results.
  var sources = null, sourcesLoading = null;
  function sourceCounts(summary) {
    if (!sources) {
      sourcesLoading = sourcesLoading || fetchJSON("sources.json").catch(function () { return {sources: [], parts: {}}; })
        .then(function (data) { sources = data; schedule(); });
      return null;
    }
    return tracked() && sources.sources.length && summary.results > 0 ? sources.parts[summary.id] || [] : null;
  }
  // Display › Sources: how far below a box's top its strip runs (below the progress tint's 4 px strip when that shows),
  // and the counts the strip shows where it shows one: on a box big enough to read and not as wide as the stage (which
  // has no outline, drawPart).
  function stripTop() { return display.bands ? 5 : 2; }
  function stripCounts(record, b) {
    return display.sources && b.w >= 40 && b.h >= 24 && !(b.x <= 0 && b.x + b.w >= size.w) ? sourceCounts(record.summary) : null;
  }
  // A part's size in words, then its share fully proved, with the counts on hover.
  function sizeLine(summary, words) {
    var line = el("p", "", words), fully = share(summary);
    if (fully) { var said = el("span", "pm-share", fully.text + "."); said.title = fully.of + " fully proved"; line.append(" ", said); }
    return line;
  }
  // A closed part's tile is tinted by what most of it is.
  function tileKind(status) {
    var counts = mix(status), total = counts.done + counts.progress + counts.waiting + counts.planned;
    if (!total) return "planned";
    return counts.done / total >= 0.9 ? "done" : (counts.done + counts.progress) / total >= 0.5 ? "progress" : "planned";
  }
  function wrap(text, width, maxLines) {
    // Lines break at ordinary spaces only: a no-break space holds its neighbours together.
    var words = text.split(/[ \t\n]+/), lines = [], line = "";
    words.forEach(function (word) {
      if (!line) line = word;
      else if ((line + " " + word).length <= width) line += " " + word;
      else { lines.push(line); line = word; }
    });
    if (line) lines.push(line);
    if (lines.length > maxLines) { lines = lines.slice(0, maxLines); lines[maxLines - 1] = clip(lines[maxLines - 1] + "…", width); }
    return lines.map(function (l) { return clip(l, width); });
  }
  function clip(text, width) { return text.length > width ? text.slice(0, Math.max(1, width - 1)) + "…" : text; }

  // ---------------------------------------------------------------- data
  // One request per file (at most the index, search, relations and 256 part files); a request that fails is forgotten,
  // so the next use of the file asks again.
  var cache = new Map();
  function fetchJSON(name) {
    if (!cache.has(name)) cache.set(name, options.loadJSON(name).catch(function (error) { cache.delete(name); throw error; }));
    return cache.get(name);
  }

  var model = {index: null, parts: new Map(), results: new Map(), search: null, searchLoading: null, graph: null, graphLoading: null};
  function part(id) { return model.parts.get(id); }
  function register(summary, parentId) {
    var known = model.parts.get(summary.id);
    if (known) { known.summary = summary; return known; }
    var record = {id: summary.id, summary: summary, parent: parentId, data: null, loading: null, box: null, ownBox: null, view: null, kids: [], results: []};
    model.parts.set(summary.id, record);
    var parent = model.parts.get(parentId);
    if (parent && parent.kids.indexOf(summary.id) < 0) parent.kids.push(summary.id);
    return record;
  }
  function chainOf(id) {
    var out = [];
    for (var at = part(id); at && at.id !== ROOT; at = part(at.parent)) out.unshift(at.id);
    return out;
  }
  // The file that holds a part: the overview for the regions and the parts in them, which the whole project draws,
  // else its shard. Parts share shards: each holds the parts whose ids hash to it.
  var overview = null;
  function loadOverview() {
    overview = overview || fetchJSON("overview.json").catch(function () { return {parts: {}}; });
    return overview;
  }
  function partFile(record) {
    return loadOverview().then(function (file) { return file.parts[record.id] ? file : fetchJSON("parts/" + record.summary.file); });
  }
  function load(id) {
    var record = part(id);
    if (!record || record.id === ROOT) return Promise.resolve(record);
    if (record.data) return Promise.resolve(record);
    if (!record.loading) {
      record.retryAt = 0;
      record.loading = partFile(record).then(function (shard) {
        var data = shard.parts && shard.parts[record.id];
        if (!data) throw new Error("Part " + record.id + " is missing from parts/" + record.summary.file);
        record.data = data;
        (data.children || []).forEach(function (child) { register(child, record.id); });
        (data.results || []).forEach(function (row) {
          model.results.set(row.id, {row: row, home: record.id, box: null});
          if (record.results.indexOf(row.id) < 0) record.results.push(row.id);
        });
        packChildren(record);
        schedule();
        return record;
      }, function (error) {
        record.loading = null; record.retryAt = performance.now() + RETRY_MS;
        throw error;
      });
    }
    return record.loading;
  }

  // ---------------------------------------------------------------- layout (from the layout module)
  var stageSize = null;      // the stage the world was packed for
  function packRoot() {
    var root = part(ROOT), top = L.packLevels(model.index, stageSize);
    // For the browser tests: the shape the world was last packed for.
    host.dataset.pmPacked = stageSize.w >= stageSize.h ? "landscape" : "portrait";
    root.box = top.root;
    root.kids.forEach(function (id) { part(id).box = top.boxes[id] || null; });
    root.kids.forEach(function (id) { packChildren(part(id)); });
    // The opened part's opening, for the new packing.
    if (state.opened && part(state.opened) && part(state.opened).box) openedAt = opening(part(state.opened));
  }
  // A part's children and its own results, once both its box and its file are known.
  function packChildren(record) {
    if (record && record.data) linksFromOwn(record);
    if (!record || !record.box || !record.data) return;
    var boxes = L.packPart(record.data, record.box, stageSize, Boolean(display.syllabus));
    record.kids.forEach(function (id) { part(id).box = boxes[id] || null; });
    record.routes = boxes.$routes; record.routeZoom = boxes.$routeZoom;
    record.ownBox = boxes[record.id + "#results"] || null;
    var widths = record.kids.map(function (id) { return part(id).box ? part(id).box.w : 0; }).sort(function (a, b) { return a - b; });
    record.kidW = widths.length ? widths[widths.length >> 1] : null;
    var results = record.data.results || [];
    record.view = record.ownBox && results.length ?
      L.layoutCommunity(results, record.data.result_edges || [], record.data.boundary_edges || [], record.ownBox) : null;
    record.results.forEach(function (id) { var entry = model.results.get(id); if (entry) entry.box = record.view ? record.view.cards[id] || null : null; });
    ownPart(record);
    record.kids.forEach(function (id) { if (part(id).data) packChildren(part(id)); });
  }
  // As many neighbours as the server lists in each direction of a part's links (project_map.TOP_LINKS), and as many
  // results as it lists as a part's most used (project_map.TOP_EXPORTS).
  var LINKS_LISTED = 8, EXPORTS_LISTED = 8;
  // A part's own results beside its children are a part of their own on the map, "<part>#results", which a click picks
  // and opens as it does a part. The server files no link for them (a result straight in a part and one in a child of
  // it have that part as their common ancestor), so their links come from the part's boundary edges and the chain of
  // parts around each edge's other end. They sit one level below the part, beside its children, and name what the
  // server's links name for a part there: the other end's part at that depth, or its deepest part where that is
  // shallower, which, for a result straight in a part around this one, is that part's own results. So the rows depend
  // only on the part's file. So loading a part never reads search. The parts inside it that its results link with list it in turn (linksFromOwn). Its most-used
  // results count the edges into each from outside them, as the server counts a part's. The record stays out of the
  // part's kids, which the layout packs and the map draws as parts.
  function ownPart(record) {
    var id = record.id + "#results", own = part(id), data = record.data, results = data.results || [];
    if (!record.ownBox || !record.kids.length || !results.length) { if (own) own.box = null; return; }
    if (!own) {
      var mine = new Set(results.map(function (row) { return row.id; })), around = chainOf(record.id), depth = around.length;
      var chains = new Map((data.outside || []).map(function (row) { return [row[0], row[2]]; }));
      var named = {uses: new Map(), used_by: new Map()}, back = new Map(), parents = new Map(), titles = new Map();
      data.links.uses.concat(data.links.used_by).forEach(function (row) { titles.set(row[0], row[1]); });
      (data.boundary_edges || []).forEach(function (edge) {
        var userMine = mine.has(edge[0]), other = userMine ? edge[1] : edge[0], chain = chains.get(other);
        if (!chain || userMine === mine.has(edge[1])) return;
        var level = Math.min(depth, chain.length - 1), at = chain[level];
        if (around.indexOf(at) >= 0) at += "#results";
        else parents.set(at, level ? chain[level - 1] : null);
        var table = named[userMine ? "uses" : "used_by"];
        (table.get(at) || table.set(at, new Set()).get(at)).add(other);
        if (chain[depth - 1] === record.id) chain.slice(depth).forEach(function (holder) {
          var counts = back.get(holder) || back.set(holder, {uses: new Set(), usedBy: new Set()}).get(holder);
          counts[userMine ? "usedBy" : "uses"].add(userMine ? edge[0] : edge[1]);
        });
      });
      // Most results first, then the part's own reading order for its children, then ids: the map does not know where
      // a part outside reads.
      var rank = function (at) { var k = record.kids.indexOf(at); return k < 0 ? Infinity : k; };
      var rows = function (table) {
        return Array.from(table.keys()).map(function (at) { return [at, null, null, table.get(at).size]; })
          .sort(function (a, b) { return b[3] - a[3] || rank(a[0]) - rank(b[0]) || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0); });
      };
      var uses = rows(named.uses), usedBy = rows(named.used_by), status = {}, exported = new Map();
      results.forEach(function (row) { status[String(row.status)] = (status[String(row.status)] || 0) + 1; });
      (data.boundary_edges || []).forEach(function (edge) {
        if (mine.has(edge[1]) && !mine.has(edge[0])) exported.set(edge[1], (exported.get(edge[1]) || 0) + 1);
      });
      // Most used first, then in the part's reading order.
      var api = results.filter(function (row) { return exported.has(row.id); })
        .map(function (row) { return [row.id, row.title, exported.get(row.id)]; })
        .sort(function (a, b) { return b[2] - a[2]; });
      own = {id: id, parent: record.id, loading: null, box: null, ownBox: null, view: null, kids: [], results: [], back: back,
        parents: parents, titles: titles,
        summary: {id: id, title: record.summary.title + " itself", results: results.length, status: status, parts: 0,
          api: api.slice(0, EXPORTS_LISTED), api_total: api.length, imports_total: 0, file: record.summary.file},
        data: {links: {uses: uses.slice(0, LINKS_LISTED), uses_total: uses.length,
          used_by: usedBy.slice(0, LINKS_LISTED), used_by_total: usedBy.length}}};
      model.parts.set(id, own);
      back.forEach(function (counts, holder) { if (part(holder) && part(holder).data) linksFromOwn(part(holder)); });
    }
    own.box = record.ownBox;
  }
  // A part inside another lists the other's own results among its links, once, where its results link with them. Their
  // title names the part they are in, so the row needs no parent's title.
  function linksFromOwn(record) {
    var links = record.data.links;
    if (!links || record.id === ROOT) return;
    chainOf(record.parent).forEach(function (around) {
      var own = part(around + "#results"), counts = own && own.back && own.back.get(record.id);
      if (!counts || (record.fromOwn || (record.fromOwn = new Set())).has(own.id)) return;
      record.fromOwn.add(own.id);
      [["uses", counts.uses], ["used_by", counts.usedBy]].forEach(function (pair) {
        if (pair[1].size) addLink(links, pair[0], [own.id, own.summary.title, null, pair[1].size]);
      });
    });
  }
  // A row joins a part's links by its count. Where the list is full, as the server cuts it, it joins only with more
  // links than the last listed, which then goes.
  function addLink(links, key, row) {
    var rows = links[key], total = links[key + "_total"] || rows.length, at = 0;
    var cut = total > rows.length || rows.length >= LINKS_LISTED;
    while (at < rows.length && rows[at][3] >= row[3]) at++;
    links[key + "_total"] = total + 1;
    if (cut && at >= rows.length) return;
    rows.splice(at, 0, row);
    if (cut) rows.pop();
  }

  // ---------------------------------------------------------------- page shell
  host.textContent = "";
  var app = el("div", "pm-app");
  var stage = el("div", "pm-stage");
  var canvas = svg("svg", {role: "application", "aria-label": "Map of the whole graph. Drag, scroll or use the arrow keys to move; Control or Command with scroll, or plus and minus, to zoom."});
  canvas.setAttribute("tabindex", "0");
  var defs = svg("defs");
  // Markers do not inherit the colour of the line that uses them, so a highlighted route has its own, as does a faint
  // one.
  defs.innerHTML = ["pm-arrow", "pm-arrow-on", "pm-arrow-faint"].map(function (id) {
    return '<marker id="' + id + '" class="' + id + '" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto-start-reverse"><path d="M0,1 L10,5 L0,9 z"/></marker>';
  }).join("") + '<marker id="pm-arrow-link" class="pm-arrow-on" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="3.6" markerHeight="3.6" markerUnits="strokeWidth" orient="auto"><path d="M0,0.5 L10,5 L0,9.5 z"/></marker>';
  // Labels draw last. A picked part's arrows to its neighbours cross other boxes, so they draw above everything but
  // the labels. A title over its box sits on a backdrop; backdrops have a layer of their own below every label, since
  // keep() appends a node only when it first creates it.
  var partLayer = svg("g"), miniLayer = svg("g"), resultLayer = svg("g"), cardRouteLayer = svg("g"),
    hoverLayer = svg("g", {class: "pm-hover-lines", "aria-hidden": "true"}), linkLayer = svg("g"), backdropLayer = svg("g"), labelLayer = svg("g");
  // As the stage moves between the map and a local graph, the frame it leaves fades out under the new one, and the
  // cards it carries across fly over both (carry, below).
  var ghostLayer = svg("g", {class: "pm-ghost", "aria-hidden": "true"}), flyLayer = svg("g", {class: "pm-flying", "aria-hidden": "true"});
  canvas.append(defs, ghostLayer, partLayer, miniLayer, resultLayer, cardRouteLayer, hoverLayer, linkLayer, backdropLayer, labelLayer, flyLayer);
  // Titles with formulas, which SVG text cannot typeset. The layer is inert: each part's and card's own label already
  // names them.
  var mathLayer = el("div", "pm-tex-layer"); mathLayer.inert = true;
  // The formulas of a frame left behind fade out with the rest of it (carry, below).
  var mathGhost = el("div", "pm-tex-ghost"); mathGhost.inert = true;
  var pin = el("div", "pm-pin"); pin.hidden = true;
  var hint = el("div", "pm-hint", "");
  // A result's local graph names its focus and holds its level stepper, the hubs it shows as chips and the way back.
  var localPanel = el("div", "pm-local"); localPanel.hidden = true; localPanel.setAttribute("role", "group");
  stage.append(canvas, mathGhost, mathLayer, pin, hint, localPanel);
  var live = el("p", "pm-sr"); live.setAttribute("aria-live", "polite");
  app.append(stage, live);
  function applyDisplay() {
    app.classList.toggle("pm-edges-off", !display.edges);
    app.classList.toggle("pm-bands", Boolean(display.bands));
  }
  applyDisplay();
  host.append(app);

  // ---------------------------------------------------------------- camera
  // The camera is the world point at the centre of the stage and the zoom k (screen px per world unit).
  var camera = {x: 0, y: 0, k: 1};
  var size = {w: 1, h: 1};
  function measure() {
    var box = canvas.getBoundingClientRect();
    size.w = Math.max(1, box.width); size.h = Math.max(1, box.height);
  }
  function fitK(box, share) { var r = visible(); return Math.min(r.w / box.w, r.h / box.h) * (share || 0.96); }
  // The visible part of the stage: the stage less what the page covers.
  function visible() {
    var i = Object.assign({top: 0, right: 0, bottom: 0, left: 0}, insetOf());
    var w = Math.max(1, size.w - i.left - i.right), h = Math.max(1, size.h - i.top - i.bottom);
    return {w: w, h: h, cx: i.left + w / 2, cy: i.top + h / 2};
  }
  // A camera worked out for the visible part alone (its centre at `cam`), moved so that part shows it.
  function framed(cam, r) {
    r = r || visible();
    var range = limits(), k = clamp(cam.k, range.low, range.high);
    return {x: cam.x - (r.cx - size.w / 2) / k, y: cam.y - (r.cy - size.h / 2) / k, k: k};
  }
  function centerOf(box) { return [box.x + box.w / 2, box.y + box.h / 2]; }
  function toScreen(x, y) { return [(x - camera.x) * camera.k + size.w / 2, (y - camera.y) * camera.k + size.h / 2]; }
  function toWorld(sx, sy) { return [(sx - size.w / 2) / camera.k + camera.x, (sy - size.h / 2) / camera.k + camera.y]; }
  function screenBox(box) {
    var a = toScreen(box.x, box.y);
    return {x: a[0], y: a[1], w: box.w * camera.k, h: box.h * camera.k};
  }
  // The layout module's camera: the world point at the stage's top-left corner and the zoom.
  function cornerCamera() { return {x: camera.x - size.w / 2 / camera.k, y: camera.y - size.h / 2 / camera.k, z: camera.k}; }
  function limits() {
    var box = state.local ? state.local.layout.bounds : part(ROOT).box, r = visible();
    return {low: Math.min(r.w / box.w, r.h / box.h) * 0.5, high: state.local ? 8 : 60000};
  }
  var flight = null;
  function flyTo(target, done, duration) {
    var range = limits();
    target = {x: target.x, y: target.y, k: clamp(target.k, range.low, range.high)};
    if (flight) { cancelAnimationFrame(flight.frame); flight = null; }
    // The current entry takes the flight's end at once, so Back and Forward straight after a jump keep each place.
    clearTimeout(cameraTimer);
    try { if (history.state && history.state.pm) history.replaceState(Object.assign({}, history.state, {camera: target}), ""); } catch (_e) { /* ignore */ }
    // Drawn at once, so `done` sees the parts at the target, as at a flight's last frame.
    if (reduceMotion) { camera = target; render(); rememberCamera(); if (done) done(); return; }
    var start = {x: camera.x, y: camera.y, k: camera.k}, began = performance.now();
    duration = duration || 420;
    flight = {frame: 0, target: target};
    var step = function (now) {
      var t = Math.min(1, (now - began) / duration), e = t < 0.5 ? 2 * t * t : 1 - Math.pow(-2 * t + 2, 2) / 2;
      // Interpolate the scale geometrically, so a deep zoom does not rush its last screens.
      camera = {x: start.x + (target.x - start.x) * e, y: start.y + (target.y - start.y) * e,
        k: Math.exp(Math.log(start.k) + (Math.log(target.k) - Math.log(start.k)) * e)};
      render();
      if (t < 1) flight.frame = nextFrame(step); else { flight = null; rememberCamera(); if (done) done(); }
    };
    flight.frame = nextFrame(step);
  }
  // Opening a part fits its content, not its whole box, or comes closer when most of its children would be too small
  // to label (the layout module decides); the layout module's camera holds the stage's top-left corner, and keeps a
  // card of the part's own results whole on the stage.
  function contentCamera(record) {
    var children = {}, cards = [];
    record.kids.forEach(function (id) { var child = part(id); if (child && child.box) children[id] = child.box; });
    if (record.view) record.results.forEach(function (id) { if (record.view.cards[id]) cards.push(record.view.cards[id]); });
    var r = visible(), corner = L.focusCamera(record.box, children, {w: r.w, h: r.h}, cards);
    return framed({x: corner.x + r.w / 2 / corner.z, y: corner.y + r.h / 2 / corner.z, k: corner.z}, r);
  }
  function flyToContent(record, done) { flyTo(contentCamera(record), done); }
  function zoomAt(factor, sx, sy) {
    var range = limits(), k = clamp(camera.k * factor, range.low, range.high);
    var world = factor > 1 ? towardContent(toWorld(sx, sy)) : toWorld(sx, sy);
    camera = {x: world[0] - (sx - size.w / 2) / k, y: world[1] - (sy - size.h / 2) / k, k: k};
    schedule();
  }
  // Zooming in over a gap or a title heads for what is inside, so a drill lands on content, not between parts: the
  // point that stays under the pointer moves just inside the nearest child or card of the deepest part around it.
  function towardContent(at) {
    var record = part(ROOT);
    if (state.local || !record.box || !inBox(record.box, at)) return at;
    for (;;) {
      var targets = [];
      record.kids.forEach(function (id) { if (part(id).box) targets.push({box: part(id).box, part: part(id)}); });
      record.results.forEach(function (id) { var entry = model.results.get(id); if (entry && entry.box) targets.push({box: entry.box}); });
      if (!targets.length) return at;
      var hit = targets.find(function (target) { return inBox(target.box, at); });
      if (hit && !hit.part) return at;
      if (hit) { record = hit.part; continue; }
      var near = targets.reduce(function (best, target) { return distance(target.box, at) < distance(best.box, at) ? target : best; });
      var b = near.box, ix = Math.min(12 / camera.k, b.w / 2), iy = Math.min(12 / camera.k, b.h / 2);
      return [clamp(at[0], b.x + ix, b.x + b.w - ix), clamp(at[1], b.y + iy, b.y + b.h - iy)];
    }
  }
  function inBox(b, at) { return at[0] >= b.x && at[0] <= b.x + b.w && at[1] >= b.y && at[1] <= b.y + b.h; }
  function distance(b, at) { return Math.hypot(Math.max(b.x - at[0], 0, at[0] - b.x - b.w), Math.max(b.y - at[1], 0, at[1] - b.y - b.h)); }
  function fitProject(instant) {
    var r = visible(), box = part(ROOT).box, k = Math.min(r.w / box.w, r.h / box.h) / 1.02;
    var target = framed({x: box.x + box.w / 2, y: box.y + box.h / 2, k: k}, r);
    // A world packed taller than its stage (many regions on a narrow screen) opens at full width, top-aligned, and pans
    // down. One packed for a stage of another shape, as after a pane drag, fits whole.
    if (box.h > stageSize.h && box.h / box.w > r.h / r.w * 1.05) {
      k = r.w / box.w / 1.02;
      target = framed({x: box.x + box.w / 2, y: box.y + r.h / 2 / k, k: k}, r);
    }
    // An instant fit replaces a flight under way, whose end was worked out for the stage as it was.
    if (instant) { if (flight) { cancelAnimationFrame(flight.frame); flight = null; } camera = target; schedule(); }
    else flyTo(target);
  }

  // ---------------------------------------------------------------- state
  // focusPart pins the view's part (the pinned title, the empty-stage hint) to a part the reader went to (ROOT for the
  // whole graph) until they move the map themselves; then it follows the part that fills the view.
  // picked: a part chosen with one click, shown where it is with its neighbours (a second click goes inside).
  // opened: the part a second click went inside, whose arrows show whenever the view is in it (viewPart), until the next
  // navigation; closing a local graph opened from it brings it back.
  // links: the shown part's neighbours by role (uses, used-by, both); linkHover: the neighbour under the pointer in the panel.
  // local: the result whose local graph replaces the map on the stage, with its level, view and layout, and the map's
  // camera and selection from before it opened, which Escape restores.
  var state = {selected: null, related: null, focusPart: null, matches: null, picked: null, opened: null, links: null, linkHover: null, error: null, local: null};
  var pending = false;
  function schedule() {
    if (pending) return;
    pending = true;
    nextFrame(function () { pending = false; render(); });
  }
  function release() { if (state.focusPart && !state.selected) state.focusPart = null; }

  // ---------------------------------------------------------------- render
  var keyed = new Map(), used = new Set();
  // Each key always gets the same attributes, so a node reused across frames never keeps a stale one.
  function keep(layer, key, tag, attrs) {
    var node = keyed.get(key);
    if (!node) { node = svg(tag); node.dataset.key = key; keyed.set(key, node); }
    if (node.parentNode !== layer) layer.appendChild(node);
    for (var name in attrs) if (node.getAttribute(name) !== String(attrs[name])) node.setAttribute(name, attrs[name]);
    used.add(key);
    return node;
  }
  function setText(node, text) { if (node.textContent !== text) node.textContent = text; return node; }
  // A title with a formula is HTML over the canvas, set by the page's typesetter; other titles stay SVG text. Its node
  // outlives the frames it is off screen, so a typeset title comes back without typesetting again.
  var mathNodes = new Map(), mathUsed = new Set(), mathPending = false;
  function hasMath(text) {
    if (!typesetter) return false;
    // A formula as withMath reads one: a lone dollar sign keeps the title SVG text.
    MARKUP.lastIndex = 0;
    for (var match; (match = MARKUP.exec(text));) if (match[4] !== undefined || match[5] !== undefined) return true;
    return false;
  }
  // New formulas wait hidden while they are set, until every pass started on the node has settled; one the typesetter
  // could not set then shows as typed.
  function typesetHidden(node) {
    node.texPasses = (node.texPasses || 0) + 1;
    node.classList.add("pm-tex-waiting");
    var settled = function () { if (!--node.texPasses) node.classList.remove("pm-tex-waiting"); };
    typeset(node).then(settled, settled);
  }
  function mathTitle(key, text, cls, x, baseline, width, size, step, lines) {
    var node = mathNodes.get(key);
    if (!node) { node = withMath(el("div"), text); mathNodes.set(key, node); }
    // The first line's baseline lands where the SVG text's would: half a line down, plus about a third of the font size.
    var style = "left:" + Math.round(x) + "px;top:" + Math.round(baseline - step / 2 - size * 0.35) + "px;width:" + Math.max(0, Math.round(width)) +
      "px;font-size:" + size + "px;line-height:" + step + "px;-webkit-line-clamp:" + lines;
    if (node.className !== "pm-tex " + cls) node.className = "pm-tex " + cls;
    if (node.getAttribute("style") !== style) node.setAttribute("style", style);
    if (node.parentNode !== mathLayer) { mathLayer.appendChild(node); if (!node.querySelector(".katex")) mathPending = true; }
    mathUsed.add(key);
  }
  // Deep zooms put ancestors' edges tens of millions of pixels away, where the compositor's float32 loses whole pixels;
  // geometry is cut to a margin around the stage first. Clamping each coordinate keeps an orthogonal route's visible
  // part exactly and folds the rest onto the margin, out of sight.
  var MARGIN = 2000;
  function cx(x) { return clamp(x, -MARGIN, size.w + MARGIN); }
  function cy(y) { return clamp(y, -MARGIN, size.h + MARGIN); }
  function placeRect(rect, b) {
    var x = cx(b.x), y = cy(b.y);
    rect.setAttribute("x", x); rect.setAttribute("y", y);
    rect.setAttribute("width", Math.max(1, cx(b.x + b.w) - x)); rect.setAttribute("height", Math.max(1, cy(b.y + b.h) - y));
  }
  function onScreen(b) { return b.x + b.w > -40 && b.x < size.w + 40 && b.y + b.h > -40 && b.y < size.h + 40; }
  // A part with parts inside stays one named tile until most of them could carry a name of their own, so the map
  // reveals the next level at the scale where it can be read, not wherever a parent happens to be large.
  function isOpen(record, b) {
    return record.id === ROOT || (!!record.data && b.w >= OPEN_W && b.h >= OPEN_H && (!record.kidW || record.kidW * camera.k >= KID_LABEL_W));
  }
  // The part the view is in: the deepest open part under the centre that fills most of the stage.
  function covers(b) {
    var r = visible();
    return b.x <= r.cx && b.x + b.w >= r.cx && b.y <= r.cy && b.y + b.h >= r.cy && Math.min(b.w, r.w) * Math.min(b.h, r.h) >= r.w * r.h * 0.45;
  }
  // The part opened with a second click is the part the view is in instead, over every part but those inside it, while
  // it shows over 45% of the share of the stage its opening showed it over and lies no further from the stage's centre
  // than its opening left it, give or take 40 px, however the opening framed it: a wide, short part opens over less than
  // half the stage, and one with many small parts inside opens closer, at the stage's top left. A part inside it takes
  // the view only once it fills the view with the camera closer than the opening. openedAt: the opened part's opening,
  // taken as it opened (flyToPart) or the world was packed again (packRoot), and kept with a local graph opened from
  // it: its zoom, the share of the stage it showed the part over, and how far the part lay from the centre.
  var openedAt = null;
  function inSight(b) { return Math.max(0, Math.min(b.x + b.w, size.w) - Math.max(b.x, 0)) * Math.max(0, Math.min(b.y + b.h, size.h) - Math.max(b.y, 0)); }
  function offCentre(b) { var r = visible(); return Math.hypot(Math.max(b.x - r.cx, 0, r.cx - b.x - b.w), Math.max(b.y - r.cy, 0, r.cy - b.y - b.h)); }
  // Whether the opened part, with its box b on the screen, keeps the view.
  function holds(b, start) { return covers(b) || inSight(b) >= 0.45 * start.seen * size.w * size.h && offCentre(b) <= start.off + 40; }
  function opening(record) {
    var range = limits(), at = contentCamera(record), k = clamp(at.k, range.low, range.high), b = record.box;
    var shown = {x: (b.x - at.x) * k + size.w / 2, y: (b.y - at.y) * k + size.h / 2, w: b.w * k, h: b.h * k};
    return {id: record.id, k: k, seen: inSight(shown) / (size.w * size.h), off: offCentre(shown)};
  }
  var deepestAtCenter = null;
  // The part the view is in: the pinned title and the empty-stage hint follow it.
  function viewPart() { return state.focusPart ? part(state.focusPart) || part(ROOT) : deepestAtCenter; }
  function render() {
    // A world packed for no stage, as when the map was hidden from the start, is not drawn.
    if (!part(ROOT) || !part(ROOT).box || stageSize.w <= 1) return;
    measure();
    used = new Set(); mathUsed = new Set();
    if (state.local) { drawLocal(); sweep(); return; }
    deepestAtCenter = part(ROOT);
    var onPath = state.selected && model.results.get(state.selected) ? new Set(chainOf(model.results.get(state.selected).home)) : null;
    var labelBoxes = {}, closed = {}, communities = [], layered = [], drawn = new Set(), tiles = [];
    // start: the opened part's opening (above); keeps: whether the opened part keeps the view; inside: whether the part
    // visited lies inside it.
    var start = openedAt && openedAt.id === state.opened ? openedAt : null, keeps = false;
    (function visit(record, inside) {
      if (!record.box) return;
      var b = screenBox(record.box);
      // A part off the stage is not drawn, but its box still keeps arrows between neighbours out (bow).
      if (record.id !== ROOT && !onScreen(b)) { tiles.push(b); return; }
      if (record.id !== ROOT && !record.data && b.w >= OPEN_W && b.h >= OPEN_H && !(record.retryAt > performance.now())) load(record.id).catch(report);
      var open = isOpen(record, b), opened = Boolean(start) && record.id === start.id;
      if (record.id !== ROOT) {
        if (opened) keeps = holds(b, start);
        else if (open && covers(b) && (!inside || camera.k > start.k * 1.01)) deepestAtCenter = record;
        drawPart(record, b, open, onPath);
        drawn.add(record.id); tiles.push(b);
        if (b.w >= LABEL_MIN_W) labelBoxes[record.id] = record.box;
        if (!open) closed[record.id] = true;
      }
      if (!open) return;
      if (record.routes && record.routes.length) layered.push(record);
      record.kids.forEach(function (id) { visit(part(id), inside || opened); });
      var ownTile = drawOwnBox(record);
      if (ownTile) tiles.push(ownTile);
      // A part's own results opened ("<part>#results") keep the view by their own box, which visit passes by.
      if (ownTile && start && start.id === record.id + "#results") keeps = holds(ownTile, start);
      if (record.view) communities.push(record);
      // Beside other children, a part's own results have a band of their own to name them.
      if (record.ownBox && record.ownBox.band && record.kids.length && screenBox(record.ownBox).w >= LABEL_MIN_W) labelBoxes[record.id + "#results"] = record.ownBox;
    })(part(ROOT), false);
    // Once every part is visited, so no part outside the opened one takes the view from it for coming later.
    if (keeps && chainOf(deepestAtCenter.id).indexOf(start.id) < 0) deepestAtCenter = part(start.id);
    // Titles keep below the pinned title, in the room the layout module leaves for it.
    var pinnedPart = pinned(), slots = L.placeLabels(labelBoxes, cornerCamera(),
      pinnedPart ? {w: size.w, h: size.h, top: L.constants.TITLE_ROOM, pinned: pinnedPart.id} : size, closed);
    var arrowed = drawLinks(tiles);
    layered.forEach(function (record) { drawPartRoutes(record, arrowed); });
    communities.forEach(function (record) { if (drawCommunity(record)) drawn.add(record.id + "#results"); });
    drawLabels(slots);
    drawPin(pinnedPart);
    drawHoverLines();
    explainEmpty(drawn);
    sweep();
  }
  // What the frame did not draw goes, new formulas are set, and the page hears of any change. The first frame of a transition
  // keeps what it does not draw a moment, in its layers' order and out of the tab order, to fade out under it.
  function sweep() {
    if (pull && pull.collect) layers.forEach(function (layer) {
      Array.prototype.slice.call(layer.childNodes).forEach(function (node) {
        var key = node.dataset && node.dataset.key;
        if (!key || used.has(key) || keyed.get(key) !== node) return;
        keyed.delete(key); node.removeAttribute("tabindex");
        pull.ghosts.set(key, ghostLayer.appendChild(node));
      });
    });
    keyed.forEach(function (node, key) { if (!used.has(key)) { node.remove(); keyed.delete(key); } });
    mathNodes.forEach(function (node, key) {
      if (mathUsed.has(key) || node.parentNode === mathGhost) return;
      if (pull && pull.collect && node.parentNode === mathLayer) mathGhost.appendChild(node); else node.remove();
    });
    if (mathPending) { mathPending = false; typesetHidden(mathLayer); }
    notify();
  }
  function drawPart(record, b, open, onPath) {
    // A part as wide as the stage fills the view across: an outline on it would read as a rule across the stage.
    var dim = state.related ? !state.related.parts.has(record.id) : Boolean(state.matches && !state.matches.parts.has(record.id));
    var wide = b.x <= 0 && b.x + b.w >= size.w;
    var fully = share(record.summary);
    var holder = keep(partLayer, "part:" + record.id, "g", {
      class: "pm-part " + (open ? "pm-open" : "pm-tile pm-tile-" + tileKind(record.summary.status)) + (dim ? " pm-dimmed" : "") +
        (state.focusPart === record.id ? " pm-focus" : "") + (onPath && onPath.has(record.id) ? " pm-on-path" : "") +
        (!state.selected && state.links && state.links.has(record.id) ? " pm-" + state.links.get(record.id) : "") +
        (state.linkHover === record.id ? " pm-link-hover" : "") + (selId() === record.id ? " pm-picked" : "") +
        (hovered && hovered.id === record.id ? " pm-hover" : "") + (wide ? " pm-stage-wide" : "") +
        (state.matches && state.matches.direct.has(record.id) ? " pm-match" : ""),
      tabindex: open ? -1 : 0, role: "button", "data-part": record.id,
      "aria-label": plain(record.summary.title) + ", " + num(record.summary.results) + " results" + (fully ? ", " + fully.text : "") +
        (record.summary.api_total ? ", " + num(record.summary.api_total) + " used elsewhere" : "")});
    var shape = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(shape, b);
    shape.setAttribute("rx", corner(b));
    tint(holder, b, corner(b), tileKind(record.summary.status),
      open ? Math.min(b.h, (record.box.band || L.constants.BAND) * (record.box.unit || 1) * camera.k) : 0);
    sourcesStrip(holder, record, b);
    // Closed, a part shows its parts faintly, sized by their results and tinted by their status, where they will sit
    // once it opens; the names come then.
    if (!open && b.w >= 120 && b.h >= 80) record.kids.forEach(function (id) {
      var kid = part(id);
      if (!kid.box) return;
      var mini = keep(miniLayer, "mini:" + id, "rect", {class: "pm-mini pm-mini-" + tileKind(kid.summary.status), rx: 2});
      placeRect(mini, screenBox(kid.box));
    });
  }
  // Display › Sources: a strip along a box's top in which each other project's share of the box's results takes its
  // colour, in sources.json's order and at least 2 px, on a track the box's width (stripCounts says where). It is the last
  // child of the box's group, so the box's dimming applies to it, no band of the progress tint covers it and every label
  // stays above it; its rects are clamped near the stage as placeRect clamps the box's.
  function sourcesStrip(holder, record, b) {
    var counts = stripCounts(record, b);
    if (!counts) return;
    var group = keep(holder, "pss:" + record.id, "g", {class: "pm-sources-strip", "aria-hidden": "true"});
    if (group.nextSibling) holder.appendChild(group);
    var r = corner(b), x0 = b.x + r + 2, w = b.w - 2 * r - 4, top = cy(b.y + stripTop()), at = x0;
    function bar(key, x, width, cls, style) {
      keep(group, key, "rect", {x: cx(x), y: top, width: Math.max(0, cx(x + width) - cx(x)), height: 4, class: cls, style: style});
    }
    bar("pss:" + record.id + ":track", x0, w, "pm-sources-track", "");
    sources.sources.forEach(function (source, index) {
      var sw = counts[index] ? Math.min(Math.max(2, w * counts[index] / record.summary.results), x0 + w - at) : 0;
      if (sw <= 0) return;
      bar("pss:" + record.id + ":" + source, at, sw, "pm-source", "fill:var(--pm-source-" + source + ")");
      at += sw;
    });
  }
  // The progress tint of a box: an open box's header band takes a light tint of its stage's colour, and every box a 4 px
  // strip in that colour along its top, over the box in its own group, with the box's corner arcs (as in the
  // prototype).
  function tint(holder, b, r, kind, header) {
    var on = display.bands && Math.min(b.w, b.h) >= 8;
    [["pm-band-head", header, ".pm-band-strip"], ["pm-band-strip", Math.min(4, b.h / 4), null]].forEach(function (band) {
      var node = holder.querySelector("." + band[0]);
      if (!on || !band[1]) { if (node) node.remove(); return; }
      node = node || holder.insertBefore(svg("path", {"aria-hidden": "true"}), band[2] && holder.querySelector(band[2]));
      node.setAttribute("class", band[0] + " pm-band-" + kind);
      node.setAttribute("d", bandPath(b, band[1], r));
    });
  }
  // The top `height` px of a box drawn by placeRect with corner radius `r`, as a plain band clipped to the box's rounded
  // outline: its top and ends follow the box's corner arcs, its bottom is one straight line across the box.
  function bandPath(b, height, r) {
    var x0 = cx(b.x), x1 = cx(b.x + b.w), y0 = cy(b.y), yb = cy(b.y + b.h), y1 = Math.min(yb, cy(b.y + height));
    if (x1 - x0 < 1 || y1 - y0 < 0.5) return "M0,0";
    r = Math.max(0, Math.min(r, (x1 - x0) / 2, (yb - y0) / 2));
    var h = y1 - y0, arc = function (x, y) { return "A" + r + "," + r + " 0 0 1 " + x + "," + y; };
    if (!r) return "M" + x0 + "," + y1 + "V" + y0 + "H" + x1 + "V" + y1 + "Z";
    if (h >= r) return "M" + x0 + "," + y1 + "V" + (y0 + r) + arc(x0 + r, y0) + "H" + (x1 - r) + arc(x1, y0 + r) + "V" + y1 + "Z";
    var d = r - Math.sqrt(r * r - (r - h) * (r - h));
    return "M" + (x0 + d) + "," + y1 + arc(x0 + r, y0) + "H" + (x1 - r) + arc(x1 - d, y1) + "Z";
  }
  // An open part's own results beside its children, as a part of their own (ownPart): a box under their cards, which a
  // click beside the cards picks. Transparent, it is outlined only while hovered, focused, picked, the view's part, or
  // a neighbour of the part shown (project-map.css). Returns its box on the screen, drawn or off the stage, which keeps
  // arrows between neighbours out as a part's tile does (bow).
  function drawOwnBox(record) {
    var own = part(record.id + "#results");
    if (!own || !own.box) return null;
    var b = screenBox(own.box);
    if (!onScreen(b)) return b;
    // As wide as the stage, its outline would read as a rule across it, as on a part (drawPart).
    var wide = b.x <= 0 && b.x + b.w >= size.w;
    var holder = keep(partLayer, "part:" + own.id, "g", {
      class: "pm-part pm-own" + (state.focusPart === own.id ? " pm-focus" : "") +
        (!state.selected && state.links && state.links.has(own.id) ? " pm-" + state.links.get(own.id) : "") +
        (state.linkHover === own.id ? " pm-link-hover" : "") + (selId() === own.id ? " pm-picked" : "") +
        (hovered && hovered.id === own.id ? " pm-hover" : "") + (wide ? " pm-stage-wide" : ""),
      tabindex: 0, role: "button", "data-part": own.id, "aria-label": plain(own.summary.title) + ", " + num(own.summary.results) + " results"});
    var shape = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(shape, b);
    shape.setAttribute("rx", corner(b));
    return b;
  }
  // An orthogonal route as a screen path, its corners rounded to radius.
  function routePath(points, radius) {
    var pts = [];
    for (var i = 0; i < points.length; i += 2) { var at = toScreen(points[i], points[i + 1]); pts.push([cx(at[0]), cy(at[1])]); }
    // Corners stay tight when the camera is far closer than the route's own level.
    var r = Math.min(radius * camera.k, 14), d = "M" + pts[0][0].toFixed(1) + "," + pts[0][1].toFixed(1);
    for (i = 1; i < pts.length - 1; i++) {
      var p0 = pts[i - 1], p1 = pts[i], p2 = pts[i + 1];
      var l1 = Math.hypot(p1[0] - p0[0], p1[1] - p0[1]), l2 = Math.hypot(p2[0] - p1[0], p2[1] - p1[1]);
      // A leg that clamping folded to nothing keeps its corner, so the path never cuts a diagonal.
      if (!l1 || !l2) { d += "L" + p1[0].toFixed(1) + "," + p1[1].toFixed(1); continue; }
      var rr = Math.min(r, l1 / 2, l2 / 2);
      d += "L" + (p1[0] - (p1[0] - p0[0]) / l1 * rr).toFixed(1) + "," + (p1[1] - (p1[1] - p0[1]) / l1 * rr).toFixed(1) +
        "Q" + p1[0].toFixed(1) + "," + p1[1].toFixed(1) + " " +
        (p1[0] + (p2[0] - p1[0]) / l2 * rr).toFixed(1) + "," + (p1[1] + (p2[1] - p1[1]) / l2 * rr).toFixed(1);
    }
    var last = pts[pts.length - 1];
    return d + "L" + last[0].toFixed(1) + "," + last[1].toFixed(1);
  }
  function routeVisible(points) {
    var x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    for (var i = 0; i < points.length; i += 2) { x0 = Math.min(x0, points[i]); x1 = Math.max(x1, points[i]); y0 = Math.min(y0, points[i + 1]); y1 = Math.max(y1, points[i + 1]); }
    var a = toScreen(x0, y0), b = toScreen(x1, y1);
    return onScreen({x: a[0], y: a[1], w: b[0] - a[0], h: b[1] - a[1]});
  }
  function arrow(on) { return on ? "url(#pm-arrow-on)" : "url(#pm-arrow)"; }
  function linkWords(route, titleOf) {
    var main = route.weights[0] + route.weights[1], back = route.weights[2] + route.weights[3];
    return titleOf(route.to) + " uses " + titleOf(route.from) + ": " + num(main) + (main === 1 ? " link" : " links") +
      (route.both ? "; " + titleOf(route.from) + " uses " + titleOf(route.to) + ": " + num(back) + (back === 1 ? " link" : " links") : "");
  }
  // The arrows of the picked part, or of the part a second click opened, to the parts its reading pane lists, beside
  // the few links drawn at rest (drawPartRoutes): straight to each neighbour the map has a box for, in from what it
  // builds on, out to what uses it, thicker for more results: 1.5 + 3 * sqrt(count / most) px, the most-linked 4.5 px.
  // Dots flow along each from what is used to what uses it.
  // A pair linked both ways gets two arrows, kept apart. A part inside a closed tile shows only as that tile, on the
  // stage or off it, so its arrows end there: the arrows that end on one tile become one, and one whose ends both fall
  // in one tile is not drawn. Its count is a floor when the pane lists only some of that side's parts, unless the tile
  // is the one part a row names and that row counts all of it: a row names a part at the picked part's depth, counting
  // everything inside it, or, when the other part is shallower, that part's own results. The arrows of the part the
  // view is in, as an opened part is, show on the stage (armsBox). Tiles are the boxes of the parts this frame drew or
  // left off the stage, which an arrow between neighbours keeps out of (bow).
  function drawLinks(tiles) {
    var source = linkSource();
    if (!source) return new Set();
    var ends = new Map(), most = 1;
    source.rows.forEach(function (row) {
      var tile = tileFor(row.part);
      if (!tile || tile === source.home) return;
      var key = row.role + ":" + tile.id, end = ends.get(key) || {role: row.role, tile: tile, count: 0, ids: []};
      end.count += row.count; end.ids.push(row.id); ends.set(key, end); most = Math.max(most, end.count);
    });
    ends.forEach(function (end, key) {
      var there = screenBox(end.tile.box), pair = end.role === "uses" ? [there, source.here] : [source.here, there];
      var away = there.x > size.w || there.y > size.h || there.x + there.w < 0 || there.y + there.h < 0;
      var both = ends.has((end.role === "uses" ? "used-by:" : "uses:") + end.tile.id);
      var d = bow(pair[0], pair[1], both, tiles), width = (1.5 + 3 * Math.sqrt(end.count / most)).toFixed(2);
      var path = keep(linkLayer, "link:" + key, "path", {
        d: d, class: "pm-link" + (end.ids.indexOf(state.linkHover) >= 0 ? " pm-link-hover" : "") + (away ? " pm-link-away" : ""),
        "stroke-width": width, "marker-end": "url(#pm-arrow-link)"});
      keep(linkLayer, "flow:" + key, "path", {d: d, class: "pm-link pm-flowing" + (away ? " pm-link-away" : ""), "stroke-width": width});
      var name = plain(end.tile.summary.title), count = (source.floor(end) ? "at least " : "") + num(end.count) + (end.count === 1 ? " result" : " results");
      setText(path.firstChild || path.appendChild(svg("title")),
        end.role === "uses" ? source.title + " uses " + count + " in " + name : count + " in " + name + (end.count === 1 ? " uses " : " use ") + source.title);
    });
    return new Set(ends.keys());
  }
  // The part a part (or a part some of whose chain is not loaded yet) shows as: its first closed ancestor, or itself.
  function shownAs(id) {
    return part(chainOf(id).filter(function (p) { return !isOpen(part(p), screenBox(part(p).box)); })[0] || id);
  }
  // A link's other end, by its part's id or its chain of part ids: the tile it shows in, on the stage or off it.
  function tileFor(at) {
    var chain = Array.isArray(at) ? at : [at], known = null;
    for (var i = 0; i < chain.length; i++) { if (part(chain[i]) && part(chain[i]).box) known = chain[i]; else if (part(chain[i])) continue; else break; }
    return known ? shownAs(known) : null;
  }
  // What the arrows leave from, while a part or a result is selected, however far the view has moved from it: the
  // selection's box, or the closed tile it shows in. A part's arrows go to the parts its links name, each with its
  // count; a result's go to the parts of the results it depends on and of those that use it, one each, except those
  // in its own part, whose routes show between its cards.
  function linkSource() {
    var at = selId(), entry = model.results.get(at);
    if (entry) {
      if (!entry.box || !part(entry.home) || !part(entry.home).box) return null;
      var rel = relationsOf(at), rows = [], cardShown = used.has("result:" + at), homeTile = shownAs(entry.home);
      [["uses", rel.uses], ["used-by", rel.usedBy]].forEach(function (pair) {
        var seen = new Set();
        pair[1].forEach(function (item) {
          if (seen.has(item.id)) return;
          seen.add(item.id);
          var other = model.results.get(item.id), outside = rel.outside.get(item.id);
          if (other && other.home === entry.home) return;
          var where = other ? other.home : outside ? outside[2] : null;
          if (where) rows.push({role: pair[0], part: where, count: 1, id: item.id});
        });
      });
      var box = cardShown ? screenBox(entry.box) : screenBox(homeTile.box);
      return {title: plain(entry.row.title), rows: rows, home: cardShown ? null : homeTile, here: armsBox(box, false), floor: function () { return false; }};
    }
    var record = at !== ROOT && part(at), links = record && record.data && record.data.links;
    if (!links || !record.box) return null;
    var home = shownAs(record.id), list = [];
    [["uses", links.uses], ["used-by", links.used_by]].forEach(function (pair) {
      pair[1].forEach(function (row) { list.push({role: pair[0], part: row[0], count: row[3], id: row[0]}); });
    });
    return {title: plain(record.summary.title), rows: list, home: home, here: armsBox(screenBox(home.box), home === viewPart()),
      // A count is a floor when the part lists only some of that side's parts, unless the tile is the one part a row
      // names and that row counts all of it.
      floor: function (end) {
        var some = end.role === "uses" ? links.uses.length < links.uses_total : links.used_by.length < links.used_by_total;
        var whole = end.ids.join() === end.tile.id && (chainOf(end.tile.id).length === chainOf(record.id).length || !end.tile.summary.parts);
        return some && !whole;
      }};
  }
  // The box a picked or opened part's arrows leave from. The part the view is in can fill the stage, with its neighbours
  // off it, so a side keeps 40 px inside the stage, and the top and the foot 84 px, clear of the title that pins at the
  // top as the part scrolls off and of the hint: each arrow shows on its neighbour's side.
  // Another part keeps its sides on the stage, so its ends stay on its edges while it shows whole, and draws a side off
  // the stage as far inside as it lies outside, up to those margins and the middle of what shows, so its ends move on as
  // the camera does. An axis too short for both margins keeps its own sides.
  function armsBox(b, inView) {
    var low = [40, 84], high = [size.w - 40, size.h - 84], from = [b.x, b.y], to = [b.x + b.w, b.y + b.h];
    for (var i = 0; i < 2; i++) {
      var stage = i ? size.h : size.w, mid = (Math.max(from[i], 0) + Math.min(to[i], stage)) / 2;
      if (high[i] - low[i] < 1) continue;
      var a = inView ? Math.max(from[i], low[i]) : from[i] < 0 ? Math.min(-from[i], low[i], mid) : from[i];
      var z = inView ? Math.min(to[i], high[i]) : to[i] > stage ? Math.max(2 * stage - to[i], high[i], mid) : to[i];
      if (z - a >= 1) { from[i] = a; to[i] = z; }
    }
    return {x: from[0], y: from[1], w: to[0] - from[0], h: to[1] - from[1]};
  }
  // Where the segment from p to q lies within MARGIN of the stage, the room the map draws in, as [t0, t1] along it; null
  // when it misses that room.
  function inRoom(p, q) {
    var t0 = 0, t1 = 1;
    for (var i = 0; i < 2; i++) {
      var d = q[i] - p[i], lo = -MARGIN, hi = (i ? size.h : size.w) + MARGIN;
      if (!d) { if (p[i] < lo || p[i] > hi) return null; continue; }
      var a = (lo - p[i]) / d, b = (hi - p[i]) / d;
      t0 = Math.max(t0, Math.min(a, b)); t1 = Math.min(t1, Math.max(a, b));
    }
    return t0 <= t1 ? [t0, t1] : null;
  }
  // How far a point lies inside the room the map draws in, MARGIN around the stage; below 0 outside it.
  function depth(point) { return Math.min(point[0] + MARGIN, size.w + MARGIN - point[0], point[1] + MARGIN, size.h + MARGIN - point[1]); }
  // A point on a box's edge moved along it so that a line through it, square to `left`, moves `by` px toward `left`:
  // at most ten times that along the edge, and clear of the corners drawPart rounds.
  function slide(box, point, left, by) {
    var i = Math.abs(point[0] - box.x) < 1e-6 || Math.abs(point[0] - box.x - box.w) < 1e-6 ? 1 : 0, moved = point.slice();
    var lo = (i ? box.y : box.x) + corner(box), hi = (i ? box.y + box.h : box.x + box.w) - corner(box);
    var along = by * Math.min(10, 1 / Math.max(Math.abs(left[i]), 1e-9)) * (left[i] < 0 ? -1 : 1);
    moved[i] = clamp(point[i] + along, Math.min(lo, hi), Math.max(lo, hi));
    return moved;
  }
  // A gentle curve from one box's edge to the other's, bowed to its left, so a reverse arrow bows the other way. Its
  // ends lie where the line between the boxes' middles leaves them, moved clear of the corners drawPart rounds. Boxes
  // less than 60 px apart with a clear gap between two of their sides get an arrow along that gap instead (gapRun). As
  // an end nears the edge of the room the map draws in, within half its margin, the bow fades and both ends slide along
  // their edges until the line lies 3 px to its left; past that edge the arrow runs straight along the true bearing,
  // cut there. So a pair linked both ways shows two lines 6 px apart, closer only where an end cannot slide into a
  // rounded corner or off a short edge, and no arrow jumps as a part crosses that edge.
  function bow(a, b, both, others) {
    var p = edgeToward(a, [b.x + b.w / 2, b.y + b.h / 2]), q = edgeToward(b, [a.x + a.w / 2, a.y + a.h / 2]);
    var dx = q[0] - p[0], dy = q[1] - p[1], length = Math.hypot(dx, dy) || 1, left = [dy / length, -dx / length];
    var apart = Math.hypot(Math.max(a.x - b.x - b.w, 0, b.x - a.x - a.w), Math.max(a.y - b.y - b.h, 0, b.y - a.y - a.h));
    var run = apart < 60 ? gapRun(a, b, left, both, others || []) : null, m;
    if (run) {
      p = run[0]; m = run[1]; q = run[2];
    } else {
      p = alongEdge(a, p, left); q = alongEdge(b, q, left);
      var fade = clamp(Math.min(depth(p), depth(q)) / (MARGIN / 2), 0, 1);
      if (fade < 1) {
        p = slide(a, p, left, 3 * (1 - fade)); q = slide(b, q, left, 3 * (1 - fade));
        var room = inRoom(p, q);
        if (room && (room[0] > 0 || room[1] < 1)) {
          var from = [0, 1].map(function (i) { return p[i] + (q[i] - p[i]) * room[0]; });
          var to = [0, 1].map(function (i) { return p[i] + (q[i] - p[i]) * room[1]; });
          return "M" + cx(from[0]).toFixed(1) + "," + cy(from[1]).toFixed(1) + " Q" + cx((from[0] + to[0]) / 2).toFixed(1) + "," +
            cy((from[1] + to[1]) / 2).toFixed(1) + " " + cx(to[0]).toFixed(1) + "," + cy(to[1]).toFixed(1);
        }
      }
      var bend = Math.min(90, length * 0.18) * fade;
      m = [(p[0] + q[0]) / 2 + dy / length * bend, (p[1] + q[1]) / 2 - dx / length * bend];
    }
    return "M" + cx(p[0]).toFixed(1) + "," + cy(p[1]).toFixed(1) + " Q" + cx(m[0]).toFixed(1) + "," + cy(m[1]).toFixed(1) +
      " " + cx(q[0]).toFixed(1) + "," + cy(q[1]).toFixed(1);
  }
  // An arrow along the gap between a side of a and the side of b across it, as [tail, bend, head]: its ends lie on
  // those sides, clear of their rounded corners, up to 4 + 0.6 x (60 - the gap) px apart along it, its head toward
  // b's middle, or to the arrow's left when the middles line up. It bends halfway across the gap to land square on b.
  // A lone arrow centres, as far as the sides allow, on where they face each other, or on the gaps' crossing when the
  // boxes meet only at a corner. A pair linked both ways shares a point there, and each arrow leaves it for its own
  // side as far as that side has room, so the two never cross; their ends keep 8 px apart where the sides have room.
  // Where the sides face each other, an end keeps off any stretch of its side that faces, across the gap, a third part
  // level with the other side, unless that leaves an arrow under 24 px long. With a gap along both axes, as at a
  // corner, the arrow crosses the wider one it can, the one across x on a tie; null when another part lies in the way
  // across both. Ties count to within rounding, so the choices hold while the camera moves.
  function gapRun(a, b, left, both, others) {
    var best = null, widest = -Infinity;
    function edge(low, high, r) { return [Math.min(low + r, high - r), Math.max(low + r, high - r)]; }
    // The offsets from s, times sign, at which a point lies on edge e.
    function room(e, s, sign) { return sign > 0 ? [e[0] - s, e[1] - s] : [s - e[1], s - e[0]]; }
    function holds(o, x) { return o.x <= x.x + 0.5 && o.y <= x.y + 0.5 && o.x + o.w >= x.x + x.w - 0.5 && o.y + o.h >= x.y + x.h - 0.5; }
    for (var k = 0; k < 2; k++) {
      var j = 1 - k, lo = [a.x, a.y], hi = [a.x + a.w, a.y + a.h], LO = [b.x, b.y], HI = [b.x + b.w, b.y + b.h];
      var from = hi[k] < LO[k] ? hi[k] : HI[k] < lo[k] ? lo[k] : null, to = hi[k] < LO[k] ? LO[k] : HI[k];
      var g = from === null ? 0 : Math.abs(to - from);
      if (from === null || g <= widest + 1e-6) continue;
      var ea = edge(lo[j], hi[j], corner(a)), eb = edge(LO[j], HI[j], corner(b));
      var u0 = Math.max(ea[0], eb[0]), u1 = Math.min(ea[1], eb[1]), middle = (LO[j] + HI[j]) - (lo[j] + hi[j]);
      // Where the sides face each other, the stretches of each that no third part faces across the gap.
      var clearA = ea.slice(), clearB = eb.slice();
      if (u0 <= u1) others.forEach(function (o) {
        if (holds(o, a) || holds(o, b)) return;
        var o0 = k ? o.y : o.x, o1 = k ? o.y + o.h : o.x + o.w, p0 = j ? o.y : o.x, p1 = j ? o.y + o.h : o.x + o.w;
        if (p0 < u1 - 1e-6 && p1 > u0 + 1e-6) return;
        // One level with a's side faces b's, and one level with b's faces a's.
        [[clearB, from], [clearA, to]].forEach(function (pair) {
          if (o0 > pair[1] + 0.5 || o1 < pair[1] - 0.5) return;
          if (p1 <= u0 + 1e-6) pair[0][0] = Math.max(pair[0][0], p1); else pair[0][1] = Math.min(pair[0][1], p0);
        });
      });
      var sign = middle > 1e-6 ? 1 : middle < -1e-6 ? -1 : left[j] < 0 ? -1 : 1, want = 4 + 0.6 * (60 - g);
      // Ends keep to those stretches, or to the whole sides when that leaves an arrow under 24 px long.
      for (var pass = 0, found = null; pass < 2 && !(found && found.long); pass++) {
        var onA = pass ? ea : clearA, onB = pass ? eb : clearB, s = (u0 + u1) / 2, w, v, heads, ends, shortest;
        if (both) {
          // The reverse arrow's head lies at -back, on a; each head goes as far as its own side has room.
          if (u0 <= u1) s = clamp(sign > 0 ? (onA[0] + onB[1]) / 2 : (onB[0] + onA[1]) / 2, u0, u1);
          var tails = room(onA, s, sign), tailsBack = room(onB, s, -sign), headsBack = room(onA, s, -sign);
          heads = room(onB, s, sign);
          w = clamp(0, Math.max(tails[0], tailsBack[0]), Math.min(tails[1], tailsBack[1]));
          v = Math.min(heads[1], Math.max(heads[0], 8 - w, w + want));
          var back = Math.min(headsBack[1], Math.max(headsBack[0], 8 - w, w + want));
          shortest = Math.min(v, back) - w;
          if (shortest < 1) continue;
          ends = [w, v, -w, -back];
        } else {
          var t = room(onA, s, sign), length = clamp(want, (heads = room(onB, s, sign))[0] - t[1], heads[1] - t[0]);
          w = clamp(-length / 2, Math.max(t[0], heads[0] - length), Math.min(t[1], heads[1] - length));
          v = w + length; shortest = length;
          if (length < 1) continue;
          ends = [w, v];
        }
        ends = ends.map(function (o) { return s + sign * o; });
        var x0 = [], x1 = [];
        x0[j] = Math.min.apply(null, ends) + 1e-6; x1[j] = Math.max.apply(null, ends) - 1e-6;
        x0[k] = Math.min(from, to) + 1e-6; x1[k] = Math.max(from, to) - 1e-6;
        if (others.some(function (o) {
          return !holds(o, a) && !holds(o, b) && o.x < x1[0] && o.x + o.w > x0[0] && o.y < x1[1] && o.y + o.h > x0[1];
        })) continue;
        var tail = [], head = [], bend = [];
        tail[j] = s + sign * w; tail[k] = from; head[j] = bend[j] = s + sign * v; head[k] = to;
        bend[k] = (from + to) / 2;
        found = {run: [tail, bend, head], long: Math.hypot(g, shortest) >= 24};
      }
      if (found) { best = found.run; widest = g; }
    }
    return best;
  }

  // The radius drawPart rounds a box's corners by.
  // A part's corner radius, shared by its box and its progress tint (as in the prototype).
  function corner(box) { return Math.min(6, box.w / 8, box.h / 8); }
  // A point on a box's edge, moved along it clear of the corners drawPart rounds. A point on a corner takes the edge
  // running more the way `left` does, or the upright edge when `left` runs as much across as down, both to within
  // rounding, so the choice holds while the camera moves.
  function alongEdge(box, point, left) {
    var c = [box.x + box.w / 2, box.y + box.h / 2];
    var across = Math.abs(point[0] - c[0]) / (box.w / 2), down = Math.abs(point[1] - c[1]) / (box.h / 2);
    var tie = Math.abs(across - down) <= 1e-9, upright = Math.abs(left[1]) - Math.abs(left[0]) > -1e-9;
    var i = across - down > 1e-9 || (tie && upright) ? 1 : 0;
    var lo = (i ? box.y : box.x) + corner(box), hi = (i ? box.y + box.h : box.x + box.w) - corner(box), moved = point.slice();
    moved[i] = clamp(point[i], Math.min(lo, hi), Math.max(lo, hi));
    return moved;
  }
  function edgeToward(box, point) {
    var c = [box.x + box.w / 2, box.y + box.h / 2], dx = point[0] - c[0], dy = point[1] - c[1];
    var s = Math.min(dx ? box.w / 2 / Math.abs(dx) : Infinity, dy ? box.h / 2 / Math.abs(dy) : Infinity, 1);
    return [c[0] + dx * s, c[1] + dy * s];
  }
  // A part's own results: status tiles while small, then cards with their titles and the links between them.
  function drawCommunity(record) {
    var view = record.view, first = view.cards[record.results[0]], shown = 0;
    var text = !!first && first.w * camera.k >= CARD_TEXT_W;
    record.results.forEach(function (id) { if (drawCard(model.results.get(id), view, text)) shown++; });
    if (!text) return shown > 0;
    var selected = state.selected && model.results.get(state.selected) && model.results.get(state.selected).home === record.id ? state.selected : null;
    function titleOf(id) { var entry = model.results.get(id); return plain(entry ? entry.row.title : id); }
    // The selected result's implied links are faint, as in its local graph.
    view.routes.concat(selected ? view.implied.filter(function (route) { return route.from === selected || route.to === selected; }) : [])
      .forEach(function (route, index) {
        if (!route.points || !routeVisible(route.points)) return;
        var involved = selected && (route.from === selected || route.to === selected), implied = index >= view.routes.length;
        var path = keep(cardRouteLayer, "croute:" + route.from + ">" + route.to, "path", {
          d: routePath(route.points, route.radius),
          class: "pm-route pm-card-route" + (route.kind === "proof" ? " pm-proof" : "") + (involved ? " pm-involved" : "") + (implied ? " pm-implied" : "") + (selected && !involved ? " pm-dimmed" : ""),
          "stroke-width": involved ? 2 : 1.25, "marker-end": arrow(involved), "marker-start": route.both ? arrow(involved) : "none"});
        setText(path.firstChild || path.appendChild(svg("title")), linkWords(route, titleOf) + (implied ? LEFT_OUT : ""));
        if (involved && !route.both && !implied) keep(cardRouteLayer, "cflow:" + route.from + ">" + route.to, "path", {d: path.getAttribute("d"), class: "pm-route pm-involved pm-flowing"});
      });
    return shown > 0;
  }
  // The links an open part's children show at rest, the few the layout keeps of the many between them (partDag), each
  // from a child to what uses it, as wide as the layout spaced it for (clearRoutes). Their strokes keep those widths in
  // pixels as the camera pulls back and their lanes close up, so they show only once the camera is close enough that no
  // two of them run together (routeZoom), as it always is at the part's fit. Where the part a reader picks, or opens
  // with a second click, draws an arrow for one of its links (drawLinks, `arrowed`), that link goes here. A pick turns
  // the other parts' links faint behind, drawn in a pale colour rather than translucent, since the paths of a trunk
  // share pixels and would add up; an opened part's links between its children stay as they are. A selected result
  // shows its own links, so none show here. partDag keeps one side of a pair linked both ways, so each has one head.
  // They come with Display › Syllabus (PR #38242, ported here), which Edges off does not hide (map.css), and carry no
  // flowing dots: those stay on the picked part's arrows.
  function drawPartRoutes(record, arrowed) {
    // The slack keeps them at the part's fit, where opening it lands, whatever the rounding.
    if (state.selected || camera.k * (1 + 1e-9) < record.routeZoom) return;
    var picked = state.picked, own = picked || (state.opened && viewPart() === part(state.opened) ? state.opened : null);
    function titleOf(id) { var p = part(id); return plain(p ? p.summary.title : id); }
    record.routes.forEach(function (route) {
      var mine = route.from === own ? "used-by:" + route.to : route.to === own ? "uses:" + route.from : null;
      // With Edges off the picked part draws no arrow, so its routes stay.
      if (!route.points || mine && display.edges && arrowed.has(mine) || !routeVisible(route.points)) return;
      var faint = picked && !mine;
      var path = keep(cardRouteLayer, "proute:" + route.from + ">" + route.to, "path", {
        d: routePath(route.points, route.radius),
        class: "pm-route pm-part-route" + (route.kind === "proof" ? " pm-proof" : "") + (faint ? " pm-dimmed" : ""),
        "stroke-width": route.width.toFixed(2), "marker-end": faint ? "url(#pm-arrow-faint)" : arrow(false)});
      setText(path.firstChild || path.appendChild(svg("title")), linkWords(route, titleOf));
    });
  }
  // A card's text, in pixels: padding, the title's lines 17 apart from a baseline 13 below the padding, and a status
  // line 18 below the last when there is one.
  function cardTextHeight(lines, meta) { return CARD_TOP + CARD_PAD + 13 + 17 * (lines - 1) + 4 + (meta ? 18 : 0); }
  function wholeTitle(title, width) { return wrap(plain(title), Math.max(4, Math.floor((width - 2 * CARD_PAD) / CARD_EM)), Infinity); }
  // A card with a `whole` title, the local graph's focus, has every line of it and its status line under it, centred. A
  // formula's lines can't be counted ahead, so a whole formula title starts at the top and takes as many lines as the
  // card holds above its status line, which stays at the foot.
  function drawCard(entry, view, text, whole) {
    if (!entry || !entry.box) return false;
    var b = screenBox(entry.box);
    if (!onScreen(b) || b.w < 1) return false;
    var row = entry.row, isSelected = row.id === state.selected;
    var dim = state.related ? !state.related.results.has(row.id) : Boolean(state.matches && !matchesResult(entry));
    // A card still flying to its place is hidden there, its text too.
    var arriving = Boolean(pull && pull.arriving.has(row.id));
    var holder = keep(resultLayer, "result:" + row.id, "g", {
      class: "pm-result pm-" + group(row.status) + (text ? " pm-card" : "") + (isSelected ? " pm-selected" : "") +
        (hovered && hovered.id === row.id ? " pm-hover" : "") + (dim ? " pm-dimmed" : "") + (arriving ? " pm-arriving" : "") +
        (state.matches && state.matches.results.has(row.id) ? " pm-match" : ""),
      tabindex: 0, role: "button", "aria-label": [plain(row.title), standing(row)].filter(Boolean).join(", "), "data-result": row.id});
    var card = holder.firstChild || holder.appendChild(svg("rect"));
    placeRect(card, b);
    card.setAttribute("rx", clamp(b.w * 0.04, 1, 8));
    tint(holder, b, clamp(b.w * 0.04, 1, 8), group(row.status), 0);
    if (!text) return true;
    var pad = CARD_PAD, width = b.w - 2 * pad, cls = (dim ? " pm-dimmed" : "") + (arriving ? " pm-arriving" : ""), most = whole ? Infinity : b.h >= 58 + CARD_TOP - CARD_PAD ? 2 : 1;
    var lines = whole ? wholeTitle(row.title, b.w) : wrap(plain(row.title), Math.max(4, Math.floor(width / CARD_EM)), most);
    // The card's fill says it is finished, the common case; the status line names any other status, or where the
    // project tracks no Lean, the result's kind, then its links outside its box, both ways.
    var stub = view.stubs[row.id], chars = Math.max(4, Math.floor(width / CARD_META_EM));
    var meta = b.h < 52 ? "" : wholeParts([group(row.status) === "done" ? "" : standing(row),
      stub && stub.usedBy ? "used " + num(stub.usedBy) + "× elsewhere" : "",
      stub && stub.uses ? "uses " + num(stub.uses) + " elsewhere" : ""], chars);
    var tex = hasMath(row.title), centred = whole && !tex;
    var top = centred ? b.y + Math.max(0, (b.h - cardTextHeight(lines.length, meta)) / 2) : b.y;
    if (whole && tex) most = Math.max(1, Math.floor((b.h - cardTextHeight(1, meta)) / 17) + 1);
    if (tex) mathTitle("ct:" + row.id, row.title, "pm-card-title" + cls, b.x + pad, top + CARD_TOP + 13, width, 13, 17, most);
    else lines.forEach(function (line, index) {
      setText(keep(labelLayer, "ct:" + row.id + ":" + index, "text", {x: b.x + pad, y: top + CARD_TOP + 13 + index * 17, class: "pm-card-title" + cls}), line);
    });
    if (meta) {
      var metaY = centred ? top + CARD_TOP + 13 + 17 * (lines.length - 1) + 18 : b.y + b.h - pad;
      setText(keep(labelLayer, "cm:" + row.id, "text", {x: b.x + pad, y: metaY, class: "pm-card-meta" + cls}), clip(meta, chars));
    }
    return true;
  }
  // A status line's parts, joined up to the first that does not fit in chars, so each shows whole or not at all and
  // none without those before it; a first part longer than the line is cut where it is drawn.
  function wholeParts(parts, chars) {
    var line = "";
    for (var texts = parts.filter(Boolean), i = 0; i < texts.length; i++) {
      if (line && line.length + 3 + texts[i].length > chars) break;
      line = line ? line + " · " + texts[i] : texts[i];
    }
    return line;
  }
  // Titles and progress in each box's header band, where the layout module finds room for them. A closed tile's title
  // wraps down the tile, up to the lines the module allows. A title the module puts over a box's content (its band still
  // too thin, the box running above the stage, or the title moved below another) sits on a backdrop in the box's fill.
  function drawLabels(slots) {
    slots.forEach(function (slot) {
      var own = /#results$/.test(slot.id), record = part(own ? slot.id.slice(0, -"#results".length) : slot.id);
      if (!record) return;
      var cls = (state.related ? !state.related.parts.has(record.id) : state.matches && !state.matches.parts.has(record.id)) ? " pm-dimmed" : "";
      var count = own ? record.results.length : 0, short = num(count) + (count === 1 ? " result" : " results");
      // A part's own results say whose they are when the line has room, and just how many when it does not.
      var long = short + " directly in " + plain(record.summary.title);
      var title = own ? (!slot.compact && long.length * L.constants.TITLE_EM <= slot.w ? long : short) : plain(record.summary.title);
      if (slot.overlay) {
        var b = screenBox(own ? record.ownBox : record.box), backdrop = keep(backdropLayer, "lb:" + slot.id, "rect", {
          class: "pm-backdrop pm-backdrop-" + (own ? "open" : isOpen(record, b) ? "open" : tileKind(record.summary.status)) + cls, rx: 6});
        // With the progress tint, the backdrop starts under the box's strip, so the strip stays a whole band.
        var top = slot.y + 1, under = display.bands ? b.y + Math.min(4, b.h / 4) : top;
        // Display › Sources: so it does under the box's sources strip.
        if (!own && stripCounts(record, b)) under = Math.max(under, b.y + stripTop() + 4);
        placeRect(backdrop, {x: b.x + 1, y: Math.max(top, under), w: b.w - 2, h: Math.max(1, slot.band - Math.max(0, under - top))});
      }
      var tex = !own && hasMath(record.summary.title);
      // Display › Sources: a compact title moves down, clear of the strip along its box's top (the strip's 4 px, 2 px of
      // air and the cap height of a 13 px title); one pinned or moved below another is clear of it already.
      var sb = slot.compact && !own ? screenBox(record.box) : null;
      var drop = sb && stripCounts(record, sb) ? Math.ceil(sb.y + stripTop() + 4 + 2 + 9.5 - slot.baseline) : 0;
      if (drop > 0) slot = Object.assign({}, slot, {baseline: slot.baseline + drop});
      if (slot.compact) {
        if (tex) mathTitle("lc:" + slot.id, record.summary.title, "pm-title pm-compact" + cls, slot.x, slot.baseline, slot.w, 13, L.constants.COMPACT_LINE, slot.lines);
        else wrap(title, Math.max(3, Math.floor(slot.w / COMPACT_EM)), slot.lines).forEach(function (line, index) {
          setText(keep(labelLayer, "lc:" + slot.id + ":" + index, "text", {x: slot.x, y: slot.baseline + index * L.constants.COMPACT_LINE,
            class: "pm-title pm-compact" + cls}), line);
        });
        return;
      }
      // The title as large as its room allows, from 15 to 30 px: the band of an open part, the top half of a closed
      // tile, or the band a held title keeps. At 15 px it keeps the layout module's lines and baseline.
      var box = screenBox(own ? record.ownBox : record.box), shut = !own && !isOpen(record, box);
      var room = shut && !slot.overlay ? box.h / 2 : slot.band, meta = false;
      // A box running off the left of the stage keeps its title on screen, inside the box.
      var x = slot.x, width = slot.w;
      if (slot.x < 12 && slot.x + slot.w - 12 >= 80) { x = 12; width = slot.x + slot.w - 12; }
      // Display › Sources: the share of the part's results that come from other projects closes the title's first line,
      // in room taken from the title's width.
      var external = display.sources && !own && width >= SOURCES_MIN ? sourceCounts(record.summary) : null;
      if (external) width -= SOURCES_W;
      function perLine(size) { return Math.max(4, Math.floor(width / (L.constants.TITLE_EM * size / 15))); }
      function stepOf(size) { return size === 15 ? L.constants.LINE : Math.round(size * 1.2); }
      // The last line's descenders stay inside the room, clear of the parts below an open band.
      function mostOf(size) { return size === 15 ? slot.lines : Math.max(1, Math.floor((room - (meta ? 22 : Math.ceil(size / 4))) / stepOf(size))); }
      function fits(size) {
        var n = perLine(size);
        return title.split(/[ \t\n]+/).every(function (word) { return word.length <= n; }) && wrap(title, n, 99).length <= mostOf(size);
      }
      // As large as the room allows, then smaller until the whole title fits; at 15 px a long one is clipped.
      var size = slot.overlay && !slot.held ? 15 : Math.round(clamp(Math.min(room * 0.4, width / 7), 15, 30));
      while (size > 15 && !fits(size)) size--;
      var step = stepOf(size), most = mostOf(size);
      var lines = most > 1 ? wrap(title, perLine(size), most) : [clip(title, perLine(size))];
      var y = air(slot.y, size, size === 15 ? slot.baseline : slot.y + Math.round(size * 1.2));
      if (tex) mathTitle("lt:" + slot.id, record.summary.title, "pm-title" + (shut ? " pm-halo" : "") + cls, x, y, width, size, step, lines.length);
      else lines.forEach(function (line, index) {
        setText(keep(labelLayer, "lt:" + slot.id + ":" + index, "text", {x: x, y: y + index * step,
          class: "pm-title" + (shut ? " pm-halo" : "") + cls, style: size === 15 ? "" : "font-size:" + size + "px"}), line);
      });
      if (external) setText(keep(labelLayer, "lsp:" + slot.id, "text", {x: x + width + SOURCES_W - 4, y: y - size * 0.35,
        "text-anchor": "end", "dominant-baseline": "central", class: "pm-sources-share" + (shut ? " pm-halo" : "") + cls}),
        percentage(external.reduce(function (a, b) { return a + b; }, 0), record.summary.results) + "%");
    });
  }
  // A quarter more room between a box's top and its title's cap height than the layout leaves.
  function air(top, size, baseline) { return baseline + 0.25 * Math.max(0, baseline - top - 0.72 * size); }
  // Zoomed into a gap, the stage would be blank under the pinned title: say where the reader is and how to get out.
  function explainEmpty(drawn) {
    var record = viewPart(), text = state.error || "";
    if (!state.error && record && record.id !== ROOT && record.data && !state.selected) {
      var inside = record.kids.some(function (id) { return drawn.has(id); }) || drawn.has(record.id + "#results");
      if (!inside && (record.kids.length || record.results.length)) text = "You are between the parts of " + plain(record.summary.title) + ". Zoom out.";
    }
    if (hint.textContent !== text) hint.textContent = text;
    hint.classList.toggle("pm-hint-strong", Boolean(text));
    hint.hidden = !text;
  }
  // Once the part the view is in has its header band scrolled off, its title stays pinned to the top of the stage.
  function pinned() {
    var record = viewPart();
    if (!record || record.id === ROOT || !record.box) return null;
    var b = screenBox(record.box), band = (record.box.band || L.constants.BAND) * (record.box.unit || 1) * camera.k;
    // The title line sits at the top of the band, however tall the band has grown: pin once that line is off the stage.
    return b.y + Math.min(30, band / 2 + 6) >= 12 || b.y + b.h < 60 ? null : record;
  }
  // A list entry's title: its formulas for the site's MathJax where that runs, else plain text. The list typesets them.
  function titled(node, text) {
    if (!hasMath(text)) { node.textContent = plain(text); return node; }
    return withMath(node, text);
  }
  function drawPin(record) {
    pin.hidden = !record;
    if (!record) return;
    if (pin.dataset.part !== record.id) {
      pin.dataset.part = record.id;
      pin.replaceChildren(titled(el("strong"), record.summary.title));
      if (hasMath(record.summary.title)) typesetHidden(pin);
    }
  }

  // ---------------------------------------------------------------- selection and relationships
  // Informal links ride beside the counted ones: listed in the panel, never weighed or highlighted.
  function relationsOf(id) {
    var entry = model.results.get(id), owner = entry && part(entry.home);
    var uses = [], usedBy = [], informalUses = [], informalUsedBy = [], outside = new Map();
    var rel = {uses: uses, usedBy: usedBy, informalUses: informalUses, informalUsedBy: informalUsedBy, outside: outside};
    if (!owner || !owner.data) return rel;
    (owner.data.outside || []).forEach(function (row) { outside.set(row[0], row); });
    (owner.data.result_edges || []).concat(owner.data.boundary_edges || []).forEach(function (edge) {
      if (edge[0] === id) uses.push({id: edge[1], weight: edge[2] + edge[3], statement: edge[2] > 0});
      else if (edge[1] === id) usedBy.push({id: edge[0], weight: edge[2] + edge[3], statement: edge[2] > 0});
    });
    (owner.data.informal_edges || []).forEach(function (edge) {
      if (edge[0] === id) informalUses.push({id: edge[1], informal: true});
      else if (edge[1] === id) informalUsedBy.push({id: edge[0], informal: true});
    });
    return rel;
  }
  // A selection keeps its relatives and every part they live in at full strength; the rest of the map dims.
  function relatedSets(id) {
    var rel = relationsOf(id), results = new Set([id]), parts = new Set();
    function addChain(chain) { chain.forEach(function (p) { parts.add(p); }); }
    var entry = model.results.get(id);
    if (entry) addChain(chainOf(entry.home));
    rel.uses.concat(rel.usedBy).forEach(function (item) {
      results.add(item.id);
      var other = model.results.get(item.id), outside = rel.outside.get(item.id);
      if (other) addChain(chainOf(other.home)); else if (outside) addChain(outside[2]);
    });
    return {results: results, parts: parts};
  }
  function select(id, options) {
    options = options || {};
    var leaving = viewState();
    if (id) state.picked = null;
    state.selected = id;
    state.related = id ? relatedSets(id) : null;
    if (options.history !== false) remember(options.replace, leaving);
    schedule();
  }

  // ---------------------------------------------------------------- arriving somewhere
  // Each navigation takes a number; one whose files arrive after a newer navigation began gives way to it.
  var navEpoch = 0;
  function navigation() { endPull(); state.error = null; state.opened = null; return ++navEpoch; }
  function ensureChain(chain) {
    return chain.reduce(function (promise, id, index) {
      return promise.then(function () {
        if (!part(id)) {
          var row = model.search && model.search.partById.get(id);
          if (!row) throw new Error("Unknown part " + id);
          register({id: id, title: row[1], results: 0, status: {}, parts: 0, api: [], api_total: 0, imports_total: 0, file: row[2]},
            index ? chain[index - 1] : ROOT);
        }
        return load(id);
      });
    }, Promise.resolve());
  }
  function partChainFromSearch(position) {
    var rows = model.search.data.parts, chain = [];
    for (var at = position; at >= 0; at = rows[at][3]) chain.unshift(rows[at][0]);
    return chain;
  }
  // Any part, loaded or not, with its chain loaded: search knows every part's chain. A part's own results are a part
  // once that part has loaded (ownPart).
  function ensurePart(id) {
    if (part(id)) return ensureChain(chainOf(id));
    if (/#results$/.test(id)) {
      return ensurePart(id.slice(0, -"#results".length)).then(function () { if (!part(id)) throw new Error("Unknown part " + id); });
    }
    return loadSearch().then(function () {
      var row = model.search.partById.get(id);
      if (!row) throw new Error("Unknown part " + id);
      return ensureChain(partChainFromSearch(model.search.data.parts.indexOf(row)));
    });
  }
  // A part the data does not know may have moved (moved.json): the map goes to where it is now.
  function goToPart(id, options) {
    return goToKnownPart(id, options).catch(function (error) {
      if (!/^Unknown part /.test(error && error.message)) throw error;
      return movedId(id).then(function (to) {
        if (!to) throw error;
        return goToKnownPart(to, Object.assign({}, options, {replace: true}));
      });
    });
  }
  function goToKnownPart(id, options) {
    // The opened part shown again keeps it opened, while its file loads too, and so does its own results' box.
    if (state.opened && state.opened === id + "#results") id = state.opened;
    var open = state.opened === id, epoch = navigation();
    if (open) state.opened = id;
    return ensurePart(id).then(function () { if (epoch === navEpoch) return flyToPart(id, Object.assign({}, options, {epoch: epoch, open: open || Boolean(options && options.open)})); });
  }
  // One click picks a part where it is: the reading pane and the map show what it builds on and what uses it. The
  // neighbours' parts load too, so the map can draw an arrow to each.
  function pick(id) {
    navigation(); leaveLocal();
    var leaving = viewState();
    state.picked = id;
    select(null, {history: false});
    remember(false, leaving);
    return loadNeighbours(id);
  }
  // A selected part's file, and the parts its links name, so the map can draw an arrow to each.
  function loadNeighbours(id) {
    return load(id).then(function () {
      schedule();
      var links = part(id) && part(id).data && part(id).data.links;
      if (!links) return;
      return Promise.all(links.uses.concat(links.used_by).map(function (row) {
        return part(row[0]) && part(row[0]).box ? null : ensurePart(row[0]).then(schedule, function () { /* no arrow to it */ });
      }));
    });
  }
  function unpick() { if (state.picked) { state.picked = null; schedule(); } }
  // Never so far out that the picked part is narrower than this on screen (px): far neighbours' arrows run off the stage.
  var PICKED_MIN_W = 100;
  function flyToNeighbourhood(record, parent) {
    var area = parent && parent.id !== ROOT ? L.contentOf(parent.box) : part(ROOT).box, links = record.data && record.data.links;
    var x0 = area.x, y0 = area.y, x1 = area.x + area.w, y1 = area.y + area.h;
    (links ? links.uses.concat(links.used_by) : []).forEach(function (row) {
      var box = part(row[0]) && part(row[0]).box;
      if (!box) return;
      x0 = Math.min(x0, box.x); y0 = Math.min(y0, box.y); x1 = Math.max(x1, box.x + box.w); y1 = Math.max(y1, box.y + box.h);
    });
    var wide = {x: x0, y: y0, w: x1 - x0, h: y1 - y0}, k = Math.max(fitK(wide, 0.92), Math.min(fitK(area), PICKED_MIN_W / record.box.w));
    // Close enough that every part around it opens, so the picked part has a tile of its own for its arrows: a hair past
    // the zoom where each opens, so that rounding, in the flight too, cannot leave one closed.
    chainOf(record.parent).forEach(function (id) {
      var around = part(id);
      if (!around.kidW) return;
      k = Math.max(k, (1 + 1e-9) * Math.max(KID_LABEL_W / around.kidW, OPEN_W / around.box.w, OPEN_H / around.box.h));
    });
    // Aim at the middle of the neighbourhood, moved only as far as keeps the picked part on the stage.
    var r = visible(), at = centerOf(wide), b = record.box, halfW = r.w / 2 / k, halfH = r.h / 2 / k, margin = 40 / k;
    flyTo(framed({x: clamp(at[0], b.x + b.w + margin - halfW, b.x - margin + halfW), y: clamp(at[1], b.y + b.h + margin - halfH, b.y - margin + halfH), k: k}, r));
  }
  // Back from a part opened this way returns to the reading pane as it was, though the pane changes before the part loads.
  function leaveFor(id) {
    var leaving = viewState();
    select(null, {history: false});
    return flyToPart(id, {leaving: leaving, open: true});
  }
  function flyToPart(id, options) {
    options = options || {};
    var epoch = options.epoch || navigation();
    if (state.picked) state.picked = null;
    // Opened from the start, so the part shown again while its file loads stays opened (goToPart).
    if (options.open) state.opened = id;
    return ensureChain(chainOf(id)).then(function () {
      if (epoch !== navEpoch) return;
      var record = part(id);
      leaveLocal();
      state.focusPart = id;
      state.opened = options.open ? id : null;
      if (options.open) openedAt = opening(record);
      if (options.history !== false) remember(options.replace, options.leaving);
      flyToContent(record);
      if (options.open && id !== ROOT && !/#results$/.test(id)) loadNeighbours(id).catch(function () { /* no arrows */ });
    });
  }
  function arrive(resultId, chain, options) {
    options = options || {};
    var epoch = options.epoch || navigation();
    return ensureChain(chain).then(function () {
      if (epoch !== navEpoch) return;
      var homeId = chain[chain.length - 1], record = part(homeId), entry = model.results.get(resultId);
      if (!entry || !entry.box) throw new Error("Result not found in its part: " + resultId);
      leaveLocal();
      state.focusPart = homeId;
      var leaving = viewState();
      select(resultId, {history: false});
      if (options.history !== false) remember(options.replace, leaving);
      if (entry.box.w > 0 && entry.box.h > 0) flyTo(cardCamera(entry, record)); else flyToContent(record);
      live.textContent = "Showing " + plain(entry.row.title);
    });
  }
  // Close enough that the result's card carries its title, with as much of its part around it as fits. The card sits in
  // the upper third, under the pinned title, so its part's band scrolls off and more of its neighbours show below it. A
  // card the layout left without area gets its part's view instead of an endless zoom.
  function cardCamera(entry, home) {
    var r = visible(), at = centerOf(entry.box), k = Math.max(fitK(L.contentOf(home.box)), (CARD_TEXT_W * 1.9) / entry.box.w);
    return framed({x: at[0], y: at[1] + r.h * 0.2 / k, k: k}, r);
  }
  // A result the map has not loaded yet (from a list in the reading pane): find its path through search.
  function arriveById(resultId, options) {
    var entry = model.results.get(resultId), epoch = navigation();
    options = Object.assign({}, options, {epoch: epoch});
    if (entry) return arrive(resultId, chainOf(entry.home), options);
    return loadSearch().then(function () {
      if (epoch !== navEpoch) return;
      var hit = model.search.byId.get(resultId);
      if (hit) return arrive(resultId, partChainFromSearch(hit[2]), options);
      return movedId(resultId).then(function (to) {
        if (!to || epoch !== navEpoch || !model.search.byId.has(to)) throw new Error("Unknown result " + resultId);
        return arriveById(to, Object.assign({}, options, {replace: true}));
      });
    });
  }
  // The id an old id now has, when the roadmap moved it (moved.json), or null.
  function movedId(id) {
    return fetchJSON("moved.json").then(function (moved) { return movedTo(moved, id); }, function () { return null; });
  }

  // ---------------------------------------------------------------- a result's local graph
  // Every result's uses, by search.json's rows, read when a local graph first opens.
  function loadGraph() {
    if (!model.graphLoading) {
      model.graphLoading = fetchJSON("relations.json").then(function (data) { model.graph = LG.graph(data); return model.graph; },
        function (error) { model.graphLoading = null; throw error; });
    }
    return model.graphLoading;
  }
  // The one way into a result's local graph, so another control could open it instead: a click on a result's card
  // opens it at level 1 (activate), and a click on a card inside it moves the focus there at the same level. The
  // result is selected as a click selects it, so the reading pane shows it.
  function openLocal(id, level, options) {
    options = options || {};
    // The opened part outlasts the navigation, so a second card pressed while the first one's graph loads keeps it too.
    var opened = state.opened, epoch = navigation(), leaving = viewState();
    state.opened = opened;
    // stage: the shape the world was packed for then.
    var before = options.before || (state.local ? state.local.before : {camera: settled(), selected: state.selected,
      focusPart: state.focusPart, view: viewPart() ? viewPart().id : null, picked: state.picked, opened: opened,
      openedAt: openedAt && openedAt.id === opened ? openedAt : null, stage: {w: stageSize.w, h: stageSize.h}});
    return Promise.all([loadSearch(), loadGraph()]).then(function () {
      if (epoch !== navEpoch) return;
      // The two files go by row, so a pair from two builds, as when the site was deployed between the two downloads,
      // opens no graph, and the click selects the result instead.
      if (!model.graph.digest || model.graph.digest !== model.search.data.rows_sha256 || model.graph.n !== model.search.rows.length) {
        throw new Error("relations.json and search.json are from different builds");
      }
      var row = model.search.rowOf.get(id);
      if (row === undefined) throw new Error("Unknown result " + id);
      var chain = partChainFromSearch(model.search.rows[row][2]);
      return ensureChain(chain).then(function () {
        if (epoch !== navEpoch) return;
        var levels = LG.levels(model.graph, row), view = levels.views[levelShown(levels, level) - 1], fromPanel = false;
        carry(function () {
          state.local = {id: id, level: level, levels: levels, view: view, layout: localLayout(view), before: before};
          state.focusPart = chain[chain.length - 1];
          select(id, {history: false});
          // The map's dimming of what the selection does not touch has nothing to say here.
          state.related = null;
          if (options.history !== false) remember(options.replace, leaving);
          fromPanel = localPanel.contains(document.activeElement);
          showLocalPanel();
          jumpTo(options.camera || localCamera());
        });
        // A chip pressed from the keyboard went with the panel it was in: focus goes to the new focus's card.
        if (fromPanel && !localPanel.contains(document.activeElement)) focusCard(id);
        live.textContent = localWords();
      });
    });
  }
  // The level chosen carries over from result to result. Where it draws nothing more than the level below it, the
  // highest level under it that adds something is drawn, and pressed.
  function levelShown(levels, level) {
    while (!levels.adds[level - 1]) level--;
    return level;
  }
  function setLevel(level) {
    var local = state.local;
    if (!local || local.level === level) return;
    // Pressing the level drawn in place of the chosen one makes it the choice, and the graph stays as it is.
    if (local.view.level === level) {
      state.local = Object.assign({}, local, {level: level});
      remember(true);
      return;
    }
    navigation();
    var view = local.levels.views[level - 1];
    carry(function () {
      state.local = Object.assign({}, local, {level: level, view: view, layout: localLayout(view)});
      remember(true);
      showLocalPanel();
      jumpTo(localCamera());
    });
    live.textContent = localWords();
  }
  // Escape: the map as it was before the local graph opened, with its camera and selection, the cards flying home.
  // Where the world was packed again for a turned stage since, that camera looks at something else: the map goes to the
  // selection, the pick or the part the view was in instead. Focus in the panel, or on a card the map does not draw,
  // goes to the selection's card or the map.
  function closeLocal(options) {
    options = options || {};
    var before = state.local.before, leaving = viewState(), active = document.activeElement;
    var refocus = localPanel.contains(active) || resultLayer.contains(active);
    var home = !before.stage || before.stage.w === stageSize.w && before.stage.h === stageSize.h;
    var selected = "selected" in options ? options.selected : before.selected;
    navigation();
    var change = function () {
      leaveLocal();
      state.focusPart = before.focusPart || null;
      state.picked = before.picked && part(before.picked) ? before.picked : null;
      state.opened = before.opened && part(before.opened) ? before.opened : null;
      if (state.opened) openedAt = home ? before.openedAt || null : opening(part(state.opened));
      selected = selected && model.results.has(selected) ? selected : null;
      select(selected, {history: false, focus: false});
      if (options.history !== false) remember(false, leaving);
      var entry = selected && model.results.get(selected), picked = state.picked && part(state.picked), at = part(state.focusPart || before.view);
      if (home) jumpTo(before.camera);
      else if (entry && entry.box && entry.box.w > 0 && part(entry.home)) jumpTo(cardCamera(entry, part(entry.home)));
      else if (picked) flyToNeighbourhood(picked, part(picked.parent));
      else if (at && at.id !== ROOT) flyToContent(at);
      else fitProject(true);
    };
    if (home) carry(change); else change();
    if (refocus) focusCard(selected);
  }
  function focusCard(id) {
    var node = id && keyed.get("result:" + id);
    (node && node.isConnected ? node : canvas).focus({preventScroll: true});
  }
  // Going anywhere else on the map closes the local graph, with the camera back where the map was, so the map never
  // draws at the graph's camera and a flight starts from the map.
  function leaveLocal() {
    if (!state.local) return;
    // The graph's history entry keeps the graph's camera, which remember() leaves there, so Back draws it as it was.
    var entry = history.state;
    if (entry && entry.pm && entry.local && entry.local.id === state.local.id) {
      try { history.replaceState(Object.assign({}, entry, {camera: settled()}), ""); } catch (_e) { /* ignore */ }
    }
    camera = Object.assign({}, state.local.before.camera);
    state.local = null; localPanel.hidden = true;
  }
  // The camera at once, as flyTo leaves it when motion is reduced; around a local graph, carry moves the cards instead.
  function jumpTo(target) {
    if (flight) { cancelAnimationFrame(flight.frame); flight = null; }
    clearTimeout(cameraTimer);
    try { if (history.state && history.state.pm) history.replaceState(Object.assign({}, history.state, {camera: target}), ""); } catch (_e) { /* ignore */ }
    camera = {x: target.x, y: target.y, k: target.k};
    render(); rememberCamera();
  }
  // Opening a local graph, moving it, changing its level and closing it carry the result cards across the stage. A
  // card drawn before and after flies from where it was to where it lands. A card new to a local graph grows out of the
  // part that held it on the map, or out of the focus, and one leaving for the map shrinks into its part where the map
  // draws that. The rest of the old frame fades out as the new one fades in. With reduced motion the stage changes at
  // once, and a press, a wheel or a key on the stage, or going anywhere else, ends the move where it would have ended.
  var PULL_MS = 480, pull = null, layers = [partLayer, miniLayer, resultLayer, cardRouteLayer, linkLayer, backdropLayer, labelLayer];
  function carry(change) {
    endPull();
    if (reduceMotion) { change(); return; }
    var from = drawnBoxes();
    pull = {collect: true, arriving: new Set(), ghosts: new Map(), cards: [], frame: 0};
    try { change(); } catch (error) { pull.collect = false; endPull(); throw error; }
    pull.collect = false;
    var to = drawnBoxes(), origin = state.local && from.cards.get(state.local.id);
    to.cards.forEach(function (box, id) {
      var start = from.cards.get(id) || state.local && dot(tileOf(id, from.parts) || origin);
      if (start) { fly(start, box, box); pull.arriving.add(id); }
    });
    var gone = new Set();
    from.cards.forEach(function (box, id) {
      var tile = !to.cards.has(id) && tileOf(id, to.parts);
      if (tile) { gone.add(id); fly(box, dot(tile), box); }
    });
    // The frame left keeps no copy of a card flying into its part, nor of its text.
    if (gone.size) pull.ghosts.forEach(function (node, key) {
      var kind = key.slice(0, key.indexOf(":")), rest = key.slice(kind.length + 1);
      var id = kind === "ct" ? rest.slice(0, rest.lastIndexOf(":")) : kind === "result" || kind === "cm" ? rest : null;
      if (id !== null && gone.has(id)) node.style.visibility = "hidden";
    });
    if (!pull.cards.length && !ghostLayer.firstChild && !mathGhost.firstChild) { endPull(); return; }
    pull.began = performance.now(); pull.stage = {w: size.w, h: size.h};
    render();
    stepPull();
  }
  // A plain card, of the class and corners of `card`, flying from `start` to `end` above the stage.
  function fly(start, end, card) {
    var node = flyLayer.appendChild(svg("g", {class: card.cls.replace(" pm-arriving", "")}));
    pull.cards.push({shape: node.appendChild(svg("rect", {rx: card.rx})), start: start, end: end});
  }
  function stepPull() {
    if (!pull) return;
    // A stage that changed shape under a move has moved its cards' places: they land at once.
    if (size.w !== pull.stage.w || size.h !== pull.stage.h) { endPull(); return; }
    var t = Math.min(1, (performance.now() - pull.began) / PULL_MS), e = t < 0.5 ? 4 * t * t * t : 1 - Math.pow(2 - 2 * t, 3) / 2;
    pull.cards.forEach(function (card) {
      var a = card.start, b = card.end;
      placeRect(card.shape, {x: a.x + (b.x - a.x) * e, y: a.y + (b.y - a.y) * e, w: a.w + (b.w - a.w) * e, h: a.h + (b.h - a.h) * e});
    });
    ghostLayer.style.opacity = mathGhost.style.opacity = String(1 - e);
    layers.concat(mathLayer).forEach(function (layer) { layer.style.opacity = String(e); });
    if (t < 1) pull.frame = nextFrame(stepPull); else endPull();
  }
  // A move still being set up runs on.
  function endPull() {
    if (!pull || pull.collect) return;
    var landed = pull.arriving.size > 0;
    cancelAnimationFrame(pull.frame);
    pull = null;
    ghostLayer.textContent = flyLayer.textContent = mathGhost.textContent = "";
    ghostLayer.style.opacity = mathGhost.style.opacity = "";
    layers.concat(mathLayer).forEach(function (layer) { layer.style.opacity = ""; });
    if (landed) render();
  }
  ["pointerdown", "wheel", "keydown"].forEach(function (type) { stage.addEventListener(type, endPull, true); });
  // Every result card and part the frame drew, by id: its box on the stage, its class and its corner radius. A part
  // shown only as a faint tile inside a closed one counts, where it has no box of its own.
  function drawnBoxes() {
    var cards = new Map(), parts = new Map(), minis = new Map();
    keyed.forEach(function (node, key) {
      var kind = key.slice(0, key.indexOf(":")), shape = kind === "mini" ? node : node.firstChild;
      if (!shape || shape.tagName !== "rect") return;
      var box = {x: +shape.getAttribute("x"), y: +shape.getAttribute("y"), w: +shape.getAttribute("width"),
        h: +shape.getAttribute("height"), cls: node.getAttribute("class"), rx: shape.getAttribute("rx")};
      var id = key.slice(kind.length + 1);
      if (kind === "result") cards.set(id, box); else if (kind === "part") parts.set(id, box); else if (kind === "mini") minis.set(id, box);
    });
    minis.forEach(function (box, id) { if (!parts.has(id)) parts.set(id, box); });
    return {cards: cards, parts: parts};
  }
  // The deepest part holding result `id` that a frame drew, from search.json, which knows every part's chain.
  function tileOf(id, parts) {
    var row = model.search && model.search.rowOf.get(id);
    if (row === undefined) return null;
    var chain = partChainFromSearch(model.search.rows[row][2]);
    for (var i = chain.length - 1; i >= 0; i--) if (parts.has(chain[i])) return parts.get(chain[i]);
    return null;
  }
  function dot(box) { return box ? {x: box.x + box.w / 2 - 1, y: box.y + box.h / 2 - 1, w: 2, h: 2} : null; }
  // The whole graph fitted to the stage, or, where its cards would be too small to carry titles, as close as carries
  // them. There the focus, its direct uses and what it feeds into stay on the stage where they fit, and of the views
  // that keep them, the one that shows the most cards whole, the furthest right of equals, is centred on its cards.
  function localCamera() { return framed(localFrame()); }
  function localFrame() {
    var layout = state.local.layout, b = layout.bounds, k = Math.min(1.25, fitK(b, 0.94)), at = centerOf(b);
    var least = CARD_TEXT_W / LG.constants.CARD_W, v = state.local.view, focus = layout.boxes[v.focus];
    if (k >= least) return {x: at[0], y: at[1], k: k};
    var w = visible().w / least, pad = 20 / least, boxes = Object.keys(layout.boxes).map(function (row) { return layout.boxes[row]; });
    var span = function (list) {
      return [Math.min.apply(null, list.map(function (box) { return box.x; })) - pad,
        Math.max.apply(null, list.map(function (box) { return box.x + box.w; })) + pad];
    };
    var near = span([v.focus].concat(v.feeds, v.nodes.filter(function (node) { return node.depth === 1; }).map(function (node) {
      return node.row; })).map(function (row) { return layout.boxes[row]; }));
    if (near[1] - near[0] > w) near = span([focus]);
    // Each view tried puts a card's edge at an edge of the stage, as far as the cards kept allow.
    var best = {shown: [focus], left: -Infinity};
    if (near[1] - w <= near[0]) boxes.forEach(function (box) {
      [box.x - pad, box.x + box.w + pad - w].forEach(function (left) {
        left = clamp(left, near[1] - w, near[0]);
        var shown = boxes.filter(function (other) { return other.x >= left && other.x + other.w <= left + w; });
        if (shown.length > best.shown.length || shown.length === best.shown.length && left > best.left) best = {shown: shown, left: left};
      });
    });
    var x = span(best.shown);
    return {x: (x[0] + x[1]) / 2, y: focus.y + focus.h / 2, k: least};
  }
  var LEVELS = {1: "Two steps back, and everything it uses directly", 2: "Three steps back, and two forward",
    3: "Everything it builds on, the nearest " + (LG ? LG.constants.CAP : "") + " at most, and three steps forward"};
  function localTitle(row) { return model.search.rows[row][0]; }
  // Arrowheads into one card keep this far apart, centre to centre, in pixels.
  var ARROW_GAP = 12;
  // At the smallest zoom that shows titles, the focus card holds its whole title and status line, with a line to spare
  // for a formula, whose typeset width its plain text only estimates, and the links at each side have their ends
  // ARROW_GAP apart.
  function localLayout(view) {
    var k = CARD_TEXT_W / LG.constants.CARD_W, into = 0, gap = ARROW_GAP / k, title = localTitle(view.focus);
    view.edges.concat(view.via).forEach(function (edge) { if (edge[0] === view.focus) into++; });
    var lines = wholeTitle(title, LG.constants.FOCUS_W * k).length + (hasMath(title) ? 1 : 0);
    var focusH = Math.max(cardTextHeight(lines, true) / k, L.sideFor(into, gap), L.sideFor(view.feeds.length, gap));
    var layout = LG.layout(view, focusH), routes = [];
    layout.leftOut = leftOut(view);
    view.edges.forEach(function (edge) { routes.push({key: localKey(layout, edge), from: String(edge[1]), to: String(edge[0]), rest: edge[0] === view.focus || edge[1] === view.focus}); });
    view.via.forEach(function (edge) { routes.push({key: "lv:" + edge[0] + ">" + edge[1], from: String(edge[1]), to: String(edge[0])}); });
    layout.routes = new Map(L.routeColumns(routes, layout.boxes).map(function (route) { return [route.key, route]; }));
    return layout;
  }
  // The focus's links that the map of its part leaves out, since other links there imply them, as "user>used" rows.
  // The local graph draws them faint under "li:" keys, so the focus's "lr:" links in its part are ones the map draws.
  function leftOut(view) {
    var out = new Set(), rows = model.search.rows, entry = model.results.get(rows[view.focus][3]);
    var record = entry && part(entry.home), implied = record && record.view ? record.view.impliedLinks : [];
    if (!implied.length) return out;
    var pairs = new Set(implied.map(function (edge) { return edge[0] + "\n" + edge[1]; }));
    view.edges.forEach(function (edge) {
      if ((edge[0] === view.focus || edge[1] === view.focus) && pairs.has(rows[edge[0]][3] + "\n" + rows[edge[1]][3])) out.add(edge[0] + ">" + edge[1]);
    });
    return out;
  }
  function localKey(layout, edge) { return (layout.leftOut.has(edge[0] + ">" + edge[1]) ? "li:" : "lr:") + edge[0] + ">" + edge[1]; }
  var LEFT_OUT = "; other links imply it, so the map leaves it out";
  // The level is named only where the panel offers levels.
  function localWords() {
    var v = state.local.view, adds = state.local.levels.adds;
    return "Local graph of " + plain(localTitle(v.focus)) + (adds[1] || adds[2] ? ", level " + v.level : "") + ". " + countWords(v);
  }
  // The chips count as shown: the panel lists them.
  function countWords(v) {
    return v.total ? "Showing " + num(v.nodes.length + v.chips.length) + " of " + num(v.total) + (v.total === 1 ? " result" : " results") +
      " it builds on" : "It builds on no other result.";
  }
  // The panel on the stage: the focus, the level stepper, how much is shown, the hubs drawn as chips (the most used
  // first), and the way back to the map.
  var CHIPS = 12;
  // The second press of a double-click lands on the panel the first one drew: it does nothing.
  localPanel.addEventListener("click", function (event) { if (event.detail > 1) event.stopPropagation(); }, true);
  function showLocalPanel() {
    var v = state.local.view, focused = localPanel.contains(document.activeElement) ? document.activeElement.dataset.level : null;
    var previous = localPanel.querySelector(".pm-local-details");
    var expanded = Boolean(previous) && previous.getAttribute("aria-expanded") === "true";
    localPanel.hidden = false;
    localPanel.setAttribute("aria-label", "What " + plain(localTitle(v.focus)) + " builds on");
    var heading = el("p", "pm-local-title");
    heading.append(el("span", "pm-kicker", "Builds on"), titled(el("strong"), localTitle(v.focus)));
    // A level that draws nothing more than the one below it is shown but cannot be chosen. Where no level adds
    // anything, as for a result that builds on nothing, there are no levels, and the count says why.
    var adds = state.local.levels.adds;
    var close = el("button", "pm-local-close", "\u2190 Map");
    close.type = "button"; close.title = "Back to the map (Escape)";
    close.setAttribute("aria-label", "Back to the map");
    close.addEventListener("click", function () { if (state.local) closeLocal(); });
    var tools = el("div", "pm-local-tools"); tools.append(close);
    if (adds[1] || adds[2]) {
      var levels = el("div", "pm-local-levels");
      levels.append(el("span", "", "Level"));
      [1, 2, 3].forEach(function (level) {
        var button = el("button", "", String(level));
        button.type = "button"; button.dataset.level = level;
        button.title = adds[level - 1] ? LEVELS[level] : "Shows nothing more than level " + (level - 1);
        button.setAttribute("aria-pressed", String(level === v.level));
        button.setAttribute("aria-label", "Level " + level + ": " + button.title);
        if (adds[level - 1]) button.addEventListener("click", function () { setLevel(level); });
        else button.setAttribute("aria-disabled", "true");
        levels.append(button);
      });
      tools.append(levels);
    }
    // Shown of all it builds on, in full on hover; a result that builds on nothing says so in words.
    var count = el("span", "pm-local-count", v.total ? num(v.nodes.length + v.chips.length) + " / " + num(v.total) : countWords(v));
    count.title = countWords(v);
    tools.append(count);
    // The title and the hubs it lists come on request, so the toolbar alone stands over the graph. A button, not a
    // <details>: in the book, Material draws a <details> as a note box.
    var details = el("button", "pm-local-details", "Details");
    details.type = "button"; details.setAttribute("aria-expanded", String(expanded));
    var extra = el("div", "pm-local-extra"); extra.hidden = !expanded;
    extra.append(heading);
    details.addEventListener("click", function () {
      extra.hidden = !extra.hidden;
      details.setAttribute("aria-expanded", String(!extra.hidden));
    });
    tools.append(details);
    var parts = [tools, extra];
    if (v.chips.length) {
      var chips = el("p", "pm-local-chips");
      chips.append(el("span", "", "Widely used, not drawn:"));
      var chip = function (row) {
        var button = el("button", "pm-hub"); button.type = "button";
        button.title = "Used by " + num(model.graph.indegree[row]) + " results";
        button.append(titled(el("span"), localTitle(row)));
        button.addEventListener("click", function () { openLocal(model.search.rows[row][3], state.local ? state.local.level : 1).catch(report); });
        return button;
      };
      chips.append.apply(chips, v.chips.slice(0, CHIPS).map(chip));
      // The rest on request, so every hub stays reachable; the row scrolls.
      if (v.chips.length > CHIPS) {
        var more = el("button", "pm-chips-more", "+" + num(v.chips.length - CHIPS) + " more"); more.type = "button";
        more.addEventListener("click", function () {
          var rest = v.chips.slice(CHIPS).map(chip);
          more.replaceWith.apply(more, rest);
          typesetHidden(chips);
          rest[0].focus();
        });
        chips.append(more);
      }
      extra.append(chips);
    }
    localPanel.replaceChildren.apply(localPanel, parts);
    typesetHidden(localPanel);
    var again = focused && localPanel.querySelector('[data-level="' + focused + '"]');
    if (again) again.focus();
  }
  // Drawn instead of the map while open: the focus, what it builds on to its left in columns by depth, and what it
  // feeds into to its right in a column for each step forward, as cards in the map's status colours. Arrows run from
  // what is used to what uses it, and a dotted "via n" edge stands for n results between that are not drawn. A link of
  // the focus that the map of its part leaves out, since other links imply it, is faint.
  var NO_STUBS = {stubs: {}};
  function drawLocal() {
    var local = state.local, v = local.view, text = LG.constants.CARD_W * camera.k >= CARD_TEXT_W, g = model.graph;
    var ahead = [].concat.apply([], v.ahead.map(function (column) { return column.rows; }));
    [v.focus].concat(v.nodes.map(function (node) { return node.row; }), v.feeds, ahead).forEach(function (row) {
      var search = model.search.rows[row];
      drawCard({row: {id: search[3], title: search[0], status: g.statuses[g.status[row]], caption: g.captions && g.captions[g.caption[row]]},
        box: local.layout.boxes[row]}, NO_STUBS, text, row === v.focus);
    });
    v.edges.forEach(function (edge) {
      var on = edge[0] === v.focus || edge[1] === v.focus, implied = local.layout.leftOut.has(edge[0] + ">" + edge[1]);
      localLink(localKey(local.layout, edge), edge, "pm-route pm-card-route" + (edge[2] ? " pm-proof" : "") + (on ? " pm-involved" : " pm-background-route") + (implied ? " pm-implied" : ""), on,
        plain(localTitle(edge[0])) + " uses " + plain(localTitle(edge[1])) + (edge[2] ? " in its proof" : "") + (implied ? LEFT_OUT : ""));
    });
    v.via.forEach(function (edge) {
      var off = edge[0] !== v.focus && edge[1] !== v.focus;
      var mid = localLink("lv:" + edge[0] + ">" + edge[1], edge, "pm-route pm-via" + (off ? " pm-background-route" : ""), false,
        plain(localTitle(edge[0])) + " uses " +
        plain(localTitle(edge[1])) + " through " + num(edge[2]) + (edge[2] === 1 ? " result" : " results") + " not drawn");
      if (mid) setText(keep(labelLayer, "lvt:" + edge[0] + ">" + edge[1], "text", {x: mid[0], y: mid[1] - 5, class: "pm-via-label"}), "via " + num(edge[2]));
    });
    local.layout.more.forEach(function (more, index) {
      var at = toScreen(more.x, more.y);
      setText(keep(labelLayer, "lmore:" + index, "text", {x: cx(at[0] + 10), y: cy(at[1]), class: "pm-card-meta"}), "+" + num(more.n) + " more");
    });
    drawPin(null);
    // The stage's hint says only what went wrong here.
    if (state.error && hint.textContent !== state.error) hint.textContent = state.error;
    hint.classList.toggle("pm-hint-strong", Boolean(state.error));
    hint.hidden = !state.error;
  }
  // Routes stay in gaps between cards; a "via" label uses the route's midpoint.
  function localLink(key, edge, cls, on, words) {
    var route = state.local.layout.routes.get(key);
    if (!route || !routeVisible(route.points)) return null;
    var path = keep(cardRouteLayer, key, "path", {
      d: routePath(route.points, route.radius),
      "data-from": model.search.rows[edge[1]][3], "data-to": model.search.rows[edge[0]][3],
      class: cls, "stroke-width": on ? 2 : 1.25, "marker-end": arrow(on)});
    setText(path.firstChild || path.appendChild(svg("title")), words);
    var lengths = [], total = 0, points = route.points;
    for (var i = 2; i < points.length; i += 2) { var length = Math.hypot(points[i] - points[i - 2], points[i + 1] - points[i - 1]); lengths.push(length); total += length; }
    var remaining = total / 2;
    for (i = 0; i < lengths.length; i++) {
      if (remaining <= lengths[i]) {
        var t = lengths[i] ? remaining / lengths[i] : 0, at = toScreen(points[2 * i] + t * (points[2 * i + 2] - points[2 * i]), points[2 * i + 1] + t * (points[2 * i + 3] - points[2 * i + 1]));
        return [cx(at[0]), cy(at[1])];
      }
      remaining -= lengths[i];
    }
    return null;
  }

  // ---------------------------------------------------------------- search
  function loadSearch() {
    if (model.search) return Promise.resolve(model.search);
    if (!model.searchLoading) {
      model.searchLoading = Promise.all([fetchJSON("search.json"), fetchJSON("uses.json").catch(function () { return null; })]).then(function (files) {
        var data = files[0], uses = files[1] && files[1].rows_sha256 === data.rows_sha256 ? files[1] : null;
        var partById = new Map(), byId = new Map(), rowOf = new Map();
        data.parts.forEach(function (row) { partById.set(row[0], row); });
        var rows = data.rows.map(function (row, index) {
          var id = typeof row[3] === "string" ? data.parts[row[2]][0] + "/" + row[3] : row[3][0];
          var entry = [row[0], row[1], row[2], id, String(row[0]).toLowerCase(), String(row[1]).toLowerCase()];
          byId.set(id, entry); rowOf.set(id, index);
          return entry;
        });
        // rowOf: each result's row, which relations.json is indexed by.
        model.search = {data: data, rows: rows, partById: partById, byId: byId, rowOf: rowOf,
          usedBy: uses ? uses.used_by : null, partResults: uses ? uses.part_results : null,
          statusOf: uses ? function (row) { return uses.statuses[uses.status[row]]; } : function () { return null; },
          partTitles: data.parts.map(function (row) { return String(plain(row[1])).toLowerCase(); })};
        // The word indexes the bar's search matches against, built with the first query.
        var titles = null, partTitles = null;
        model.search.titleIndex = function () { return titles || (titles = wordIndex(rows.map(function (row) { return row[0]; }))); };
        model.search.partIndex = function () { return partTitles || (partTitles = wordIndex(data.parts.map(function (row) { return plain(row[1]); }))); };
        return model.search;
      });
    }
    return model.searchLoading;
  }
  // The map's search, as the page's bar shows it: the top hits (at most 2 areas, 3 parts, then results), and how many
  // match in all. Titles match word by word, in any order, by prefix and with a typo or two (search/fuzzy.mjs); a Lean
  // name by its start or its last component. Exact words rank before prefixes, prefixes before typos, and then the most
  // used first. The parts and results that match stay bright on the map and the rest dims, until the search is cleared.
  function searchMap(text) {
    var query = String(text || "").trim();
    if (!query) { clearSearch(); return Promise.resolve(null); }
    return loadSearch().then(function (search) {
      var parts = [], areas = [], results = [], partRows = search.data.parts;
      var titleMatch = match(search.titleIndex(), query), partMatch = match(search.partIndex(), query);
      var marks = Array.from(new Set(Array.from(titleMatch.matched).concat(Array.from(partMatch.matched))));
      partMatch.rows.forEach(function (rank, index) {
        var row = partRows[index];
        var hit = {kind: /^region:/.test(row[0]) ? "area" : "part", id: row[0], rank: rank, index: index,
          total: partMatch.totals.get(index), weight: search.partResults ? search.partResults[index] : 0};
        (hit.kind === "area" ? areas : parts).push(hit);
      });
      titleMatch.rows.forEach(function (rank, i) {
        results.push({kind: "result", id: search.rows[i][3], rank: rank, total: titleMatch.totals.get(i), index: i, weight: search.usedBy ? search.usedBy[i] : 0});
      });
      var lower = query.toLowerCase();
      if (!/\s/.test(lower) && lower.length >= 2) {
        for (var i = 0; i < search.rows.length; i++) {
          var lean = search.rows[i][5];
          if (lean && !titleMatch.rows.has(i) && (lean.indexOf(lower) === 0 || lean.endsWith("." + lower))) {
            results.push({kind: "result", id: search.rows[i][3], rank: PREFIX, total: PREFIX, index: i, weight: search.usedBy ? search.usedBy[i] : 0});
          }
        }
      }
      // The weakest word's match first, then all the words' matches, then the most used (or the largest part).
      var order = function (a, b) { return a.rank - b.rank || a.total - b.total || b.weight - a.weight || a.id.length - b.id.length; };
      areas.sort(order); parts.sort(order); results.sort(order);
      var marked = {parts: new Set(), direct: new Set(), results: new Set()};
      areas.concat(parts).forEach(function (hit) {
        marked.direct.add(hit.id);
        partChainFromSearch(hit.index).forEach(function (id) { marked.parts.add(id); });
      });
      results.forEach(function (hit) {
        marked.results.add(hit.id);
        partChainFromSearch(search.rows[hit.index][2]).forEach(function (id) { marked.parts.add(id); });
      });
      state.matches = marked;
      schedule();
      var top = areas.slice(0, 2).concat(parts.slice(0, 3));
      top = top.concat(results.slice(0, 8 - top.length));
      return {query: text, total: areas.length + parts.length + results.length, hits: top.map(function (hit) {
        var chain = hit.kind === "result" ? partChainFromSearch(search.rows[hit.index][2]) : partChainFromSearch(hit.index).slice(0, -1);
        var row = hit.kind === "result" ? search.rows[hit.index] : partRows[hit.index];
        var known = hit.kind === "result" ? model.results.get(hit.id) : part(hit.id);
        return {kind: hit.kind, id: hit.id, title: plain(hit.kind === "result" ? row[0] : row[1]), marks: marks, close: hit.rank === FUZZY,
          path: chain.map(function (id) { var r = search.partById.get(id); return plain(r ? r[1] : id); }).join(" › "),
          stage: known ? (hit.kind === "result" ? group(known.row.status) : tileKind(known.summary.status)) :
            hit.kind === "result" && search.statusOf(hit.index) ? group(search.statusOf(hit.index)) : null,
          lean: hit.kind === "result" ? row[1] || null : null};
      })};
    });
  }
  function clearSearch() { if (state.matches) { state.matches = null; schedule(); } }
  // A card stays bright while it, or a part around it that the search names, matches.
  function matchesResult(entry) {
    if (state.matches.results.has(entry.row.id)) return true;
    return chainOf(entry.home).some(function (id) { return state.matches.direct.has(id); });
  }

  // Formulas go to the page's typesetter, which reads only the spans marked for it.
  function typeset(node) {
    return Promise.resolve(typesetter ? typesetter(node) : null);
  }
  // A title's markup: closed code spans and unambiguous inline formulas, which the typesetter sets; anything else stays
  // literal.
  var MARKUP = /\\([\\`$])|(?<![\\`])(`+)(?!`)([^\n]*?)(?<!`)\2(?!`)|(?<![\\$])\$(?![\s$])((?:\\.|[^\\$\n])+?)(?<!\s)\$(?![$\d])|(?<!\\)\\\(((?:\\[^)]|[^\\\n])+?)\\\)/g;
  function withMath(node, text) {
    text = String(text || "");
    var last = 0, match, parts = [];
    MARKUP.lastIndex = 0;
    while ((match = MARKUP.exec(text))) {
      // An unmatched backtick may own later dollars: keep the whole text literal instead of guessing where code ends.
      if (text.slice(last, match.index).indexOf("`") >= 0) { node.append(document.createTextNode(text)); return node; }
      if (match.index > last) parts.push(document.createTextNode(text.slice(last, match.index)));
      parts.push(match[1] !== undefined ? document.createTextNode(match[1]) : match[2] !== undefined ? el("code", "", match[3].trim()) :
        el("span", "arithmatex", "\\(" + (match[4] !== undefined ? match[4] : match[5]) + "\\)"));
      last = MARKUP.lastIndex;
    }
    if (text.slice(last).indexOf("`") >= 0) { node.append(document.createTextNode(text)); return node; }
    if (last < text.length) parts.push(document.createTextNode(text.slice(last)));
    parts.forEach(function (piece) { node.append(piece); });
    return node;
  }

  // ---------------------------------------------------------------- history
  // Where the camera is, or where it is going during a flight: history never records a pose halfway along one.
  function settled() { var at = flight ? flight.target : camera; return {x: at.x, y: at.y, k: at.k}; }
  function snapshot() {
    return {pm: 1, camera: settled(), selected: state.selected, focusPart: state.focusPart, picked: state.picked, opened: state.opened,
      chain: state.selected && model.results.get(state.selected) ? chainOf(model.results.get(state.selected).home) :
        state.focusPart && state.focusPart !== ROOT ? chainOf(state.focusPart) : [],
      local: state.local ? {id: state.local.id, level: state.local.level, before: state.local.before} : null};
  }
  // What Back restores besides the camera and the selection: nothing more, for now.
  function viewState() { return {}; }
  // `leaving` is the view state of the entry being left, when the reading pane has already changed under it.
  function remember(replace, leaving) {
    var snap = snapshot(), at = selId();
    var hash = at === ROOT ? location.pathname + location.search : (model.results.has(at) ? "#result=" : "#part=") + encodeURIComponent(at);
    // The current entry keeps its camera, so Back returns to exactly where the reader was. A local graph's entry just
    // left has the graph's already: the camera is the map's again.
    var left = history.state && history.state.local && !state.local;
    try { history.replaceState(Object.assign({}, history.state || {}, {pm: 1, camera: left ? history.state.camera : settled(), selected: history.state && history.state.selected, focusPart: history.state && history.state.focusPart, chain: history.state && history.state.chain}, leaving || viewState()), ""); } catch (_e) { /* ignore */ }
    // Going nowhere new (Whole project from the whole project, Escape with nothing chosen) is not a new entry.
    var current = history.state, same = current && current.pm && current.selected === snap.selected &&
      current.picked === snap.picked && current.opened === snap.opened && sameLocal(current.local, snap.local);
    if (replace || same) history.replaceState(Object.assign(snap, viewState()), "", hash); else history.pushState(snap, "", hash);
  }
  // The place the address names: #result=<id> or #part=<id>, or none for the whole project.
  function addressed() {
    var params = new URLSearchParams(location.hash.slice(1));
    return {result: params.get("result"), part: params.get("part")};
  }
  // An address the map did not write, as a link pasted or typed while the page is open, or an entry it never marked:
  // the map goes where it says, as it does on the page's first view.
  var ownPath = location.pathname;
  function followAddress() {
    var place = addressed();
    state.picked = null;
    if (location.pathname !== ownPath) return;
    if (place.result) { arriveById(place.result, {replace: true}).catch(report); return; }
    if (place.part) { goToPart(place.part, {replace: true, open: true}).catch(report); return; }
    select(null, {history: false}); state.focusPart = ROOT; fitProject(true); live.textContent = "The whole graph";
  }
  function sameLocal(a, b) { return a ? Boolean(b) && a.id === b.id && a.level === b.level : !b; }
  on(window, "popstate", function (event) {
    if (options.ownsPop && options.ownsPop()) return;
    var snap = event.state;
    clearTimeout(cameraTimer);  // a camera write still pending belongs to the entry just left
    if (snap && snap.pm && snap.local) {
      openLocal(snap.local.id, snap.local.level, {history: false, camera: snap.camera, before: snap.local.before}).catch(report);
      return;
    }
    var epoch = navigation();
    leaveLocal();
    if (!snap || !snap.pm) { followAddress(); return; }
    ensureChain(snap.chain || []).then(function () {
      if (epoch !== navEpoch) return;
      state.focusPart = snap.focusPart || null;
      state.picked = snap.picked && part(snap.picked) ? snap.picked : null;
      select(snap.selected || null, {history: false});
      state.opened = snap.opened && part(snap.opened) ? snap.opened : null;
      if (state.opened) openedAt = opening(part(state.opened));
      var here = snap.selected && model.results.get(snap.selected);
      live.textContent = here ? "Showing " + plain(here.row.title) : selId() !== ROOT && part(selId()) ?
        "Showing " + plain(part(selId()).summary.title) : "The whole graph";
      if (snap.camera) flyTo(snap.camera);
    }).catch(report);
  });
  // Keep the camera of the current entry up to date as the reader moves around.
  var cameraTimer = 0;
  function rememberCamera() {
    clearTimeout(cameraTimer);
    cameraTimer = setTimeout(function () {
      var current = history.state && history.state.pm ? history.state : snapshot();
      try { history.replaceState(Object.assign({}, current, {camera: settled(), focusPart: state.focusPart}, viewState()), ""); } catch (_e) { /* ignore */ }
    }, 250);
  }

  // ---------------------------------------------------------------- input
  var drag = null;
  // Zoom per pixel of Control scroll or pinch: a wheel notch (100 px) zooms 2.2 times and a full trackpad pinch about
  // 5, so a reader crosses the library's levels in a few gestures. A key or button press zooms twice.
  var ZOOM_PER_PIXEL = 0.008, ZOOM_STEP = 1.6;
  // As in the explorer: scrolling (a two-finger swipe) pans, and Control or Command with scroll zooms. Browsers send a
  // trackpad pinch as a Control scroll.
  canvas.addEventListener("wheel", function (event) {
    event.preventDefault();
    var box = canvas.getBoundingClientRect(), pixels = event.deltaMode === 1 ? 25 : 1;
    release();
    if (event.ctrlKey || event.metaKey) {
      zoomAt(clamp(Math.exp(-event.deltaY * pixels * ZOOM_PER_PIXEL), 0.25, 4), event.clientX - box.left, event.clientY - box.top);
    } else {
      camera = {x: camera.x + event.deltaX * pixels / camera.k, y: camera.y + event.deltaY * pixels / camera.k, k: camera.k};
      schedule();
    }
    rememberCamera();
  }, {passive: false});
  // A second finger turns a drag into a pinch, which zooms about the fingers' midpoint and pans with it; nothing is
  // activated when the fingers lift.
  var touches = new Map(), pinch = null;
  function spread() {
    var p = Array.from(touches.values()), box = canvas.getBoundingClientRect();
    return {d: Math.max(1, Math.hypot(p[0][0] - p[1][0], p[0][1] - p[1][1])), x: (p[0][0] + p[1][0]) / 2 - box.left, y: (p[0][1] + p[1][1]) / 2 - box.top};
  }
  function lift(event) {
    touches.delete(event.pointerId);
    if (pinch && touches.size < 2) { pinch = null; rememberCamera(); }
  }
  // The browser's count of quick presses in one place, from the mousedown that follows a pointerdown.
  var presses = 0;
  canvas.addEventListener("mousedown", function (event) { presses = event.detail; });
  canvas.addEventListener("pointerdown", function (event) {
    presses = 0;
    if (event.pointerType === "touch") touched = true;
    if (event.button !== 0) return;
    if (event.pointerType === "touch") touches.set(event.pointerId, [event.clientX, event.clientY]);
    if (touches.size === 2) { drag = null; canvas.classList.remove("pm-dragging"); release(); pinch = spread(); return; }
    if (touches.size > 2) return;
    drag = {x: event.clientX, y: event.clientY, cx: camera.x, cy: camera.y, moved: false, id: event.pointerId};
  });
  canvas.addEventListener("pointermove", function (event) {
    if (touches.has(event.pointerId)) touches.set(event.pointerId, [event.clientX, event.clientY]);
    if (pinch) {
      var now = spread();
      camera = {x: camera.x - (now.x - pinch.x) / camera.k, y: camera.y - (now.y - pinch.y) / camera.k, k: camera.k};
      zoomAt(now.d / pinch.d, now.x, now.y);
      pinch = now;
      return;
    }
    if (!drag || event.pointerId !== drag.id) return;
    // A press released off the map sent no pointerup here, so the drag ends at the next move with no button down.
    if (!event.buttons) { drag = null; canvas.classList.remove("pm-dragging"); return; }
    var dx = event.clientX - drag.x, dy = event.clientY - drag.y;
    if (!drag.moved && Math.hypot(dx, dy) < 4) return;
    if (!drag.moved) { drag.moved = true; canvas.setPointerCapture(drag.id); canvas.classList.add("pm-dragging"); release(); }
    camera = {x: drag.cx - dx / camera.k, y: drag.cy - dy / camera.k, k: camera.k};
    schedule();
  });
  function endDrag(event) {
    lift(event);
    if (!drag || event.pointerId !== drag.id) return;
    var moved = drag.moved; drag = null; canvas.classList.remove("pm-dragging");
    if (moved) { rememberCamera(); return; }
    if (event.pointerType === "touch") { tap(event); return; }
    activate(event.target, presses > 1);
  }
  // On a touch screen, a tap shows what is under it, as hovering does, and a double tap selects it and goes to it: a part
  // opens in place, a result is centred. A tap on empty space puts the card away, or selects the whole graph.
  var touched = false;
  var lastTap = null;
  function tap(event) {
    var node = nodeAt(event.target), id = node && idOf(node), now = Date.now();
    var twice = Boolean(id && lastTap && lastTap.id === id && now - lastTap.at < 400 &&
      Math.abs(event.clientX - lastTap.x) < 30 && Math.abs(event.clientY - lastTap.y) < 30);
    lastTap = twice ? null : {id: id, at: now, x: event.clientX, y: event.clientY};
    if (!id) { if (hovered) hover(null); else activate(event.target, false); return; }
    if (!twice) { hover(event.target, event.clientX, event.clientY, true); return; }
    hover(null);
    if (node.hasAttribute("data-result")) {
      if (state.local) return;
      navigation();
      arriveById(id).catch(report);
    } else activate(event.target, true);
  }
  canvas.addEventListener("pointerup", endDrag);
  canvas.addEventListener("pointercancel", function (event) { lift(event); drag = null; canvas.classList.remove("pm-dragging"); });
  // One press selects a result or a part; a second press of a double-click goes inside (a part opens in place, a result
  // shows its local graph). A press on empty space selects the whole graph.
  function activate(target, twice) {
    var node = nodeAt(target), id = node && idOf(node);
    if (node && node.hasAttribute("data-result")) {
      if (twice) {
        if (state.local && state.local.id === id) return;
        var epoch = navEpoch;
        openLocal(id, state.local ? state.local.level : 1).catch(function (error) {
          if (epoch === navEpoch && !state.local) { navigation(); select(id); }
          report(error);
        });
      } else if (state.selected !== id) {
        if (!state.local) navigation();
        select(id);
      }
      return;
    }
    // A press between the local graph's cards keeps it open.
    if (state.local) return;
    if (id) {
      if (twice) flyToPart(id, {open: true}).catch(report); else if (selId() !== id) pick(id).catch(report);
      return;
    }
    if (!twice) selectRoot();
  }
  function nodeAt(target) { return target && target.closest ? target.closest("[data-result], [data-part]") : null; }
  function idOf(node) { return node.getAttribute("data-result") || node.getAttribute("data-part"); }
  // The whole graph selected, where the camera is.
  function selectRoot() {
    if (selId() === ROOT && !state.local) return;
    var leaving = viewState();
    navigation(); leaveLocal(); state.picked = null; state.focusPart = ROOT;
    select(null, {history: false});
    remember(false, leaving);
    live.textContent = "The whole graph";
  }
  canvas.addEventListener("keydown", function (event) {
    // With a modifier the keys are the browser's: Command-Left goes Back, Command-0 resets its zoom.
    if (event.altKey || event.metaKey || event.ctrlKey) return;
    var target = event.target, step = 80;
    if (event.key === "Enter" || event.key === " ") {
      if (target !== canvas) { event.preventDefault(); activate(target, selId() === idOf(nodeAt(target) || canvas)); }
      return;
    }
    if (target !== canvas && !/^Arrow/.test(event.key)) return;
    if (event.key === "ArrowLeft") camera.x -= step / camera.k;
    else if (event.key === "ArrowRight") camera.x += step / camera.k;
    else if (event.key === "ArrowUp") camera.y -= step / camera.k;
    else if (event.key === "ArrowDown") camera.y += step / camera.k;
    else return;
    release();
    event.preventDefault(); schedule();
    rememberCamera();
  });
  // Zooms by `factor` about the centre of what is visible, in a short flight (as in the prototype).
  function zoomBy(factor) {
    release();
    var r = visible(), range = limits(), k = clamp(camera.k * factor, range.low, range.high), world = toWorld(r.cx, r.cy);
    flyTo({x: world[0] - (r.cx - size.w / 2) / k, y: world[1] - (r.cy - size.h / 2) / k, k: k}, null, 260);
  }
  // The selection framed: a result's card, a part's content, or the whole graph.
  function recenter() {
    var at = selId();
    if (state.local) return flyTo(localCamera());
    if (at === ROOT) return fitProject();
    var entry = model.results.get(at);
    if (entry && entry.box && entry.box.w > 0 && part(entry.home)) return flyTo(cardCamera(entry, part(entry.home)));
    if (part(at) && part(at).box) return flyToContent(part(at));
  }
  function wholeProject() {
    var leaving = viewState();
    navigation(); leaveLocal(); state.focusPart = ROOT; state.picked = null; select(null, {history: false}); remember(false, leaving); fitProject(); live.textContent = "The whole graph";
  }
  // One level up from the selection: from a result to its part, from a part to the part around it, from an area to the
  // whole graph. A local graph closes first.
  function upOneLevel() {
    if (state.local) { closeLocal(); return; }
    var at = selId();
    if (at === ROOT) return;
    var entry = model.results.get(at);
    if (entry) { leaveFor(entry.home).catch(report); return; }
    var here = part(at);
    if (!here) return;
    var parent = /#results$/.test(here.id) ? part(here.parent) : part(here.parent);
    if (!parent || parent.id === ROOT) wholeProject(); else flyToPart(parent.id, {open: true}).catch(report);
  }
  // The world is packed for the stage's shape: a resize refits the camera, and turning between portrait and landscape repacks.
  function resized() {
    if (!stageSize) return;
    measure();
    // A hidden stage waits until it shows again.
    if (size.w <= 1) return;
    if (stageSize.w <= 1 || (size.w >= size.h) !== (stageSize.w >= stageSize.h)) {
      stageSize = {w: size.w, h: size.h};
      packRoot();
      if (state.local) camera = localCamera(); else fitProject(true);
    }
    schedule();
  }
  var resizing = new ResizeObserver(resized);
  resizing.observe(stage);
  cleanups.push(function () { resizing.disconnect(); });
  function report(error) {
    state.error = "Something went wrong: " + (error && error.message ? error.message : error) + ". Try again, or reload the page.";
    live.textContent = state.error;
    schedule();
    if (window.console) console.error(error);
  }

  // ---------------------------------------------------------------- start
  loadOverview();
  fetchJSON("index.json").then(function (index) {
    model.index = index;
    // A project that tracks no Lean has no Lean names to search for.
    if (!index.regions.length) {
      var nothing = "Nothing is on the map yet: the roadmap has no results.";
      hint.textContent = nothing; hint.classList.add("pm-hint-strong"); hint.hidden = false;
      return;
    }
    var root = {id: ROOT, summary: {id: ROOT, title: rootTitle || index.title, results: index.results, status: index.status, parts: index.regions.length, api: [], api_total: 0, imports_total: 0},
      parent: null, data: {children: index.regions, edges: index.region_edges}, loading: null, box: null, ownBox: null, view: null, kids: [], results: []};
    model.parts.set(ROOT, root);
    index.regions.forEach(function (summary) { register(summary, ROOT); });
    measure();
    stageSize = {w: size.w, h: size.h};
    packRoot();
    // The map opens on the whole graph, selected until the reader goes somewhere.
    state.focusPart = ROOT;
    fitProject(true);
    var place = addressed();
    var start = place.result ? arriveById(place.result, {replace: true})
      : place.part ? goToPart(place.part, {replace: true, open: true})
      : Promise.resolve(remember(true));
    start.catch(report);
    schedule();
  }).catch(function (error) {
    hint.textContent = "The map could not load: " + error.message; hint.classList.add("pm-hint-strong"); hint.hidden = false;
  });

  // ---------------------------------------------------------------- what the page reads and asks
  // The selection: a result, a part picked with one click, a part gone into, or the whole graph.
  function selId() { return state.selected || state.picked || state.opened || ROOT; }
  // A part's or a result's facts, for the page's panels and hover card: kind ("root", "area", "part" or "result"),
  // plain title, the chain of parts above it, stage, counts by stage and, for a result, its links.
  function describe(id) {
    if (!model.index) return null;
    if (!id || id === ROOT) return {id: ROOT, kind: "root", title: plain(part(ROOT).summary.title), chain: [],
      summary: Object.assign({}, part(ROOT).summary, {results: model.index.results, fully_proved: model.index.fully_proved}),
      counts: mix(model.index.status), stage: tileKind(model.index.status), parts: model.index.regions.length,
      percent: percentage(model.index.fully_proved, model.index.results)};
    var entry = model.results.get(id);
    if (entry) {
      var rel = relationsOf(id), home = part(entry.home), count = function (list) { return new Set(list.map(function (item) { return item.id; })).size; };
      return {id: id, kind: "result", title: plain(entry.row.title), chain: chainInfo(chainOf(entry.home)), row: entry.row, stage: group(entry.row.status),
        status: statusWords(entry.row.status), caption: entry.row.caption || null, lean: entry.row.lean || null, uses: count(rel.uses), usedBy: count(rel.usedBy),
        home: home ? {id: home.id, title: plain(home.summary.title), percent: percentage(home.summary.fully_proved, home.summary.results)} : null};
    }
    var record = part(id);
    if (!record) return null;
    var own = /#results$/.test(id), folder = own ? part(record.parent) : record;
    return {id: own ? folder.id : id, kind: /^region:/.test(id) ? "area" : "part", title: plain(folder.summary.title),
      chain: chainInfo(chainOf(folder.parent)), summary: folder.summary, counts: mix(folder.summary.status), stage: tileKind(folder.summary.status),
      parts: folder.kids.length || folder.summary.parts || 0, percent: percentage(folder.summary.fully_proved, folder.summary.results)};
  }
  function chainInfo(ids) { return ids.map(function (id) { return {id: id, title: plain(part(id) ? part(id).summary.title : id)}; }); }
  // What the page shows, sent when it changes: the selection, whether ↑ can go up, and whether a local graph is open.
  var listeners = new Set(), told = "";
  function view() {
    var at = selId();
    return {ready: Boolean(model.index), selection: describe(at), canUp: at !== ROOT || Boolean(state.local), local: Boolean(state.local)};
  }
  function notify() {
    if (!listeners.size || !model.index) return;
    var at = selId(), record = part(at), entry = model.results.get(at);
    var signature = [at, Boolean(state.local), record ? Boolean(record.data) + ":" + chainOf(at).length : "", entry ? relationsOf(at).usedBy.length : ""].join("|");
    if (signature === told) return;
    told = signature;
    var now = view();
    listeners.forEach(function (listener) { listener(now); });
  }
  // The hovered part or result: a ring on the map, and its facts for the page's card.
  var hovered = null;
  function hover(target, x, y, tapped) {
    var node = target ? nodeAt(target) : null, id = node ? idOf(node) : null;
    if (id === (hovered && hovered.id)) {
      if (hovered && options.onHoverMove) options.onHoverMove(x, y);
      return;
    }
    hovered = id ? {id: id} : null;
    schedule();
    if (options.onHover) options.onHover(id ? Object.assign({x: x, y: y, tapped: Boolean(tapped)}, describe(id)) : null);
  }
  canvas.addEventListener("pointermove", function (event) {
    if (event.pointerType === "touch" || drag && drag.moved || pinch) return;
    hover(event.target, event.clientX, event.clientY);
  });
  canvas.addEventListener("pointerleave", function (event) { if (event.pointerType !== "touch") hover(null); });
  canvas.addEventListener("pointerdown", function (event) { if (event.pointerType !== "touch" && hovered) hover(null); }, true);
  // A hovered result's links to the cards on the stage: faint lines to what it depends on and to what uses it.
  function drawHoverLines() {
    var entry = hovered && !state.local && model.results.get(hovered.id);
    if (!entry || !entry.box || !display.edges) return;
    var from = screenBox(entry.box), a = [from.x + from.w / 2, from.y + from.h / 2], rel = relationsOf(hovered.id);
    [["uses", rel.uses], ["used-by", rel.usedBy]].forEach(function (pair) {
      pair[1].forEach(function (item) {
        var other = model.results.get(item.id);
        if (!other || !other.box || !used.has("result:" + item.id)) return;
        var to = screenBox(other.box), b = [to.x + to.w / 2, to.y + to.h / 2];
        keep(hoverLayer, "hl:" + pair[0] + ":" + item.id, "line", {x1: cx(a[0]), y1: cy(a[1]), x2: cx(b[0]), y2: cy(b[1]), class: "pm-hover-line pm-hover-" + pair[0]});
      });
    });
  }

  return {
    destroy: function () {
      dead = true;
      listeners.clear();
      cleanups.forEach(function (undo) { undo(); });
      clearTimeout(cameraTimer);
      host.replaceChildren();
    },
    subscribe: function (listener) {
      listeners.add(listener);
      if (model.index) listener(view());
      return function () { listeners.delete(listener); };
    },
    describe: describe,
    // The parts directly in a part (the areas, for the whole graph), loading them when needed.
    children: function (id) {
      var record = part(id || ROOT);
      if (!record) return Promise.resolve([]);
      var list = function () { return record.kids.map(function (kid) { return describe(kid); }).filter(Boolean); };
      return record.id === ROOT || record.data ? Promise.resolve(list()) : load(record.id).then(list);
    },
    zoomIn: function () { zoomBy(ZOOM_STEP); },
    zoomOut: function () { zoomBy(1 / ZOOM_STEP); },
    recenter: recenter,
    up: upOneLevel,
    // The view goes to a part (into it) or a result, and selects it; the whole graph for the root.
    goTo: function (id) {
      if (!id || id === ROOT) return wholeProject();
      if (model.results.has(id) || !(part(id) || model.search && model.search.partById.has(id)) && !/^region:/.test(id)) {
        return arriveById(id).catch(function () { return goToPart(id, {open: true}); }).catch(report);
      }
      return goToPart(id, {open: true}).catch(report);
    },
    selectRoot: selectRoot,
    closeLocal: function () { if (!state.local) return false; closeLocal(); return true; },
    search: searchMap,
    clearSearch: clearSearch,
    setDisplay: function (next) {
      var repack = "syllabus" in next && Boolean(next.syllabus) !== Boolean(display.syllabus);
      display = Object.assign({}, display, next);
      applyDisplay();
      // Syllabus lays the open parts' children out again (layers or strips), where the camera is.
      if (repack && stageSize && part(ROOT) && part(ROOT).box) packRoot();
      schedule();
    },
    focus: function () { canvas.focus({preventScroll: true}); },
  };
}
