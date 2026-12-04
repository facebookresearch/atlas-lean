// Opens the pages that the GitHub Pages copy of the site stores gzipped: the pages under mathlib/ and roadmap/
// (scripts/pack_pages_site.py, docs/BLUEPRINT.md), and inflates the data of the map and the explorer that it stores
// gzipped. GitHub Pages serves a stored .gz file as application/gzip, without Content-Encoding, so the browser does
// not inflate it. The site serves this script as javascripts/pages-packing.js.
//
// - At the address of each stored page, a small page loads this script, naming where the page is stored:
//   - data-page-bundle="HASH:N" names row N of the bundle javascripts/page-bundles/HASH.json.gz below the site's
//     root. Inflated, a bundle is the UTF-8 JSON [words, rows]; a row is [path, tokens], where path is the page's
//     path below the site's root, not percent-encoded, and the page is its tokens joined with ">", a token being
//     its text or the index of a word. The script opens the row only if its path is the address's own.
//   - data-packed-page="FILE.html.gz" names the page's own stored file, next to the small page.
//   The script fetches what the small page names, inflates it with DecompressionStream and opens the page in
//   place of the small page.
// - The explorer and the project map fetch the pages they show and their data. Each loads this script first:
//   - for a page under mathlib/ or roadmap/: fetch the address as asked. A small page ends with the loader tag
//     at the depth of the address, optionally followed by the legacy closing tags. Fetch its payload; pass other
//     responses through. The explorer cannot consume the first page byte until the whole bundle has arrived.
//   - for stored map, scope or chapter data: inflate the same gzip file whether the request names FILE.json or
//     FILE.json.gz. The latter is the address in the published catalog. The map's index.json stays plain.
//   The answer has no URL of its own, so the explorer reads the file as the one it asked for. In a browser
//   without DecompressionStream, a fetch of a stored data file fails and says why. Every other request goes to the
//   browser's fetch as it came, unread. What the script fetches for an answer is a plain GET of a file of the
//   site, which refuses a redirect.
// - If a cached small page points to a missing file, read the small page once without using the cached response.
//   If it still names the same file, reload that file once.
(function () {
  "use strict";
  var script = document.currentScript;
  if (!script) return;
  var root = new URL("..", script.src);
  var stored = script.getAttribute("data-packed-page");
  var bundled = script.getAttribute("data-page-bundle");
  var inflates = typeof window.fetch === "function" && typeof DecompressionStream === "function";
  // The tag that ends a small page; its first group is the way up to the site's root.
  var SMALL = new RegExp('^<script src="((?:\\.\\./)*)javascripts/pages-packing\\.js(?:\\?v=[0-9]+)?" (?:' +
    'data-page-bundle="([0-9a-f]{64}:(?:0|[1-9][0-9]{0,8}))"|data-packed-page="([A-Za-z0-9_.~%-]+)")' +
    '></script>\\s*(?:</body>\\s*</html>\\s*)?$');
  var BUNDLE = /^([0-9a-f]{64}):(0|[1-9][0-9]{0,8})$/;

  function inflated(response) {
    return response.body.pipeThrough(new DecompressionStream("gzip"));
  }

  // The same rules as pack_pages_site.py's is_packed and is_data, on a path below the site's root.
  function isPacked(path) {
    return /^(?:mathlib|roadmap)\/.+\.html$/.test(path);
  }
  function isData(path) {
    return /^dependencies\/(?:map\/data|scopes|chapters)\/.*\.json$/.test(path) &&
      path !== "dependencies/map/data/index.json";
  }

  // A page's address below the site's root: its path as in the URL (raw), with index.html after a final slash,
  // and the paths of a bundle's row that are this address: the path decoded, and for an address without .html the
  // path with .html, which GitHub Pages serves there. An encoded slash, backslash or NUL names no file.
  function place(url) {
    if (url.origin !== root.origin || url.pathname.indexOf(root.pathname) !== 0) return null;
    var raw = url.pathname.slice(root.pathname.length);
    if (raw === "" || /\/$/.test(raw)) raw += "index.html";
    var names = [];
    if (!/%(?:2f|5c|00)/i.test(raw)) {
      try { names.push(decodeURIComponent(raw)); } catch (error) { names = []; }
    }
    if (names.length && !/\.html$/.test(names[0])) names.push(names[0] + ".html");
    var page = new URL(url.href);
    page.hash = "";
    return {href: page.href, search: url.search, raw: raw, names: names};
  }

  // What the small page `text` at the address `raw` names, read only from its final tag; null for any other text.
  function marker(text, raw) {
    var at = text.lastIndexOf('<script src="');
    var found = at < 0 ? null : SMALL.exec(text.slice(at));
    if (!found || found[1] !== new Array(raw.split("/").length).join("../")) return null;
    if (found[3]) return {stored: found[3]};
    var parts = BUNDLE.exec(found[2]);
    return {hash: parts[1], ordinal: Number(parts[2])};
  }

  // The request for a file of the site: nothing of the asked request but its credentials and signal.
  function options(how, cache) {
    var init = {credentials: how.credentials === "omit" ? "omit" : "same-origin", redirect: "error"};
    if (how.signal) init.signal = how.signal;
    if (cache) init.cache = cache;
    return init;
  }

  function stopIfAborted(signal) {
    if (signal && signal.aborted) {
      throw signal.reason !== undefined ? signal.reason : new Error("The fetch was aborted");
    }
  }

  var fetch = null;
  // A copy loaded before this one wrapped the browser's fetch and kept it; one from before page bundles kept nothing.
  if (typeof window.fetch === "function") fetch = (window.fetch.pagesPacking && window.fetch.native) || window.fetch;

  // The bundle read last, kept for the explorer's next page.
  var last = null;

  // A bundle as {hash, words, rows}, or {missing: response} when the site does not answer it.
  function readBundle(hash, how, cache) {
    if (last && last.hash === hash && !cache) return Promise.resolve(last);
    stopIfAborted(how.signal);
    var file = new URL(root.href);
    file.pathname = root.pathname + "javascripts/page-bundles/" + hash + ".json.gz";
    file.search = "";
    file.hash = "";
    return fetch.call(window, new Request(file.href, options(how, cache))).then(function (response) {
      if (!response.ok) return {missing: response};
      return new Response(inflated(response)).text().then(function (text) {
        var data = JSON.parse(text);
        if (!Array.isArray(data) || data.length !== 2 || !Array.isArray(data[0]) || !Array.isArray(data[1])) {
          throw new TypeError("The page bundle " + hash + " is malformed");
        }
        last = {hash: hash, words: data[0], rows: data[1]};
        return last;
      });
    });
  }

  // Row `ordinal` of a bundle, rebuilt, if its path is one of `names`.
  function rowPage(bundle, ordinal, names) {
    var row = bundle.rows[ordinal], words = bundle.words, parts = [];
    if (!Array.isArray(row) || row.length !== 2 || names.indexOf(row[0]) < 0 || !Array.isArray(row[1])) {
      throw new TypeError("The page bundle does not hold this page");
    }
    for (var i = 0; i < row[1].length; i++) {
      var token = row[1][i];
      if (typeof token === "number" && token >= 0 && token % 1 === 0 && typeof words[token] === "string") {
        token = words[token];
      } else if (typeof token !== "string") {
        throw new TypeError("The page bundle is malformed");
      }
      parts.push(token);
    }
    return parts.join(">");
  }

  var htmlType = {headers: {"Content-Type": "text/html; charset=utf-8"}};

  // Resolve either marker to an HTML response. Keep a legacy page as bytes, including its BOM and any non-UTF-8 data.
  function resolvePage(mark, at, how, cache) {
    stopIfAborted(how.signal);
    if (mark.hash) return readBundle(mark.hash, how, cache).then(function (bundle) {
      return bundle.missing || new Response(rowPage(bundle, mark.ordinal, at.names), htmlType);
    });
    var name;
    try { name = decodeURIComponent(mark.stored); } catch (error) { name = null; }
    if (!at.names.some(function (path) { return path.slice(path.lastIndexOf("/") + 1) + ".gz" === name; })) {
      throw new TypeError("The small page names another page's stored file");
    }
    var file = new URL("./" + encodeURIComponent(name), at.href);
    file.search = at.search;
    return fetch.call(window, new Request(file.href, options(how, cache))).then(function (response) {
      return response.ok ? new Response(inflated(response), htmlType) : response;
    });
  }

  // A cached stub can outlive its payload. Refetch the page once, without navigating or losing its fragment.
  function openPage(mark, at, how) {
    return Promise.resolve().then(function () { return resolvePage(mark, at, how); }).then(function (result) {
      if (result.status !== 404 && result.status !== 410) return result;
      stopIfAborted(how.signal);
      return fetch.call(window, new Request(at.href, options(how, "no-cache"))).then(function (response) {
        if (!response.ok || response.redirected) return response;
        return response.clone().text().then(function (text) {
          var now = marker(text, at.raw);
          if (!now) return response;
          var same = now.hash === mark.hash && now.stored === mark.stored;
          return resolvePage(now, at, how, same ? "reload" : undefined);
        });
      });
    });
  }

  if (fetch && !window.fetch.pagesPacking) {
    var packed = function (input, init) {
      // Tell a fetch of a stored file from the rest without reading the request, so that a request with a body
      // reaches the browser's fetch untouched.
      var url, method, path;
      try {
        url = new URL(input instanceof Request ? input.url : String(input), document.baseURI);
        method = String((init && init.method) || (input instanceof Request ? input.method : "GET")).toUpperCase();
      } catch (error) {
        return fetch.apply(window, arguments);
      }
      path = url.pathname.slice(root.pathname.length);
      if (/\/$/.test(path)) path += "index.html";
      if (/\.json\.gz$/.test(path) && isData(path.slice(0, -3))) path = path.slice(0, -3);
      if (method !== "GET" || url.origin !== root.origin || url.pathname.indexOf(root.pathname) !== 0 ||
          !(isPacked(path) || isData(path))) {
        return fetch.apply(window, arguments);
      }
      if (!inflates) {
        if (!isData(path)) return fetch.apply(window, arguments);
        return Promise.reject(new TypeError(
          "This file is stored compressed, and this browser cannot open it: it lacks DecompressionStream"));
      }
      var asked;
      try {
        asked = new Request(input instanceof Request ? input : url.href, init);
      } catch (error) {
        return fetch.apply(window, arguments);
      }
      if (isPacked(path)) {
        var at = place(url), how = {credentials: asked.credentials, signal: asked.signal};
        // The request as asked, its address resolved against the page's.
        return fetch.call(window, asked).then(function (response) {
          var type = response.headers.get("Content-Type");
          if (!response.ok || response.redirected || (type && !/html/i.test(type))) return response;
          return response.clone().text().then(function (text) {
            var mark = marker(text, at.raw);
            return mark ? openPage(mark, at, how) : response;
          });
        });
      }
      var file = new URL(root.href);
      file.pathname = root.pathname + path + ".gz";
      file.search = url.search;
      // A stored file is never redirected, and a redirect could lead outside the site.
      var request;
      try {
        request = new Request(new Request(file.href, asked), {redirect: "error"});
      } catch (error) {
        return fetch.apply(window, arguments);
      }
      return fetch.call(window, request).then(function (response) {
        if (!response.ok) return response;
        return new Response(inflated(response), {headers: {"Content-Type": "application/json; charset=utf-8"}});
      });
    };
    packed.pagesPacking = true;
    packed.native = fetch;
    window.fetch = packed;
  }

  if (!stored && !bundled) return;

  // The small page's note, made visible at once and saying what went wrong.
  function show(message) {
    var write = function () {
      var note = document.querySelector("p") || document.body.appendChild(document.createElement("p"));
      note.textContent = message;
      note.style.animation = "none";
      note.style.visibility = "visible";
    };
    if (document.body) write(); else document.addEventListener("DOMContentLoaded", write);
  }

  if (!inflates) {
    show("This page is stored compressed, and this browser cannot open it: it lacks fetch or DecompressionStream.");
    return;
  }
  var here = place(new URL(location.href)), ref = bundled && BUNDLE.exec(bundled);
  Promise.resolve().then(function () {
    if (!here || !here.names.length || (bundled && !ref)) throw new Error("its address or its bundle is not one of the site's");
    return openPage(ref ? {hash: ref[1], ordinal: Number(ref[2])} : {stored: stored}, here, {credentials: "same-origin"});
  }).then(function (response) {
    if (!response.ok) throw new Error("HTTP " + response.status);
    return response.text();
  }).then(function (page) {
    var anchor = "";
    try { anchor = decodeURIComponent(location.hash.slice(1)); } catch (error) { anchor = ""; }
    document.open();
    document.write(page);
    document.close();
    // The browser looked for the address's anchor before the page existed.
    if (anchor) {
      window.addEventListener("load", function () {
        var target = document.getElementById(anchor);
        if (target) target.scrollIntoView();
      });
    }
  }).catch(function (error) {
    show("This page is stored compressed and could not be opened: " + error.message + ".");
  });
})();
