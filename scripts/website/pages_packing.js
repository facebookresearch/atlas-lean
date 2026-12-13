// Opens the pages that the GitHub Pages copy of the site stores gzipped: the pages under mathlib/, roadmap/ and wiki/
// (scripts/website/pack_pages_site.py, docs/infra/website.md), and inflates the data of the map and the explorer, and the
// explorer's catalog, that it stores gzipped. GitHub Pages serves a stored .gz file as application/gzip, without
// Content-Encoding, so the browser does not inflate it. The site serves this script as javascripts/pages-packing.js.
//
// - At the address of each stored page, a small page loads this script with the page's place in data-packed:
//   FILE,AT,SIZE,TRAILER, where FILE is a bundle of the page's folder (packed-N.bin), the folder's pages gzipped one
//   after another, AT the start of the page's gzip member in it, SIZE its length and TRAILER its last 8 bytes in
//   hexadecimal, the gzip trailer that holds the page's CRC-32 and length. The script fetches the member, asking for
//   its bytes alone by range and cutting it from the whole bundle when the server sends that, checks that it is a gzip
//   member with that trailer, inflates it with DecompressionStream and opens it in place of the small page. A small
//   page of the copy before bundles names its page's own stored file, PAGE.gz, in data-packed-page instead: the
//   script fetches and opens that file whole.
// - A small page may come from the browser's cache, from the copy before the bundle the script fetches, and name
//   another place than the bundle now has, or the bundle may come from the cache, from the copy before the small
//   page. When the member does not check, or the fetch or the inflating fails, the script fetches the small page once
//   more, past the cache, and the member it names then, past the cache too; only if that fails too does it say why.
//   It never opens another page than the one at the address. Pages load the script as pages-packing.js?v=3, a
//   version that changes with the small page's format and with the files the script answers with, so that a new
//   copy never runs an older cached script.
// - The explorer and the project map fetch the pages they show, and their data: the map's under
//   dependencies/map/data/, but its index.json, and the explorer's under dependencies/scopes/ and
//   dependencies/chapters/, which is stored as FILE.gz with nothing at its address, and the explorer's catalog,
//   dependencies/index.json, stored as dependencies/index.json.gz with only a note at its address. Every page that
//   runs either loads this script first, and the script answers a fetch of a stored file with the inflated file: for
//   a page, it fetches the small page at the page's address and then the member it names, as above. The answer has no
//   URL of its own, so the explorer reads the file as the one it asked for, and hashes the catalog's inflated bytes,
//   which dependencies/wiki-links.json names. A fetch of a stored data file at its stored address, FILE.gz, as the
//   copy's catalog names the explorer's data, is answered the same way. Where the copy has no
//   dependencies/index.json.gz, as a copy made before the catalog was stored gzipped, the catalog is read at its own
//   address, as it is. In a browser without DecompressionStream, a fetch of a stored data file fails and says why.
//   Every other request goes to the browser's fetch as it came, unread.
(function () {
  "use strict";
  var script = document.currentScript;
  if (!script) return;
  var root = new URL("..", script.src);
  var inflates = typeof window.fetch === "function" && typeof DecompressionStream === "function";
  var MISMATCH = "the stored page does not match its bundle";

  function inflated(response) {
    return response.body.pipeThrough(new DecompressionStream("gzip"));
  }

  // A page's place, as pack_pages_site.py's stub writes it in data-packed: its bundle's name, then where its member
  // starts, its length, in bytes, and its trailer.
  function place(value) {
    var found = /^(packed-(?:0|[1-9][0-9]*)\.bin),(0|[1-9][0-9]*),([1-9][0-9]*),([0-9a-f]{16})$/.exec(value || "");
    return found && {file: found[1], at: Number(found[2]), size: Number(found[3]), trailer: found[4]};
  }

  // The stored file a small page of the copy before bundles names in data-packed-page, its HTML escapes undone: only
  // a file of the small page's own folder, PAGE.gz; null for anything else.
  function storedName(value) {
    var name = String(value).replace(/&amp;/g, "&").replace(/&quot;/g, '"').replace(/&#x27;/g, "'")
      .replace(/&lt;/g, "<").replace(/&gt;/g, ">");
    return /^[^\/\\?#:]+\.gz$/.test(name) && !/^\.\.?$/.test(name.slice(0, -3)) ? name : null;
  }

  // The places a small page's text names: the new form's, or the old form's stored file; null for a page that is no
  // small page.
  function named(small) {
    var where = /\sdata-packed="([^"]*)"/.exec(small), whole = /\sdata-packed-page="([^"]*)"/.exec(small);
    if (where) return {where: place(where[1])};
    if (whole) return {whole: storedName(whole[1])};
    return null;
  }

  // The request for a page's member, made from the request *asked* for the page (its credentials, its signal): the
  // member's bytes alone, never redirected, since a stored file never is and a redirect could lead outside the site.
  function memberRequest(href, where, asked) {
    var last = where.at + where.size - 1;
    return new Request(new Request(href, asked),
                       {redirect: "error", headers: {Range: "bytes=" + where.at + "-" + last}});
  }

  // The member, from the answer to memberRequest: the range asked for, or the whole bundle, which a server that does
  // not serve ranges sends instead, cut to the member. It must be a gzip member with the trailer the place names.
  function member(response, where) {
    var cut = response.status === 206 ? null : where;
    if (response.status === 206) {
      var range = /^bytes ([0-9]+)-([0-9]+)\//.exec(response.headers.get("Content-Range") || "");
      if (!range || Number(range[1]) !== where.at || Number(range[2]) !== where.at + where.size - 1) {
        return Promise.reject(new Error("the server sent another part of the stored file"));
      }
    }
    return response.arrayBuffer().then(function (bytes) {
      if (cut) {
        if (bytes.byteLength < where.at + where.size) throw new Error("the stored file is shorter than the page");
        bytes = bytes.slice(where.at, where.at + where.size);
      }
      var view = new Uint8Array(bytes), trailer = "";
      for (var at = Math.max(view.length - 8, 0); at < view.length; at++) {
        trailer += (view[at] + 256).toString(16).slice(1);
      }
      if (view.length !== where.size || view[0] !== 0x1f || view[1] !== 0x8b || trailer !== where.trailer) {
        throw new Error(MISMATCH);
      }
      return bytes;
    });
  }

  // The page, inflated whole from its checked member, as text.
  function page(bytes) {
    return new Response(new Response(bytes).body.pipeThrough(new DecompressionStream("gzip"))).text();
  }

  // An error that stands for an answer that is not ok, so that the explorer still gets that answer.
  function failed(response) {
    var error = new Error("HTTP " + response.status);
    error.response = response;
    return error;
  }

  // The page a small page's places open, fetched with *init* (the asking request) from *base*, the small page's
  // address: its text, or an error, which is a failed answer's (failed) when the bundle or the stored file answers
  // with one.
  function open(found, base, init) {
    if (found.where) {
      var bundle = new URL(found.where.file, base);
      bundle.search = new URL(base).search;
      return window.fetch(memberRequest(bundle.href, found.where, init)).then(function (response) {
        if (!response.ok) throw failed(response);
        return member(response, found.where).then(page);
      });
    }
    if (!found.whole) return Promise.reject(new Error("the small page names no stored page of its folder"));
    var copy = new URL(found.whole, base);
    copy.search = new URL(base).search;
    return window.fetch(new Request(new Request(copy.href, init), {redirect: "error"})).then(function (response) {
      if (!response.ok) throw failed(response);
      return new Response(inflated(response)).text();
    });
  }

  // The same rules as pack_pages_site.py's is_packed and is_fetched, on a path below the site's root: the stored
  // pages, and the stored files the map and the explorer fetch, their data and the explorer's catalog.
  function isPacked(path) {
    return /^(?:mathlib|roadmap|wiki)\/.+\.html$/.test(path);
  }
  function isFetched(path) {
    return /^dependencies\/(?:map\/data|scopes|chapters)\/.*\.json$/.test(path) &&
      path !== "dependencies/map/data/index.json" || path === "dependencies/index.json";
  }

  if (typeof window.fetch === "function" && !window.fetch.pagesPacking) {
    var fetch = window.fetch;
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
      if (/\.json\.gz$/.test(path) && isFetched(path.slice(0, -3))) path = path.slice(0, -3);
      if (method !== "GET" || url.origin !== root.origin || url.pathname.indexOf(root.pathname) !== 0 ||
          !(isPacked(path) || isFetched(path))) {
        return fetch.apply(window, arguments);
      }
      if (!inflates) {
        if (!isFetched(path)) return fetch.apply(window, arguments);
        return Promise.reject(new TypeError(
          "This file is stored compressed, and this browser cannot open it: it lacks DecompressionStream"));
      }
      var type = isFetched(path) ? "application/json; charset=utf-8" : "text/html; charset=utf-8";
      var file = new URL(root.href);
      file.pathname = root.pathname + path + (isFetched(path) ? ".gz" : "");
      file.search = url.search;
      // A stored file is never redirected, and a redirect could lead outside the site.
      var asked, request;
      try {
        asked = new Request(input instanceof Request ? input : url.href, init);
        request = new Request(new Request(file.href, asked), {redirect: "error"});
      } catch (error) {
        return fetch.apply(window, arguments);
      }
      if (isFetched(path)) {
        return fetch.call(window, request).then(function (response) {
          // A copy from before the catalog was stored gzipped has it plain at its address: read it there, as it is,
          // past the cache, so that a copy whose stored catalog is missing gives its note, never an older catalog.
          if (response.status === 404 && path === "dependencies/index.json") {
            var plain = new URL(file.href);
            plain.pathname = root.pathname + path;
            return fetch.call(window, new Request(new Request(plain.href, asked),
                                                  {redirect: "error", cache: "no-cache"}));
          }
          if (!response.ok) return response;
          return new Response(inflated(response), {headers: {"Content-Type": type}});
        });
      }
      // A page: its small page names where the page is stored. If that fails, the small page may be a cached one
      // from the copy before: it is fetched once more past the cache, and the page opened from its place then.
      var answer = function (text) { return new Response(text, {headers: {"Content-Type": type}}); };
      var attempt = function (fresh) {
        var small = fresh ? new Request(request, {cache: "no-cache"}) : request;
        return fetch.call(window, small).then(function (response) {
          if (!response.ok) return response;
          return response.text().then(function (text) {
            var found = named(text);
            // Not a small page: the page itself, as it came.
            if (!found) {
              return new Response(text, {status: response.status, statusText: response.statusText,
                                         headers: response.headers});
            }
            return open(found, file.href, fresh ? new Request(asked, {cache: "no-cache"}) : asked).then(answer);
          });
        });
      };
      return attempt(false).catch(function (error) {
        if (error && error.name === "AbortError") throw error;
        return attempt(true);
      }).catch(function (error) {
        if (error && error.response) return error.response;
        throw error;
      });
    };
    packed.pagesPacking = true;
    packed.original = fetch;
    window.fetch = packed;
  }

  var where = place(script.getAttribute("data-packed"));
  var stored = script.getAttribute("data-packed-page");
  if (!stored && !where) return;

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
  var address = location.href.split("#")[0];
  var init = {credentials: "same-origin"};
  open(where ? {where: where} : {whole: storedName(stored)}, address, init).catch(function () {
    // The small page may be a cached one from the copy before: once more, past the cache, as the browser fetches it.
    var again = {credentials: "same-origin", redirect: "error", cache: "no-cache"};
    return (window.fetch.original || window.fetch).call(window, address, again)
      .then(function (response) {
        if (!response.ok) throw failed(response);
        return response.text();
      }).then(function (small) {
        var found = named(small);
        return found ? open(found, address, {credentials: "same-origin", cache: "no-cache"}) : small;
      });
  }).then(function (text) {
    var anchor = "";
    try { anchor = decodeURIComponent(location.hash.slice(1)); } catch (error) { anchor = ""; }
    document.open();
    document.write(text);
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
