// Temporary shim: this script moved to scripts/website/pages_packing.js, which the site serves as
// javascripts/pages-packing.js. Run with Node (`node scripts/pages_packing.js`) or required, it runs the moved script
// and exports what it exports. It is no copy of the loader: never serve or pack this file. It goes, with the other
// shims, once every caller has moved (scripts/README.md, "Temporary shims").
module.exports = require("./website/pages_packing.js");
