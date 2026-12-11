# Word Round Half Up Shift

Round half up on an intermediate word: add `2 ^ s / 2` one bit wider,
so the addition cannot wrap, shift right arithmetically by `s`, and narrow
back. The rounded value always fits the intermediate width.
