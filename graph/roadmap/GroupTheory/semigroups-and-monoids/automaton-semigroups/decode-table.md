# Decode Table

A row-major encoding of a complete (Mealy) table with `n + 1` states and `m` letters:
every state has a transition on every letter. The entry at `q * m + a` gives the successor and
the output; a missing entry reads as `(0, 0)`, and the successor and output indices are read
modulo `n + 1` and `m`.
