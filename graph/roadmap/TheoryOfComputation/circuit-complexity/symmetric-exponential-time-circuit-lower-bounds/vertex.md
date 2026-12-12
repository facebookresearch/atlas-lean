# Vertex

The label of vertex `(i, j)` of the GGM tree of `C` with root label `x`: starting from `x`,
read the `i` low bits of `j` from the most significant one down, and on each bit replace the
label by the first half of `C`'s output on it for `0` and by the second half for `1`.
