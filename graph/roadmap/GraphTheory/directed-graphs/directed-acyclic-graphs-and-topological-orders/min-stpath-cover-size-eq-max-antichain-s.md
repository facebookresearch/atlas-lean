# Minimum source-to-sink path cover and Dilworth's theorem

Let `G` be a digraph on a
finite vertex type with no directed cycle, and let `s`, `t` be vertices such that every vertex
is reachable from `s` and reaches `t`. Then the least number of paths from `s` to `t` covering
all vertices equals the largest number of vertices no two of which are joined by a walk, that
is, the maximum antichain size of the reachability order `toPartialOrder (transClosure G)`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (statement headed "Dilworth's Theorem"), and Methods, section "Proof of Dilworth's Theorem"; R. P. Dilworth, "A decomposition theorem for partially ordered sets", Annals of Mathematics 51 (1950), 161-166.
