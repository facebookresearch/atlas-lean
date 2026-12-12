# Existence of a source-to-sink path cover

Let `G` be a digraph on a finite vertex type
with no directed cycle, and let `s`, `t` be vertices. Some finite set of paths from `s` to `t`
covers all vertices (`G.IsSTPathCover s t P`) if and only if every vertex is reachable from `s`
and reaches `t`.

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction" (covers of the read graph).
