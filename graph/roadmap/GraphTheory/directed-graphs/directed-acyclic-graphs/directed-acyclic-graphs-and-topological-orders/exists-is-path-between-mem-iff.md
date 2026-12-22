# Vertices on a path from the source to the sink

Let `G` be a digraph on a finite vertex
type with no directed cycle, and let `s`, `t`, `v` be vertices. Then `v` is an entry of some path
of `G` from `s` to `t` if and only if `s` reaches `v` and `v` reaches `t`
(`Relation.ReflTransGen G.Adj`).

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Proposition (vertices of the read graph lying on a directed path from the source to the sink).
