# Transitive reduction of a digraph

For a digraph `G`, `G.transReduction` is the digraph
on the same vertices whose arcs are the arcs `a → b` of `G` for which there is no vertex `c`
with a walk of positive length from `a` to `c` and a walk of positive length from `c` to `b`
(`Relation.TransGen G.Adj`).

## Sources

- N. Eriksson, L. Pachter, Y. Mitsuya, S.-Y. Rhee, C. Wang, B. Gharizadeh, M. Ronaghi, R. W. Shafer and N. Beerenwinkel, "Viral population estimation using pyrosequencing", PLoS Computational Biology 4(5) (2008) e1000074, Results, section "Haplotype reconstruction", Definition (Read graph), third condition on edges.
