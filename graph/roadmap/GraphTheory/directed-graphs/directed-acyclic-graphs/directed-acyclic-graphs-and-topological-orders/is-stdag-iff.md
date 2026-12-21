# Vertices of an `s`-`t` DAG lie on `s`-`t` paths

For a digraph `G` and vertices `s` and
`t`, `G` is an `s`-`t` DAG (no directed cycle, every vertex reachable from `s`, every vertex
reaching `t`) if and only if `G` has no directed cycle and every vertex `v` lies on some
`s`-`t` path, that is, on a list of vertices from `s` to `t` whose consecutive entries are
joined by arcs of `G`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 3 (the source and sink added to a splicing graph).
