# Compatible arcs

Two pairs of vertices `e` and `f` are compatible in a digraph `G` when
some directed path of `G` (a list in `Digraph.paths`: consecutive vertices joined by arcs of `G`
and no repeated vertex) contains both as pairs of consecutive entries, that is, `[e.1, e.2]` and
`[f.1, f.2]` are contiguous sublists (`List.IsInfix`) of that path. The pairs are incompatible
when no such path exists.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 2 (compatible and incompatible edges).
