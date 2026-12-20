# Every arc lies on a path from the source to the sink

For a digraph `G` on a finite type
that is an `s`-`t` DAG and an arc `(u, v)` of `G`, some directed path of `G` (a list in
`Digraph.paths`) starts at `s`, ends at `t` and contains `[u, v]` as a contiguous sublist.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods (edge-path-covers explaining all the observed splicing events) and Section 3 (the added source and sink).
