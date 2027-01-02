# GRAPH MOTIF is NP-complete

The decision problem GRAPH MOTIF belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [GRAPH MOTIF belongs to NP](graph-motif-mem-np.md), and [SAT reduces to GRAPH MOTIF](sat-dec-poly-many-one-red-graph-motif.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- M. R. Fellows, G. Fertin, D. Hermelin and S. Vialette, "Upper and lower bounds for finding connected motifs in vertex-colored graphs", Journal of Computer and System Sciences 77(4) (2011), 799-811, doi:10.1016/j.jcss.2010.07.003.
- V. Lacroix, C. G. Fernandes and M.-F. Sagot, "Motif search in graphs: application to metabolic networks", IEEE/ACM Transactions on Computational Biology and Bioinformatics 3(4) (2006), 360-368, doi:10.1109/TCBB.2006.55.
