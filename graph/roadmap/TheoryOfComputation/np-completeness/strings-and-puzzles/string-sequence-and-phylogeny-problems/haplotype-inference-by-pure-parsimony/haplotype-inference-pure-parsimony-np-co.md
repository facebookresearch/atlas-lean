# HAPLOTYPE INFERENCE BY PURE PARSIMONY is NP-complete

The decision problem HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAPLOTYPE INFERENCE BY PURE PARSIMONY belongs to NP](haplotype-inference-pure-parsimony-mem-n.md), and [SAT reduces to HAPLOTYPE INFERENCE BY PURE PARSIMONY](sat-dec-poly-many-one-red-haplotype-infe.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- G. Lancia, M. C. Pinotti, and R. Rizzi, "Haplotyping populations by pure parsimony: complexity of exact and approximation algorithms", INFORMS Journal on Computing 16 (2004), 348-359, doi:10.1287/ijoc.1040.0085.
- R. Sharan, B. V. Halldórsson, and S. Istrail, "Islands of tractability for parsimony haplotyping", IEEE/ACM Transactions on Computational Biology and Bioinformatics 3 (2006), 303-311, doi:10.1109/TCBB.2006.40 (NP-hardness, crediting the first proof to E. Hubbell, unpublished).
