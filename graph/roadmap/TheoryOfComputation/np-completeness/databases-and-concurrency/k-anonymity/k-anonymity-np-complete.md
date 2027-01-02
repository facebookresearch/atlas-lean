# k-ANONYMITY (entry suppression) is NP-complete

The decision problem k-ANONYMITY (entry suppression) is NP-complete: it belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Meyerson and Williams (2004), Theorem 3.1.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [k-ANONYMITY with entry suppression belongs to NP](k-anonymity-mem-np.md), and [SAT reduces to k-ANONYMITY with entry suppression](sat-dec-poly-many-one-red-k-anonymity.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.
