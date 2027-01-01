# DOSUN-FUWARI is NP-complete

The decision problem DOSUN-FUWARI belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DOSUN-FUWARI belongs to NP](dosun-fuwari-mem-np.md), and [SAT reduces to DOSUN-FUWARI](sat-dec-poly-many-one-red-dosun-fuwari.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- C. Iwamoto and T. Ibusuki, "Dosun-Fuwari is NP-complete", Journal of Information Processing 26 (2018), 358-361, doi:10.2197/ipsjjip.26.358.
