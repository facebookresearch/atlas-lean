# MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-complete

The decision problem [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](minimum-trellis-complexity-permutation-d.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION belongs to NP](minimum-trellis-complexity-permutation-m.md), and [SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION](sat-dec-poly-many-one-red-minimum-trelli.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Sources

- N. Kashyap, "Matroid pathwidth and code trellis complexity", SIAM Journal on Discrete Mathematics 22 (2008), 256-272, doi:10.1137/070691152 (Corollary 3.3 and Section 4; the problem is "Trellis State-Complexity" of Vardy and "Maximum Partition Rank Permutation" of G. B. Horn and F. R. Kschischang, IEEE Transactions on Information Theory 42 (1996), 2042-2048, doi:10.1109/18.556701, who conjectured it NP-hard).
