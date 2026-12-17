# Knapsack problem and exponential equations in groups

Knapsack problems and exponential equations ask whether a product of powers of given group elements, with unknown exponents, can equal a given element; these pages record groups where they are undecidable.

For a group $G$ with a finite generating set, the knapsack problem $\mathrm{KP}(G)$ asks for an algorithm that, given words in the generators and their inverses for $g_1, \dots, g_n$ and $g$, with $n$ part of the input, decides whether the instance they give is [solvable with natural exponents](knapsack-instance-with-natural-exponents.md). The integer knapsack problem asks the same for [integer exponents](knapsack-instance-with-integer-exponents.md), and $\mathrm{ExpEq}(G)$ asks it for [systems of exponent equations](solvable-system-of-exponent-equations.md) whose constants and bases are given by words. The knapsack problem for groups was introduced by Miasnikov, Nikolaev and Ushakov.

Decidability of either version does not depend on the finite generating set. The integer version reduces to the version with natural exponents by replacing each $g_i^{x_i}$ with $g_i^{y_i} (g_i^{-1})^{z_i}$. With integer exponents the knapsack problem is membership of $g$ in the product of cyclic subgroups $\langle g_1 \rangle \langle g_2 \rangle \cdots \langle g_n \rangle$; for $n = 1$ this is the [power problem](../../conjugacy-order-and-power-problems/order-and-power-problems/power-problem.md).

- [Solvable knapsack instance with natural exponents](knapsack-instance-with-natural-exponents.md)
- [Solvable knapsack instance with integer exponents](knapsack-instance-with-integer-exponents.md)
- [Solvable system of exponent equations](solvable-system-of-exponent-equations.md)
- [A finitely presented group with decidable power problem but undecidable power problem of order two](decidable-power-problem-undecidable-order-two.md)
- [Knapsack is undecidable for wreath products over the Heisenberg group](knapsack-undecidable-wreath-over-heisenberg.md)
- [Knapsack is undecidable for direct powers of the Heisenberg group](knapsack-undecidable-direct-powers-heisenberg.md)
- [Knapsack is undecidable in some finitely generated abelian-by-cyclic group](knapsack-undecidable-abelian-by-cyclic.md)
- [Systems of exponent equations are undecidable in solvable Baumslag–Solitar groups](exponent-equations-undecidable-bs-1-q.md)
- [Addition encoded by powers in a Baumslag–Solitar group](bs1q-addition-encoding.md)
- [Strict order encoded by an exponent equation in a Baumslag–Solitar group](bs1q-strict-order-encoding.md)
- [Multiplication by a power of the base encoded by conjugation](bs1q-exponential-scaling-encoding.md)
- [Central coordinate of a product of Heisenberg powers](heisenberg-product-central-coordinate.md)
- [Encoding integer multiplication by Heisenberg powers](heisenberg-integer-multiplication.md)
- [Solutions of exponential expressions in a direct product](exponential-solutions-in-direct-products.md)
- [Reduction from integer exponential equations to cyclic-product membership](exponential-to-cyclic-product-membership.md)
- [Positive intersection knapsack](positive-intersection-knapsack.md)
- [Positive satisfiability in an extended Cayley graph](positive-cayley-graph-satisfiability.md)
- [A central power identity in the discrete Heisenberg group](heisenberg-central-power-identity.md)
- [Positive Cayley-graph satisfiability is undecidable in the Heisenberg group](heisenberg-positive-sat-undecidable.md)
- [Monomial sums as alternating products in a Laurent module extension](monomial-sums-as-alternating-products.md)
- [A single Heisenberg coordinate forces the order of letters](heisenberg-single-coordinate-word.md)
- [A Heisenberg power-product block encodes addition](heisenberg-addition-power-product.md)
- [Six Heisenberg coordinates transmit two exponents](heisenberg-six-coordinate-power-products.md)
- [A Heisenberg power-product block encodes multiplication](heisenberg-multiplication-power-product.md)
- [The range-indexed auxiliary group for the two-power problem](two-power-auxiliary-group.md)
- [A power-exponent bound after substituting in a free group](free-group-substitution-power-bound.md)
- [Two-power equations detect the range of the indexing map](two-power-equations-detect-range.md)
- [Two-power equations reduce along a computable embedding](two-power-reduction-along-embeddings.md)
