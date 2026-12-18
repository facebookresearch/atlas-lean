# Positivity of a translation-invariant MPDO for all system sizes is undecidable

No algorithm decides, for seven given $7 \times 7$ integer matrices, whether the periodic, diagonal matrix product density operator they define is positive semidefinite for every system size, or eventually fails to be, even under the promise that one of these two cases holds.

**Problem.** Given integer matrices $A_1, \dots, A_7 \in \mathbb{Z}^{7 \times 7}$, consider the operators $\rho_A^L$, $L \geq 1$, of the [periodic diagonal matrix product density operator](periodic-diagonal-matrix-product-density-operators.md) they define. One is promised that exactly one of the following holds:

1. $\rho_A^L \geq 0$ for all $L$;
2. there is an $L_0$ such that $\rho_A^L \not\geq 0$ for all $L \geq L_0$.

The problem is to decide which case holds.

**Theorem (De las Cuevas, Cubitt, Cirac, Wolf and Pérez-García).** This promise problem is undecidable (Problem 2 and Lemma 3 of the source).

In particular no algorithm decides, given $A_1, \dots, A_7$, whether $\rho_A^L \geq 0$ for all $L$. The source uses this to show that some families of such operators that are positive for every $L$ have no translation-invariant purification valid for all $L$ (Theorem 1 of the source).

## Depends on

- [Periodic diagonal matrix product density operators](periodic-diagonal-matrix-product-density-operators.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Reduction from corner zeros to the MPDO positivity promise](corner-zero-to-mpdo-positivity.md)
- [Zero-in-the-upper-left-corner problem for matrix semigroups](../../../GroupTheory/semigroups-and-monoids/decision-problems-for-matrix-semigroups/zero-in-the-upper-left-corner-problem.md)

## Expansion

The remaining prerequisite is undecidability of the zero-in-the-upper-left-corner problem for five $3\times3$ integer matrices that share an invertible rational change of basis to upper triangular form. The proof of Lemma 3 of arXiv:1512.05709v2 cites the input problem without specifying the field of the change of basis. Triangularization over $\mathbb C$ alone does not guarantee real eigenvalues for the products, which the unmarked-word trace argument needs. The rational input argument must account for the upper-triangular matrices $\Psi(u,v)$ in Cassaigne, Halava, Harju and Nicolas, arXiv:1404.0644v2, Lemma 7, Equation (1), and Theorem 1, and for the single rational conjugation used to obtain the upper-left corner in Proposition 2. Multiplying all five matrices by a common positive denominator preserves the triangularization and whether any nonempty product has zero upper-left entry.

## Sources

- G. De las Cuevas, T. S. Cubitt, J. I. Cirac, M. M. Wolf and D. Pérez-García, "Fundamental limitations in the purifications of tensor networks", *Journal of Mathematical Physics* 57(7), 071902, 2016, doi:[10.1063/1.4954983](https://doi.org/10.1063/1.4954983). Numbering of the version read, arXiv:1512.05709v2: Problem 2, Lemma 3 and its proof (Equations (5)–(13)), and Theorem 1 (no purification for all system sizes).
- J. Cassaigne, V. Halava, T. Harju and F. Nicolas, "Tighter undecidability bounds for matrix mortality, zero-in-the-corner problems, and more", arXiv:1404.0644v2 ([arXiv](https://arxiv.org/abs/1404.0644v2)), the version the first source cites for the zero-in-the-upper-left-corner problem; read only for the form of its instances: Lemma 7 and Equation (1), Theorem 1 and Proposition 2.
