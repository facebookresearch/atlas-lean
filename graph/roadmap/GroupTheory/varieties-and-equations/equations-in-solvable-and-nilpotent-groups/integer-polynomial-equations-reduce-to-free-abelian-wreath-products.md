# Polynomial equations over the integers reduce to equations in free abelian wreath products

Let $m, n \ge 1$, let $A \cong \mathbb Z^m$ and $B \cong \mathbb Z^n$ be free abelian groups, written multiplicatively, with bases $a_1, \ldots, a_m$ and $b_1, \ldots, b_n$, and let $G = B \wr A$ be their [restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md), whose base group consists of the finitely supported functions $A \to B$ and on which $A$ acts by shifting.

**Theorem (Kharlampovich and Miasnikov).** Some algorithm turns each polynomial $f \in \mathbb Z[z_1, \ldots, z_s]$ into a finite system $S_f$ of [equations over $G$](../equationally-noetherian-groups/solutions-2.md), with coefficients written as words in $a_1, \ldots, a_m, b_1, \ldots, b_n$, such that $f(z_1, \ldots, z_s) = 0$ has a solution in $\mathbb Z^s$ if and only if $S_f$ has a solution in $G$.

## Remarks

The source's claims beyond the statement above.

- The source's algorithm runs in polynomial time (Theorem 4.1, p. 11).

## Depends on

- [Restricted wreath product](../../soluble-finite-groups/solubility-nilpotency-and-subnormality/restricted-wreath.md)
- [Abelian group](../../group-basics/abelian-group.md)
- [Solution set of a system of equations](../equationally-noetherian-groups/solutions-2.md)

## Proof depends on

- [The base group of a wreath product of free abelian groups is a free module over the group ring](base-group-of-a-free-abelian-wreath-product-is-a-free-module.md): $b_1^{e} \in N^{\Delta^{d+1}}$ exactly when $e \in \Delta^{d+1}$.
- [Cyclic subgroups of the active group are definable by equations in a free abelian wreath product](cyclic-subgroups-of-the-active-group-are-e-definable-in-free-abelian-wreath-products.md): the unknowns $x_i$ range over $\langle a_1 \rangle$.
- [A power of the augmentation ideal detects integer zeros of a polynomial](powers-of-the-augmentation-ideal-detect-integer-zeros-of-polynomials.md): $e_f \in \Delta^{d+1}$ exactly when $f$ vanishes.
- [The submodules given by powers of the augmentation ideal are definable by equations in a free abelian wreath product](augmentation-power-submodules-are-e-definable-in-free-abelian-wreath-products.md): membership in $N^{\Delta^{d+1}}$ by equations.

## Expansion

This node is still to be broken down. A good expansion adds a page for the identity $[u, x, \ldots, x] = u^{(x - 1)^k}$, with $k$ entries $x$, for $u$ in the base group and $x \in A$, which the proof uses to write the elements $b_1^{e_\alpha}$ with commutators and which the source states without argument (proof of Theorem 4.1, p. 12), and links it here.

## Sources

- O. Kharlampovich and A. Miasnikov, "The Diophantine problem in iterated wreath products of free abelian groups is undecidable", *International Journal of Algebra and Computation*, Online Ready (published online 14 May 2026), pp. 1–14, doi:10.1142/S0218196726400096 (not read; unverified); read in arXiv:2502.09442v1, <https://arxiv.org/abs/2502.09442v1>: §4.2, Theorem 4.1 and its proof, pp. 11–13, with the notation of §2.2, p. 3.
