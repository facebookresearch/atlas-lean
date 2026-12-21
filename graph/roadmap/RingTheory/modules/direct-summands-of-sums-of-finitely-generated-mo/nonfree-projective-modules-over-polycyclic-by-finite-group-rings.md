# Nonfree projective modules over polycyclic-by-finite group rings

Let $G$ be a polycyclic-by-finite group: it has a finite subnormal series from $1$ to $G$ in which each factor is cyclic or finite. Write $R=\mathbb ZG$ for its integral group ring, and take all modules below to be unital right $R$-modules.

The following conditions are equivalent:

1. $G$ is not polycyclic: it has no finite subnormal series with all factors cyclic.
2. There exists a projective right $R$-module that is neither finitely generated nor free.
3. There exists a nonzero projective right $R$-module $P$ such that if $P=U\oplus V$ and $U$ is finitely generated, then $U=0$.

In the third condition, $P$ must be nonzero and only **nonzero finitely generated** direct summands are excluded. This does not assert that $P$ is indecomposable.

## Depends on

- [Polycyclic group](../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-polycyclic.md) specifies the cyclic-factor condition; [Almost polycyclic group](../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-almost-polycyclic.md) gives the finite-index formulation of the hypothesis on $G$.
- In [Group rings](../../../GroupTheory/group-rings/README.md) the multiplication on $\mathbb ZG$ extends the group law by distributivity: its elements are finite sums $\sum_g n_g g$ with $n_g\in\mathbb Z$ (§4, v1, p. 6).
- A projective right module is isomorphic to a summand of a [Free module](../../../LinearAlgebra/bases-and-dimension/free-module.md); for the right-module convention, take the left scalar ring in that definition and in [Finitely generated module](../finitely-generated-module.md) to be $R^{\mathrm{op}}$.
- A direct summand has a complementary submodule: $P=U+V$ and $U\cap V=0$; [Indecomposable modules](../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md) would exclude every such decomposition with both summands nonzero, without the finite-generation restriction.

## Proof depends on

- In §2 (v1, p. 3), the trace ideal of a right module $P$ is the sum in $R$ of the images of the right-linear maps $P\to R_R$.
- For $G$ not polycyclic, Theorem 5.8 (v1, p. 10) produces a projective module with nonzero proper trace ideal, which rules out a nonzero finitely generated summand because such a summand would already have trace $R$.
- A witness in (3) cannot itself be finitely generated, since it is its own summand, and it cannot be free, since a single basis element would span a nonzero cyclic summand (§2, v1, p. 3; Theorem 5.8, p. 10).
- Proposition 6.1 (v1, pp. 10–11) proves that when $G$ is polycyclic, projectivity together with failure of finite generation forces freeness, a result the authors credit to P. Smith’s earlier work (v1, p. 2).

## Related results

- [Direct summands of direct sums of finitely generated modules need not be such sums](direct-summand-of-sum-of-fgmodules-is-su-2.md) records the negative answer to Kourovka Problem 2.33 and cites the finite nonsoluble group case; the equivalence here ranges over polycyclic-by-finite groups.

## Expansion

Formalize the three conditions with right scalars and with zero excluded both as the witness and as an obstruction in the direct-summand condition.

## Sources

- Peter A. Linnell, Gena Puninski and Patrick Smith, [*Idempotent ideals and nonfinitely generated projective modules over integral group rings of polycyclic-by-finite groups*](https://doi.org/10.1016/j.jalgebra.2005.12.010), *Journal of Algebra* **305** (2006), no. 2, 845–858. Locators for [arXiv:math/0512446v1](https://arxiv.org/abs/math/0512446v1): right modules, freeness, projectivity and trace, pp. 2–3; group conventions, pp. 4–5; integral group rings, p. 6; Theorem 5.8, p. 10; Proposition 6.1 and its proof, pp. 10–11; Theorem 6.6 and its proof, p. 11.
