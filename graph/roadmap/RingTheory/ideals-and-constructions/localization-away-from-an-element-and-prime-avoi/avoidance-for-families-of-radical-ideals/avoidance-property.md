# Avoidance for a family of ideals

Let $R$ be a commutative ring with $1\ne0$, and let $\mathcal S$ be a set of ideals of $R$. The family satisfies **avoidance** if for every ideal $J$ of $R$,

$$J\subseteq\bigcup_{K\in\mathcal S}K\quad\Longrightarrow\quad J\subseteq K\text{ for some }K\in\mathcal S.$$

The union here is a union of subsets of the ring, not the ideal they generate. In the contrapositive form, if no single member contains $J$, some element of $J$ lies outside them all.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

Use membership in the union of the underlying sets. Keep the existential choice of one member on the right outside the quantifier over elements of the test ideal.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §2, p. 2, opening definition and ring convention. Published in *Journal of Algebra* 582 (2021), 88–99.
