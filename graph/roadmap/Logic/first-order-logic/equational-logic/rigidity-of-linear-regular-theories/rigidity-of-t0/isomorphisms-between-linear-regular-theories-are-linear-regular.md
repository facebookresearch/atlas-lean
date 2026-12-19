# The inclusions of LrET in RegET and of RegET in ET are full on isomorphisms

A [term in context](../linear-regular-terms-and-equations.md) $t : \vec x_n$ is called *regular* when each of the variables $x_1, \dots, x_n$ appears in $t$, possibly more than once. An equation in context $s = t : \vec x_n$ is *regular* when its two sides $s : \vec x_n$ and $t : \vec x_n$ are regular terms in that context. An [equational theory](../linear-regular-equational-theories.md) $T = (L, A)$ is a *regular theory* when each equation in context that $T$ proves can already be derived from the regular equations in context that $T$ proves. An [interpretation](../interpretations-of-equational-theories.md) $I : T \to T'$ is *regular* when $I(f) : \vec x_n$ is a regular term in context for every $n \in \omega$ and every $f \in L_n$.

Let $\mathbf{RegET}$ be the subcategory of the [category $\mathbf{ET}$ of equational theories](category-of-equational-theories.md) whose objects are regular theories and whose morphisms are equivalence classes of regular interpretations, and let $\mathbf{LrET}$ be the subcategory of $\mathbf{ET}$ whose objects are [linear-regular theories](../linear-regular-equational-theories.md) and whose morphisms are equivalence classes of [linear-regular interpretations](../linear-regular-interpretations.md). Then both inclusion functors

$$
\mathbf{LrET} \longrightarrow \mathbf{RegET} \quad \text{and} \quad \mathbf{RegET} \longrightarrow \mathbf{ET}
$$

are full on isomorphisms: every isomorphism in $\mathbf{RegET}$ between linear-regular theories is represented by a linear-regular interpretation, and every isomorphism in $\mathbf{ET}$ between regular theories is represented by a regular interpretation.

## Remarks

The source's claims beyond the statement above. Szawiel and Zawadowski also define $\mathbf{RiET}$ as the full subcategory of $\mathbf{LrET}$ whose objects are rigid equational theories, and state that in the chain $\mathbf{RiET} \to \mathbf{LrET} \to \mathbf{RegET} \to \mathbf{ET}$ the first inclusion is full while the other two are full on isomorphisms (2014, Section 2, p. 6; 2015, Section 1, p. 3). Specifically, in their 2014 paper Proposition 6.2 (pp. 25–26, using Proposition 4.3, p. 17, and Proposition 6.1, pp. 24–25) proves that the symmetric-operad functor $\mathcal{P}_a^{oe} : \mathbf{SOp} \to \mathbf{ET}$ is faithful and full on isomorphisms and factors as an equivalence $\mathcal{E}_o : \mathbf{SOp} \to \mathbf{LrET}$ followed by the inclusion $\mathcal{P}_a^e : \mathbf{LrET} \to \mathbf{ET}$. In their 2015 paper, Proposition 4.5 (pp. 20–22) proves that $\mathcal{P}_f : \mathbf{RegOp} \to \mathbf{LT}$ is full on isomorphisms with essential image $\mathbf{RegLT}$, and Proposition 6.1 and Theorem 6.2 (pp. 27–28) prove that $\mathcal{E}_o^r : \mathbf{RegOp} \to \mathbf{RegET}$ is an equivalence fitting into a commuting square with $\mathbf{FOp} \simeq \mathbf{ET}$.

## Depends on

- [Linear-regular terms and equations](../linear-regular-terms-and-equations.md)
- [Linear-regular equational theories](../linear-regular-equational-theories.md)
- [Interpretations of equational theories](../interpretations-of-equational-theories.md)
- [Linear-regular interpretations](../linear-regular-interpretations.md)
- [The category of equational theories](category-of-equational-theories.md)

## Proof depends on

- [Equational calculus](../../equational-calculus.md)
- [Consequences of regular equations are regular](../../consequences-of-regular-identities-are-regular.md)
- [Consequences of balanced identities are balanced](../../consequences-of-balanced-identities-are-balanced.md)

## Sources

- S. Szawiel and M. Zawadowski, "Theories of analytic monads", *Mathematical Structures in Computer Science* 24(6), 2014, article e240604, doi:10.1017/S0960129513000868 (not read; unverified); read as [arXiv:1204.2703v2](https://arxiv.org/abs/1204.2703v2) (28 April 2012): Section 2, pp. 5–6 (regular terms, equations, theories and interpretations; $\mathbf{LrET}$ and $\mathbf{RegET}$; statement of fullness on isomorphisms), and Section 6, Proposition 6.2, pp. 25–26 (fullness on isomorphisms of $\mathcal{P}_a^{oe} : \mathbf{SOp} \to \mathbf{ET}$ factoring through the equivalence $\mathcal{E}_o : \mathbf{SOp} \to \mathbf{LrET}$).
- S. Szawiel and M. Zawadowski, "Monads of Regular Theories", *Applied Categorical Structures* 23(3), 2015, pp. 215–262, doi:10.1007/s10485-013-9331-x (not read; unverified); read as [arXiv:1207.0121v1](https://arxiv.org/abs/1207.0121v1) (30 June 2012): Section 1, p. 3 (diagram and fullness on isomorphisms of $\mathbf{LrET} \to \mathbf{RegET}$ and $\mathbf{RegET} \to \mathbf{ET}$), Section 4, Proposition 4.5, pp. 20–22 (fullness on isomorphisms of $\mathcal{P}_f : \mathbf{RegOp} \to \mathbf{LT}$), and Section 6, Proposition 6.1 and Theorem 6.2, pp. 27–28 (equivalence $\mathcal{E}_o^r : \mathbf{RegOp} \to \mathbf{RegET}$ and commuting square with $\mathbf{RegET} \to \mathbf{ET}$).
