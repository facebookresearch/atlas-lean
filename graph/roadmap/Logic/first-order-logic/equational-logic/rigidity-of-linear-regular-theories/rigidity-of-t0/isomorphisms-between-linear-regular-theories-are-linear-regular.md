# The inclusions of LrET in RegET and of RegET in ET are full on isomorphisms

A [term in context](../linear-regular-terms-and-equations.md) $t : \vec x_n$ is called *regular* when each of the variables $x_1, \dots, x_n$ appears in $t$, possibly more than once. An equation in context $s = t : \vec x_n$ is *regular* when its two sides $s : \vec x_n$ and $t : \vec x_n$ are regular terms in that context. An [equational theory](../linear-regular-equational-theories.md) $T = (L, A)$ is a *regular theory* when each equation in context that $T$ proves can already be derived from the regular equations in context that $T$ proves. An [interpretation](../interpretations-of-equational-theories.md) $I : T \to T'$ is *regular* when $I(f) : \vec x_n$ is a regular term in context for every $n \in \omega$ and every $f \in L_n$.

Let $\mathbf{RegET}$ be the subcategory of the [category $\mathbf{ET}$ of equational theories](category-of-equational-theories.md) whose objects are regular theories and whose morphisms are equivalence classes of regular interpretations, and let $\mathbf{LrET}$ be the subcategory of $\mathbf{ET}$ whose objects are [linear-regular theories](../linear-regular-equational-theories.md) and whose morphisms are equivalence classes of [linear-regular interpretations](../linear-regular-interpretations.md). Then both inclusion functors

$$
\mathbf{LrET} \longrightarrow \mathbf{RegET} \quad \text{and} \quad \mathbf{RegET} \longrightarrow \mathbf{ET}
$$

are full on isomorphisms: every isomorphism in $\mathbf{RegET}$ between linear-regular theories is represented by a linear-regular interpretation, and every isomorphism in $\mathbf{ET}$ between regular theories is represented by a regular interpretation.

## Remarks

The source's claims beyond the statement above. Szawiel and Zawadowski also define $\mathbf{RiET}$ as the full subcategory of $\mathbf{LrET}$ whose objects are rigid equational theories, state that the first inclusion in the chain $\mathbf{RiET} \to \mathbf{LrET} \to \mathbf{RegET} \to \mathbf{ET}$ is full while the other two are full on isomorphisms, and refer to [Z1] (not read; unverified) for these facts (Section 2, p. 6). In Section 6 they state that the functor $\mathcal{P}_a^{oe} : \mathbf{SOp} \to \mathbf{ET}$ is faithful and full on isomorphisms (Proposition 6.2, pp. 25–26, whose proof uses Proposition 6.1, pp. 24–25, and the fullness on isomorphisms of $\mathcal{P}_a$ from Proposition 4.3, p. 17).

## Depends on

- [Linear-regular terms and equations](../linear-regular-terms-and-equations.md)
- [Linear-regular equational theories](../linear-regular-equational-theories.md)
- [Interpretations of equational theories](../interpretations-of-equational-theories.md)
- [Linear-regular interpretations](../linear-regular-interpretations.md)
- [The category of equational theories](category-of-equational-theories.md)

## Proof depends on

- [Consequences of balanced identities are balanced](../../consequences-of-balanced-identities-are-balanced.md)

## Sources

- S. Szawiel and M. Zawadowski, "Theories of analytic monads", [arXiv:1204.2703v2](https://arxiv.org/abs/1204.2703v2) (28 April 2012): Section 2, pp. 5–6 (regular terms, equations, theories and interpretations; the categories $\mathbf{LrET}$ and $\mathbf{RegET}$ and fullness on isomorphisms of $\mathbf{LrET} \to \mathbf{RegET}$ and $\mathbf{RegET} \to \mathbf{ET}$, referring to [Z1] (not read; unverified)), and Section 6, Proposition 6.2, pp. 25–26. Published in *Mathematical Structures in Computer Science* 24(6), 2014, article e240604, doi:10.1017/S0960129513000868 (not read; unverified).
