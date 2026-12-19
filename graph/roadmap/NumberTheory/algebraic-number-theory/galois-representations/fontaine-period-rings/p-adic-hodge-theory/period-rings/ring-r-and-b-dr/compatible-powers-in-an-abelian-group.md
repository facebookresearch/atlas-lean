# Compatible powers in an abelian group

Let $p$ be prime and let $T$ be an abelian group in multiplicative notation. Write $V_{(p)}(T)=\operatorname{Hom}(\mathbb Z[1/p],T)$, using the additive group of fractions $m/p^n$ with $m\in\mathbb Z$ and $n\ge0$. Evaluation gives a group isomorphism

$$
V_{(p)}(T)\longrightarrow
\{(x_n)_{n\ge0}\in T^{\mathbb N}: x_{n+1}^p=x_n\text{ for every }n\ge0\},\qquad
f\longmapsto(f(p^{-n}))_{n\ge0}.
$$

The group operations on both sides are pointwise.

## Depends on

- [Abelian group](../../../../../../../GroupTheory/group-basics/abelian-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md)

## Proof depends on

- [Multiplication-preserving maps and group homomorphisms](../../../../../../../GroupTheory/semigroups-and-monoids/group-homomorphism.md), for the value on $m/p^n$ and comparison at a common denominator

## Sources

- J.-M. Fontaine, [*Le corps des périodes p-adiques*](https://www.numdam.org/item/AST_1994__223__59_0.pdf#page=22), Astérisque 223 (1994), Exposé II, §3.1.1, p. 79, for the description of the Hom group by compatible elements.
