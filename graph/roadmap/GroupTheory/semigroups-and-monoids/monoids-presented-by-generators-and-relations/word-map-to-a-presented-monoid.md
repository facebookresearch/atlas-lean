# Word map to a presented monoid

Let $A$ be a set and $A^*$ the monoid of finite words over $A$ under concatenation, with empty word $\varepsilon$. Let $R$ be any binary relation on $A^*$ and $M$ the [monoid presented by these generators and relations](quotient-of-the-word-monoid-by-defining-relations.md).

The **word map** is the monoid homomorphism

$$
\pi_R:A^*\longrightarrow M,\qquad w\longmapsto [w],
$$

where $[w]$ is the class of $w$ under the least monoid congruence containing $R$. It sends $\varepsilon$ to the identity of $M$ and concatenation to multiplication. Neither the alphabet nor the relation is required to be finite or nonempty.

## Sources

- Mathlib, [`PresentedMonoid.mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/PresentedMonoid/Basic.lean#L54 "PresentedMonoid.mk").
