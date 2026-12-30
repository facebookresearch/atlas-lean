# Preimage of a set under a relation

Let $X$ and $Y$ be types, $R \subseteq X \times Y$ a relation and $T \subseteq Y$.
The preimage of $T$ under $R$ consists of the elements of $X$ related to at least one element of $T$:

$$
R^{-1}[T] = \{x \in X : \exists y \in T,\ (x,y) \in R\}.
$$

The types $X$ and $Y$ and the set $T$ may be empty. The relation need not be total or single-valued.

## Sources

- Mathlib, [`SetRel.preimage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Rel.lean#L222 "SetRel.preimage").
