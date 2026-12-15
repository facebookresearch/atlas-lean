# Salience and intersection with the negative cone

Let $R$ be a partially ordered semiring: $0\leq 1$, addition preserves order, and multiplication on either side by a nonnegative scalar preserves order. Let $M$ be a left $R$-semimodule whose addition makes it an abelian group. Let $C\subseteq M$ be a pointed cone (a submodule over the nonnegative scalars). It is salient, meaning that no nonzero member $x$ also has $-x\in C$, if and only if $C\cap(-C)=\{0\}$, where $-C=\{-x:x\in C\}$.

Source: Mathlib, [`PointedCone.salient_iff_inter_neg_eq_singleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Convex/Cone/Pointed.lean#L379 "PointedCone.salient_iff_inter_neg_eq_singleton").
