# Generators from a right transversal

Let $H$ be a subgroup of a group $G$, and let $S\subseteq G$ generate $G$ as a group. Choose a set $R$ containing the identity and exactly one element of each right coset of $H$. For $g\in G$, let $\rho(g)$ be the representative in $R$ of the coset $Hg$. Then the elements $rs\rho(rs)^{-1}$, with $r\in R$ and $s\in S$, generate $H$ as a subgroup of $G$. Neither $R$ nor $S$ has to be finite.

If $S$ is empty and generates $G$, then $G$ and its subgroup $H$ are trivial. In this case there are no pairs $(r,s)$, and the construction gives the empty generating set of $H$.

Source: Mathlib, [`Subgroup.closure_mul_image_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Schreier.lean#L97 "Subgroup.closure_mul_image_eq").
