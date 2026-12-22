# Fraction pairs do not depend on the model of the completion

Let $M$ be a commutative monoid. Suppose $f:M\to G$ and $g:M\to H$ are localizations at the whole of $M$, with $G,H$ commutative groups. Let $T$ be a submonoid of $G$ and let $e:H\to G$ be the canonical isomorphism of the two localizations, taking $g(a)$ to $f(a)$ for each $a\in M$. The submonoid of fraction pairs defined using $g$ and the inverse image $e^{-1}(T)$ is the same submonoid of $M\times M$ as the one defined using $f$ and $T$.

Source: [Mathlib, `Submonoid.divPairs_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/MonoidLocalization/DivPairs.lean#L39 "Submonoid.divPairs_comap").
