# Testing image containment using an inverse image

Let $M$ and $N$ be sets with binary multiplications and two-sided identities, and let $f:M\to N$ preserve multiplication and identity. Given submonoids $S\subseteq M$ and $T\subseteq N$, the image $f(S)$ is contained in $T$ if and only if $S$ is contained in the inverse image $f^{-1}(T)$.

Source: [Mathlib, `Submonoid.map_le_iff_le_comap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Submonoid/Operations.lean#L245 "Submonoid.map_le_iff_le_comap").
