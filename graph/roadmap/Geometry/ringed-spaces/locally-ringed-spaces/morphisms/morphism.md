# The data of a morphism

Let $X$ and $Y$ be locally ringed spaces, with structure sheaves $\mathcal{O}_X$ and $\mathcal{O}_Y$. A morphism $X\to Y$ consists of a continuous map $f:X\to Y$ together with a unital ring homomorphism

$$
f^\#_V:\mathcal{O}_Y(V)\longrightarrow \mathcal{O}_X(f^{-1}(V))
$$

for every open $V\subseteq Y$, compatible with all restrictions to smaller open sets. For each $x\in X$ the induced homomorphism $f^\#_x:\mathcal{O}_{Y,f(x)}\to\mathcal{O}_{X,x}$ must be local: if $f^\#_x(a)$ is invertible, then $a$ is invertible.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.Hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace.lean#L81 "AlgebraicGeometry.LocallyRingedSpace.Hom").
