# A morphism of presheafed spaces

Let $(X,\mathcal F)$ and $(Y,\mathcal G)$ be presheafed spaces with values in the same category $C$. A morphism from the first to the second consists of a continuous map $f:X\to Y$ and a natural transformation $\mathcal G\to f_*\mathcal F$. Its component on each open $V\subseteq Y$ is a morphism in $C$,

$$
\mathcal G(V)\longrightarrow \mathcal F(f^{-1}(V)).
$$

Naturality means that for any smaller open $W\subseteq V$, restricting before applying the component at $W$ gives the same map as applying the component at $V$ and then restricting to $f^{-1}(W)$.

Source: Mathlib, [`AlgebraicGeometry.PresheafedSpace.Hom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/PresheafedSpace.lean#L70 "AlgebraicGeometry.PresheafedSpace.Hom").
