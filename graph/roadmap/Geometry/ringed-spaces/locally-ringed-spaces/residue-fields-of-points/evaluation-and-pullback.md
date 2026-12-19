# Evaluation commutes with pullback

Let $f:X\to Y$ be a morphism of locally ringed spaces, $V\subseteq Y$ open and $x\in f^{-1}(V)$. The following two ring homomorphisms from $\mathcal{O}_Y(V)$ to the residue field $\kappa(x)$ coincide:

- evaluate at $f(x)$ and then apply the induced map $\kappa(f(x))\to\kappa(x)$;
- pull back to $\mathcal{O}_X(f^{-1}(V))$ and then evaluate at $x$.

Source: Mathlib, [`AlgebraicGeometry.LocallyRingedSpace.evaluation_naturality`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/RingedSpace/LocallyRingedSpace/ResidueField.lean#L127 "AlgebraicGeometry.LocallyRingedSpace.evaluation_naturality").
