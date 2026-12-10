# Chain rule for the derivative

Let $\mathbb{K}$ be a nontrivially normed field and let $E$, $E'$, $E''$ be normed spaces over $\mathbb{K}$. Let $M$, $M'$, $M''$ be topological spaces with atlases of charts to model spaces $H$, $H'$, $H''$, with models with corners $I$ on $E$, $I'$ on $E'$ and $I''$ on $E''$; no smoothness of the transition maps is assumed. Let $f:M\to M'$, $g:M'\to M''$ and $x\in M$. If $f$ is differentiable at $x$ and $g$ is differentiable at $f(x)$, then

$$
d(g\circ f)_x=dg_{f(x)}\circ df_x
$$

as continuous linear maps $T_xM\to T_{g(f(x))}M''$.

## Sources

- Mathlib, [`mfderiv_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1241 "mfderiv_comp").
