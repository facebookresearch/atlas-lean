# Chain rule for given derivatives

Let $\mathbb{K}$ be a nontrivially normed field and let $E$, $E'$, $E''$ be normed spaces over $\mathbb{K}$. Let $M$, $M'$, $M''$ be topological spaces with atlases of charts to model spaces $H$, $H'$, $H''$, with models with corners $I$ on $E$, $I'$ on $E'$ and $I''$ on $E''$; no smoothness of the transition maps is assumed. Let $f:M\to M'$, $g:M'\to M''$ and $x\in M$, and let $L:T_xM\to T_{f(x)}M'$ and $L':T_{f(x)}M'\to T_{g(f(x))}M''$ be continuous $\mathbb{K}$-linear maps. If $g$ has derivative $L'$ at $f(x)$ and $f$ has derivative $L$ at $x$, then $g\circ f$ has derivative $L'\circ L$ at $x$.

## Sources

- Mathlib, [`HasMFDerivAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1153 "HasMFDerivAt.comp").
