# The differential of a map into a product on a tangent vector

Let $M,N,P$ be charted topological spaces with models with corners in normed vector spaces over the same nontrivially normed field $k$. Let $f:M\to N$ and $g:M\to P$ be manifold differentiable at $x\in M$ for these models. Give $N\times P$ the product model and set $h(y)=(f(y),g(y))$. Writing $T_xM$ for the tangent space and $df_x,dg_x,dh_x$ for the manifold derivatives, the continuous linear map $dh_x$ sends $v\in T_xM$ to $(df_x(v),dg_x(v))\in T_{f(x)}N\times T_{g(x)}P$. The maps need only be differentiable at the chosen point.

Source: Mathlib, [`mfderiv_prodMk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/SpecificFunctions.lean#L226 "mfderiv_prodMk").
