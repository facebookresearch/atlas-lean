# Pullback of smooth sections by a smooth map

Let $M,P,N$ be topological spaces in one universe with charts and models with corners in normed vector spaces over a common nontrivially normed field $k$. Write $\mathcal S_X$ for the sheaf of smooth maps from open subsets of $X$ to $N$, where $X=M$ or $P$. A smooth map $f:M\to P$ induces a morphism of sheaves of sets $\mathcal S_P\to f_*\mathcal S_M$ on $P$. On an open $V\subseteq P$ it sends $g:V\to N$ to the section on $f^{-1}(V)$ given by $x\mapsto g(f(x))$.

Source: Mathlib, [`ContMDiff.smoothSheafHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L162 "ContMDiff.smoothSheafHom").
