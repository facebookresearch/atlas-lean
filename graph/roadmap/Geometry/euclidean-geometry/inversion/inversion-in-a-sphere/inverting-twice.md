# Inverting twice returns the original point

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. Fix $c\in P$ and $R\in\mathbb R\setminus\{0\}$, and let $I$ denote [inversion](radial-formula.md) with centre $c$ and radius parameter $R$, taking $I(c)=c$. Then $I(I(x))=x$ for every $x\in P$, including $x=c$.

Source: Mathlib, [`EuclideanGeometry.inversion_inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L111 "EuclideanGeometry.inversion_inversion").
