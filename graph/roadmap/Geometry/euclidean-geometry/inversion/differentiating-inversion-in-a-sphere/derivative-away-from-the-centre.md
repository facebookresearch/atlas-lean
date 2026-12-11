# The derivative of inversion away from the centre

Let $E$ be a real inner product space, $c\in E$ and $R\in\mathbb R$. Let $I:E\to E$ be inversion with centre $c$ and radius parameter $R$. At each $x\ne c$, $I$ has real Fréchet derivative

$$
D I(x)=\left(\frac{R}{\|x-c\|}\right)^2 S_x,
$$

where $S_x$ is the linear reflection that negates $x-c$ and fixes every vector perpendicular to $x-c$. This holds for $R=0$ as well, with zero derivative.

Source: Mathlib, [`EuclideanGeometry.hasFDerivAt_inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Calculus.lean#L95 "EuclideanGeometry.hasFDerivAt_inversion").
