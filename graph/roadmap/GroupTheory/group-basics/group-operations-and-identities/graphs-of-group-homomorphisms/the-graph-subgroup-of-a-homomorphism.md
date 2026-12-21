# The graph subgroup of a homomorphism

For groups $G,H$ and a homomorphism $f:G\to H$, its graph is the subgroup of $G\times H$ with underlying set $\{(g,f(g)):g\in G\}$. Its identity is $(1_G,1_H)$. Multiplication and inversion are coordinatewise, as in $G\times H$: for $x,y\in G$,

$$
\begin{aligned}
(x,f(x))(y,f(y))&=(xy,f(x)f(y)),\\
(x,f(x))^{-1}&=(x^{-1},f(x)^{-1}).
\end{aligned}
$$

Source: Mathlib, [Graph, line 156](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Graph.lean#L156 "MonoidHom.graph"); the [group structure on a product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Prod.lean#L135 "Prod.instGroup").
