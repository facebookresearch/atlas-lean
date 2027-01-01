# Normal quotients of a transverse inverse image

Let $f:M\to N$ be a smooth map between finite-dimensional, Hausdorff, second-countable real smooth manifolds without boundary. Suppose $f$ is transverse to an embedded smooth submanifold $S\subseteq N$ without boundary. Give $W=f^{-1}(S)$ its induced submanifold structure.

At every $x\in W$, put $y=f(x)$. The differential induces a linear isomorphism of normal spaces

$$
\begin{aligned}
T_xM/T_xW&\longrightarrow T_yN/T_yS,\\
v+T_xW&\longmapsto df_x(v)+T_yS.
\end{aligned}
$$

The normal spaces here are quotients by the tangent subspaces, with no choice of inner product.

## Depends on

- [Transversality to a submanifold](transversality-to-a-submanifold.md)
- [The induced submanifold and its tangent spaces](transverse-preimage-tangent-space.md)
- [Quotients by linear subspaces](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [The first isomorphism theorem for modules](../../../../../Algebra/modules/first-isomorphism-theorem-modules.md)

## Sources

- Eckhard Meinrenken, [*Lie Groupoids and Lie Algebroids*](https://www.math.utoronto.ca/mein/teaching/MAT1341_LieGroupoids/Groupoids.pdf#page=47), University of Toronto, Fall 2017, §8.2, p. 47, definition before (18), map (19) and the fibrewise isomorphism immediately following it.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LinearMap.quotKerEquivOfSurjective` and `LinearMap.quotKerEquivOfSurjective_apply_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Isomorphisms.lean#L46-L58), for the linear isomorphism on cosets of the kernel of $v\mapsto df_x(v)+T_yS$.
