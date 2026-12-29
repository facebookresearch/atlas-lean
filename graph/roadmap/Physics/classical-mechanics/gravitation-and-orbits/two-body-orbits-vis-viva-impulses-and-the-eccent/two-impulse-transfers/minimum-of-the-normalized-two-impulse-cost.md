# Minimum of the normalized two-impulse cost

For a real ratio $R>1$ define

$$
H=\sqrt{\frac{2R}{1+R}},\qquad W(x,y)=x^2+(1-R^{-2})y^2-2(1-R^{-1}).
$$

For real $x,y$ subject only to $W(x,y)\ge0$, the minimum of

$$
\sqrt{x^2+(y-1)^2}+\sqrt{W(x,y)+(R^{-1/2}-y/R)^2}
$$

is $H-1+R^{-1/2}-H/R$, attained at $(x,y)=(0,H)$. The variables represent radial and signed transverse departure velocities in units of the inner circular speed, with $R$ the outer radius divided by the inner one. The transverse variable is the velocity after the first impulse, not the change in velocity.

## Depends on

- [Real square root](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None

## Sources

- L. Xie, Y. Zhang and J. Xu, [*Hohmann Transfer via Constrained Optimization*](https://arxiv.org/pdf/1712.01512v1#page=3), arXiv:1712.01512v1, published in *Frontiers of Information Technology & Electronic Engineering* 19 (2018), 1444–1458, §II, pp. 3–5, (2)–(7), Theorem II.1 and its proof on pp. 5–9, especially (23)–(24), p. 7. Here $R=\bar r_f$, $x=x_0$, $y=1+y_0$, and $W=x_f^2$. Compare the pinned Physlib [endpoint comparison](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/OrbitalMechanics/Hohmann/Optimality/PublicStatement.lean#L45 "ClassicalMechanics.HohmannOptimality.global_two_impulse_endpoint_optimality").
