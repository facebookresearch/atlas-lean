# Sending a convex boundary to the unit sphere

Let $E$ be a real normed vector space and let $A\subseteq E$ be bounded and
convex with nonempty interior. There is a homeomorphism $h:E\to E$ that sends
the interior, closure and boundary of $A$ to the open unit ball, closed unit
ball and unit sphere about $0$, respectively. In other words, the same $h$
satisfies all three equalities

$$
\begin{aligned}
h(\operatorname{int} A)&=\{x\in E:\|x\|<1\},\\
h(\overline A)&=\{x\in E:\|x\|\le 1\},\\
h(\partial A)&=\{x\in E:\|x\|=1\}.
\end{aligned}
$$

## Sources

- Mathlib, [`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/GaugeRescale.lean#L193 "exists_homeomorph_image_interior_closure_frontier_eq_unitBall").
