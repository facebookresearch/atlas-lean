# Error bound for the projected CMG momentum Hessian

Let $H(\delta)=h_0\sum_{i=1}^m\hat h_i(\delta_i)$ be the momentum of $m\ge 4$ single-gimbal control moment gyroscopes with unit spin axes $\hat h_i$ and common momentum magnitude $h_0>0$. Use real angle coordinates modulo $2\pi$. At a fixed configuration $\delta$ let $C=DH(\delta)$ have rank $r$ and let the columns of $N\in\mathbb R^{m\times(m-r)}$ be any basis of $\ker C$.

For a unit vector $u\in\mathbb R^3$ let $D(u)$ be the projection deficit at $\delta$, and put $a_i=u^\top\hat h_i(\delta_i)$. The Hessian of $\alpha\mapsto u^\top H(\delta+N\alpha)$ at zero is

$$
Q=N^\top\operatorname{diag}(-h_0a_1,\ldots,-h_0a_m)N.
$$

For all $\alpha\in\mathbb R^{m-r}$, with $v=N\alpha$, the error satisfies

$$
\left|u^\top\bigl(H(\delta+v)-H(\delta)\bigr)-\tfrac12\alpha^\top Q\alpha\right|
\le \frac{\sqrt{D(u)}}{6}\|v\|_2^3+\frac{h_0}{24}\sum_{i=1}^m |a_i|v_i^4.
$$

If $D(u)=0$, the error is at most $h_0\|v\|_2^4/24$. In this case every $C^2$ curve of gimbal angles $\gamma$ with $\gamma(0)=\delta$ and $\gamma'(0)=v$ satisfies

$$
\left.\frac{d^2}{ds^2}\right|_{s=0} u^\top H(\gamma(s))=\alpha^\top Q\alpha.
$$

The fourth-order bound concerns the straight increment $v$, not an arbitrary curve with initial velocity $v$.

## Depends on

- [Single-gimbal momentum and torque Jacobian](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Projection deficit of a CMG cluster](cmg-projection-deficit.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)

## Proof depends on

- [Single-gimbal rotation formula](../spacecraft-attitude-dynamics-and-control/single-gimbal-cmg-dynamics-and-torque-jacobian.md)
- [Projection deficit and the torque Jacobian](projection-deficit-and-torque-jacobian.md)
- [Zero projection deficit and singular directions of a CMG cluster](zero-deficit-and-singular-directions.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

- The projection deficit bound on the remainder for finite null-space increments.
- The acceleration-independent second variation at zero deficit.

## Sources

The momentum and angle conventions are those of the linked ATLAS page on single-gimbal dynamics. The error estimate for arbitrary projection directions and its zero-deficit specialization are derived here.
