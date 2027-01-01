# Shell estimate and tangent motion for a moving-ball union

Fix $m\ge 2$, $N\ge 1$, and positive radii $r_1,\ldots,r_N$. For configurations $x,y\in(\mathbb R^m)^N$, let $U_x=\bigcup_{i=1}^N B(x_i,r_i)$, where $B(x_i,r_i)$ is the closed ball of radius $r_i$ about $x_i$. Let $V(x)=\operatorname{Vol}_m(U_x)$, $\omega_m=\operatorname{Vol}_m(B(0,1))$, and $\delta=\max_{1\le i\le N}\|x_i-y_i\|$. Then

$$
|V(x)-V(y)|\le \omega_m\sum_{i=1}^N\bigl((r_i+\delta)^m-r_i^m\bigr).
$$

If $c$ is a smooth motion of the centers on an open interval and $t_0$ is in the interval, set $\ell_i(t)=c_i(t_0)+(t-t_0)c_i'(t_0)$. Then $V(c(t))$ is differentiable at $t_0$ if and only if $V(\ell(t))$ is, and their derivatives there agree. The radii are fixed throughout. Neither assertion requires distinct centers.

## Depends on

- [Euclidean volume](../../../../convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md).

## Proof depends on

- Monotonicity and finite subadditivity of Euclidean volume, and scaling of the volume of a Euclidean ball under dilation.
- [Taylor's theorem with remainder](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md), applied to the finitely many scalar coordinates of the center motion.

## Expansion

Record the finite union-to-shell inclusion and the difference-quotient step with the same evaluation time in both motions. The shell bound depends on the radii and the maximum displacement, not on regularity or combinatorial type of the union boundary.

## Sources

- B. Csikós, [*On the Volume of the Union of Balls*](https://link.springer.com/content/pdf/10.1007/PL00009395.pdf), *Discrete Comput. Geom.* 20 (1998), 449–461, §2, pp. 450–451, Lemma 2.1 and its shell estimate, and Corollary 2.2.
