# Differentiating parallel transport back to a fixed fibre

**Theorem (Robbin and Salamon, §3.1, Theorem 3.4(vi) and its normal-bundle extension).** Let $I\subset\mathbb R$ be an interval with nonempty interior and $\gamma:I\to M$ a smooth curve in a smooth submanifold $M\subset\mathbb R^n$. Derivatives at endpoints included in $I$ are one-sided. Let $B(t)=T_{\gamma(t)}M$ for every $t\in I$, or let $B(t)=(T_{\gamma(t)}M)^\perp$ for every $t\in I$. For a smooth field $w:I\to\mathbb R^n$ with $w(t)\in B(t)$, set $D_Bw(t)=P_{B(t)}\dot w(t)$, where $P_{B(t)}:\mathbb R^n\to B(t)$ is orthogonal projection. For $s,t\in I$, define $U_B(t,s):B(s)\to B(t)$ by taking $v\in B(s)$ to the value at time $t$ of the unique field $z$ in the chosen bundle satisfying $D_Bz=0$ and $z(s)=v$. Then for each fixed $s\in I$,

$$
\frac{d}{dt}\bigl(U_B(s,t)w(t)\bigr)=U_B(s,t)D_Bw(t).
$$

Extend an orthonormal basis of $B(s)$ to parallel fields $e_1(t),\ldots,e_r(t)$, where $r=\dim B(s)$. Their pairwise inner products are constant: each $\dot e_i(t)$ is orthogonal to $B(t)$, so both terms in the derivative of $\langle e_i(t),e_j(t)\rangle$ vanish. Since $B(t)$ has dimension $r$, these fields form an orthonormal basis at each time. Write $w(t)=\sum_{i=1}^r a_i(t)e_i(t)$ with smooth coefficients $a_i(t)=\langle w(t),e_i(t)\rangle$. Projecting the derivative removes the terms $a_i(t)\dot e_i(t)$, so $D_Bw(t)=\sum_{i=1}^r\dot a_i(t)e_i(t)$. Transport back to $s$ is linear and sends each $e_i(t)$ to $e_i(s)$. Differentiating the transported field in that fixed basis gives the displayed identity.

## Depends on

- [Covariant differentiation along a path](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)
- [Existence and uniqueness for a globally Lipschitz ODE](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): the tangent parallel-field equation is a linear ODE in a local frame.
- [Tangent and normal parallel transport along a path in Euclidean space](tangent-and-normal-parallel-transport.md)

## Sources

- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §3.1, Theorem 3.3, pp. 134–136; Theorem 3.4(i), (iii), (v)–(vi) and the parallel-frame proof, pp. 136–138; normal-bundle extension, p. 141.
