# Fourth-order growth for projected rotations

Let $q$ tend to infinity through an infinite set of integers $q\ge 2$. For each $q$, choose an integer $1\le p_q<q$ coprime to $q$. Let $R_q$ be the counterclockwise rotation of $\mathbb R^2$ through $\theta_q=p_q\pi/q$, and let $P$ be orthogonal projection onto the first coordinate axis.

Suppose the positive real numbers $a_q,d_q$ satisfy

$$
q^4(1-a_q)\longrightarrow\alpha,\qquad
q^3(1-d_q)\longrightarrow\beta
$$

for some $\alpha,\beta\in\mathbb R$. Then the [joint spectral radius](joint-spectral-radius-of-a-finite-matrix-family.md) of the pair satisfies

$$
q^4\left(\rho\left(\frac{a_q}{d_q}P R_q,\ a_q R_q\right)-1\right)
\longrightarrow \max\{0,\beta\}-\alpha.
$$

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Real planar rotation matrices](../../../special-matrices/rotation-matrices/real-planar-rotation-matrices.md)

## Proof depends on

- [Exact radius for a projected rational rotation](exact-radius-for-a-projected-rational-rotation.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [First-order bound for log(1 + x)](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/abs-log-one-add-sub-linear-le.md)
- [Quadratic bound for the exponential remainder](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/abs-exp-sub-one-sub-id-le.md)

## Expansion

Show that $q^2(d_q-\cos(\pi/q))\to\pi^2/2$. For the remaining limit apply the logarithm estimate at $d_q-1$ and the exponential estimate at $-\log(d_q)/q$. Use continuity of the maximum at zero rather than assuming that $d_q-1$ has constant sign.

## Sources

- The limit is derived here. [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md) supplies the norm-limit convention.
