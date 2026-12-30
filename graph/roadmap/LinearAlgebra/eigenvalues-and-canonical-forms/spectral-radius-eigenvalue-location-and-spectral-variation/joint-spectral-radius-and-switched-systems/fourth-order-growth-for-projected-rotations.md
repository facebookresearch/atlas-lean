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

## Proof depends on

- [Joint spectral radius with a rank-one generator](joint-spectral-radius-with-a-rank-one-generator.md)

## Expansion

- The bound $|\cos(m\theta_q)|\le\cos(\pi/q)$ for every positive integer $m$ not divisible by $q$.
- The exact value $a_q\max\{1,d_q^{-1/q}\}$ of the joint spectral radius whenever $d_q>\cos(\pi/q)$.

## Sources

- The limit is derived here. [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md) supplies the norm-limit convention.
