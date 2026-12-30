# Exact radius for a projected rational rotation

Let $p,q$ be coprime integers with $1\le p<q$ and put $\theta=p\pi/q$. Let $R$ be the counterclockwise rotation matrix through $\theta$ and $P=\operatorname{diag}(1,0)$. For real $a>0$ and $d>\cos(\pi/q)$ one has

$$
\rho\bigl((a/d)PR,\ aR\bigr)=a\max\{1,d^{-1/q}\},
$$

where $\rho$ denotes the joint spectral radius. For $d<1$ the product $((a/d)PR)(aR)^{q-1}$ has spectral radius equal to the $q$-th power of this value. For $d\ge1$ the matrix $aR$ alone attains the joint spectral radius.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [Real planar rotation matrices](../../../special-matrices/rotation-matrices/real-planar-rotation-matrices.md)

## Proof depends on

- [Joint spectral radius with a rank-one generator](joint-spectral-radius-with-a-rank-one-generator.md)
- [Cosine gap for rational rotations](cosine-gap-for-rational-rotations.md)
- [Identities of planar rotation matrices](../../../special-matrices/rotation-matrices/rotation-matrix-identities.md)
- [Spectral radius of a rank-one matrix](../spectral-radius-vec-mul-vec.md)

## Expansion

Separate multiples of $q$ in the rank-one formula. When $d>1$, the supremum over those multiples need not be attained, so keep the singleton term.

## Sources

Derived here.
