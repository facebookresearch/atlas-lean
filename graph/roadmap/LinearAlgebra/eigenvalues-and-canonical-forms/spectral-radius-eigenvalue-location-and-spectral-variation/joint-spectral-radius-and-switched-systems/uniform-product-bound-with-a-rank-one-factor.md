# Uniform product bound with a rank-one factor

Let $B$ be a real $n\times n$ matrix, $n\ge1$, and let $A=uv^{\mathsf T}$ for nonzero column vectors $u,v\in\mathbb R^n$. Use the Euclidean operator norm. Suppose $r>\rho(B)$, where $\rho(B)$ is the joint spectral radius of the singleton family, and

$$
|v^{\mathsf T}B^j u|\le r^{j+1}\qquad(j\ge0).
$$

Then $D=\sup_{j\ge0} r^{-j}\|B^j\|$ is finite, and every product $P$ of length $m\ge1$ in $A,B$ containing at least one copy of $A$ satisfies

$$
\|P\|\le D^2\|A\|r^{m-1}.
$$

Only the two end runs of $B$ contribute factors of $D$.

## Depends on

- [Joint spectral radius of a finite matrix family](joint-spectral-radius-of-a-finite-matrix-family.md)
- [The operator norm as the infimum of uniform bounds](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)

## Proof depends on

- [Products between rank-one factors](products-between-rank-one-factors.md)

## Expansion

Use the norm limit to bound the tail defining $D$. Separate the finitely many earlier powers, including $B^0$.

## Sources

Derived here.
