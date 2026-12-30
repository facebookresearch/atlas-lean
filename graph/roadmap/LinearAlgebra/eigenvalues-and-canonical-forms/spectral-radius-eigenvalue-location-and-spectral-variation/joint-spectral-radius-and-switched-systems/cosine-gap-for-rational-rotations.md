# Cosine gap for rational rotations

Let $p,q$ be coprime integers with $1\le p<q$ and put $\theta=p\pi/q$. For every positive integer $m$,

$$
\begin{aligned}
q\mid m &\implies |\cos(m\theta)|=1,\\
q\nmid m &\implies |\cos(m\theta)|\le \cos(\pi/q).
\end{aligned}
$$

In the second case equality holds exactly when $mp\equiv 1$ or $mp\equiv-1\pmod q$. The two residue classes coincide for $q=2$.

## Depends on

None.

## Proof depends on

- [Bézout coefficients are modular inverses](../../../../NumberTheory/congruences/congruences-modular-arithmetic/modular-inverses-from-the-euclidean-algorithm/bezout-coeffs-are-inverses.md)

## Expansion

Use the residue of $mp$ modulo $q$ and its distance from the nearer endpoint of $[0,q]$. Apply `Real.strictAntiOn_cos` on $[0,\pi]$.

## Sources

Derived here.
