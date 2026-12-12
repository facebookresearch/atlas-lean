# Turning on one truth-table entry

Let $d\ge 2$ and $b\ge 1$. Suppose an OR-rooted depth-$d$ formula $\varphi$ computes a nonconstant function $f:\{0,1\}^b\to\{0,1\}$. Fix an input $z$ with $f(z)=0$, and let $h$ agree with $f$ off $z$ and satisfy $h(z)=1$. If $h$ is also nonconstant, its minimum leaf size, with either output gate allowed, satisfies

$$
L_d(h)\le |\varphi|+b.
$$

## Depends on

- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)

## Proof depends on

The indicator of a single $b$-bit assignment is an AND of $b$ literals.

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, proof of Proposition 4.2, p. 34:17 (the bound with $b=\log_2 m$ input bits).
