# Turning on one truth-table entry

Let $d\ge 2$ and $b\ge 1$. Suppose an OR-rooted depth-$d$ formula $\varphi$ computes $f:\{0,1\}^b\to\{0,1\}$, and fix an input $z$ with $f(z)=0$. Let $h$ agree with $f$ off $z$ and satisfy $h(z)=1$. Then the unrestricted choice of output gate at depth $d$ gives the leaf-size bound

$$
L_d(h)\le |\varphi|+b.
$$

## Depends on

- [Minimum leaf size of a depth-bounded formula](formula-leaf-size.md)

## Proof depends on

The indicator of a single $b$-bit assignment is an AND of $b$ literals.

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, proof of Proposition 4.2, p. 34:17 (the bound with $b=\log_2 m$ input bits).
