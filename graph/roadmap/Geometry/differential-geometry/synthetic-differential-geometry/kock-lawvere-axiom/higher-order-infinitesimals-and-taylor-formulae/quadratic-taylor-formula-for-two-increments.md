# Quadratic Taylor formula for a sum of two first-order infinitesimals

Let $R$ be a commutative ring object in a cartesian closed category with finite limits.
Assume that $2$ is invertible in $R$ and that $R$ satisfies the first-order Kock–Lawvere
axiom. Write $D=\{d\in R\mid d^2=0\}$. Let $U\hookrightarrow R$ be a subobject such
that addition sends $U\times D$ into $U$.

For any map $f:U\to R$, take $x\in U$ and $d_1,d_2\in D$ and set $\delta=d_1+d_2$.
Writing $f'$ for the synthetic derivative and $f''$ for its derivative, one has

$$
f(x+\delta)=f(x)+\delta f'(x)+\frac{\delta^2}{2}f''(x).
$$

This is an identity on $U\times D\times D$. The increment is a sum of two square-zero
increments, not an arbitrary element satisfying $\delta^3=0$.

Source: Anders Kock, [*Synthetic Differential Geometry*, 2nd ed.](https://users-math.au.dk/kock/sdg99.pdf#page=20),
§I.2, condition (2.3), Proposition 2.3 and the paragraph after its proof, pp. 7–9.

## Depends on

- [The object of first-order infinitesimals](../the-kock-lawvere-axiom/first-order-infinitesimals.md)
- [The Kock–Lawvere axiom](../the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Invariance under first-order infinitesimal translations](../synthetic-differentiation/is-invariant-under-infinitesimals.md)
- [The derivative of a map of the line](../the-kock-lawvere-axiom/derivative.md)

## Proof depends on
