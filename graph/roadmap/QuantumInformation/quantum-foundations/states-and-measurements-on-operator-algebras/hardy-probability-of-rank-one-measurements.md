# The Hardy probability of rank-one measurements on two qubits

Let $\psi\in\mathbb C^2\otimes\mathbb C^2$ be a unit vector, and let $E^x_1$ and $F^y_1$ be the orthogonal projections onto the lines of unit vectors $a_x$ and $b_y$ in $\mathbb C^2$, for $x,y\in\{0,1\}$, with $E^x_0=I-E^x_1$ and $F^y_0=I-F^y_1$. Let $a_1^\perp$ and $b_1^\perp$ be unit vectors orthogonal to $a_1$ and $b_1$, and put

$$
X=|\langle a_1\otimes b_1^\perp,\psi\rangle|^2,\qquad Y=|\langle a_1^\perp\otimes b_1,\psi\rangle|^2,\qquad Z=|\langle a_1^\perp\otimes b_1^\perp,\psi\rangle|^2 .
$$

For real numbers $X,Y,Z\ge0$ let $h(X,Y,Z)=\dfrac{XYZ}{(X+Z)(Y+Z)}$ if $X+Z>0$ and $Y+Z>0$, and $h(X,Y,Z)=0$ otherwise.

1. If the behaviour $P(a,b\mid x,y)=\langle\psi,(E^x_a\otimes F^y_b)\psi\rangle$ satisfies [Hardy's conditions](hardy-conditions.md), then $X+Y+Z=1$ and $P(1,1\mid0,0)=h(X,Y,Z)$.
2. For all $X,Y,Z\ge0$ with $X+Y+Z=1$ there are a unit vector $\psi$ and unit vectors $a_x,b_y$ as above with these values of $X,Y,Z$ for which the behaviour satisfies Hardy's conditions.

## Depends on

- [Hardy's conditions and the Hardy probability](hardy-conditions.md)
- [Orthogonal projection onto the line of a unit vector](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Proof depends on

- [Orthonormal basis of a completed Hilbert tensor product](../../../Analysis/hilbert-spaces/orthogonal-systems-and-general-orthogonal-series/cartesian-hermite-eigenbases/orthonormal-basis-of-tensor-product.md), for the basis $a_1\otimes b_1$, $a_1\otimes b_1^\perp$, $a_1^\perp\otimes b_1$, $a_1^\perp\otimes b_1^\perp$
- [The quadratic form of an orthogonal projection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/quadratic-form-of-an-orthogonal-projection.md)

## Expansion

Compare the formula with the cited article.

## Sources

- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668, https://doi.org/10.1103/PhysRevLett.71.1665 (not read; unverified): background.

The statement in this form and its proof are derived here.
