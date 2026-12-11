# Morphisms of synthetic vector fields

Let $X$ and $Y$ be vector fields on objects $M$ and $N$ of a cartesian closed
category with finite limits and a commutative ring object $R$. For a square-zero
infinitesimal $d\in D=\{r\in R\mid r^2=0\}$, write $X_d$ and $Y_d$ for the
corresponding transformations of $M$ and $N$.

A **morphism of vector fields** from $(M,X)$ to $(N,Y)$ is a map $f:M\to N$
that intertwines these transformations:

$$
f\circ X_d=Y_d\circ f\qquad(d\in D).
$$

This is an internal equation: the two maps $M\times D\to N$ agree. These are
the morphisms in the category of objects equipped with a vector field.

Source: A. Kock, [*Synthetic Differential Geometry*, 2nd ed.](https://users-math.au.dk/kock/sdg99.pdf)
(2006), §I.8, Exercise 8.2 (Lawvere), p. 31, the definition preceding the exercise's example.

## Depends on

- [Vector field](vector-field.md)

## Proof depends on

None.
