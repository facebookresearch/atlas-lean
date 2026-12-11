# Morphisms of synthetic vector fields

Work internally in synthetic differential geometry with geometric line $R$, a
commutative $\mathbb Q$-algebra satisfying the Kock–Lawvere axiom. Let $X$ and
$Y$ be vector fields on $M$ and $N$, respectively. For each square-zero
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
(2006), §I.1, pp. 2–3 (the geometric line and Axiom 1), and §I.8, Exercise 8.2
(Lawvere), p. 31 (the definition preceding the exercise's example).

## Depends on

- [The Kock–Lawvere axiom](../../kock-lawvere-axiom/the-kock-lawvere-axiom/kock-lawvere-axiom.md)
- [Vector field](vector-field.md)

## Proof depends on

None.
