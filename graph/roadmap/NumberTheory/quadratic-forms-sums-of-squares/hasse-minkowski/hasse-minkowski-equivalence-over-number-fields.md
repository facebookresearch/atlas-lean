# Hasse–Minkowski theorem for equivalence over number fields

Let $K$ be a number field, and for each place $v$ of $K$, finite or infinite, let $K_v$ be the completion of $K$ at $v$. Two nondegenerate quadratic forms $f$ and $g$ in $n \ge 1$ variables with coefficients in $K$ are equivalent over $K$, that is, $g(x) = f(Ax)$ for an invertible $n \times n$ matrix $A$ with entries in $K$, if and only if they are equivalent over $K_v$ for every place $v$.

## Depends on

- [Places of a number field](../../algebraic-number-theory/adeles-class-field-theory/places-of-a-number-field/place.md)

## Proof depends on

- [Hasse–Minkowski theorem over number fields](hasse-minkowski-over-number-fields.md)

## Expansion

This page is still to be broken down. The proof goes by induction on $n$. A value $a \ne 0$ of $f$ over $K$ is a value of $g$ over every $K_v$, so by the statement on representations it is a value of $g$ over $K$. Splitting off the form $a x_1^2$ from both and cancelling it over each $K_v$ leaves two forms in $n - 1$ variables that are again equivalent over every $K_v$. A good expansion has a page for Witt's cancellation theorem over a field of characteristic other than $2$, which this step uses.

## Sources

- H. Hasse, *Äquivalenz quadratischer Formen in einem beliebigen algebraischen Zahlkörper*, J. Reine Angew. Math. 153 (1924), 158–162.
- O. T. O'Meara, *Hilbert's eleventh problem: The arithmetic theory of quadratic forms*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 379–400.
