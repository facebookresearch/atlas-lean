# Parametrizing a conic by projection from a point

Let $C$ be a nonsingular conic in the projective plane $\mathbb P(V)$ over a field of characteristic different from two. Fix a point $A$ of $C$ and a projective line $L$ not through $A$. There is a bijection $f:L\to C$: for $X\in L$, take the second intersection of the line $AX$ with $C$, taking $A$ itself when $AX$ is tangent at $A$.

Explicitly, let $B$ be a nondegenerate symmetric bilinear form defining $C$, and choose representative vectors $a$ and $x$ for $A$ and $X$. Then $f(X)$ is the projective point represented by

$$
B(x,x)a-2B(a,x)x.
$$

The inverse sends a point $Y\ne A$ of $C$ to the intersection of $AY$ with $L$. It sends $A$ to the intersection of the tangent at $A$ with $L$.

Source: Nigel Hitchin, [*Projective Geometry*, “Quadrics”](https://people.maths.ox.ac.uk/hitchin/files/LectureNotes/Projective_geometry/Chapter_2_Quadrics.pdf#page=6), Oxford lecture notes (January 2003 PDF), §3.3, Theorem 11 and equation (4), pp. 28–29; stated here in characteristic different from two.

## Depends on

- [Nondegenerate projective conic and pole-polar duality](nondegenerate-projective-conic.md)

## Proof depends on

- [The projective plane over a field](../projective-spaces-and-incidence/projective-plane-over-a-field.md)
