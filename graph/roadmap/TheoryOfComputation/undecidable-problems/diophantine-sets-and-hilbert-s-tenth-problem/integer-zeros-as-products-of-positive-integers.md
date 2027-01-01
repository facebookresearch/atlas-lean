# Integer zeros of a polynomial as solutions of a system of products in positive integers

There is an algorithm that, given a polynomial $f \in \mathbb Z[x_1, \dots, x_n]$ with $n \ge 1$, computes an integer $N \ge 1$, a finite set $T \subseteq \{1, \dots, N\}^3$ of triples and integers $c_0, c_1, \dots, c_N$ such that the following are equivalent:

1. $f$ has a zero in $\mathbb Z^n$;
2. there are positive integers $z_1, \dots, z_N$ with

    $$
    z_k = z_i z_j \quad \text{for all } (i, j, k) \in T, \qquad c_0 + c_1 z_1 + \dots + c_N z_N = 0 ;
    $$

3. there are nonnegative integers $z_1, \dots, z_N$ that satisfy the same equations.

## Depends on

- [Hilbert's tenth problem over a ring](hilbert-s-tenth-problem-over-a-ring.md): for $A = R = \mathbb Z$, the problem whose instances are transformed.

## Proof depends on

- [Integer zeros through differences of positive integers](integer-zeros-and-differences-of-positive-integers.md)
- [A polynomial as a linear form in products of its unknowns](a-polynomial-as-a-linear-form-in-products-of-unknowns.md), applied to the polynomial in the $2n$ new unknowns

## Expansion

The two steps under Proof depends on give the statement directly; no further steps need pages. A source check looks for a published form of the statement.

## Sources

- ATLAS, [Hilbert's tenth problem over a ring](hilbert-s-tenth-problem-over-a-ring.md), for the problem over the integers only. The equivalence is derived here.
