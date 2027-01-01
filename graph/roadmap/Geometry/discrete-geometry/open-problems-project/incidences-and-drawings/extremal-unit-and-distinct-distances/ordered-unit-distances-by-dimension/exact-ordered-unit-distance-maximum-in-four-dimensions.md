# Exact maximum of ordered unit-distance pairs in four dimensions

Let $f_4(n)$ be the maximum number of ordered pairs at Euclidean distance one among $n$ distinct points in $\mathbb{R}^4$. For every integer $n\ge5$,

$$
f_4(n)=
\begin{cases}
2\lfloor n^2/4\rfloor+2n,&\text{if }8\mid n\text{ or }10\mid n,\\
2\lfloor n^2/4\rfloor+2n-2,&\text{otherwise}.
\end{cases}
$$

## Depends on

- [Maximum number of ordered unit-distance pairs](maximum-ordered-unit-distance-pairs.md): the ordered count. The result cited below counts unordered pairs, so both cases are doubled.

## Proof depends on


- The exact unordered four-dimensional result of Brass using Van Wamelen's number-theoretic result, as reported by Swanepoel in §1.1. The [two-circle construction](../unit-distance-pairs-from-two-orthogonal-circles.md) gives a lower bound from the cross-circle pairs, not the proof of this exact maximum.
- [Four-dimensional unit-distance construction for multiples of eight](four-dimensional-unit-distance-squares.md)
- [Ordered and unordered unit-distance counts](../../../../part-01/distinct-and-unit-distances/ordered-and-unordered-unit-distance-counts.md)

## Expansion

For every integer $n\ge5$, record the upper bound for arbitrary $n$-point subsets of $\mathbb R^4$: at most $\lfloor n^2/4\rfloor+n$ unordered unit-distance pairs if $8\mid n$ or $10\mid n$, and at most $\lfloor n^2/4\rfloor+n-1$ if neither divides $n$. The inscribed-square construction attains the first bound when $8\mid n$. Record constructions attaining that same bound when $10\mid n$ but $8\nmid n$, and attaining the second bound when neither divisor applies. Each unordered unit-distance pair contributes exactly two ordered pairs.

## Sources

- K. J. Swanepoel, [*Unit distances and diameters in Euclidean spaces*](https://doi.org/10.1007/s00454-008-9082-x), *Discrete & Computational Geometry* 41 (2009), 1–27, §1.1, p. 2 (the paragraph giving $u_4(n)$ and crediting Brass and Van Wamelen); [author's manuscript](https://arxiv.org/abs/0707.0213v1).
