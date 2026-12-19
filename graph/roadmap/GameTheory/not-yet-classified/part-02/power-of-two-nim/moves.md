# Legal single-heap reductions with a global cap

On a finite list of natural heap sizes with bound $r\in\mathbb N\cup\{\infty\}$, replace one
heap of size $x$ by a natural $y\lt x$ with $x-y\le r$. With `carry` true the next bound, on
all heaps, is $x-y$. With `carry` false it is infinity, giving ordinary Nim from an unrestricted
opening. The differences are ordinary nonnegative differences since $y\lt x$.

## Sources

- Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1), 28 September 2015, §8, Theorem 22 and Corollary 23, p. 12.
