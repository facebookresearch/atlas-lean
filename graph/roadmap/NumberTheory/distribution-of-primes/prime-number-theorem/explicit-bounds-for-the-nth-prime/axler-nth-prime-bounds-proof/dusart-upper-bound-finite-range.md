# Finite range of Dusart's upper bound for the $n$th prime

Let $p_n$ be the $n$th prime, with $p_1=2$, and let $\log$ denote the natural logarithm. For every integer $n$ with

$$
688383\le n\le3278840,
$$

one has

$$
p_n\le n\left(\log n+\log\log n-1+\frac{\log\log n-2}{\log n}\right).
$$

These primes lie between $p_{688383}=10384261$ and $6\cdot10^7$. The bound fails at $n=688382$, where $p_n=10384259$.

## Depends on

- [The $m$-th prime, counted from one](../../../prime-gaps-short-intervals/bonse-s-inequality/prime-nth.md), for $p_n$
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

None. The proof is a finite computation.

## Expansion

Turn the finite computation into one that a proof assistant can check. The right side increases with $n$ in this range. So the indices can be covered by a chain of intervals: from a first index $n$ the interval goes up to the last $j$ for which $p_j$ is at most a rational lower bound of the right side at $n$. With lower bounds rounded down to integers a chain of $10240$ intervals covers the range.

## Sources

The statement is derived here by computation.
