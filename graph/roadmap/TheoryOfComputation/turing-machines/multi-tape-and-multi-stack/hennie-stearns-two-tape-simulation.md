# Hennie–Stearns theorem: O(T log T) two-tape simulation of multi-tape Turing machines

Any multi-tape Turing machine can be simulated by a two-tape Turing machine with at most a logarithmic multiplicative time overhead.

**Theorem (Hennie and Stearns, 1966).** Let $M$ be a deterministic $k$-tape Turing machine ($k \ge 1$) running in time $T(n) \ge n$ on every input of length $n$. Then there exists a deterministic $2$-tape Turing machine $M'$ (with two read/write work tapes, one initially holding the input) that decides the same language and computes the same output as $M$ in time $O(T(n) \log T(n))$, where the implicit constant depends only on $k$ and the alphabet size of $M$.

When head-movement obliviousness is additionally required, Pippenger and Fischer (1979) proved that an oblivious $2$-tape Turing machine also simulates $M$ in time $O(T(n) \log T(n))$.

## Depends on

- [Deterministic time classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Proof depends on

- [Deterministic time classes on multi-tape machines](../../complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)

## Expansion

Construct the Hennie–Stearns segmented tape representation on one main work tape (with exponentially growing blocks $B_0, B_1, \dots$ of size $2^i$ flanking the stationary simulated head, each block empty, half-full, or full) and one auxiliary scratch tape. Prove the amortized rebalancing invariant: block $B_i$ is shifted at most once every $2^i$ simulated steps at cost $O(2^i)$, yielding $O(\log T)$ amortized work per simulated step and $O(T \log T)$ total time. Package the oblivious head-movement corollary as a companion theorem.

## Sources

- F. C. Hennie and R. E. Stearns, "Two-tape simulation of multitape Turing machines", *Journal of the ACM* 13(4) (1966), 533–546.
- N. Pippenger and M. J. Fischer, "Relations among complexity measures", *Journal of the ACM* 26(2) (1979), 361–381.
