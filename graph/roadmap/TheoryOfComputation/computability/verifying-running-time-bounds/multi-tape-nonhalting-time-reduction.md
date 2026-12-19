# A multi-tape time-bound reduction from nonhalting

Fix $T : \mathbb N\to\mathbb R_{\ge 0}$ with $T(n)\ge n+1$ for every $n$. There is an algorithm which takes a deterministic one-tape Turing machine $H$ and returns a deterministic multi-tape machine $M$ such that the following are equivalent:

1. $H$ does not halt on the empty word.
2. $M$ runs in time $n+1$.
3. $M$ runs in time $T(n)$.
4. $M$ halts on every input.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

None.

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §3, Lemma 3.2.
