# A time bound below the input-reading threshold forces constant time

Let $T : \mathbb N \to \mathbb R_{\ge 0}$, and suppose $T(n_0)<n_0+1$ for some $n_0\in\mathbb N$. If a deterministic multi-tape or one-tape Turing machine runs in time $T(n)$, then it runs in constant time: one constant bounds its number of steps on every input.

On a word of length $n_0$ the machine makes at most $n_0$ steps. It therefore never reads the input symbol in position $n_0+1$, even on a longer word.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

None.

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), proof of Lemma 3.1, case 1 of Theorem 3.4, and case 1 of Theorem 4.2.
