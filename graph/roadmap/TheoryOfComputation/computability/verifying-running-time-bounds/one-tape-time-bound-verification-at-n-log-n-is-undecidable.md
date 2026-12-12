# Verifying an Ω(n log n) time bound for one-tape machines is undecidable

Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfy both

- $T(n) \ge n + 1$ for every $n \in \mathbb{N}$, and
- $T(n) = \Omega(n \log n)$: there are $k > 0$ and $N \in \mathbb{N}$ such that $T(n) \ge k n \log n$ for every $n \ge N$.

Then $\mathrm{HALT}^1_{T(n)}$, the problem of [deciding whether a deterministic one-tape Turing machine runs in the fixed time bound $T(n)$](turing-machines-running-within-a-time-bound.md), is undecidable.

The order hypothesis is $\Omega(n\log n)$, not the strict condition $\omega(n\log n)$; in particular, a positive constant multiple of $n\log n$ has the required order. The pointwise condition $T(n) \ge n+1$ is separate and holds at every input length.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [A one-tape halting reduction within an Ω(n log n) time bound](one-tape-halting-reduction-for-n-log-n-time-bounds.md)
- [The halting problem for single-tape machines is undecidable](../halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and PDF page of the fixed version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Theorem 4.5 (p. 9), using Lemma 4.1 and Lemma 2.5.
