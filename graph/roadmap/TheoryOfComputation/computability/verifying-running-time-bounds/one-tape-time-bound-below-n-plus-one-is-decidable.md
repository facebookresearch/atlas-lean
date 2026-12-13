# A one-tape time bound below n+1 at one length is decidable

Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$. If there is an $n_0 \in \mathbb{N}$ such that

$$T(n_0) < n_0 + 1,$$

then $\mathrm{HALT}^1_{T(n)}$, the problem of [deciding whether a deterministic one-tape Turing machine runs in the fixed time bound $T(n)$](turing-machines-running-within-a-time-bound.md), is decidable.

The inequality is strict and is required at only one input length. It is the complementary pointwise case to the hypothesis $T(n) \ge n+1$ for every $n$ in the undecidability theorem for bounds of order $\Omega(n\log n)$.

## Proof sketch

A machine that makes at most $T(n_0) < n_0+1$ steps on every input of length $n_0$ cannot inspect an $(n_0+1)$-st input symbol. After checking its finitely many computations on inputs of length at most $n_0$, its behavior on every longer input is therefore determined by one of finitely many length-$n_0$ prefixes. The remaining comparison with the fixed function $T$ has only finitely many possible running-time values. This gives a decision procedure; the source observes that the proof is the same as for multi-tape machines.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the fixed version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Proposition 4.6 (p. 9), referring to the proof of Lemma 3.1 (p. 5).
