# Undecidability of multi-tape time-bound class verification

Let $\mathcal F$ be a class of functions $\mathbb N\to\mathbb R_{\ge 0}$ containing arbitrarily large constants: for every $K\in\mathbb N$, some constant function $n\mapsto c$ with $c\ge K$ belongs to $\mathcal F$. For this fixed class, the problem $\mathrm{HALT}_{\mathcal F}$ is undecidable. Its input is the encoding of a deterministic multi-tape Turing machine $M$. It asks whether there is **one** $T\in\mathcal F$ such that on every input word $w$, $M$ halts within $T(|w|)$ steps. Accepting and rejecting both count as halting.

Gajser splits the proof according to whether some $T\in\mathcal F$ satisfies $T(n)\ge n+1$ for every $n$. If none does, a machine bounded by a member of $\mathcal F$ runs in constant time. Given a one-tape machine $H$, the constructed machine simulates $H$ on the empty word for up to $|w|$ steps. It halts immediately if $H$ halts in fewer steps; otherwise it takes at least one extra step and halts. It runs in constant time exactly when $H$ halts on the empty word.

If such a $T$ exists, the nonhalting reduction instead produces a machine that runs in time $n+1$ exactly when $H$ does not halt on the empty word, and that fails to halt on some input otherwise.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [Halting on the empty input is undecidable for one-tape machines](one-tape-halting-on-empty-input.md)
- [A time bound below the input-reading threshold forces constant time](subthreshold-bound-forces-constant-time.md)
- [A multi-tape time-bound reduction from nonhalting](multi-tape-nonhalting-time-reduction.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §3, Theorem 3.4 and its proof.
