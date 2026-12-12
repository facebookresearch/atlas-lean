# Undecidability of one-tape time-bound class verification

Let $\mathcal F$ be a class of functions $\mathbb N\to\mathbb R_{\ge 0}$ containing arbitrarily large constants: for every $K\in\mathbb N$, some constant function $n\mapsto c$ with $c\ge K$ belongs to $\mathcal F$. For this fixed class, the problem $\mathrm{HALT}^{1}_{\mathcal F}$ is undecidable. Its input is the encoding of a deterministic one-tape Turing machine $M$. It asks whether there is **one** $T\in\mathcal F$ such that on every input word $w$, $M$ halts within $T(|w|)$ steps. Accepting and rejecting both count as halting.

Let $F$ consist of the $T\in\mathcal F$ with $T(n)\ge n+1$ for every $n$. If no $T\in F$ is $\Omega(n\log n)$, Gajser simulates a one-tape machine $H$ on the empty word for up to $|w|$ steps. If $H$ halts in fewer steps, the new machine halts immediately; otherwise it takes extra steps and halts, with at least $n\log_2 n$ extra steps on inputs of length $n\ge 2$. It runs in constant time exactly when $H$ halts on the empty word. A bound outside $F$ forces constant time, while no bound in $F$ can cover the extra steps when $H$ never halts.

If some $T\in F$ is $\Omega(n\log n)$, the one-tape nonhalting reduction produces a machine that runs in time $T(n)$ exactly when $H$ does not halt on the empty word, and that fails to halt on some input otherwise.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [Halting on the empty input is undecidable for one-tape machines](one-tape-halting-on-empty-input.md)
- [A time bound below the input-reading threshold forces constant time](subthreshold-bound-forces-constant-time.md)
- [A one-tape time-bound reduction from nonhalting](one-tape-nonhalting-time-reduction.md)

## Sources

- David Gajser, [*Verifying time complexity of Turing machines*](https://doi.org/10.1016/j.tcs.2015.07.028), **Theoretical Computer Science** 600 (2015), 86–97. See [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §4.1, Theorem 4.2 and its proof.
