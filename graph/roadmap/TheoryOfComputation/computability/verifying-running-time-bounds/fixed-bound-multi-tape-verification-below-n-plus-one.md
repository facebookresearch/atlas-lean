# Fixed-bound multi-tape verification is decidable if the bound dips below n + 1

For a fixed time bound, falling strictly below $n+1$ at even one input length makes verification decidable.

**Lemma.** Fix a function $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$. Let $\mathrm{HALT}_{T(n)}$ be the set of canonical encodings of deterministic multi-tape Turing machines that make at most $T(n)$ steps on every input of length $n$. If there is an $n_0 \in \mathbb{N}$ such that $T(n_0) < n_0 + 1$, then $\mathrm{HALT}_{T(n)}$ is decidable.

Here $T$ is fixed as part of the decision problem; only the machine encoding is an input. The strict inequality need hold at only one input length.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Fixed-bound multi-tape verification](time-bounded-by-real-3.md)
- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.1 and its proof.
