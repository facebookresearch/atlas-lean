# Fixed-bound multi-tape verification is decidable if the bound dips below n + 1

For a fixed time bound, falling strictly below $n+1$ at even one input length makes verification decidable.

**Lemma.** Fix a function $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$. Let $\mathrm{HALT}_{T(n)}$ be the set of canonical encodings of deterministic multi-tape Turing machines such that, for every $n \in \mathbb{N}$ and every input word $w$ of length $n$, the machine makes at most $T(n)$ steps on $w$. If there is an $n_0 \in \mathbb{N}$ such that $T(n_0) < n_0 + 1$, then $\mathrm{HALT}_{T(n)}$ is decidable.

Here $T$ is fixed as part of the decision problem; only the machine encoding is an input. The strict inequality need hold at only one input length.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Expansion

Break the proof down inside the source's machine model. First add the short-prefix lemma: after checking every input of length at most $n_0$, a machine meeting the bound at $n_0$ cannot read the $(n_0+1)$-st input symbol, so its running time on a longer input is bounded by the maximum $T_w$ attained on the finitely many words of length $n_0$. Then add the finite tail-table lemma: because $T$ is fixed and the integer $T_w$ has only finitely many possible values at most $T(n_0)$, a decider can hard-code, for each possible $T_w$, whether $T_w \le T(n)$ for every $n>n_0$. This finite table is why the argument assumes neither a computable presentation of $T$ nor a uniform input encoding for it.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.1 and its proof.
