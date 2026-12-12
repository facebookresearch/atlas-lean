# Fixed-bound multi-tape verification is undecidable exactly at the n + 1 threshold

For a fixed nonnegative real time bound, verification for deterministic multi-tape machines has a sharp pointwise threshold at $n+1$.

**Theorem.** Fix any function $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$. Let $\mathrm{HALT}_{T(n)}$ be the set of canonical encodings of deterministic multi-tape Turing machines, with a read-only input tape and finitely many two-way-infinite work tapes, that make at most $T(n)$ steps on every input of length $n$. Then $\mathrm{HALT}_{T(n)}$ is undecidable if and only if

$$
T(n) \ge n+1 \qquad\text{for every }n \in \mathbb{N}.
$$

Equivalently, $\mathrm{HALT}_{T(n)}$ is decidable if and only if $T(n_0) < n_0+1$ for some $n_0 \in \mathbb{N}$. Thus equality at $n+1$ is already on the undecidable side, while a strict dip below $n+1$ at one input length is on the decidable side.

The function $T$ is a fixed parameter of the decision problem: an instance contains only the machine encoding, not an encoding of $T$. The theorem assumes neither that $T$ is computable nor that it is monotone.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Fixed-bound multi-tape verification](time-bounded-by-real-3.md)
- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Fixed-bound multi-tape verification is decidable if the bound dips below n + 1](fixed-bound-multi-tape-verification-below-n-plus-one.md)
- [Empty-input nonhalting reduces to n + 1 multi-tape running time](empty-input-nonhalting-reduces-to-n-plus-one-multi-tape-time.md)
- [Halting on the empty input is undecidable for one-tape machines](halting-on-empty-input-for-one-tape-machines.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 2, "Models used" and "Definitions of problems", and Section 3, Theorem 3.3 with Lemmas 3.1 and 3.2.
