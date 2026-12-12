# The machine language for NL

For a positive unary length $n\ge 1$, the word $\langle M\rangle\diamond x\diamond a^n$ belongs to Wolf’s machine language $L_{\mathrm{NL}}$ exactly when the nondeterministic Turing machine $M$ has an accepting computation on input $x$ that visits at most $\log n$ distinct tape positions. Here $x$ is a word over the input alphabet of $M$ and $\diamond$ denotes the source’s dollar-sign separator.

The candidate language in the proof of Theorem 1 ranges over $n\ge 0$, so it also includes the empty unary field. Definition 2 gives no separate membership convention for that field; the positive-length clause does not assign a value there.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, Definition 2 (p. 2) and the candidate language in the proof of Theorem 1 (p. 3).
