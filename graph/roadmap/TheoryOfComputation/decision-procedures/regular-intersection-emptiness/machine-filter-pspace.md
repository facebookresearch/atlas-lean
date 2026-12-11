# The machine language for PSPACE

The filter $L_{\mathrm{PSPACE}}$ consists of the words $\langle M\rangle\diamond x\diamond a^n$ for which the nondeterministic Turing machine described by $\langle M\rangle$ has an accepting computation on $x$ that visits at most $n$ distinct tape positions. Here $x$ is a word over the input alphabet of $M$, $\diamond$ denotes the source’s dollar-sign separator, and the block $a^n$ writes the natural number $n$ in unary.

## Depends on

- [Encoded nondeterministic machines and their resource bounds](encoded-machines-and-resource-bounds.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §2, paragraph extending Definition 2 immediately before Theorem 1 (p. 3).
