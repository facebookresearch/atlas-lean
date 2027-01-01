# The clocked simulation is computable on codes of machines

An algorithm turns the code of a deterministic one-tape Turing machine $H$ into the code of its [clocked simulation](clocked-simulation-on-the-empty-input.md) $\tilde{H}$.

Number the input letters of a machine and then its other nonblank tape symbols, and separately its non-halting states, by initial segments of $\mathbb{N}$, the initial state first. Encode the one-tape machines numbered in this way, and likewise the multi-tape machines, as natural numbers by structural encodings: these list how many input letters, tape symbols and non-halting states there are, for a multi-tape machine also how many work tapes, and the entries of the transition table; they are primitive recursive and have primitive recursive decodings. Write $\langle M \rangle$ for the code of a numbered machine $M$. The clocked simulation of a numbered machine $H$ is numbered as follows: the symbols and the states of $H$ keep their numbers, and the new state $\infty$ comes right after the states of $H$.

**Lemma.** There is a [computable](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md) function $F : \mathbb{N} \to \mathbb{N}$ such that $F(\langle H \rangle) = \langle \tilde{H} \rangle$ for every numbered deterministic one-tape Turing machine $H$.

Nothing is claimed about $F$ at numbers that are not codes of one-tape machines. The source fixes no encoding; the page assumes encodings of this kind.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)
- [Clocked simulation of a one-tape machine on the empty input](clocked-simulation-on-the-empty-input.md)
- [Unary primitive-recursive functions](../../primitive-recursive-functions/primitive-recursion-with-a-parameter.md)
- [Turing computable equals recursive](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Computable functions are closed under composition](../../computable-functions-are-closed-under-composition.md)

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Lemma 3.2 (p. 6), by which an algorithm makes the multi-tape machine from the one-tape machine, and Section 2, footnote 5 (p. 4), on the encoding of machines.
