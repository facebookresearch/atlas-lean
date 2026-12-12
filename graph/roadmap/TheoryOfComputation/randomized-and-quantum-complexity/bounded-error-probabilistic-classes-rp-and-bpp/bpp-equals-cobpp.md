# BPP equals coBPP

For every language $L$ of finite bitstrings, $L$ belongs to $\mathsf{BPP}$ if and only if its complement $\overline L$ belongs to $\mathsf{BPP}$. Equivalently, $\mathsf{BPP}=\mathsf{coBPP}$.

## Proof sketch

A BPP verifier accepts with probability at least $2/3$ on members and at most $1/3$ on nonmembers. These bounds are symmetric: negating the verifier's answer gives a verifier for the complement. The polynomial-time obligation concerns the same pair of inputs (the input string and the random string): the new verifier is the composition of the original verifier with Boolean negation.

## Depends on

- [BPP](../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [The complement class of a decision complexity class](complement-class.md)
- [Language of a decision problem](../../complexity-classes/time-and-space-complexity-classes/lang-of.md)

## Proof depends on

- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Boolean negation is polynomial-time computable](polynomial-time-boolean-negation.md)
- [Polynomial-time functions are closed under composition](../../turing-machines/multi-tape-and-multi-stack/composition-of-multi-stack-machines/comp-2.md)

## Sources

- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/), web draft of January 8, 2007: [Definition 7.4](https://theory.cs.princeton.edu/complexity/book.pdf#page=133) gives the random-string verifier; [§7.7, first sentence of the proof of Theorem 7.18](https://theory.cs.princeton.edu/complexity/book.pdf#page=143) uses the equality $\mathsf{BPP}=\mathsf{coBPP}$.
- Dan Spielman, [*Advanced Complexity Theory*, lecture 7](https://courses.cs.duke.edu/spring07/cps240/lectures/Spielman/lecture7.pdf), March 1, 2001, note after Theorem 2: the equality follows from the symmetry of the BPP definition.
