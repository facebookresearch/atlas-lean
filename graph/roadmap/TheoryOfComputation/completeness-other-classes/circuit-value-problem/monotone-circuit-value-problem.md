# The Monotone Circuit Value Problem

A well-formed fan-in-two monotone encoded Boolean circuit on $n$ inputs is a nonempty finite list
$C = (g_0, \dots, g_{m-1})$ of encoded circuit gates, each a $(\mathrm{kind}, \mathrm{references})$ pair,
whose decoded flat Boolean circuit on $n$ inputs is well formed (every decoded gate references only strictly
earlier gates), is monotone (every decoded gate is an input variable $x_i$ with $i < n$, an AND gate, or an
OR gate, with no constant, NOT, or modular gates), and has every AND gate and every OR gate of exact fan-in
two (each takes a list of two references to strictly earlier gates, not necessarily distinct).

Use a self-delimiting bitstring encoding of triples $(n, C, a)$ with binary indices, an explicit list
of gates and a list of input bits. Validation, parsing and construction take logarithmic space.
The Monotone Circuit Value Problem ($\mathrm{MCVP}$) accepts a bitstring $x$ exactly when $x$ decodes
under this encoding to a natural number
$n$, a well-formed fan-in-two monotone encoded Boolean circuit $C$ on $n$ inputs, and a list $a$ of $n$
booleans such that the evaluation of $C$ on $a$ has its last entry equal to true. It rejects every bitstring
that does not decode to such a triple.

## Depends on

- [Decision problems](../../complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Decoding function of a bitstring encoding](../../complexity-classes/the-classes-p-np-and-conp/bit-decode.md)
- [Encoded circuit gates](cvgate.md)
- [Evaluation of an encoded Boolean circuit](cv-circuit-eval.md)
- [Well-formed encoded circuits](cvwell-formed.md)
- [Decoding a gate from its (kind, references) pair](../../complexity-classes/time-and-space-complexity-classes/ac-gate-of-pair.md)
- [Monotone circuits](../../complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Fan-in exactly two](../../../ComputerScience/heuristic-search-and-planning/markov-decision-processes/is-fan-in-two.md)

## Sources

- J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley, 1998 (author's electronic edition of 23 July 2008, <https://cs.brown.edu/people/jsavage/book/book.html>), Chapter 2, Definitions 2.2.1-2.2.2 (p. 38), and Chapter 8, Section 8.9 (MONOTONE CIRCUIT VALUE, p. 353).
- R. Greenlaw, H. J. Hoover and W. L. Ruzzo, *Limits to Parallel Computation: P-Completeness Theory*, Oxford University Press, 1995 (authors' PDF at <https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf>), Chapter 2, Definitions 2.3.1-2.3.4 (pp. 27-29), and Appendix A, Problem A.1.3 (p. 122).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community/blob/9f403e4f8bb14eccca301eda2feafe90179b98df/pdm-public.pdf>, Chapter 37 (Problem MCVP, p. 342).
