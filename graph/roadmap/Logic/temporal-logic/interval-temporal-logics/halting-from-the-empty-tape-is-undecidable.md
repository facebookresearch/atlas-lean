# Halting of Turing machines with a left-end marker from the empty tape is undecidable

Consider the [Turing machines with a left-end marker](turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, encoded as natural numbers by a structural encoding: one that lists the states, the tape symbols, the initial state, the halt state, the blank and the table of the transition function, is primitive recursive and has primitive recursive decoding. No multi-stack machine [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for such a machine $\mathcal A$, whether $\mathcal A$ halts with empty input. The source fixes no encoding; the page assumes one of this kind.

## Depends on

- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Compiling a two-sided tape and its input for a machine with a left-end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/compiling-a-two-sided-tape-for-the-write-or-move-marker-model.md): the source machine is fixed and the word is encoded in the target's initialization states.
- [Mapping reductions computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above.

The source uses the undecidability of halting with empty input for its machines (its problem HALTING, which it lists as $\Sigma^0_1$-hard), and of divergence with empty input (NON-HALTING, $\Pi^0_1$-hard), citing a textbook for both.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909; read as arXiv:1604.03515v5, <https://arxiv.org/abs/1604.03515v5>, whose page numbers are used: §4.2, the problems HALTING and NON-HALTING, p. 15.
- B. M. Moret, *The Theory of Computation*, Addison-Wesley, 1998, cited by the source for these problems (not read; unverified).
