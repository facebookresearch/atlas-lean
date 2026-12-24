# Compiling partial recursive codes to blank-tape machines with a nonrecurring start state

Number the symbols and states of a [Turing machine with a start and an end state](turing-machines-with-an-end-state.md) from $0$ in each set. Code its table by the two sizes, the indices of the blank symbol, start state and end state, and the list of transition triples in lexicographic order of the input symbol and state. Number the moves left, remain and right by $0,1,2$. Fix a coding of tuples and lists of natural numbers for which encoding and decoding, the test for malformed codes, list length, entry lookup and appending an entry are primitive recursive.

Call a table *normal* if the start and end states differ and no transition enters the start state. Let $H \subseteq \mathbb N$ consist of the codes of normal tables that [halt from the blank tape](halting-from-the-blank-tape.md).

For every fixed $n \in \mathbb N$ there is a primitive recursive map $g_n$ sending each partial recursive code $c$ to the code of a normal table, over an alphabet independent of $c$, such that

$$
g_n(c) \in H \quad\Longleftrightarrow\quad c \text{ halts on input } n.
$$

The set $H$ is recognizable but not co-recognizable by a multi-stack machine. In fact, no multi-stack machine recognizes non-halting even if required to be correct only on the outputs of $g_n$.

## Depends on

- [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md)
- [Halting of a Turing machine from the blank tape](halting-from-the-blank-tape.md)
- [Halting of a code on an input](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/halts.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Single-tape recognizability of halting for partial recursive codes](../../../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-halting.md)
- [Predicates recognizable by a single-tape Turing machine](../../../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/single-tape-recognizable.md)
- [Halting on an input](../../../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [One step of a single-tape Turing machine](../../../../../TheoryOfComputation/turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/step-some.md)
- [Primitive recursive coding of a finite type](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primcodable-of-fintype.md)
- [Binary codes of natural numbers in a tape alphabet are primitive recursive](../../../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/primrec-map-encode-nat.md)
- [The $\Sigma_1$ characterization of recursively enumerable predicates](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [The halting problem is not co-recognizable by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-co-recognizable-halting.md)
- [Recognizability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)

## Expansion

- A primitive recursive translation of input words for a fixed single-tape machine into normal tables with the same halting behaviour on a blank tape.
- A primitive recursive test, given a normal table code and a time, for whether the machine is in its end state at that time.

## Sources

- The [machine](turing-machines-with-an-end-state.md) and [run](halting-from-the-blank-tape.md) pages supply the conventions for the transition function and halting only.
- Mathlib, [partial recursive codes and their numbering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L74-L135) and [evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/PartrecCode.lean#L458-L472), for the input conventions only.

The compilation and the recognizability statements for normal tables are derived here.
