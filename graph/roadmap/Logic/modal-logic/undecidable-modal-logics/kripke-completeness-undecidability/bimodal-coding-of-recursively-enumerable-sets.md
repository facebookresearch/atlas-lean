# A bimodal axiom and a computable sequence of formulas that code a recursively enumerable set

Let $\mathcal L_2$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1, 2\}$, write $\mathbf K_2$ for $\mathbf K_{\{1, 2\}}$, and write $\mathbf K_2 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_2$. For every recursively enumerable set $C$ of positive integers there are a formula $\beta \in \mathcal L_2$ and a computable sequence $\alpha_1, \alpha_2, \ldots$ in $\mathcal L_2$ with the following two properties:

1. for every positive integer $n$, $n \in C$ if and only if $\alpha_n$ is a thesis of $\mathbf K_2 \oplus \{\beta\}$;
2. for every [connected](connected-general-frame.md), [refined](refined-general-frame.md) [general frame](general-frames-for-polymodal-logics.md) $(\mathbf W, P)$ for $\mathbf K_2$ on which $\beta$ is valid, and every positive integer $n$, $\alpha_n$ is valid on $(\mathbf W, P)$ or $\neg\alpha_n$ is valid on $(\mathbf W, P)$.

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable. It assumes that a set of positive integers is *recursively enumerable* when, as a predicate on the positive integers, it is [recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md), and that a sequence of formulas is *computable* when a multi-stack machine, in the sense of [decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), computes the code of its $n$-th formula from $n$.

## Remarks

The source's claims beyond the statement above. The source reads recursion-theoretic notions informally: a set of positive integers is recursively enumerable when some effective procedure lists its members, in any order, and recursive when some effective procedure decides membership in it (Thomason, p. 342). Its positive integers form the set $N = \{1, 2, \ldots\}$ (p. 341), and it identifies formulas with natural numbers through a Gödel numbering that it leaves unspecified (p. 343).

The source proves the lemma (pp. 343–344) from two constructions of its reference [7], S. K. Thomason, *Reduction of tense logic to modal logic II*, *Theoria* 41 (1975), 154–169, which was not read. On p. 343 the source reports a coding satisfying both conditions in a finite signature (Section 4 of [7], with condition 2 by inspection), and a coding satisfying condition 1 with one box (Section 2 of [7]). In the latter coding, on each connected, refined general frame validating the axiom, the truth set of each test formula is independent of the valuation.

The page adds the coding of formulas and the readings of recursive enumerability and of computable sequences through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [General frames for normal polymodal logics](general-frames-for-polymodal-logics.md)
- [Connected general frame](connected-general-frame.md)
- [Refined general frame](refined-general-frame.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [General frames determine a finitely axiomatized normal polymodal logic](general-frames-determine-the-logic.md)
- [Kripke frames for normal polymodal logics](kripke-frames-for-polymodal-logics.md)
- [Normal modal logics with the universal modality](../../unification-and-admissibility/normal-modal-logics-with-the-universal-modality.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Every r.e. predicate is the halting set of a machine with finite alphabets](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/exists-finite-tm2-halts-on-iff-of-re-pre.md)
- [Halting agrees with evaluation for multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm2-halts-on-iff-eval-dom.md)
- [Two-step single-tape translation of a multi-stack machine](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr.md)
- [A multi-stack machine is supported by all its labels](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/supports-univ.md)
- [The emulation visits finitely many states](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-supports.md)
- [The restricted machine evaluates like the original](../../../../TheoryOfComputation/turing-machines/single-tape/restricting-a-single-tape-machine-to-a-supportin/eval-restrict.md)
- [The emulation halts iff the multi-stack machine halts](../../../../TheoryOfComputation/turing-machines/single-tape/simulating-multi-stack-machines-on-a-single-tape/tr-eval-dom.md)
- [Primitive recursive coding of a finite type](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primcodable-of-fintype.md)
- [The input encoding of the single-tape emulation is primitive recursive](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primrec-tr-init-encode-nat.md)
- [Single-tape halting many-one reduces to the word problem of a fixed Thue system](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/many-one-reducible-tm0-halts-on-eqv-gen.md)
- [The word problem of a Thue system](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/thue-wp.md)
- [One-step rewriting](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/step.md)
- [Turing computable equals recursive](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Expansion

Two modal results remain to be linked:

- For each finite Thue system $R$ over a finite alphabet there are an axiom $\delta_R$ in the signature $\{1\}$ and a computable map from words $w$ to formulas $F_w$ built from the truth constant (a fixed propositional tautology), Boolean connectives and $\Box_1$ alone. Words equivalent under $R$ give tests with identical truth sets on every general frame validating $\delta_R$. For any two inequivalent words, some Kripke frame validating $\delta_R$ has a point where their tests differ. Words and rule sides may be empty.
- Let $p$ be a propositional variable and $\Diamond_2$ the dual of $\Box_2$. On every connected bimodal general frame validating $\Box_2 p\to p$, $\Box_2 p\to\Box_2\Box_2 p$, $p\to\Box_2\Diamond_2 p$ and $\Box_2 p\to\Box_1 p$, if a formula $\chi$ has the same truth set under all admissible valuations, then either $\Box_2\chi$ or $\neg\Box_2\chi$ is valid.

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: p. 341 (the set $N$), p. 342 (recursion-theoretic notions), p. 343 (Gödel numbering, the notation $K_m$, conditions (\*) and (\*\*) and the Lemma), and pp. 343–344 (its proof).
