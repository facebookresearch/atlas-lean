# Clock minimization of timed automata is undecidable

For every $n \ge 2$, no algorithm decides whether a given timed automaton with $n$ clocks is equivalent to one with $n - 1$ clocks.

**Theorem (Finkel).** Fix an integer $n \ge 2$, and code [timed automata over finite timed words](timed-automata-over-finite-timed-words.md), with their alphabets and rational constants, by natural numbers through a computable coding. The following problem is undecidable: given a timed automaton $\mathcal{A}$ with $n$ clocks, is there a timed automaton $\mathcal{B}$ with $n - 1$ clocks such that $L(\mathcal{B}) = L(\mathcal{A})$? Here $n$ is fixed and only the automaton varies, and no witness $\mathcal{B}$ has to be constructed.

## Remarks

The source's claims beyond the statement above. As the source recalls, Tripakis had shown that no algorithm decides the question and also constructs such a witness, while the decision problem itself had been left open (Section 4). For $n = 1$ the source notes that universality of one-clock timed automata is decidable, a result it attributes to Ouaknine and Worrell, and that one can decide whether a one-clock timed automaton has an equivalent automaton without clocks, which it states without proof (Remark 3). For timed Büchi automata on infinite timed words the source states the analogous problem, for $n \ge 2$, to be $\Pi^1_1$-hard (Theorem 10 in Section 6).

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A timed language that needs n clocks exactly when a given automaton is not universal](universality-to-clock-minimization.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

This page becomes ready once:

- Undecidability of universality for timed automata with $n$ clocks over finite timed words, for every $n \ge 2$ (proof prerequisite; not yet stated)

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:10.1007/11867340_14 (not read; unverified); read as arXiv:0712.1363v1, <https://arxiv.org/abs/0712.1363v1>: Theorem 2 with its proof and the paragraph before it on Tripakis's Problem 5 (Section 4), Remark 3, and Theorem 10 (Section 6).
