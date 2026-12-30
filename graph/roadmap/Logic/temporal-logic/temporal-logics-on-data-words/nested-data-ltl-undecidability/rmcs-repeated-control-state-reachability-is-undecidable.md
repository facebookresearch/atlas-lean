# Repeated control-state reachability in reset multi-counter systems is undecidable

**Theorem.** The [repeated control-state reachability problem for reset multi-counter systems](reset-multi-counter-systems.md) is undecidable: under a standard effective encoding of pairs $(\mathcal M, q)$ consisting of a finite [reset multi-counter system](reset-multi-counter-systems.md) $\mathcal M = (Q, C, \delta, Q_0)$ and a control state $q \in Q$, the predicate asserting that $\mathcal M$ admits an infinite run visiting $q$ infinitely often is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Reset multi-counter systems](reset-multi-counter-systems.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Operational semantics of reset multi-counter systems](operational-semantics-of-reset-multi-counter-systems.md), for item 1 below
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Decker, Habermehl, Leucker and Thoma state the undecidability of repeated control-state reachability in rMCS citing Bouajjani and Mayr (1999), which states undecidability of infinite-run existence from some initial configuration (Proposition 30, citing Mayr 1998 (not read; unverified)) and proves undecidability of LTL model checking for lossy vector addition systems with inhibitor arcs (Theorem 31, p. 9 of the authors' copy). Schnoebelen (MFCS 2010, Section 6, p. 9) likewise states that recurrent reachability is undecidable for reset counter machines.

A good expansion establishes:

1. Equivalence between the injection-based definition of [rMCS runs](reset-multi-counter-systems.md) starting with all counters at zero and standard operational counter semantics with increment, positive-guarded decrement, and reset-to-zero steps. This step now has a page, [Operational semantics of reset multi-counter systems](operational-semantics-of-reset-multi-counter-systems.md).
2. A reduction from halting of deterministic two-counter machines started with zero counters ([Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)) to repeated control-state reachability in rMCS: either via Mayr's reduction to bounded-strongly-cyclic zero-initializing three-counter machines (Mayr 2003, Lemma 9, pp. 6-7), to existence of an infinite run from some initial capacity in strongly-cyclic input-bounded four-counter lossy counter machines under reset-lossiness (Section 2, p. 4; Theorem 10, pp. 7-8; Theorem 11, pp. 8-9), and simulation of reset-lossy steps by reset transitions (Section 5.3, Lemma 17, p. 14); or via Schnoebelen's budgeted-Minsky reduction for [Büchi acceptance of lossy counter machines](../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/buchi-acceptance-for-lossy-counter-machines-sigma01-complete.md) (Schnoebelen, RP 2010, Section 7.3, Proposition 7.3 and Corollary 7.4, pp. 16-17) combined with replacing zero tests by resets (Schnoebelen, MFCS 2010, Section 6.1, Lemma 6.1, p. 10).

## Sources

- N. Decker, P. Habermehl, M. Leucker and D. Thoma, "Ordered Navigation on Multi-attributed Data Words", in *CONCUR 2014 - Concurrency Theory*, Lecture Notes in Computer Science 8704, Springer, 2014, pp. 497-511, doi:[10.1007/978-3-662-44584-6_34](https://doi.org/10.1007/978-3-662-44584-6_34) (not read; unverified); read as arXiv:1404.6064v1 (<https://arxiv.org/abs/1404.6064v1>, 25 pp.): Section 5, p. 12.
- A. Bouajjani and R. Mayr, "Model Checking Lossy Vector Addition Systems", in *STACS 99*, Lecture Notes in Computer Science 1563, Springer, 1999, pp. 323-333, doi:[10.1007/3-540-49116-3_30](https://doi.org/10.1007/3-540-49116-3_30) (not read; unverified); read as the authors' PostScript copy (<https://homepages.inf.ed.ac.uk/rmayr/stacs99.ps.gz>, 10 pp.): Section 5, Proposition 30 and Theorem 31, p. 9.
- R. Mayr, "Undecidable Problems in Unreliable Computations", *Theoretical Computer Science* 297(1-3):337-354, 2003, doi:[10.1016/S0304-3975(02)00646-1](https://doi.org/10.1016/S0304-3975(02)00646-1) (not read; unverified); read as the author's PostScript copy (<https://homepages.inf.ed.ac.uk/rmayr/lcmtcs.ps.gz>, 20 pp.): Section 2 (reset-lossiness, p. 4), Section 4 (Lemma 9, pp. 6-7; Theorem 10, pp. 7-8; Theorem 11, pp. 8-9), and Section 5.3 (Lemma 17, p. 14).
- Ph. Schnoebelen, "Revisiting Ackermann-Hardness for Lossy Counter Machines and Reset Petri Nets", in *MFCS 2010*, Lecture Notes in Computer Science 6281, Springer, 2010, pp. 616-628, doi:[10.1007/978-3-642-15155-2_54](https://doi.org/10.1007/978-3-642-15155-2_54) (not read; unverified); read as the author's open-access copy (<http://www.lsv.fr/Publis/PAPERS/PDF/phs-mfcs10.pdf>, 12 pp.): Section 6 (p. 9) and Section 6.1 (Lemma 6.1, p. 10).
- Ph. Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", in *Reachability Problems (RP 2010)*, Lecture Notes in Computer Science 6227, Springer, 2010, pp. 51-75, doi:[10.1007/978-3-642-15349-5_4](https://doi.org/10.1007/978-3-642-15349-5_4) (not read; unverified); read as the author's open-access copy (<http://www.lsv.fr/Publis/PAPERS/PDF/phs-rp10.pdf>, 25 pp.): Section 5 (Theorem 5.2, p. 13) and Section 7.3 (Proposition 7.3 and Corollary 7.4, pp. 16-17).
