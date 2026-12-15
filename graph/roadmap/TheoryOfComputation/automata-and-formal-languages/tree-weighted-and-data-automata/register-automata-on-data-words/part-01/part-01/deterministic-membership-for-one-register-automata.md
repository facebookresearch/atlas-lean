# Deterministic membership of one-register automata is undecidable

No algorithm decides whether the language of a given nondeterministic register automaton with one register is recognized by some deterministic register automaton.

**Theorem.** The DRA membership problem is undecidable for one-register automata: there is no algorithm that, given a nondeterministic [register automaton](register-automata-on-data-words.md) $A$ with one register, decides whether some deterministic register automaton, with any number of registers, recognizes $L(A)$.

When the number $k$ of registers of the deterministic automaton is fixed, the problem becomes decidable for one-register inputs (Theorem 1.2 of the source), although not primitive recursive; for fixed $k$ it is undecidable for two-register inputs and for one-register inputs with guessing (Theorem 1.6 of the source).

## Depends on

- [Register automata on data words](register-automata-on-data-words.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete](../../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)
- [A lossy counter machine has finitely many reachable configurations exactly when its bad run encodings form a DRA language](lcm-finiteness-is-dra-membership-of-the-bad-encodings.md)

## Expansion

- Prove that for every lossy counter machine $M$ with four counters a nondeterministic one-register automaton recognizing the complement of the language $L_M$ of reversal run encodings of [the finiteness reduction](lcm-finiteness-is-dra-membership-of-the-bad-encodings.md) exists (stated without proof in Clemente, Lasota and Piórkowski, Section 8.2.1).
- Prove that this one-register automaton is computable from $M$ (not covered in Clemente, Lasota and Piórkowski).

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, "Determinisability of register and timed automata", *Logical Methods in Computer Science* 18(2), 2022, paper 9, doi:[10.46298/lmcs-18(2:9)2022](https://doi.org/10.46298/lmcs-18(2:9)2022); numbering of arXiv:2104.03690v4 ([arXiv](https://arxiv.org/abs/2104.03690v4)): Theorem 1.4 (Section 1.3), its proof in Section 8.2 (encoding of lossy counter machine runs and Lemma 8.2, relating finiteness to DRA membership, with Corollary 8.3); Theorems 1.2 and 1.6.
