# Positive first-order definability of regular languages is undecidable

No algorithm decides, given a regular language over a powerset alphabet, whether it is definable in positive first-order logic.

**Theorem.** The following problem is undecidable: given a regular language $L$ of finite words (for instance by a finite automaton) over a powerset alphabet $A=\mathcal P(P)$ ordered by inclusion, is $L$ definable in [positive first-order logic](positive-first-order-logic-on-words.md)?

Since first-order definability of regular languages is decidable, the problem is equally undecidable when $L$ is given by a first-order sentence. Undecidability on powerset alphabets implies undecidability on general ordered alphabets.

## Depends on

- [Positive first-order logic on words](positive-first-order-logic-on-words.md)
- [Is FOPlus Definable](is-foplus-definable.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Successive configuration words of the same length have a common upper bound](successive-configuration-words-have-a-common-upper-bound.md)
- [Configuration words with a common upper bound are equal or successive](configuration-words-with-a-common-upper-bound-are-equal-or-successive.md)

## Expansion

- Prove that it is undecidable whether a deterministic Turing machine is mortal, that is, halts within some uniform number of steps from every finite configuration (used without proof in Kuperberg, Theorem 6.2, citing Hooper).
- Prove that making three copies of the state set, with each transition moving to the next copy, preserves mortality (stated without proof in Kuperberg, Section 6.2).
- Define the $n$-round ordered Ehrenfeucht–Fraïssé game on two words and the relation $u \preceq_n v$ that Duplicator wins it (Kuperberg, Section 3.3).
- Prove that a language is not $\mathrm{FO}^+$-definable if and only if for every $n$ some $u$ in the language and $v$ outside it have $u \preceq_n v$ (Kuperberg, Corollary 3.8).
- Define the monotone closure of a language over an ordered alphabet, the words lying above some word of the language for $\le_A$ (Kuperberg, Definition 2.3).
- Define the languages $C_1, C_2, C_3$ of configuration words of a deterministic Turing machine $M$ whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$), by the type of their state, as on [the common-upper-bound page](configuration-words-with-a-common-upper-bound-are-equal-or-successive.md) (Kuperberg, Section 6.3).
- Define the language $L_{\mathrm{base}} = (\varepsilon + C_3\# + C_2\#C_3\#)(C_1\#C_2\#C_3\#)^*(C_1 + C_1\#C_2 + C_1\#C_2\#C_3)$ (Kuperberg, Section 6.3).
- Define the language $L_M$ as the monotone closure of $L_{\mathrm{base}}$ over the ordered alphabet $A$ (Kuperberg, Section 6.6).
- Prove that a finite automaton for $L_M$ can be computed from $M$ (Kuperberg, Section 6.6, by Lemma 2.4).
- Prove that for a deterministic Turing machine $M$ whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$), no word of $A^*$ lies above three distinct configuration words of $M$ for $\le_A$ (Kuperberg, Lemma 6.7).
- Prove that if a deterministic Turing machine $M$ whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$) is not mortal, then $L_M$ is not $\mathrm{FO}^+$-definable (Kuperberg, Section 6.7).
- Prove that if a deterministic Turing machine $M$ whose states are partitioned into $Q_1, Q_2, Q_3$ with every transition from $Q_i$ leading to $Q_{i+1}$ (indices mod $3$) is mortal, then $L_M$ is $\mathrm{FO}^+$-definable (Kuperberg, Section 6.8).
- Prove that from $M$ one can compute a regular language over a powerset alphabet ordered by inclusion that is $\mathrm{FO}^+$-definable if and only if $L_M$ is (stated without proof in Kuperberg, Remark 6.25).

## Sources

- Denis Kuperberg, "Positive First-order Logic on Words and Graphs", *Logical Methods in Computer Science* 19(3), 2023, paper 7, doi:[10.46298/lmcs-19(3:7)2023](https://doi.org/10.46298/lmcs-19(3:7)2023); numbering of arXiv:2201.11619v5 ([arXiv](https://arxiv.org/abs/2201.11619v5)): Section 2.1 (powerset alphabets, ordered by inclusion), Theorem 6.1 and its proof in Section 6. (not read; unverified)
