# Nonemptiness of safety alternating one-register automata is EXPSPACE-complete

Whether a safety one-way alternating automaton with one register accepts some data $\omega$-word is decidable in exponential space, and no easier: the problem is EXPSPACE-complete.

**Theorem (Lazić).** The nonemptiness problem for [safety one-way alternating automata with one register](safety-alternating-one-register-automata.md) (safety 1ARA$_1$), which asks, given such an automaton $\mathcal A$, whether $L(\mathcal A)\neq\emptyset$, is complete for [EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md):

1. it is in EXPSPACE (Corollary 3.4);
2. it is EXPSPACE-hard (Theorem 4.1): every problem in EXPSPACE reduces to it by a [polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md).

## Depends on

- [Safety alternating automata with one register on data ω-words](safety-alternating-one-register-automata.md)
- [The class EXPSPACE](../../complexity-classes/time-and-space-complexity-classes/expspace.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "Safety 1ARA$_1$ nonemptiness and safety LTL$^{\downarrow}_1$(X, R) satisfiability are in ExpSpace" (Corollary 3.4) and "are ExpSpace-hard" (Theorem 4.1), where safety LTL$^{\downarrow}_1$(X, R) is the safety fragment of future-time LTL with the freeze quantifier and one register, which translates into safety 1ARA$_1$ in logarithmic space (Theorem 2.5). "Dropping the safety restriction, adding past temporal operators, or adding one more register, each causes undecidability." (Abstract.)

With the weak acceptance condition in place of the safety condition, nonemptiness of [one-way alternating automata with one register](one-way-alternating-one-register-automata.md) over data $\omega$-words is [$\Pi^0_1$-complete](nonemptiness-of-alternating-one-register-automata-on-data-omega-words.md).

## Expansion

The upper bound has two stages. Theorem 3.2 computes from $\mathcal A$, in polynomial space, a safety counter automaton with incrementing errors and nondeterministic transfers (an IPCANT) with the same alphabet, accepting exactly the letter sequences of the data $\omega$-words that $\mathcal A$ accepts, whose counters are indexed by nonempty sets of states of $\mathcal A$, so that its basis size is linear in the number of states of $\mathcal A$; its simultaneous transfers are distributive for the inclusion order on counters, as defined in Section 2.4 and shown in the proof of Theorem 3.2; Lemma 3.1 derives from it that the source's relation $\sqsubseteq$ between counter valuations is downwards compatible with such transfers. Theorem 3.3 shows by an inductive counting argument that nonemptiness of a safety IPCANT is decidable in space exponential in its basis size and polylogarithmic in its alphabet size and number of locations; for the automaton computed from $\mathcal A$, this amounts to its having an infinite run iff it has a run, from the initial configuration, of length doubly exponential in the size of $\mathcal A$ (Section 1, "Contribution"). The lower bound (Theorem 4.1) reduces the problem whether a Turing machine of size $n$ has an infinite computation on a tape of length $2^n$ to satisfiability of a safety LTL$^{\downarrow}_1$(X, R) sentence computed in logarithmic space, in which data identify tape cells by their positions, and then uses the translation of Theorem 2.5. A good expansion adds pages for safety IPCANTs, for the two stages of the upper bound, for the safety fragment of LTL with the freeze quantifier and its translation into safety 1ARA$_1$, and for the exponential-tape Turing machine problem.

## Sources

- Ranko Lazić, "Safety alternating automata on data words", *ACM Transactions on Computational Logic* 12(2), article 10, 2011, doi:[10.1145/1877714.1877716](https://doi.org/10.1145/1877714.1877716); read in arXiv:0802.4237v3 ([arXiv](https://arxiv.org/abs/0802.4237v3)), whose numbering is used: the abstract, Section 1 ("Contribution"), Theorem 2.5, Section 3 (Lemma 3.1, Theorems 3.2 and 3.3, Corollary 3.4) and Section 4 (Theorem 4.1 with its proof).
