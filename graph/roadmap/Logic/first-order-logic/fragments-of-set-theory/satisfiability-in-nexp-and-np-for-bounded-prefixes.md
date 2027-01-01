# Satisfiability of $\forall^{\pi}_{0,2}$-formulas is in NEXP, and NP-complete for bounded quantifier prefixes

**Theorem (Cantone and Longo).** The satisfiability problem for the formulas of the language [$\forall^{\pi}_{0,2}$](language-forall-pi-0-2.md) is in [NEXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md). For each integer $h \ge 0$, the satisfiability problem for the $(\forall^{\pi}_{0,2})_{\le h}$-formulas, the formulas of $\forall^{\pi}_{0,2}$ whose simple prenex subformulas have quantifier prefixes of length at most $h$, is [NP-complete](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md).

The page assumes that the set variables are $s_0, s_1, s_2, \ldots$ and the map variables are $m_0, m_1, m_2, \ldots$, and that formulas are written as bitstrings by a coding that is computable in polynomial time in both directions: the code of a formula is computable from the formula, and from a bitstring one can compute whether it codes a formula and, if it does, the formula. A satisfiability problem is the decision problem that accepts exactly the codes of satisfiable formulas of the class.

## Remarks

The source's claims beyond the statement above. The two statements are the source's Corollary 1 (p. 231) and Lemma 3 (p. 232), with the bounded formulas defined on p. 232. The source fixes no coding of formulas. The page adds the variables $s_0, s_1, \ldots$ and $m_0, m_1, \ldots$ and the coding.

## Depends on

- [The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers](language-forall-pi-0-2.md)
- [The complexity class NEXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)
- [NP-complete decision problems](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on


- [Cook–Levin theorem: SAT is NP-complete](../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
- [The one-sorted language $\forall^{\pi}_{0}$ of sets with ordered pairs](language-forall-pi-0.md)
- [Normalized conjunctions are invariant under changes of pair encoding](pairing-invariance-normalized-conjunctions.md)
- [The syntactic translation of normalized conjunctions into $\forall^{\pi}_{0}$](translation-to-forall-pi-0.md)

## Expansion

The one-sorted fragment and its semantics, pairing invariance (Lemma 1), and the syntactic translation are available as proof prerequisites. The remaining steps are:

- Establish the semantic comparison needed in place of Lemma 2 (p. 230). Its stated hypotheses do not exclude a pair-valued component bound by a pair quantifier. An atom testing membership of that component in a free set can change truth under the translation if the set is not a quantifier domain and contains that pair.
- Establish Theorem 1 (pp. 230–231): the linear-time equisatisfiability reduction from normalized conjunctions to the one-sorted fragment, including the interpretation constructions in both directions and the resulting NEXP bound for normalized conjunctions.
- Verify the two results cited from D. Cantone, C. Longo, and M. Nicolosi Asmundo, "A Decidable Quantified Fragment of Set Theory Involving Ordered Pairs with Applications to Description Logics", CSL 2011, LIPIcs 12 (2011), pp. 129–143, doi:10.4230/LIPIcs.CSL.2011.129: the unrestricted one-sorted NEXP bound (§3.1) and the fixed-prefix result used for the NP upper bound (Corollary 4).
- Account separately for the two conclusions of this page. For Corollary 1 (pp. 231–232), establish the nondeterministic Boolean-skeleton step and the equisatisfiable normalization of the resulting signed conjunction, including the fresh witnesses for negated universal clauses. For Lemma 3 (p. 232), establish the corresponding upper bound for each fixed prefix limit, accounting for the one-quantifier guards in Theorem 1 when the input limit is zero, and the reduction from propositional satisfiability to the quantifier-free case, which supplies NP-hardness for every limit.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §4, Theorem 1, Corollary 1 and Lemma 3 with their proofs, pp. 229–232.
