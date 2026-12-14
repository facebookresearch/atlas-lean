# Satisfiability of $\forall^{\pi}_{0,2}$-formulas is in NEXP, and NP-complete for bounded quantifier prefixes

**Theorem (Cantone and Longo).** The satisfiability problem for the formulas of the language [$\forall^{\pi}_{0,2}$](language-forall-pi-0-2.md) is in [NEXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md). For each integer $h \ge 0$, the satisfiability problem for the $(\forall^{\pi}_{0,2})_{\le h}$-formulas, the formulas of $\forall^{\pi}_{0,2}$ whose simple prenex subformulas have quantifier prefixes of length at most $h$, is [NP-complete](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md).

The page assumes that the set variables are $s_0, s_1, s_2, \ldots$ and the map variables are $m_0, m_1, m_2, \ldots$, and that formulas are written as bitstrings by a coding that is computable in polynomial time in both directions: the code of a formula is computable from the formula, and from a bitstring one can compute whether it codes a formula and, if it does, the formula. A satisfiability problem is the decision problem that accepts exactly the codes of satisfiable formulas of the class.

## Remarks

The source states: "Corollary 1. The s.p. for $\forall^{\pi}_{0,2}$-formulae is in NExpTime." (p. 231) and "Lemma 3. For any integer constant $h \ge 0$, the s.p. for $(\forall^{\pi}_{0,2})_{\le h}$-formulae is NP-complete." (p. 232), with "Next we consider $(\forall^{\pi}_{0,2})_{\le h}$-formulae, namely $\forall^{\pi}_{0,2}$-formulae whose simple-prenex subformulae have quantifier-prefix lengths bounded by the constant $h \ge 0$." (p. 232). The source fixes no coding of formulas. The page adds the variables $s_0, s_1, \ldots$ and $m_0, m_1, \ldots$ and the coding.

## Depends on

- [The two-sorted language $\forall^{\pi}_{0,2}$ of sets and maps with restricted quantifiers](language-forall-pi-0-2.md)
- [The complexity class NEXP](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)
- [NP-complete decision problems](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Cook–Levin theorem: SAT is NP-complete](../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Expansion

The source proves Corollary 1 from its Theorem 1, "The s.p. for normalized $\forall^{\pi}_{0,2}$-conjunctions can be reduced in linear time to the s.p. for $\forall^{\pi}_{0}$-formulae, and therefore it is in NExpTime." (p. 230), whose proof uses its Lemmas 1 and 2 (pp. 228–230) and the result of [6] that satisfiability of $\forall^{\pi}_{0}$-formulae is in NExpTime ([6, Section 3.1], cited on p. 231), together with a nondeterministic guess of a Boolean valuation of the propositional skeleton (pp. 231–232). It proves Lemma 3 by the same reduction for bounded prefixes with [6, Corollary 4] and by a reduction from propositional satisfiability (p. 232). A complete expansion adds pages for the fragment $\forall^{\pi}_{0}$ and its semantics (p. 229), Lemma 1, Lemma 2 and Theorem 1, the two results of [6] read in [6] itself, and the two statements of this page. The lead for the results it cites is [6], D. Cantone, C. Longo and M. Nicolosi Asmundo, "A Decidable Quantified Fragment of Set Theory Involving Ordered Pairs with Applications to Description Logics", in *CSL 2011*, LIPIcs 12, 2011, pp. 129–143, doi:10.4230/LIPIcs.CSL.2011.129, which was not read for this page.

## Sources

- D. Cantone and C. Longo, "A decidable quantified fragment of set theory with ordered pairs and some undecidable extensions", in M. Faella and A. Murano (eds.), *Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 224–237, <https://doi.org/10.4204/EPTCS.96.17> (CC BY), read in arXiv:1210.2461v1, the copy EPTCS deposited, with its published page numbers: §4, Theorem 1, Corollary 1 and Lemma 3 with their proofs, pp. 229–232.
