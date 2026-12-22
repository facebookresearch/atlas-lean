# Semantic tableaux

Analytic tableaux for classical propositional logic: expansion rules, soundness, termination of strict expansion, Hintikka sets and completeness. The reading path below asks what changes when formulas also have denotations and a tableau must keep track of their identity.

- [Propositional semantic tableau](propositional-semantic-tableau.md)
- [Tableau expansion preserves satisfiability](tableau-expansion-preserves-satisfiability.md)
- [Soundness of propositional tableaux](soundness-of-propositional-tableaux.md)
- [Strict propositional tableau expansions are finite](strict-tableau-expansions-are-finite.md)
- [Hintikka set](hintikka-set.md)
- [Hintikka's lemma](hintikka-s-lemma.md)
- [Maximal open tableau paths are satisfiable](maximal-open-paths-are-satisfiable.md)
- [Completeness of propositional tableaux](completeness-of-propositional-tableaux.md)
- [Expansion rules of the propositional tableau](propositional-tableau-rule-eq-some-iff.md)
- [Formulas without a propositional tableau expansion](propositional-tableau-rule-eq-none-iff.md)
- [Formulas, denotations and truth in SCI](sci-denotations.md)
- [Replacing identical propositions in a formula context](sci-replacement.md)
- [Hilbert derivability and validity in SCI](sci-hilbert.md)
- [SCI is conservative over classical propositional logic](sci-conservativity.md)
- [Three denotations separate identity from equivalence](sci-three-denotations.md)
- [Signed tableaux for sentential identity](sci-signed-tableaux.md)
- [SCI satisfiability is NP-complete](sci-decision.md)
- [When does strict equivalence become propositional identity?](sci-modal-collapse.md)

## Reading path: truth and propositional identity

How can two sentences agree in truth in every model and still fail to denote the same proposition? This five-meeting route through Suszko's Sentential Calculus with Identity (SCI) starts with classical truth tables and ends with a tableau branch you can turn into a model. It is intended for an advanced undergraduate or first graduate course.

**Before starting:** evaluate an implication using [classical truth tables](../propositional-natural-deduction/eval-bool.md), explain [designation in a logical matrix](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/non-deterministic-logical-matrices.md), and distinguish the two rules in [modus ponens and uniform substitution](../intuitionistic-many-valued-and-substructural-logics/recognizing-problems-for-propositional-calculi/propositional-calculi-with-modus-ponens-and.md). For the last two meetings, review [classical tableaux](propositional-semantic-tableau.md), polynomial reductions and the meaning of a modal box.

1. **Interpret a sentence.** Read [Formulas, denotations and truth](sci-denotations.md). Draw a syntax tree and annotate each node twice: with its value in the domain, then with its truth status. Which annotation does the identity connective inspect?
2. **Prove what identity licenses.** Work through [replacement in a context](sci-replacement.md), [the Hilbert derivation and its semantic theorem](sci-hilbert.md), and [classical conservativity](sci-conservativity.md). Derive symmetry from the axioms. Then explain why projecting to two bits proves conservativity but cannot interpret identity in every model.
3. **Find where the converse fails.** Predict the five values requested in the [three-denotation exercise](sci-three-denotations.md) before uncovering the tables. Give both arguments: the one that works in every model and the one that needs just a single countermodel.
4. **Search for a model.** Reconstruct the [two signed tableaux](sci-signed-tableaux.md); mark the precise equality that closes each branch of the first. Read [the decision theorem](sci-decision.md) and explain what to guess, what to verify, and why one short branch does not make a short search tree.
5. **Change the logic.** Read [Lewitzka's modal collapse theorem](sci-modal-collapse.md). Compare agreement here, necessary agreement, and identity. Finish with the research direction below: what must change in a labelled proof search when implication is intuitionistic rather than classical?

**Research direction (literature checked December 4, 2026).** On April 29, 2021, Golińska-Pilarek, Huuskonen and Zawidzki proposed adapting their classical labelled tableau to other non-Fregean logics, explicitly including intuitionistic variants ([§5, arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697); [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3)). Take **ISCI**, intuitionistic sentential calculus with Suszko's identity. Its decidability is not an open problem: Galmiche, Gawek and Méry give a **labelled sequent calculus** using Beth semantics ([FSCD 2021, Theorem 41, proof sketch, and Corollary 42](https://doi.org/10.4230/LIPIcs.FSCD.2021.13)). A terminating calculus and an implemented search strategy are different results. Galmiche, Hornbeck and Méry implemented and benchmarked **AutoPSI** ([ARQNL 2024, §§4–5](https://ceur-ws.org/Vol-3875/ARQNL2024_paper3.pdf)). Section 5.2 bounds substitutions in its left identity rule by the size of the initial formula; the completeness result cited for that bound covers implication and identity, not full ISCI. The reported implementation does not output countermodels. Those results do not simply reuse the classical tableau's positive/negative implication rules. A specific project is to compare a Beth-aware adaptation of the *denotation-equality tableau* with AutoPSI on the same formulas, first proving the proposed rules sound and complete. This is a research direction, not a claim that no such adaptation exists, nor an open decidability claim for either calculus.

**Formalization exercise, distinct from the source theorems.** For classical background, compare the declarations for [truth-table evaluation](../propositional-natural-deduction/eval-bool.md) and [classical completeness](../propositional-natural-deduction/derivable-in-cpl-iff.md) with [generic Hilbert derivability](../intuitionistic-many-valued-and-substructural-logics/propositional-calculi-with-modus-ponens-and-subs/derives.md). In [Mathlib's Boolean algebra interface](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/BooleanAlgebra/Defs.lean#L101-L140), `Bool.instBooleanAlgebra` provides the two-element classical structure. These are prerequisites, not proofs about primitive sentential identity. As an exercise, define a formula datatype separately from a carrier with a designated subset and three operations. Prove context replacement by induction, then use the three-element model to test whether the encoding preserves the distinction between equivalence and identity. Tableau correctness and modal collapse are separate exercises with different hypotheses.

**Exit question.** Without quoting a truth table, explain why double negation preserves membership in the designated set in every SCI model. Then exhibit a denotation at which it fails to preserve the element, and a one-hole context that detects that failure.
