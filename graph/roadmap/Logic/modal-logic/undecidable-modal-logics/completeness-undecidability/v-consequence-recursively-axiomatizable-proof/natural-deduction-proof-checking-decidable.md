# Proof checking for first-order natural deduction over a finite language is decidable

Fix a finite first-order language $L$, equipped with a numbering of its symbols and the induced injective encoding of $L$-sentences by natural numbers. There is a binary predicate $R((c_\Gamma, c_\psi), d)$ on pairs consisting of a finite list of sentence codes $c_\Gamma$ and a sentence code $c_\psi$, together with derivation codes $d \in \mathbb N$, such that:

1. $R$ is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md); and
2. for every finite list $\Gamma$ of $L$-sentences and every $L$-sentence $\psi$, there exists $d \in \mathbb N$ with $R((\mathrm{code}(\Gamma), \mathrm{code}(\psi)), d)$ if and only if $\Gamma \vdash \psi$ in classical first-order [natural deduction](../../../../first-order-logic/first-order-natural-deduction/derivable.md) (with each sentence viewed as a formula over $\mathbb N$).

## Depends on

- [Natural deduction](../../../../first-order-logic/first-order-natural-deduction/derivable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- Checked Lean proof for the sequent-style calculus `Cslib.Logic.FOL.Derivable` over any finite first-order language (`FiniteAlphabet L`, for all formulas over $\mathbb N$, and in particular sentences via `codeFormula_relabel_empty`): [`CSLibExt/Logics/FinitelyUndecidable.lean`](https://github.com/facebookresearch/atlas-lean/blob/c3ffb24bd2a0adc852b74a17a423657d62852029/CSLibExt/Logics/FinitelyUndecidable.lean#L2697-L2724) (`checkDerivationCode`, `primrec_checkDerivationCode` and `exists_checkDerivationCode`, together with `codeJudgment_inj`, lines 2278–2282, and `codeFormula_relabel_empty`, lines 2786–2790, private declarations supporting `re_logicalValidityCodes`), combined with `tm2Decidable_iff_computablePred`.
- Open Logic Project, *The Open Logic Text*, complete build, revision 17052d6 (2026-11-30), CC BY 4.0, <https://builds.openlogicproject.org/open-logic-complete.pdf>: §34.2, Definition 34.1 and Proposition 34.2, p. 538 (coding symbols of an enumerable first-order language), and §34.7, Definition 34.18 and Propositions 34.22–34.24, pp. 546–550 (primitive recursiveness of derivation checking and open-assumption checking for sentences in tree-style first-order natural deduction).
