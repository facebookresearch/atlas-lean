# Proof checking for first-order natural deduction over a finite language is decidable

Fix a finite first-order language $L$, presented by a bijection between its set of function and relation symbols (with their arities) and $\{0, \dots, N-1\}$. Assign to each $L$-sentence $\psi$ its fixed prefix-list code $\mathrm{code}(\psi) \in \mathbb N$ (`FiniteAlphabet.codeSentence` in the cited source): serialize $\psi$ and its subterms into prefix token lists with function and relation symbols represented by their indices in $\{0, \dots, N-1\}$, and encode the resulting token list into $\mathbb N$ by the standard pairing-based list encoding; encode a finite list $\Gamma = [\gamma_1, \dots, \gamma_k]$ of $L$-sentences entrywise as $\mathrm{code}(\Gamma) = [\mathrm{code}(\gamma_1), \dots, \mathrm{code}(\gamma_k)]$.

There is a binary predicate $R((c_\Gamma, c_\psi), d)$ on pairs consisting of a finite list $c_\Gamma$ of natural numbers and a natural number $c_\psi$, together with derivation codes $d \in \mathbb N$, such that:

1. $R$ is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md); and
2. for every finite list $\Gamma$ of $L$-sentences and every $L$-sentence $\psi$, there exists $d \in \mathbb N$ with $R((\mathrm{code}(\Gamma), \mathrm{code}(\psi)), d)$ if and only if $\Gamma \vdash \psi$ in classical first-order [natural deduction](../../../../first-order-logic/first-order-natural-deduction/derivable.md) (with each sentence viewed as a formula over $\mathbb N$).

## Depends on

- [Natural deduction](../../../../first-order-logic/first-order-natural-deduction/derivable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)

## Sources

- Checked Lean proof for the sequent-style calculus `Cslib.Logic.FOL.Derivable` over any finite first-order language (`FiniteAlphabet L`, lines 123–130, with the fixed prefix-list sentence coding `formulaEncoding`, `sentenceEncoding` and `codeSentence`, lines 1494–1512, and entrywise context coding `codeJudgment`, lines 2248–2249, applied to sentences via `codeFormula_relabel_empty`, lines 2786–2790): [`CSLibExt/Logics/FinitelyUndecidable.lean`](https://github.com/facebookresearch/atlas-lean/blob/c3ffb24bd2a0adc852b74a17a423657d62852029/CSLibExt/Logics/FinitelyUndecidable.lean#L2697-L2724) (`checkDerivationCode`, `primrec_checkDerivationCode` and `exists_checkDerivationCode`, together with `codeJudgment_inj`, lines 2278–2282, private declarations supporting `re_logicalValidityCodes`), combined with `tm2Decidable_iff_computablePred`.
