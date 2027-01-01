/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.DLCoalQuartetGap

/-! # Conditional quartet gaps for the DLCoal law -/

@[expose] public section

open Biology.Phylogenetics.DLCoal

namespace Biology.Phylogenetics.DLCoal

/-- **Balanced quartet.** Under the joint conditioning below, `x` is the probability that the
uniform copies from `A,B` share a locus at `R`; `y` is the analogous probability for `C,D`.
Their minimum is at least `1/I`. The split probability difference `P[ab|cd] - P[ac|bd]`
strictly exceeds `min (x - 1/I) (y - 1/I) / 12` under independent uniform sampling.
The DLCoal tree starts with one locus, positive species branches and nonnegative rates.
The duplication and loss rates differ.
`A,B,C,D` are four distinct leaves.
The ancestor `ab` of `A,B` is strictly below the common ancestor `R` of all four.
The ancestor `cd` of `C,D` is strictly below `R` as well.
`I ≥ 1` fixes the number of outgoing loci at `R`.
Each fixed species count `Xⱼ` is at least one.
The joint count atom has positive mass (the discrete almost-sure qualification).
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3.1, Proposition 1 and Lemma 1. -/
theorem_wanted balanced_quartet_gap (m : Model) (q : Fin 4 → List Bool)
    (I : ℕ) (X : Fin 4 → ℕ) :
    let ab := ancestor (q 0) (q 1)
    let cd := ancestor (q 2) (q 3)
    let r := ancestor ab cd
    let s := some (⟨r, I, X⟩ : Stratum)
    let P := m.conditional q s
    let x := P (.same r 0 1)
    let y := P (.same r 2 3)
    m.birth ≠ m.loss → m.IsQuartet q → r ≠ ab → r ≠ cd → 1 ≤ I → (∀ j, 1 ≤ X j) →
      0 < m.mass q s .any →
      1 / (I : ℝ) ≤ min x y ∧ min (x - 1 / I) (y - 1 / I) / 12 < P (.split 0 1) - P (.split 0 2)

/-- **Caterpillar quartet.** The conditional probability `x` that the uniform `a,b` share
a locus at `R` is at least `1/I`; the conditional `ab|cd` minus `ac|bd` probability is
strictly greater than `(x - 1/I) / 3`.
The DLCoal tree starts with one locus, positive species branches and nonnegative rates.
The duplication and loss rates differ.
`A,B,C,D` are four distinct leaves.
The common ancestor `R` of `A,B,C` lies strictly above the ancestor of `A,B`.
`R` lies strictly below the quartet root, giving `(((A,B),C),D)`.
`I ≥ 1` fixes the number of outgoing loci at `R`.
Each fixed species count `Xⱼ` is at least one.
The joint count atom has positive mass (the discrete almost-sure qualification).
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §3.2, Proposition 2 and Lemma 7. -/
theorem_wanted caterpillar_quartet_gap (m : Model) (q : Fin 4 → List Bool)
    (I : ℕ) (X : Fin 4 → ℕ) :
    let ab := ancestor (q 0) (q 1)
    let r := ancestor ab (q 2)
    let s := some (⟨r, I, X⟩ : Stratum)
    let P := m.conditional q s
    let x := P (.same r 0 1)
    m.birth ≠ m.loss → m.IsQuartet q → r ≠ ab → ancestor r (q 3) ≠ r → 1 ≤ I →
      (∀ j, 1 ≤ X j) → 0 < m.mass q s .any →
      1 / (I : ℝ) ≤ x ∧ (x - 1 / I) / 3 < P (.split 0 1) - P (.split 0 2)

/-- **Joint survival.** Let `Δ` be the species-tree depth and `σ` the least probability
that all four species of a quartet have surviving copies; the counts need not be independent.
The species tree starts with one locus and its rates `λ, μ` are nonnegative.
There exist four distinct leaves.
If `λ < μ`, then `σ ≥ [exp (-(μ - λ) Δ) (1 - λ/μ)]⁴`.
If `μ < λ`, then `σ ≥ (1 - μ/λ)⁴`.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.1, Lemma 13. -/
theorem_wanted quartet_survival_lower (m : Model) : (∃ q, m.IsQuartet q) →
    (m.birth < m.loss →
      (Real.exp (-((m.loss : ℝ) - m.birth) * m.depth) * (1 - (m.birth : ℝ) / m.loss)) ^ 4 ≤
        m.survival) ∧
    (m.loss < m.birth → (1 - (m.loss : ℝ) / m.birth) ^ 4 ≤ m.survival)

/-- **Survival-conditioned quartet gap.** The concordance probability conditional only on
survival minus `1/3` is at least `(2/3) min (1 - exp (-f)) (1/8) σ³/α³`, where `f` is the
shortest branch, `σ` the worst quartet survival probability and `α` the maximum of the
one-founder Kendall marginal means at vertex distances (including the founder count one).
The DLCoal tree starts with one locus, positive species branches and nonnegative rates.
The duplication and loss rates differ.
The quartet consists of four distinct leaves `A,B,C,D`.
Their unrooted split is `AB|CD`, regardless of where the root lies.
Sources: Hill, Legried and Roch, arXiv:2007.06697v1, §4.3, Lemmas 16–17. -/
theorem_wanted survival_conditioned_quartet_gap (m : Model) (q : Fin 4 → List Bool) :
    m.birth ≠ m.loss → m.IsQuartet q → displaysABCD q = true →
      (2 / 3) * min (1 - Real.exp (-m.minBranch)) (1 / 8) * m.survival ^ 3 /
        m.maxExpectedCopies ^ 3 ≤ m.conditional q none (.split 0 1) - 1 / 3

end Biology.Phylogenetics.DLCoal
