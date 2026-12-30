/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.TargetDecoyPValue

/-!
# Lower-tail target–decoy p-values from database maxima
-/

public section

namespace Domains.Biology.Omics.TargetDecoyPValue

open MeasureTheory ProbabilityTheory Finset

/-- **Target–decoy p-values counting decoys at most the best target score.** On a probability
space with measure `μ`, score each of `q` spectra against the peptides in nonempty finite
databases `T` and `D`. Write `zT h` and `zD h` for the maxima of the real scores `BF h` over
`T` and `D`, and `H h` for the indicator that the generating peptide `gen h` belongs to `T`.
Suppose the triples `(zT h, zD h, H h)` are measurable, independent and identically distributed.
For a fixed spectrum `g`, suppose the conditional law of `zT g` given `H g = false` is the law
of `zD g`, with continuous distribution function. Then for
`p_g = (1 + #{h | zD h ≤ zT g}) / (q + 1)` the supremum of
`|P(p_g ≤ u | H g = false) - u|` over `u ∈ [0, 1]` is at most `2 / q`.

Source:
- C. McKennan, Z. Sang and Y. Shi, "A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification", *The Annals of Applied Statistics* 19(1) (2025), 614–636, <https://doi.org/10.1214/24-aoas1975>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2110.07818v1.
- C. McKennan, Z. Sang and Y. Shi, "A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification", preprint arXiv:2110.07818v1 (2021), Section 3 (the setting and $H_g$), Section 3.1 ((3.1b), (3.2), Proposition 3.1 and the paragraph after it) and Section 3.2, <https://arxiv.org/abs/2110.07818v1>.
-/
theorem abs_cond_measureReal_bestScore_neg_le_sub_le {Ω P : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq P] {q : ℕ} (T D : Finset P)
    (hT : T.Nonempty) (hD : D.Nonempty) (BF : Fin q → P → Ω → ℝ) (gen : Fin q → Ω → P)
    (g : Fin q) :
    let zT := fun h ω => bestScore T hT (fun p => BF h p ω)
    let zD := fun h ω => bestScore D hD (fun p => BF h p ω)
    let H := fun h ω => inDatabase T (gen h ω)
    let triple := fun h ω => (zT h ω, zD h ω, H h ω)
    let p := fun ω => (1 + ((univ.filter fun h => zD h ω ≤ zT g ω).card : ℝ)) / (q + 1)
    (∀ h, Measurable (triple h)) → iIndepFun triple μ →
    (∀ h h', IdentDistrib (triple h) (triple h') μ μ) →
    (μ[|H g ⁻¹' {false}]).map (zT g) = μ.map (zD g) → Continuous (cdf (μ.map (zD g))) →
    (⨆ u : Set.Icc (0 : ℝ) 1, |(μ[|H g ⁻¹' {false}]).real {ω | p ω ≤ u.val} - u.val|) ≤
      2 / q := by
  intro zT zD H triple p hm hind hident hnull hcont
  refine ciSup_le fun u => ?_
  simpa only [p, empiricalPValue, neg_le_neg_iff, Fintype.card_fin] using
    abs_cond_measureReal_empiricalPValue_neg_le_sub_le (zT := zT) (zD := zD) (H := H)
      (fun h => (hm h).fst) (fun h => (hm h).snd.fst) (fun h => (hm h).snd.snd)
      hind hident g hnull hcont u.property.1 u.property.2

end Domains.Biology.Omics.TargetDecoyPValue
