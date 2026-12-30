/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ShiftStep
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
import MathlibExt.Algebra.Order.BigOperators.ProdSubProdLeSum
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform

@[expose] public section

/-! # The shift step does not lower the virtual objective (Lemma 8, Analysis II)

For buyers with revenue curves `rᵢ`, write `Φᵢ` for a value of the virtual-value law
`virtualLaw rᵢ`. The virtual objective of Fact 1 of Jin, Lu, Qi, Tang and Xiao is
`∑ᵢ rᵢ(0) + ∫_{(0, ∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx`, endpoint revenues plus the expected positive
part of the largest virtual value for independent buyers.

`sum_add_integral_virtualLaw_le_shift`: let every `rᵢ` be continuous and concave on `[0, 1]` with
`rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, with
`0 < aᵢ < 1`, and let `0 ≤ zᵢ ≤ aᵢ`. Replacing each curve by `shift rᵢ aᵢ zᵢ` (`ShiftStep`), whose
value at `0` is `0`, and counting the revenue terms `rᵢ(zᵢ)` instead of `rᵢ(0)`, does not lower the
objective:
`∑ᵢ rᵢ(0) + ∫ (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) ≤ ∑ᵢ rᵢ(zᵢ) + ∫ (1 - ∏ᵢ (1 - Pr[Φ̃ᵢ ≥ x]))`.
In Lemma 8 the source uses the monopoly quantiles and the cuts selected by Algorithm 4,
with `r₀ + ∑ᵢ rᵢ(zᵢ) = 1`. The separate value-one buyer of §3.1 makes equation (19) in
Appendix C.3 an inequality for the loss integrated over `(1, ∞)`, not `(0, ∞)`. The old product
tail minus the shifted product tail is nonnegative pointwise on `(0, ∞)`. Its integral over
`(1, ∞)` is therefore at most its full integral. Restriction and endpoint normalization together
give (19); normalization alone does not change the lower limit.

The shape hypotheses `SharpAnonymousPricing.Lemma2Shape`, the tail `SharpAnonymousPricing.vTail`
with its integrals over `(0, ∞)`, and the product bounds
`SharpAnonymousPricing.prod_sub_prod_le_sum` and `SharpAnonymousPricing.integrableOn_one_sub_prod`
are stated here under their `SharpAnonymousPricing` names; the module
`MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Lemma8`, which imports this file,
uses them too.

The proof compares the integrands pointwise (`Pr[Φ̃ᵢ ≥ x] ≤ Pr[Φᵢ ≥ x]` for `x > 0`,
`virtualQuantile_shift_le`) and integrates the difference exactly
(`∫ Pr[Φᵢ ≥ x] = rᵢ(aᵢ) - rᵢ(0)`, `∫ Pr[Φ̃ᵢ ≥ x] = rᵢ(aᵢ) - rᵢ(zᵢ)`). `aᵢ` need not be a monopoly
quantile beyond the stated monotonicity, and Fact 1 itself (the objective equals the optimal
revenue) is not used.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 8, Analysis II (Appendix C.3); Fact 1 for the
objective.
-/

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- `vTail r x` is `(virtualLaw r).real (Ici x)`, the virtual-value upper tail at `x`. -/
noncomputable def vTail (r : ℝ → ℝ) (x : ℝ) : ℝ := (virtualLaw r).real (Ici x)

/-- Regular revenue-curve shape for a buyer curve `r` with monopoly quantile `a`: `r` is concave
and continuous on `[0, 1]`, `r 0 ≥ 0`, `a ∈ (0, 1)`, `r` is nondecreasing on `[0, a]`, and `r q
= r a * (1 - q) / (1 - a)` for every `q ∈ [a, 1]`. -/
structure Lemma2Shape (r : ℝ → ℝ) (a : ℝ) : Prop where
  /-- The revenue curve is concave on `[0, 1]`. -/
  concave : ConcaveOn ℝ (Icc 0 1) r
  /-- The revenue curve is continuous on `[0, 1]`. -/
  cont : ContinuousOn r (Icc 0 1)
  /-- Revenue at quantile zero is nonnegative. -/
  zero_nonneg : 0 ≤ r 0
  /-- The monopoly quantile is positive. -/
  pos : 0 < a
  /-- The monopoly quantile is strictly less than one. -/
  lt_one : a < 1
  /-- Revenue is nondecreasing from quantile zero to the monopoly quantile. -/
  mono : MonotoneOn r (Icc 0 a)
  /-- From quantile `a` to one, the curve follows the line from `(a, r a)` to `(1, 0)`. -/
  lin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)

/-- For any curve `r` and real `x`, `vTail r x ∈ [0, 1]`. -/
lemma vTail_mem (r : ℝ → ℝ) (x : ℝ) : vTail r x ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- For any curve `r`, `vTail r` is measurable. -/
lemma measurable_vTail (r : ℝ → ℝ) : Measurable (vTail r) := by
  have h : Antitone (vTail r) := fun x y hxy => measureReal_mono (Ici_subset_Ici.mpr hxy)
  exact h.measurable

namespace Lemma2Shape

variable {r : ℝ → ℝ} {a z : ℝ} (h : Lemma2Shape r a)
include h

/-- Given `Lemma2Shape r a`, `0 ≤ r a`. -/
lemma peak_nonneg : 0 ≤ r a :=
  le_trans h.zero_nonneg (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)

/-- Given `Lemma2Shape r a` and `q ∈ [0, 1]`, `r q ≤ r a`. -/
lemma le_peak {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : r q ≤ r a := by
  rcases le_total q a with hqa | haq
  · exact h.mono ⟨hq.1, hqa⟩ ⟨h.pos.le, le_rfl⟩ hqa
  · rw [h.lin q ⟨haq, hq.2⟩]
    have h1a : 0 < 1 - a := by linarith [h.lt_one]
    rw [div_le_iff₀ h1a]; nlinarith [hq.2, h.peak_nonneg]

/-- Given `Lemma2Shape r a`, `vTail r` is integrable on `(0, ∞)`. -/
lemma integrableOn_vTail : IntegrableOn (vTail r) (Ioi 0) :=
  integrableOn_virtualLaw_real_Ici h.concave h.cont

/-- Given `Lemma2Shape r a`, `∫ x in Ioi 0, vTail r x = r a - r 0`. -/
lemma integral_vTail : ∫ x in Ioi 0, vTail r x = r a - r 0 := by
  have := add_integral_virtualLaw_real_Ici_eq h.concave h.cont ⟨h.pos.le, h.lt_one.le⟩
    (fun q hq => h.le_peak hq)
  unfold vTail; linarith

/-- Given `Lemma2Shape r a`, `0 ≤ z ≤ a`, and `q ∈ [0, 1]`, `shift r a z q ≤ shift r a z (a -
z)`. -/
lemma shift_le_peak (hz0 : 0 ≤ z) (hza : z ≤ a) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    shift r a z q ≤ shift r a z (a - z) := by
  have hR : r z ≤ r a := h.mono ⟨hz0, hza⟩ ⟨h.pos.le, le_rfl⟩ hza
  rw [shift_eq_of_le h.concave h.lt_one hz0 hza h.mono (by linarith) le_rfl, sub_add_cancel]
  rcases le_total q (a - z) with hqa | haq
  · rw [shift_eq_of_le h.concave h.lt_one hz0 hza h.mono hq.1 hqa]
    linarith [h.mono ⟨by linarith [hq.1], by linarith⟩ ⟨h.pos.le, le_rfl⟩ (by linarith :
      q + z ≤ a)]
  · rw [shift_eq_of_ge h.concave h.lt_one hz0 hza h.mono haq hq.2]
    have hB : 0 < 1 - (a - z) := by linarith [h.lt_one]
    rw [div_le_iff₀ hB]; nlinarith

/-- Given `Lemma2Shape r a` and `0 ≤ z ≤ a`, `vTail (shift r a z)` is integrable on `(0, ∞)`. -/
lemma integrableOn_vTail_shift (hz0 : 0 ≤ z) (hza : z ≤ a) :
    IntegrableOn (vTail (shift r a z)) (Ioi 0) :=
  integrableOn_virtualLaw_real_Ici (concaveOn_shift h.concave h.lt_one hz0 hza h.mono)
    (continuousOn_shift h.cont h.lt_one hz0 hza)

/-- Given `Lemma2Shape r a` and `0 ≤ z ≤ a`, `∫ x in Ioi 0, vTail (shift r a z) x = r a - r z`. -/
lemma integral_vTail_shift (hz0 : 0 ≤ z) (hza : z ≤ a) :
    ∫ x in Ioi 0, vTail (shift r a z) x = r a - r z := by
  have := add_integral_virtualLaw_real_Ici_eq (concaveOn_shift h.concave h.lt_one hz0 hza h.mono)
    (continuousOn_shift h.cont h.lt_one hz0 hza) ⟨by linarith, by linarith [h.lt_one]⟩
    (fun q hq => h.shift_le_peak hz0 hza hq)
  rw [shift_zero h.concave h.lt_one hz0 hza h.mono,
    shift_eq_of_le h.concave h.lt_one hz0 hza h.mono (by linarith) le_rfl, sub_add_cancel] at this
  unfold vTail; linarith

/-- Given `Lemma2Shape r a`, `0 ≤ z ≤ a`, and `0 < x`, `vTail (shift r a z) x ≤ vTail r x`. -/
lemma vTail_shift_le (hz0 : 0 ≤ z) (hza : z ≤ a) {x : ℝ} (hx : 0 < x) :
    vTail (shift r a z) x ≤ vTail r x := by
  unfold vTail
  rw [virtualLaw_real_Ici (concaveOn_shift h.concave h.lt_one hz0 hza h.mono),
    virtualLaw_real_Ici h.concave]
  exact virtualQuantile_shift_le h.concave h.lt_one hz0 hza h.mono hx

end Lemma2Shape

/-! ## Products of numbers in `[0, 1]` -/

/-- For `x, y : Fin n → ℝ` with `0 ≤ y i ≤ x i ≤ 1` for all `i`, `∏ i, x i - ∏ i, y i ≤ ∑ i, (x
i - y i)`. -/
theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i) := by
  intro n x y hy hyx hx1
  exact Finset.prod_sub_prod_le_sum Finset.univ x y (fun i _ => hy i) (fun i _ => hyx i)
    (fun i _ => hx1 i)

/-- For measurable `[0, 1]`-valued functions `G i : ℝ → ℝ` integrable on `(0, ∞)`, `x ↦ 1 - ∏ i,
(1 - G i x)` is integrable on `(0, ∞)`. -/
lemma integrableOn_one_sub_prod {n : ℕ} {G : Fin n → ℝ → ℝ} (hm : ∀ i, Measurable (G i))
    (hG : ∀ i x, G i x ∈ Icc (0 : ℝ) 1) (hi : ∀ i, IntegrableOn (G i) (Ioi 0)) :
    IntegrableOn (fun x => 1 - ∏ i, (1 - G i x)) (Ioi 0) := by
  refine (integrable_finsetSum Finset.univ fun i _ => hi i).mono' ?_ ?_
  · exact (measurable_const.sub (Finset.measurable_prod _ fun i _ =>
      measurable_const.sub (hm i))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hle := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - G i x)
      (fun i => by linarith [(hG i x).2]) (fun i => by linarith [(hG i x).1]) (fun _ => le_rfl)
    have hnn : 0 ≤ 1 - ∏ i, (1 - G i x) := by
      have : ∏ i, (1 - G i x) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hG i x).2])
        (fun i _ => by linarith [(hG i x).1])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Finset.prod_const_one, sub_sub_cancel] at hle
    simpa only [Finset.sum_apply] using hle

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

open MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- **The shift step does not lower the virtual objective.** Let `rᵢ` be continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`,
with `0 < aᵢ < 1`, and let `0 ≤ zᵢ ≤ aᵢ`. Then
`∑ᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) dx` is at most
`∑ᵢ rᵢ(zᵢ) + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φ̃ᵢ ≥ x])) dx`, where `Φᵢ` and `Φ̃ᵢ` have the virtual laws
of `rᵢ` and `shift rᵢ aᵢ zᵢ`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 8, Analysis II (Appendix C.3).
The paper uses monopoly quantiles and Algorithm 4's cuts, with `r₀ + ∑ᵢ rᵢ(zᵢ) = 1`. Its
separate value-one buyer (§3.1) gives equation (19) a lower integration limit of one. The old
product tail minus the shifted product tail is nonnegative on `(0, ∞)`, so restricting that loss
to `(1, ∞)` can only reduce it; under the endpoint normalization the full-tail inequality shown
here therefore implies (19). -/
theorem sum_add_integral_virtualLaw_le_shift {n : ℕ} {r : Fin n → ℝ → ℝ} {a z : Fin n → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hz0 : ∀ i, 0 ≤ z i) (hza : ∀ i, z i ≤ a i) :
    ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
      ∑ i, r i (z i) +
        ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (shift (r i) (a i) (z i))).real (Ici x))) := by
  have hshape : ∀ i, Lemma2Shape (r i) (a i) := fun i =>
    ⟨hr i, hc i, h0 i, ha0 i, ha1 i, hmono i, hlin i⟩
  set G := fun i => vTail (r i)
  set H := fun i => vTail (shift (r i) (a i) (z i))
  have hGi : ∀ i, IntegrableOn (G i) (Ioi 0) := fun i =>
    Lemma2Shape.integrableOn_vTail (hshape i)
  have hHi : ∀ i, IntegrableOn (H i) (Ioi 0) :=
    fun i => Lemma2Shape.integrableOn_vTail_shift (hshape i) (hz0 i) (hza i)
  have hfG := integrableOn_one_sub_prod (G := G) (fun i => measurable_vTail _)
    (fun i x => vTail_mem _ x) hGi
  have hfH := integrableOn_one_sub_prod (G := H) (fun i => measurable_vTail _)
    (fun i x => vTail_mem _ x) hHi
  have hsumint : IntegrableOn (fun x => ∑ i, (G i x - H i x)) (Ioi 0) :=
    integrable_finsetSum _ fun i _ => (hGi i).sub (hHi i)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), (1 - ∏ i, (1 - G i x)) - ∑ i, (G i x - H i x) ≤
      1 - ∏ i, (1 - H i x) := by
    intro x hx
    have hle := Finset.prod_sub_prod_le_sum Finset.univ (fun i => 1 - H i x) (fun i => 1 - G i x)
      (fun i _ => by linarith [(vTail_mem (r i) x).2])
      (fun i _ => by linarith [Lemma2Shape.vTail_shift_le (hshape i) (hz0 i) (hza i) hx])
      (fun i _ => by linarith [(vTail_mem (shift (r i) (a i) (z i)) x).1])
    simp only [sub_sub_sub_cancel_left] at hle
    linarith
  have hmono' := setIntegral_mono_on (hfG.sub hsumint) hfH measurableSet_Ioi hpt
  simp only [Pi.sub_apply] at hmono'
  rw [integral_sub hfG hsumint, integral_finsetSum (f := fun i x => G i x - H i x) Finset.univ
    (fun i _ => (hGi i).sub (hHi i))] at hmono'
  have hterm : ∀ i, ∫ x in Ioi 0, (G i x - H i x) = r i (z i) - r i 0 := by
    intro i
    rw [integral_sub (hGi i) (hHi i)]
    simp only [G, H]
    rw [Lemma2Shape.integral_vTail (hshape i),
      Lemma2Shape.integral_vTail_shift (hshape i) (hz0 i) (hza i)]
    ring
  simp only [hterm] at hmono'
  rw [Finset.sum_sub_distrib] at hmono'
  change ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - G i x)) ≤
    ∑ i, r i (z i) + ∫ x in Ioi 0, (1 - ∏ i, (1 - H i x))
  linarith

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
