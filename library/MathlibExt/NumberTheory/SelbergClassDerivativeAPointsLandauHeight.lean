/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauRectangle
public import MathlibExt.NumberTheory.SelbergClassDerivativeAPointsLandauDiskData
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.Infinite

/-!
# Height cutoffs in the Landau formula

The upper contour must miss the zeros, but the requested cutoff need not. A displacement of
less than one therefore requires counting zeros at the original height as well.
-/

open Complex Metric Set RectilinearRectangle

namespace MetaMathlibExt.Landau

/-- Sum `x^z` over the zeros of `f` with `E₂ < re z < E₁` and `0 < im z < t`, counted with
analytic multiplicity. The finite sum convention gives zero if the support is infinite. -/
@[expose] public noncomputable def weightedZeroSum (f : ℂ → ℂ) (E₂ E₁ x t : ℝ) : ℂ :=
  ∑ᶠ z ∈ {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ 0 < z.im ∧ z.im < t ∧ f z = 0},
    (analyticOrderNatAt f z : ℂ) * (x : ℂ) ^ z

variable {f : ℂ → ℂ} {A B E₂ E₁ x U V T t C d : ℝ}

/-- If the zeros of `f` are finite on compact sets, every open unit interval of heights
contains a height where the closed horizontal segment from `A` to `B` misses the zeros. -/
public lemma exists_height (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite)
    (A B t : ℝ) : ∃ V ∈ Ioo t (t + 1), ∀ z : ℂ, A ≤ z.re → z.re ≤ B → z.im = V → f z ≠ 0 := by
  have h := (hfin (Icc A B ×ℂ Icc t (t + 1)) (isCompact_Icc.reProdIm isCompact_Icc)).image im
  obtain ⟨V, hV, hn⟩ := (Ioo_infinite (by linarith : t < t + 1)).exists_notMem_finset h.toFinset
  refine ⟨V, hV, fun z ha hb he hz ↦ hn (h.mem_toFinset.mpr ⟨z, ⟨?_, hz⟩, he⟩)⟩
  rw [mem_reProdIm, he]
  exact ⟨⟨ha, hb⟩, Ioo_subset_Icc_self hV⟩

private lemma weightedZeroSum_sub (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite)
    (x E₂ E₁ : ℝ) (hu : 0 < U) (huv : U ≤ V) :
    weightedZeroSum f E₂ E₁ x V - weightedZeroSum f E₂ E₁ x U =
      ∑ᶠ z ∈ {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ U ≤ z.im ∧ z.im < V ∧ f z = 0},
        (analyticOrderNatAt f z : ℂ) * (x : ℂ) ^ z := by
  let Z (v : ℝ) := {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ 0 < z.im ∧ z.im < v ∧ f z = 0}
  let W := {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ U ≤ z.im ∧ z.im < V ∧ f z = 0}
  have hZ (v : ℝ) : (Z v).Finite := by
    apply (hfin (Icc E₂ E₁ ×ℂ Icc 0 v) (isCompact_Icc.reProdIm isCompact_Icc)).subset
    rintro z ⟨hl, hr, ha, hb, hz⟩
    exact ⟨⟨⟨hl.le, hr.le⟩, ha.le, hb.le⟩, hz⟩
  have hW : W.Finite := (hZ V).subset fun z ⟨hl, hr, ha, hb, hz⟩ ↦
    ⟨hl, hr, hu.trans_le ha, hb, hz⟩
  have hd : Disjoint W (Z U) := Set.disjoint_left.mpr fun _ hw hz ↦
    (not_lt_of_ge hw.2.2.1) hz.2.2.2.1
  have he : Z V = W ∪ Z U := by
    ext z
    simp only [Z, W, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hl, hr, h₁, h₂, h⟩
      rcases lt_or_ge z.im U with h' | h'
      · exact .inr ⟨hl, hr, h₁, h', h⟩
      · exact .inl ⟨hl, hr, h', h₂, h⟩
    · rintro (⟨hl, hr, h₁, h₂, h⟩ | ⟨hl, hr, h₁, h₂, h⟩)
      · exact ⟨hl, hr, hu.trans_le h₁, h₂, h⟩
      · exact ⟨hl, hr, h₁, h₂.trans_le huv, h⟩
  let g (z : ℂ) := (analyticOrderNatAt f z : ℂ) * (x : ℂ) ^ z
  change (∑ᶠ z ∈ Z V, g z) - (∑ᶠ z ∈ Z U, g z) = ∑ᶠ z ∈ W, g z
  rw [he, finsum_mem_union hd hW (hZ U), add_sub_cancel_right]

/-- Moving a strict cutoff `t > 0` to `V ∈ [t,t+1]` changes the weighted sum by at most
`C d log V x^B` if the zeros are finite on compact sets, the disk estimates hold, `x > 1`,
`E₁ ≤ B`, `d ≥ 1`, `B-E₂+1 ≤ 8d`, `V ≥ T` and `100d ≤ V`. -/
public lemma norm_weightedZeroSum_sub_le
    (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite)
    (h : HasLandauDiskBounds f B E₂ E₁ T C) (hx : 1 < x) (hb : E₁ ≤ B)
    (hd : 1 ≤ d) (hd' : B - E₂ + 1 ≤ 8 * d) (ht : 0 < t) (htv : t ≤ V) (hv : V ≤ t + 1)
    (hT : T ≤ V) (hv' : 100 * d ≤ V) :
    ‖weightedZeroSum f E₂ E₁ x V - weightedZeroSum f E₂ E₁ x t‖ ≤ C * d * Real.log V * x ^ B := by
  obtain ⟨S, hs, -, hn, -⟩ := h V d hT hd hv'
  let W := {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ t ≤ z.im ∧ z.im < V ∧ f z = 0}
  have hsub : W ⊆ (S : Set ℂ) := by
    rintro z ⟨hl, hr, h₁, h₂, hz⟩
    refine (hs z).mpr ⟨?_, hz⟩
    rw [mem_closedBall, dist_eq_norm]
    apply (norm_le_abs_re_add_abs_im _).trans
    simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, mul_I_im, mul_I_re,
      neg_zero, add_zero, zero_add, abs_of_nonpos (by linarith : z.re - B ≤ 0),
      abs_of_nonpos (by linarith : z.im - V ≤ 0)]
    linarith
  have hw := S.finite_toSet.subset hsub
  have hx₀ := zero_lt_one.trans hx
  rw [weightedZeroSum_sub hfin x E₂ E₁ ht htv, finsum_mem_eq_finite_toFinset_sum _ hw]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hx₀.le B))
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ w ∈ hw.toFinset, (analyticOrderNatAt f w : ℝ) * x ^ B) ?_ ?_
  · refine Finset.sum_le_sum fun w hmem ↦ ?_
    rw [norm_mul, norm_natCast, norm_cpow_eq_rpow_re_of_pos hx₀]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx.le ((hw.mem_toFinset.mp hmem).2.1.le.trans hb))
      (by positivity)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hmem ↦ hsub (hw.mem_toFinset.mp hmem))
      (fun _ _ _ ↦ by positivity)

/-- Between two positive heights `U ≤ V` missing the zeros on `[A,B]`, the weighted
argument principle gives the difference of the two strict sums. Here `A ≤ B`, `A < E₂`,
`E₁ < B`, `x > 1`, `f` is analytic above and at `U` with all zeros there strictly between
`E₂` and `E₁`, and its zero set is finite on compact sets. -/
public lemma boundaryIntegral_eq_sub
    (hfin : ∀ S : Set ℂ, IsCompact S → {z ∈ S | f z = 0}.Finite) (hx : 1 < x)
    (ha : A < E₂) (hb : E₁ < B) (hab : A ≤ B) (hu : 0 < U) (huv : U ≤ V)
    (hf : ∀ z : ℂ, U ≤ z.im → AnalyticAt ℂ f z)
    (hloc : ∀ z : ℂ, U ≤ z.im → f z = 0 → E₂ < z.re ∧ z.re < E₁)
    (hU : ∀ z : ℂ, A ≤ z.re → z.re ≤ B → z.im = U → f z ≠ 0)
    (hV : ∀ z : ℂ, A ≤ z.re → z.re ≤ B → z.im = V → f z ≠ 0) :
    (ofBounds A B U V).boundaryIntegral (fun z ↦ (x : ℂ) ^ z * logDeriv f z) =
      (2 * Real.pi : ℂ) * I * (weightedZeroSum f E₂ E₁ x V - weightedZeroSum f E₂ E₁ x U) := by
  let D := (ofBounds A B U V).carrier
  have hD : D = Icc A B ×ℂ Icc U V := by
    simp [D, carrier, Rectangle, uIcc_of_le hab, uIcc_of_le huv]
  have hS := hfin D (by rw [hD]; exact isCompact_Icc.reProdIm isCompact_Icc)
  have he : {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ U ≤ z.im ∧ z.im < V ∧ f z = 0} =
      {z ∈ D | f z = 0} := by
    ext z
    rw [hD]
    simp only [mem_ofPred_eq, mem_reProdIm, mem_Icc]
    constructor
    · rintro ⟨hl, hr, h₁, h₂, h⟩
      exact ⟨⟨⟨(ha.trans hl).le, (hr.trans hb).le⟩, h₁, h₂.le⟩, h⟩
    · rintro ⟨⟨⟨hl, hr⟩, h₁, h₂⟩, h⟩
      exact ⟨(hloc _ h₁ h).1, (hloc _ h₁ h).2, h₁, h₂.lt_of_ne (fun e ↦ hV z hl hr e h), h⟩
  rw [weightedZeroSum_sub hfin x E₂ E₁ hu huv, he, finsum_mem_eq_finite_toFinset_sum _ hS]
  refine boundaryIntegral_mul_logDeriv (fun z hz ↦ hf _ ?_) ?_ (fun z ↦ hS.mem_toFinset) ?_
  · have hz' : z ∈ D := hz
    rw [hD, mem_reProdIm] at hz'
    exact hz'.2.1
  · have hW : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ z) :=
      differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'))
    exact fun z _ ↦ hW.analyticAt z
  · intro z hz
    obtain ⟨hzd, h⟩ := hS.mem_toFinset.mp hz
    rw [hD, mem_reProdIm] at hzd
    obtain ⟨⟨hl, hr⟩, h₁, h₂⟩ := hzd
    exact ⟨ha.trans (hloc _ h₁ h).1, (hloc _ h₁ h).2.trans hb,
      h₁.lt_of_ne (fun e ↦ hU z hl hr e.symm h), h₂.lt_of_ne (fun e ↦ hV z hl hr e h)⟩

end MetaMathlibExt.Landau
