/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Replacement
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exchange of material between two small squares

At points of differentiation, compare the two original phases to layers with fractions
`1 - t` and `t - t²`. The missing `t²` makes this a feasible change without any assumption
that the budget is saturated.
-/

open MeasureTheory Set Filter Topology Function InnerProductSpace
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω A B C S T : Set E} {a μ : ℝ} {u : H} {g : V} {x y : E} {v w : E → ℝ}

private lemma cost_nonneg (ha : 0 < a) (ha' : a < 1) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = μ) (hmin : μ ≤ firstEigenvalue Ω (twoPhase a 1 B))
    (hv : IsTestFunctionOn Ω v) : 0 ≤ ∫ x, cost a μ A B u g v x := by
  obtain ⟨w, k, ew, ek⟩ := test_lift hv
  have hp : (w, k) ∈ dirichlet Ω := (testPairs Ω).le_topologicalClosure
    (show (w, k) ∈ testPairs Ω from ⟨v, hv, ew, ek⟩)
  have hsum : (u + w, g + k) ∈ dirichlet Ω := (dirichlet Ω).add_mem h hp
  have hl := (mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u + w‖)).trans
    (rayleigh_le ha ha'.le hB hsum)
  have hμ : 0 ≤ μ := (mul_nonneg ha.le (sq_nonneg _)).trans ((flux_lower ha'.le hA g).trans_eq he)
  have e : (∫ x, cost a μ A B u g v x) = ⟪flux a hB (g + k), g + k⟫ - ⟪flux a hA g, g⟫ -
      2 * μ * ⟪u, w⟫ := by
    have hi := L2.integrable_inner (𝕜 := ℝ) (flux a hB (g + k)) (g + k)
    have hj := L2.integrable_inner (𝕜 := ℝ) (flux a hA g) g
    have hm := L2.integrable_inner (𝕜 := ℝ) u w
    rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul,
      ← integral_sub' hi hj, ← integral_sub (hi.sub hj) (hm.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [ew, ek, Lp.coeFn_add g k, flux_ae a hB (g + k), flux_ae a hA g]
      with x hx hk hsum h₁ h₂
    simp only [cost, Pi.sub_apply, h₁, h₂, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hsum, Pi.add_apply, hk, Real.inner_apply, hx, twoPhase]
  rw [e, he]
  rw [norm_add_sq_real, hu] at hl
  linarith only [hl, mul_nonneg hμ (sq_nonneg ‖w‖)]

private lemma split_cost (ha : 0 < a) (ha' : a < 1) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hd : Disjoint S T) (hBS : B ⊆ S) (hCT : C ⊆ T) (hv : IsTestFunctionOn S v)
    (hw : IsTestFunctionOn T w) (μ : ℝ) (u : H) (g : V) :
    (∫ x, cost a μ A ((A \ (S ∪ T)) ∪ (B ∪ C)) u g (v + w) x) =
      (∫ x in S, cost a μ A B u g v x) + ∫ x in T, cost a μ A C u g w x := by
  classical
  let D := (A \ (S ∪ T)) ∪ (B ∪ C)
  let J := cost a μ A D u g (v + w)
  have hm : MeasurableSet D := (hA.diff (hS.union hT)).union (hB.union hC)
  have ht : IsTestFunctionOn (S ∪ T) (v + w) := ⟨hv.1.add hw.1, hv.2.1.add hw.2.1,
    (tsupport_add v w).trans (union_subset_union hv.2.2 hw.2.2)⟩
  have hi : Integrable J := cost_integrable ha ha'.le hA hm μ u g ht
  have hz : ∀ x ∉ S ∪ T, J x = 0 := by
    intro x hx
    have hn : x ∉ tsupport (v + w) := fun h => hx (ht.2.2 h)
    have eq := (notMem_tsupport_iff_eventuallyEq.mp hn).gradient_eq
    have hbc : x ∉ B ∪ C := fun h => hx (union_subset_union hBS hCT h)
    have he : x ∈ D ↔ x ∈ A :=
      ⟨fun h => h.elim (fun e => e.1) (fun e => (hbc e).elim), fun h => Or.inl ⟨h, hx⟩⟩
    change cost a μ A D u g (v + w) x = _
    unfold cost
    rw [eq, image_eq_zero_of_notMem_tsupport hn]
    simp [twoPhase, he, gradient]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, setIntegral_union hd hT
    hi.integrableOn hi.integrableOn]
  congr 1
  · refine setIntegral_congr_fun hS fun x hx => ?_
    have hx' := disjoint_left.mp hd hx
    have hcx : x ∉ C := fun h => hx' (hCT h)
    have hw' : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx' (hw.2.2 h)
    have e : v + w =ᶠ[𝓝 x] v := by simpa using (EventuallyEq.rfl (f := v)).add hw'
    have he : x ∈ D ↔ x ∈ B := by simp [D, hx, hcx]
    unfold J cost
    rw [e.gradient_eq, e.eq_of_nhds]
    simp only [twoPhase, he]
  · refine setIntegral_congr_fun hT fun x hx => ?_
    have hx' := disjoint_left.mp hd.symm hx
    have hbx : x ∉ B := fun h => hx' (hBS h)
    have hv' : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx' (hv.2.2 h)
    have e : v + w =ᶠ[𝓝 x] w := by simpa using hv'.add (EventuallyEq.rfl (f := w))
    have he : x ∈ D ↔ x ∈ C := by simp [D, hx, hbx]
    unfold J cost
    rw [e.gradient_eq, e.eq_of_nhds]
    simp only [twoPhase, he]

private lemma fractions {p q : ℝ} (ha : 0 < a) (ha' : a < 1) (hp : 0 ≤ p) (h : a * p < q) :
    ∃ s t ε : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ s + t < 1 ∧ 0 < ε ∧
      (1 / (s / a + (1 - s)) * p ^ 2 - a * p ^ 2 + ε) +
        (1 / (t / a + (1 - t)) * q ^ 2 - q ^ 2 + ε) < 0 := by
  let r (s : ℝ) := 1 / (s / a + (1 - s))
  let f (t : ℝ) := r (1 - t) * p ^ 2 + r (t - t ^ 2) * q ^ 2
  have e : f 0 = a * p ^ 2 + q ^ 2 := by simp [f, r]
  have der {v : ℝ → ℝ} {d : ℝ} (hv : HasDerivAt v d 0)
      (hne : v 0 / a + (1 - v 0) ≠ 0) :
      HasDerivAt (fun t => r (v t)) (-(d / a - d) / (v 0 / a + (1 - v 0)) ^ 2) 0 := by
    have hder := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
      ((hv.div_const a).add ((hasDerivAt_const _ _).sub hv)) hne
    simpa [r, Pi.div_def, Pi.add_def, Pi.sub_def, sub_eq_add_neg] using hder
  have hd : HasDerivAt f ((1 / a - 1) * ((a * p) ^ 2 - q ^ 2)) 0 := by
    have d₁ := der ((hasDerivAt_const _ 1).sub (hasDerivAt_id' (0 : ℝ))) (by simp [ha.ne'])
    have d₂ := der ((hasDerivAt_id' (0 : ℝ)).sub ((hasDerivAt_id' (0 : ℝ)).pow 2)) (by simp)
    convert (d₁.mul_const (p ^ 2)).add (d₂.mul_const (q ^ 2)) using 1
    norm_num
    field_simp
    ring
  have hneg : (1 / a - 1) * ((a * p) ^ 2 - q ^ 2) < 0 := by
    refine mul_neg_of_pos_of_neg (sub_pos.mpr ((one_lt_div ha).mpr ha')) (sub_neg.mpr ?_)
    exact pow_lt_pow_left₀ h (mul_nonneg ha.le hp) (by decide)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have htop : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := (hpos.and (htop.and (ht.eventually (gt_mem_nhds hneg)))).exists
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht₁, zero_mul, sub_neg] at ht₃
  refine ⟨1 - t, t - t ^ 2, (f 0 - f t) / 4, by linarith, by linarith, by nlinarith,
    by nlinarith, by nlinarith, by linarith, ?_⟩
  rw [e] at ht₃ ⊢
  unfold f r at ht₃ ⊢
  linarith

private lemma order (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : 0 < a) (ha' : a < 1)
    (hA : MeasurableSet A) (hs : A ⊆ Ω) (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = μ) (hmin : ∀ B ⊆ Ω, MeasurableSet B → volume.real B ≤ volume.real A →
      μ ≤ firstEigenvalue Ω (twoPhase a 1 B)) (hx : x ∈ A) (hy : y ∈ Ω) (hy' : y ∉ A)
    (gx : Good a A u g x) (gy : Good a A u g y) : ‖g y‖ ≤ a * ‖g x‖ := by
  classical
  by_contra! hg
  obtain ⟨s, t, ε, hs₁, hs₂, ht₁, ht₂, hst, heps, hgain⟩ := fractions ha ha' (norm_nonneg _) hg
  have hxy : x ≠ y := fun e => hy' (e ▸ hx)
  obtain ⟨U, W, hU, hW, hxU, hyW, hd⟩ := t2_separation hxy
  have harea := gx.2.2.2
  rw [indicator_of_mem hx] at harea
  have hdata := (patch_eventually ((hU.inter ho).mem_nhds ⟨hxU, hs hx⟩)).and
    (patch_eventually ((hW.inter ho).mem_nhds ⟨hyW, hy⟩))
  have hB := replace_patch ha ha' hs₁ hs₂ hA gx μ heps
  have hC := replace_patch ha ha' ht₁ ht₂ hA gy μ heps
  have hpos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin
  obtain ⟨l, hl, ⟨hS, hT⟩, harea', hB', hC'⟩ := (hpos.and (hdata.and
    ((harea.eventually (lt_mem_nhds hst)).and (hB.and hC)))).exists
  obtain ⟨B, hBS, hBm, hBv, v, hv, hv'⟩ := hB'
  obtain ⟨C, hCT, hCm, hCv, w, hw, hw'⟩ := hC'
  let S := patch x l
  let T := patch y l
  let D := (A \ (S ∪ T)) ∪ (B ∪ C)
  have hSm : MeasurableSet S := (patch_open x l).measurableSet
  have hTm : MeasurableSet T := (patch_open y l).measurableSet
  have hsd : Disjoint S T := hd.mono (hS.trans inter_subset_left) (hT.trans inter_subset_left)
  have hSΩ : S ⊆ Ω := hS.trans inter_subset_right
  have hTΩ : T ⊆ Ω := hT.trans inter_subset_right
  have hDm : MeasurableSet D := (hA.diff (hSm.union hTm)).union (hBm.union hCm)
  have hDΩ : D ⊆ Ω := union_subset (sdiff_subset.trans hs)
    (union_subset (hBS.trans hSΩ) (hCT.trans hTΩ))
  have hfin : volume A ≠ ⊤ := (hb.subset hs).measure_lt_top.ne
  have hvol : volume.real D ≤ volume.real A := by
    have harea_le := measureReal_mono (μ := volume) (show S ∩ A ⊆ A ∩ (S ∪ T) from
      fun z hz => ⟨hz.2, Or.inl hz.1⟩) (measure_ne_top_of_subset inter_subset_left hfin)
    rw [lt_inv_mul_iff₀ (sq_pos_of_pos hl)] at harea'
    have hpart := measureReal_sdiff_add_inter (hSm.union hTm) hfin
    refine (measureReal_union_le _ _).trans ?_
    have hbc := measureReal_union_le (μ := volume) B C
    rw [hBv, hCv, ← mul_add] at hbc
    exact (add_le_add le_rfl (hbc.trans (harea'.le.trans harea_le))).trans_eq hpart
  have hp : IsTestFunctionOn Ω (v + w) := ⟨hv.1.add hw.1, hv.2.1.add hw.2.1,
    (tsupport_add v w).trans (union_subset (hv.2.2.trans hSΩ) (hw.2.2.trans hTΩ))⟩
  have hcost := cost_nonneg ha ha' hA hDm h hu he (hmin D hDΩ hDm hvol) hp
  rw [split_cost ha ha' hA hBm hCm hSm hTm hsd hBS hCT hv hw] at hcost
  have hneg := add_lt_add hv' hw'
  rw [← mul_add] at hneg
  have ex : twoPhase a 1 A x = a := by simp [twoPhase, hx]
  have ey : twoPhase a 1 A y = 1 := by simp [twoPhase, hy']
  rw [ex, ey, one_mul] at hneg
  exact (not_lt_of_ge hcost) (hneg.trans (mul_neg_of_pos_of_neg (sq_pos_of_pos hl) hgain))

private lemma cross (p q : E) (ha' : a < 1) (h : ‖q‖ ≤ a * ‖p‖) :
    ‖a • p - q‖ ^ 2 ≤ ⟪a • p - q, p - q⟫ := by
  have hp : 0 ≤ ⟪a • p - q, p⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
    exact sub_nonneg.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))))
  have e : p - q = a • p - q + (1 - a) • p := by rw [sub_smul, one_smul]; abel
  rw [e, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha'.le) hp)

/-- For a normalized minimizing Dirichlet pair with `0 < a < 1` on a measurable phase in
a bounded open planar set, if no measurable phase of at most the same area inside the set has
smaller first eigenvalue, then on a full-measure set of interior points the squared norm of
any flux difference is at most its pairing with the corresponding gradient difference. -/
public lemma flux_monotone (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : 0 < a)
    (ha' : a < 1) (hA : MeasurableSet A) (hs : A ⊆ Ω) (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = μ) (hmin : ∀ B ⊆ Ω, MeasurableSet B → volume.real B ≤ volume.real A →
      μ ≤ firstEigenvalue Ω (twoPhase a 1 B)) :
    ∃ D : Set E, (∀ᵐ x ∂volume, x ∈ D) ∧ ∀ x ∈ Ω, x ∈ D → ∀ y ∈ Ω, y ∈ D →
      ‖flux a hA g x - flux a hA g y‖ ^ 2 ≤ ⟪flux a hA g x - flux a hA g y, g x - g y⟫ := by
  classical
  refine ⟨{z | Good a A u g z ∧ flux a hA g z = (if z ∈ A then a else 1) • g z},
    (good_ae ha ha'.le hA u g).and (flux_ae a hA g), ?_⟩
  rintro x hx ⟨gx, ex⟩ y hy ⟨gy, ey⟩
  rw [ex, ey]
  by_cases h₁ : x ∈ A <;> by_cases h₂ : y ∈ A
  · rw [ite_eq_left h₁, ite_eq_left h₂, ← smul_sub, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith : a ^ 2 ≤ a) (sq_nonneg _)
  · rw [ite_eq_left h₁, ite_eq_right h₂, one_smul]
    exact cross _ _ ha' (order ho hb ha ha' hA hs h hu he hmin h₁ hy h₂ gx gy)
  · rw [ite_eq_left h₂, ite_eq_right h₁, one_smul, ← neg_sub (a • g y) (g x),
      ← neg_sub (g y) (g x), norm_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact cross _ _ ha' (order ho hb ha ha' hA hs h hu he hmin h₂ hx h₁ gy gx)
  · rw [ite_eq_right h₁, ite_eq_right h₂, one_smul, one_smul, real_inner_self_eq_norm_sq]

end MathlibExt.Analysis.TwoPhaseSquare
