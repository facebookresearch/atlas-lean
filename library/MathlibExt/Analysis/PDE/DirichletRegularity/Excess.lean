/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PDE.DirichletRegularity.ZeroTrace
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison with a frozen solution

A smooth test vanishing on the plane can be cut to the positive side. The resulting function
is Lipschitz, so integration by parts on lines identifies its weak gradient. Translation inward
and approximation in the graph norm then allow the cut test in the variational problem.
-/

open Filter Set Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology InnerProduct
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.DirichletRegularity.Frozen
open MathlibExt.Analysis.PDE.DirichletRegularity.Dirichlet

noncomputable section
namespace MathlibExt.Analysis.PDE.DirichletRegularity.Excess

variable {d : ℕ} {n a : E d} {r : ℝ} {φ ψ : E d → ℝ}

private def side (n : E d) : Set (E d) := {x | n = 0 ∨ 0 < ⟪n, x⟫}

private lemma open_side (n : E d) : IsOpen (side n) := by
  by_cases h : n = 0
  · simp [side, h]
  · simp only [side, h, false_or]
    exact isOpen_lt continuous_const (innerSL ℝ n).continuous

/-- A ball or open half-ball centered at zero is open. -/
public lemma open_patch (n : E d) (r : ℝ) : IsOpen (patch n r) :=
  (isOpen_lt continuous_norm continuous_const).inter (open_side n)

private lemma away (hn : n ≠ 0) : ∀ᵐ x, ⟪n, x⟫ ≠ 0 := by
  have h : (ℝ ∙ n)ᗮ ≠ ⊤ := by
    intro h
    have hmem : n ∈ (ℝ ∙ n)ᗮ := h.symm ▸ Submodule.mem_top
    exact hn (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem))
  rw [ae_iff]
  simpa only [not_not, Set.ext_iff, Submodule.mem_orthogonal_singleton_iff_inner_right] using
    (show volume {x | ⟪n, x⟫ = 0} = 0 by
      rw [show {x | ⟪n, x⟫ = 0} = ((ℝ ∙ n)ᗮ : Set (E d)) by
        ext; exact Submodule.mem_orthogonal_singleton_iff_inner_right.symm]
      exact Measure.addHaar_submodule volume _ h)

private lemma cut_lip {C : NNReal} (hf : LipschitzWith C φ)
    (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) : LipschitzWith C ((side n).indicator φ) := by
  have cross (x y : E d) (hx : x ∈ side n) (hy : y ∉ side n) :
      ‖φ x‖ ≤ C * ‖x - y‖ := by
    have hn : n ≠ 0 := fun he => hy (Or.inl he)
    have hy' : ⟪n, y⟫ ≤ 0 := le_of_not_gt fun h => hy (Or.inr h)
    have hx' := hx.resolve_left hn
    let t := ⟪n, x⟫ / (⟪n, x⟫ - ⟪n, y⟫)
    have hd : 0 < ⟪n, x⟫ - ⟪n, y⟫ := sub_pos.mpr (hy'.trans_lt hx')
    have ht : 0 ≤ t := div_nonneg hx'.le hd.le
    have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have h0 := hz hn (x - t • (x - y)) (by
      rw [inner_sub_right, real_inner_smul_right, inner_sub_right]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd.ne').symm)
    have h := lipschitzWith_iff_norm_sub_le.mp hf x (x - t • (x - y))
    rw [h0, sub_zero, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) ht') C.coe_nonneg)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  by_cases hx : x ∈ side n <;> by_cases hy : y ∈ side n
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    exact lipschitzWith_iff_norm_sub_le.mp hf _ _
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
    exact cross x y hx hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, norm_sub_rev]
    exact cross y x hy hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    positivity

private lemma cut_deriv (hφ : Differentiable ℝ φ) (n v : E d) :
    ∀ᵐ x, lineDeriv ℝ ((side n).indicator φ) x v =
      ⟪v, (side n).indicator (gradient φ) x⟫ := by
  have hmem (x : E d) (hx : x ∈ side n) : lineDeriv ℝ ((side n).indicator φ) x v =
      ⟪v, (side n).indicator (gradient φ) x⟫ := by
    have he : (side n).indicator φ =ᶠ[𝓝 x] φ :=
      ((open_side n).eventually_mem hx).mono fun _ h => indicator_of_mem h _
    rw [he.lineDeriv_eq, (hφ x).lineDeriv_eq_fderiv, indicator_of_mem hx,
      real_inner_comm, inner_gradient_left]
  by_cases hn : n = 0
  · exact Eventually.of_forall fun x => hmem x (Or.inl hn)
  filter_upwards [away hn] with x hx
  rcases hx.lt_or_gt with h | h
  · have he : (side n).indicator φ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(innerSL ℝ n).continuous.continuousAt.eventually (gt_mem_nhds h)]
        with y hy using indicator_of_notMem (fun hz : y ∈ side n =>
          (not_lt_of_ge (le_of_lt hy)) (hz.resolve_left hn)) _
    have hx' : x ∉ side n := fun he => (not_lt_of_ge h.le) (he.resolve_left hn)
    rw [he.lineDeriv_eq, indicator_of_notMem hx', inner_zero_right,
      (differentiableAt_const _).lineDeriv_eq_fderiv]
    simp
  exact hmem x (Or.inr h)

private lemma cut_weak {C : NNReal} (hf : LipschitzWith C φ) (hφ : Differentiable ℝ φ)
    (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) (hψ : IsTestFunctionOn univ ψ) (v : E d) :
    (∫ x, ⟪v, (side n).indicator (gradient φ) x⟫ * ψ x) =
      -∫ x, (side n).indicator φ x * fderiv ℝ ψ x v := by
  obtain ⟨_, hl⟩ := hψ.1.lipschitzWith_of_hasCompactSupport hψ.2.1 (by simp)
  have eq := (cut_lip hf hz).integral_lineDeriv_mul_eq (μ := volume) hl hψ.2.1 v
  rw [← integral_neg]
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae ?_))
  · filter_upwards [cut_deriv hφ n v] with x hx
    rw [hx]
  · filter_upwards with x
    rw [(hψ.1.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg, neg_mul, mul_comm]

private lemma cut_support (hφ : IsTestFunctionOn (ball 0 r) φ) (n : E d) :
    ∃ K : Set (E d), IsCompact K ∧ (∀ x ∉ K, (side n).indicator φ x = 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ K, x + t • n ∈ patch n r := by
  let K := tsupport φ ∩ {x | 0 ≤ ⟪n, x⟫}
  have hc : IsCompact K := hφ.2.1.inter_right
    (isClosed_le continuous_const (innerSL ℝ n).continuous)
  obtain ⟨δ, hδ, hs⟩ := hc.exists_cthickening_subset_open isOpen_ball
    (inter_subset_left.trans hφ.2.2)
  refine ⟨K, hc, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ side n
    · have h0 : 0 ≤ ⟪n, x⟫ := h.elim (fun he => by simp [he]) (fun he => he.le)
      rw [indicator_of_mem h]
      exact image_eq_zero_of_notMem_tsupport (fun hz => hx ⟨hz, h0⟩)
    exact indicator_of_notMem h _
  · have ht : Tendsto (fun t : ℝ => t • n) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (fun t : ℝ => t • n) := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin, ht.eventually (ball_mem_nhds 0 hδ)] with t ht' ht'' x hx
    refine ⟨mem_ball_zero_iff.mp (hs (mem_cthickening_of_dist_le _ _ _ _ hx ?_)), ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left]
      exact (mem_ball_zero_iff.mp ht'').le
    · by_cases hn : n = 0
      · exact Or.inl hn
      right
      rw [inner_add_right, real_inner_smul_right]
      exact add_pos_of_nonneg_of_pos hx.2 (mul_pos ht' (real_inner_self_pos.mpr hn))

private lemma cut_test (hφ : IsTestFunctionOn (ball 0 r) φ)
    (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) :
    ∃ w ∈ zeroTrace (patch n r), ⇑w.fst =ᵐ[volume] (side n).indicator φ ∧
      ⇑w.snd =ᵐ[volume] (side n).indicator (gradient φ) := by
  obtain ⟨C, hl⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2.1 (by simp)
  have hm : NullMeasurableSet (side n) volume := (open_side n).measurableSet.nullMeasurableSet
  have hv : MemLp ((side n).indicator φ) 2 volume :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).indicator hm
  have hc : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hφ.1.continuous_fderiv (by simp))
  have hcg : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.intro hφ.2.1 fun x hx => ?_
    rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  have hg : MemLp ((side n).indicator (gradient φ)) 2 volume :=
    (hc.memLp_of_hasCompactSupport hcg).indicator hm
  let w : Jet d := WithLp.toLp 2 (hv.toLp _, hg.toLp _)
  have hv' : ⇑w.fst =ᵐ[volume] (side n).indicator φ := hv.coeFn_toLp
  have hg' : ⇑w.snd =ᵐ[volume] (side n).indicator (gradient φ) := hg.coeFn_toLp
  refine ⟨w, ?_, hv', hg'⟩
  have hw : WeakJet w := by
    intro ψ hψ v
    refine Eq.trans (integral_congr_ae ?_) ((cut_weak hl (hφ.1.differentiable (by simp))
      hz hψ v).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [hg'] with x hx; rw [hx]
    · filter_upwards [hv'] with x hx; rw [hx]
  obtain ⟨K, hK, hs, ht⟩ := cut_support hφ n
  exact hw.inward (open_patch n r) hK (hv'.mono fun x hx h => hx.trans (hs x h)) n ht

private lemma test_zero_integral (hφ : IsTestFunctionOn (ball 0 r) φ)
    (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) (v : E d) :
    (∫ x, ⟪v, (side n).indicator (gradient φ) x⟫) = 0 := by
  obtain ⟨_, hl⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2.1 (by simp)
  have hc : HasCompactSupport ((side n).indicator φ) := by
    refine HasCompactSupport.intro hφ.2.1 fun x hx => ?_
    by_cases h : x ∈ side n
    · rw [indicator_of_mem h, image_eq_zero_of_notMem_tsupport hx]
    exact indicator_of_notMem h _
  have hconst : LipschitzWith 0 (fun _ : E d => (1 : ℝ)) :=
    LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have h := hconst.integral_lineDeriv_mul_eq (μ := volume)
    (cut_lip hl hz) hc (-v)
  have h0 (x : E d) : lineDeriv ℝ (fun _ => (1 : ℝ)) x (-v) = 0 := by
    rw [(differentiableAt_const _).lineDeriv_eq_fderiv]; simp
  simp only [h0, zero_mul, integral_zero, neg_neg, mul_one] at h
  refine Eq.trans (integral_congr_ae ?_) h.symm
  filter_upwards [cut_deriv (hφ.1.differentiable (by simp)) n v] with x hx using hx.symm

private lemma cut_affine (ha : n ≠ 0 → a ∈ ℝ ∙ n) (hψ : IsTestFunctionOn univ ψ) (v : E d) :
    (∫ x, ⟪v, (side n).indicator (fun _ => a) x⟫ * ψ x) =
      -∫ x, (side n).indicator (fun y => ⟪a, y⟫) x * fderiv ℝ ψ x v := by
  have hz (hn : n ≠ 0) (y : E d) (hy : ⟪n, y⟫ = 0) : innerSL ℝ a y = 0 := by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp (ha hn)
    rw [← hs, innerSL_apply_apply, real_inner_smul_left, hy, mul_zero]
  have hg : gradient (innerSL ℝ a) = fun _ => a := by
    funext x
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, (innerSL ℝ a).hasFDerivAt.fderiv]
    rfl
  have h := cut_weak (innerSL ℝ a).lipschitzWith (innerSL ℝ a).differentiable hz hψ v
  rw [hg] at h
  exact h

variable {U : Set (E d)} {u w f : Jet d} {A : E d →L[ℝ] E d}

private lemma restrict_graph (h : patch n r ⊆ U) (hw : w ∈ zeroTrace (patch n r)) :
    w ∈ zeroTrace U := by
  refine closure_mono (s := (testGraph (patch n r) : Set (Jet d)))
    (t := (testGraph U : Set (Jet d))) ?_ hw
  rintro z ⟨g, hg, hv, hd⟩
  exact ⟨g, ⟨hg.1, hg.2.1, hg.2.2.trans h⟩, hv, hd⟩

private lemma residual_gradient (hu : u ∈ zeroTrace U)
    (hU : ∀ x, ‖x‖ < r → (x ∈ U ↔ x ∈ side n))
    (ha : n ≠ 0 → a ∈ ℝ ∙ n) (hψ : IsTestFunctionOn (ball 0 r) ψ) (v : E d) :
    (∫ x, ⟪v, (patch n r).indicator (fun y => u.snd y - a) x⟫ * ψ x) =
      -∫ x, (u.fst x - (side n).indicator (fun y => ⟪a, y⟫) x) * fderiv ℝ ψ x v := by
  have hψ' : IsTestFunctionOn univ ψ := ⟨hψ.1, hψ.2.1, subset_univ _⟩
  let b := (side n).indicator fun _ => a
  let g := (side n).indicator fun y => ⟪a, y⟫
  have hmeas := (open_side n).measurableSet
  have hi : Integrable (fun x => ⟪v, b x⟫ * ψ x) := by
    have h := ((continuous_const (y := ⟪v, a⟫)).mul hψ.1.continuous).integrable_of_hasCompactSupport
      (μ := volume) hψ.2.1.mul_left
    refine (h.indicator hmeas).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ side n <;> simp [b, hx]
  have hd : Integrable (fun x => g x * fderiv ℝ ψ x v) := by
    have h := ((innerSL ℝ a).continuous.mul
      ((hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))))
      |>.integrable_of_hasCompactSupport (μ := volume) (hψ.2.1.fderiv_apply ℝ v).mul_left
    refine (h.indicator hmeas).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ side n <;> simp [g, hx]
  have hi' : Integrable (fun x => ⟪v, u.snd x⟫ * ψ x) :=
    ((innerSL ℝ v).comp_memLp u.snd).integrable_mul
      (hψ.1.continuous.memLp_of_hasCompactSupport (p := 2) hψ.2.1)
  have hd' : Integrable (fun x => u.fst x * fderiv ℝ ψ x v) :=
    (Lp.memLp u.fst).integrable_mul (((hψ.1.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (p := 2) (hψ.2.1.fderiv_apply ℝ v))
  have he : (∫ x, ⟪v, (patch n r).indicator (fun y => u.snd y - a) x⟫ * ψ x) =
      ∫ x, ⟪v, u.snd x⟫ * ψ x - ⟪v, b x⟫ * ψ x := by
    apply integral_congr_ae
    filter_upwards [zero_outside hu] with x hx
    by_cases ht : x ∈ tsupport ψ
    · have hr := mem_ball_zero_iff.mp (hψ.2.2 ht)
      by_cases hs : x ∈ side n
      · have hp : x ∈ patch n r := ⟨hr, hs⟩
        simp [hp, b, hs, inner_sub_right, sub_mul]
      · have hp : x ∉ patch n r := fun h => hs h.2
        simp [hp, b, hs, (hx (mt (hU x hr).mp hs)).2]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [he, integral_sub hi' hi, weak_gradient hu _ hψ' v]
  simp_rw [sub_mul]
  rw [integral_sub hd' hd]
  have heq : (∫ x, ⟪v, b x⟫ * ψ x) = -∫ x, g x * fderiv ℝ ψ x v := cut_affine ha hψ' v
  rw [heq, neg_sub_neg, neg_sub]

private lemma jet_pair (A : E d →L[ℝ] E d) (u z : Jet d) :
    ⟪A.compLpL 2 volume u.snd, z.snd⟫ = ∫ x, ⟪A (u.snd x), z.snd x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL u.snd] with x hx
  rw [hx]

private lemma gradient_integrable (A : E d →L[ℝ] E d) (u z : Jet d) :
    Integrable (fun x => ⟪A (u.snd x), z.snd x⟫) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (A.compLpL 2 volume u.snd) z.snd).congr
  filter_upwards [A.coeFn_compLpL u.snd] with x hx
  rw [hx]

private lemma residual_flux
    (he : ∀ z ∈ zeroTrace (patch n r), ⟪A.compLpL 2 volume u.snd, z.snd⟫ = 0)
    (hφ : IsTestFunctionOn (ball 0 r) φ) (hz : n ≠ 0 → ∀ y, ⟪n, y⟫ = 0 → φ y = 0) :
    (∫ x, fderiv ℝ φ x (A ((patch n r).indicator (fun y => u.snd y - a) x))) = 0 := by
  obtain ⟨z, hzt, _, hzg⟩ := cut_test hφ hz
  have h1 := he z hzt
  rw [jet_pair] at h1
  have h2 : (∫ x, ⟪A a, z.snd x⟫) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (test_zero_integral hφ hz (A a))
    filter_upwards [hzg] with x hx
    rw [hx]
  have hint : Integrable (fun x => ⟪A a, z.snd x⟫) := by
    have h := (Lp.memLp z.snd).locallyIntegrable (by norm_num)
    have hh := (h.integrableOn_isCompact (isCompact_closedBall (0 : E d) r)).mono_set
      (show patch n r ⊆ closedBall 0 r from fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le)
    have hi : Integrable ⇑z.snd := by
      apply (hh.integrable_indicator (open_patch n r).measurableSet).congr
      filter_upwards [zero_outside hzt] with x hx
      by_cases hmem : x ∈ patch n r
      · exact indicator_of_mem hmem _
      · rw [indicator_of_notMem hmem, (hx hmem).2]
    exact hi.const_inner _
  have ee := integral_sub (gradient_integrable A u z) hint
  rw [h1, h2, sub_zero] at ee
  refine Eq.trans (integral_congr_ae ?_) ee
  filter_upwards [hzg] with x hx
  rw [hx, ← inner_sub_left, ← map_sub, ← inner_gradient_left, real_inner_comm]
  by_cases ht : x ∈ tsupport φ
  · have hr := mem_ball_zero_iff.mp (hφ.2.2 ht)
    by_cases hs : x ∈ side n
    · rw [indicator_of_mem hs, indicator_of_mem (show x ∈ patch n r from ⟨hr, hs⟩)]
    · have hp : x ∉ patch n r := fun h => hs h.2
      rw [indicator_of_notMem hs, indicator_of_notMem hp, map_zero, inner_zero_left,
        inner_zero_right]
  · by_cases hs : x ∈ side n <;> simp [hs, gradient, fderiv_of_notMem_tsupport ℝ ht]

private lemma to_frozen (hu : u ∈ zeroTrace U)
    (hU : ∀ x, ‖x‖ < r → (x ∈ U ↔ x ∈ side n)) (ha : n ≠ 0 → a ∈ ℝ ∙ n)
    (he : ∀ z ∈ zeroTrace (patch n r), ⟪A.compLpL 2 volume u.snd, z.snd⟫ = 0) :
    FrozenField r n A ((patch n r).indicator fun y => u.snd y - a) := by
  apply of_weak_gradient (fun x => u.fst x - (side n).indicator (fun y => ⟪a, y⟫) x)
  · have hl := (Lp.memLp u.snd).locallyIntegrable (by norm_num)
    have hi := (hl.integrableOn_isCompact (isCompact_closedBall (0 : E d) r)).sub
      (integrableOn_const (C := a) measure_closedBall_lt_top.ne)
    exact (hi.mono_set (fun x (hx : x ∈ patch n r) => mem_closedBall_zero_iff.mpr hx.1.le))
      |>.integrable_indicator (open_patch n r).measurableSet
  · intro hn y hy
    exact indicator_of_notMem (fun hz : y ∈ patch n r =>
      (not_lt_of_ge hy.le) (hz.2.resolve_left hn)) _
  · exact fun _ hψ v => residual_gradient hu hU ha hψ v
  · exact fun _ hφ hz => residual_flux he hφ hz

private lemma comparison_bound {α : ℝ}
    (hell : ∀ v, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (hd : 0 < d) (hr : 0 < r)
    (hw : Solves (patch n r) (fun _ => A) 0 f w) :
    α * ‖w.snd‖ ≤ 2 * r * ‖f.fst‖ + ‖f.snd‖ := by
  have h1 := hw.2 w hw.1
  rw [zero_mul, zero_add] at h1
  have h2 : α * ‖w.snd‖ ^ 2 ≤ ⟪f, w⟫ := by
    rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
    apply integral_mono ((L2.integrable_inner _ _).const_mul _) (gradient_integrable _ _ _)
    exact fun x => by simp only [real_inner_self_eq_norm_sq]; exact hell _
  have h3 := poincare hd hr (show patch n r ⊆ closedBall 0 r from fun _ hx =>
    mem_closedBall_zero_iff.mpr hx.1.le) hw.1
  have h4 : ⟪f, w⟫ = ⟪f.fst, w.fst⟫ + ⟪f.snd, w.snd⟫ := WithLp.prod_inner_apply _ _
  rw [h4] at h2
  rcases (norm_nonneg w.snd).eq_or_lt with he | he
  · rw [← he, mul_zero]; positivity
  apply le_of_mul_le_mul_right _ he
  have h5 := (le_abs_self _).trans (abs_real_inner_le_norm f.fst w.fst)
  have h6 := (le_abs_self _).trans (abs_real_inner_le_norm f.snd w.snd)
  nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg f.fst)]

private lemma compare {α : ℝ} (hα : 0 < α)
    (hell : ∀ v, α * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) (hd : 0 < d) (hr : 0 < r)
    (hu : u ∈ zeroTrace U) (hU : ∀ x, ‖x‖ < r → (x ∈ U ↔ x ∈ side n))
    (hload : ∀ z ∈ zeroTrace (patch n r), ⟪A.compLpL 2 volume u.snd, z.snd⟫ = ⟪f, z⟫)
    (ha : n ≠ 0 → a ∈ ℝ ∙ n) :
    ∃ w : Jet d, α * ‖w.snd‖ ≤ 2 * r * ‖f.fst‖ + ‖f.snd‖ ∧
      FrozenField r n A ((patch n r).indicator fun y => (u - w).snd y - a) := by
  have hb : patch n r ⊆ closedBall 0 r := fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le
  obtain ⟨w, hw, _⟩ := existsUnique_solution (memLp_top_const A) hα
    (Eventually.of_forall fun _ => hell) le_rfl (Or.inr ⟨hd, r, hr, hb⟩) f
  have hsub : patch n r ⊆ U := fun y hy => (hU y hy.1).mpr hy.2
  have hw' := (zeroTrace U).sub_mem hu (restrict_graph hsub hw.1)
  refine ⟨w, comparison_bound hell hd hr hw, to_frozen hw' hU ha ?_⟩
  intro z hz
  have h := hw.2 z hz
  rw [zero_mul, zero_add] at h
  rw [show (u - w).snd = u.snd - w.snd from rfl, map_sub, inner_sub_left, hload z hz,
    jet_pair, h, sub_self]

open scoped Pointwise

/-- The square root of `volume.real s`, zero for infinite volume. -/
@[expose] public def scale (s : Set (E d)) : ℝ := √(volume.real s)

/-- On a set of positive finite volume, the root mean square error of the gradient component
from `a`. The value is zero for null sets and sets of infinite volume. -/
@[expose] public def error (u : Jet d) (s : Set (E d)) (a : E d) : ℝ :=
  lpNorm (fun x => u.snd x - a) 2 (volume.restrict s) / scale s

private lemma finite_patch (n : E d) (r : ℝ) : volume (patch n r) ≠ ⊤ :=
  ((measure_mono (show patch n r ⊆ ball 0 r from fun _ hx => mem_ball_zero_iff.mpr hx.1)).trans_lt
    measure_ball_lt_top).ne

/-- The square-root volume of a positive-radius ball or half-ball is positive. -/
public lemma scale_pos (n : E d) (hr : 0 < r) : 0 < scale (patch n r) := by
  have h : (patch n r).Nonempty := by
    by_cases hn : n = 0
    · exact ⟨0, by simpa using hr, Or.inl hn⟩
    have hp := norm_pos_iff.mpr hn
    refine ⟨(r / 2 / ‖n‖) • n, ?_, Or.inr ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
      exact half_lt_self hr
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
  exact Real.sqrt_pos.mpr (ENNReal.toReal_pos ((open_patch n r).measure_pos volume h).ne'
    (finite_patch n r))

/-- Dilation by `θ > 0` multiplies the square-root volume of a patch by `√(θ ^ d)`. -/
public lemma scale_mul (n : E d) (r : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    scale (patch n (θ * r)) = √(θ ^ d) * scale (patch n r) := by
  have he : patch n (θ * r) = θ • patch n r := by
    ext y
    rw [mem_smul_set]
    constructor
    · intro hy
      refine ⟨θ⁻¹ • y, ⟨?_, ?_⟩, smul_inv_smul₀ hθ.ne' _⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hθ]
        exact hy.1
      · exact hy.2.imp_right fun h => by rw [real_inner_smul_right]; exact mul_pos (by positivity) h
    · rintro ⟨x, hx, rfl⟩
      constructor
      · rw [norm_smul, Real.norm_of_nonneg hθ.le]; exact mul_lt_mul_of_pos_left hx.1 hθ
      · exact hx.2.imp_right fun h => by rw [real_inner_smul_right]; exact mul_pos hθ h
  rw [he, scale, scale, measureReal_def, Measure.addHaar_smul_of_nonneg _ hθ.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Real.sqrt_mul (by positivity)]
  rfl

private lemma offset_mem (u : Jet d) {s : Set (E d)} (hs : volume s ≠ ⊤) (a : E d) :
    MemLp (fun x => u.snd x - a) 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  exact ((Lp.memLp u.snd).mono_measure Measure.restrict_le_self).sub (memLp_const a)

/-- The normalized `L²` gradient error over a finite-volume set is the square root of its
mean squared pointwise error. -/
public lemma error_eq (u : Jet d) {s : Set (E d)} (hs : volume s ≠ ⊤) (a : E d) :
    error u s a = √(⨍ x in s, ‖u.snd x - a‖ ^ 2) := by
  rw [error, scale, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (offset_mem u hs a).aestronglyMeasurable, setAverage_eq, smul_eq_mul, ← div_eq_inv_mul,
    Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _)]
  norm_num [Real.sqrt_eq_rpow]

/-- The gradient RMS error on any set is nonnegative. -/
public lemma error_nn (u : Jet d) (s : Set (E d)) (a : E d) : 0 ≤ error u s a :=
  div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _)

private lemma error_transfer {s : Set (E d)} (hs : volume s ≠ ⊤) (u w : Jet d) (a : E d) :
    error u s a ≤ error w s a + ‖(u - w).snd‖ / scale s := by
  rw [error, error, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (lpNorm_le_lpNorm_add_lpNorm_sub (offset_mem w hs a) (by norm_num)).trans
  apply add_le_add_right
  rw [lpNorm_sub_comm, ← toReal_eLpNorm, Lp.norm_def]
  have he : ((fun x => u.snd x - a) - (fun x => w.snd x - a)) =ᵐ[volume.restrict s]
      ⇑(u - w).snd := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u.snd w.snd)] with x hx
    change u.snd x - a - (w.snd x - a) = (u.snd - w.snd) x
    rw [hx, Pi.sub_apply]; abel
  rw [eLpNorm_congr_ae he]
  exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- On a set of positive finite volume, the distance between two constant vectors is at most
the sum of their RMS errors from a common gradient. -/
public lemma constants_bound {s : Set (E d)} (hs : volume s ≠ ⊤) (hpos : 0 < scale s)
    (u : Jet d) (a b : E d) : ‖a - b‖ ≤ error u s a + error u s b := by
  have h := lpNorm_sub_le (g := fun x => u.snd x - b) (offset_mem u hs a) (by norm_num)
  rw [show ((fun x => u.snd x - a) - (fun x => u.snd x - b)) = fun _ => b - a by
    funext x; simp only [Pi.sub_apply]; abel,
    lpNorm_const' (by norm_num) (by norm_num), measureReal_restrict_apply_univ, norm_sub_rev] at h
  rw [error, error, ← add_div, le_div_iff₀ hpos]
  simpa [scale, Real.sqrt_eq_rpow] using h

/-- The error on a subset of a finite-volume set is bounded by the original unnormalized
`L²` error divided by the subset's square-root volume, with zero division interpreted as zero. -/
public lemma smaller_error (u : Jet d) {s t : Set (E d)} (hs : volume s ≠ ⊤)
    (ht : t ⊆ s) (a : E d) :
    error u t a ≤ lpNorm (fun x => u.snd x - a) 2 (volume.restrict s) / scale t := by
  unfold error
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (offset_mem u hs a).eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono ht le_rfl))

private lemma decay_transfer {θ C : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    {b : E d} (hf : error (u - w) (patch n (θ * r)) b ≤ C * θ * error (u - w) (patch n r) a) :
    error u (patch n (θ * r)) b ≤ C * θ * error u (patch n r) a +
      (C * θ + (√(θ ^ d))⁻¹) * (‖w.snd‖ / scale (patch n r)) := by
  have h1 := error_transfer (finite_patch n (θ * r)) u (u - w) b
  have h2 := error_transfer (finite_patch n r) (u - w) u a
  rw [sub_sub_cancel, scale_mul n r hθ] at h1
  rw [sub_right_comm, sub_self, zero_sub, show (-w).snd = -w.snd from rfl, norm_neg] at h2
  exact h1.trans ((add_le_add_left (hf.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    _).trans_eq (by rw [div_mul_eq_div_div_swap]; ring))

/-- Changing the comparison vector on a set of positive finite volume increases the RMS
error by at most the distance between the vectors. -/
public lemma shift_error {s : Set (E d)} (hs : volume s ≠ ⊤) (hpos : 0 < scale s)
    (u : Jet d) (a b : E d) : error u s b ≤ error u s a + ‖a - b‖ := by
  have h := lpNorm_add_le (g := fun _ => a - b) (offset_mem u hs a) (by norm_num)
  rw [show ((fun x => u.snd x - a) + (fun _ => a - b)) = fun x => u.snd x - b by
    funext x; simp only [Pi.add_apply]; abel, lpNorm_const' (by norm_num) (by norm_num),
    measureReal_restrict_apply_univ] at h
  rw [error, error, div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
  simpa [scale, Real.sqrt_eq_rpow] using h

private lemma shrink_error (u : Jet d) (n a : E d) (hr : 0 < r) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ ≤ 1) :
    error u (patch n (θ * r)) a ≤ error u (patch n r) a / √(θ ^ d) := by
  have hs : patch n (θ * r) ⊆ patch n r := fun _ hx =>
    ⟨hx.1.trans_le (mul_le_of_le_one_left hr.le hθ'), hx.2⟩
  refine (smaller_error u (finite_patch _ _) hs a).trans_eq ?_
  rw [scale_mul n r hθ, error, div_mul_eq_div_div_swap]

private lemma square_mem (u : Jet d) (n a : E d) (r : ℝ) :
    IntegrableOn (fun x => ‖u.snd x - a‖ ^ 2) (patch n r) := by
  exact (offset_mem u (finite_patch n r) a).norm.integrable_sq

/-- At any fixed ellipticity factor bound `L > 0`, the weak equation with frozen coefficient
`S S†` on a ball or half-ball admits a new comparison constant at any sufficiently small scale.
The new RMS error is at most `C θ` times the previous error plus the displayed loss from the
scalar and vector loads divided by the ellipticity bound and the square root of the patch
volume. Here `d > 0`, `‖S‖, ‖S⁻¹‖ ≤ L`, the lower bound is `α > 0`, the old and new
constants are normal on a half-ball and the old zero-trace domain agrees with the specified
side inside the ball. -/
public theorem comparison (hd : 0 < d) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : E d ≃L[ℝ] E d), ‖(S : E d →L[ℝ] E d)‖ ≤ L →
      ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L → ∀ (α : ℝ), 0 < α →
      let T := (S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)
      (∀ v, α * ‖v‖ ^ 2 ≤ ⟪T v, v⟫) → ∀ (U : Set (E d)) (u f : Jet d) (n a : E d)
        (r : ℝ), 0 < r → u ∈ zeroTrace U →
        (∀ x, ‖x‖ < r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫)) →
        (∀ z ∈ zeroTrace (patch n r), (∫ x, ⟪T (u.snd x), z.snd x⟫) = ⟪f, z⟫) →
        (n ≠ 0 → a ∈ ℝ ∙ n) → ∃ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) ∧
        ∀ θ ∈ Ioo 0 (min 1 (1 / (2 * L ^ 2))),
          error u (patch n (θ * r)) b ≤ C * θ * error u (patch n r) a +
            (C * θ + (√(θ ^ d))⁻¹) * ((2 * r * ‖f.fst‖ + ‖f.snd‖) / α / scale (patch n r)) := by
  obtain ⟨C, hC, hdec⟩ := frozen_rms d hL
  refine ⟨C, hC, ?_⟩
  intro S hS hi α hα T hell U u f n a r hr hu hU hload ha
  obtain ⟨w, hcomp, hw⟩ := compare (f := f) hα hell hd hr hu hU
    (fun z hz => (jet_pair T u z).trans (hload z hz)) ha
  obtain ⟨b, hb, he⟩ := hdec S hS hi (u - w).snd n a r hr ha (square_mem (u - w) n a r) hw
  refine ⟨b, hb, ?_⟩
  intro θ hθ
  have h := he θ hθ
  rw [← error_eq (u - w) (finite_patch _ _), ← error_eq (u - w) (finite_patch _ _)] at h
  apply (decay_transfer hθ.1 hC h).trans
  have ht := hθ.1
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((le_div_iff₀ hα).mpr (by rwa [mul_comm])) (scale_pos n hr).le) (by positivity)

private lemma compare_scales (hr : 0 < r) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (u : Jet d) (n a b : E d) :
    dist a b ≤ error u (patch n r) a / q ^ d + error u (patch n (q ^ 2 * r)) b := by
  rw [dist_eq_norm]
  apply (constants_bound (finite_patch _ _) (scale_pos n (by positivity : 0 < q ^ 2 * r))
    u a b).trans
  have h := shrink_error u n a hr (by positivity : 0 < q ^ 2) (pow_le_one₀ hq.le hq1)
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)] at h
  exact add_le_add h le_rfl

private lemma nested_error (u : Jet d) (n a : E d) {s q : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hl : q ^ 2 * r ≤ s) (hu : s ≤ r) :
    error u (patch n s) a ≤ error u (patch n r) a / q ^ d := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hl
  have h := shrink_error u n a hr (div_pos hs hr) ((div_le_one hr).mpr hu)
  rw [div_mul_cancel₀ _ hr.ne'] at h
  have hle : q ^ d ≤ √((s / r) ^ d) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) ((le_div_iff₀ hr).mpr hl) _
  exact h.trans (div_le_div_of_nonneg_left (error_nn _ _ _) (by positivity) hle)

private def jump (d : ℕ) (q : ℝ) := (q ^ d)⁻¹ + 1

private lemma jump_pos (d : ℕ) {q : ℝ} (hq : 0 < q) : 0 < jump d q := by
  unfold jump; positivity

private lemma adjacent {q B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) (hr : 0 < r)
    {b : E d} (ha : error u (patch n r) a ≤ B)
    (hb : error u (patch n (q ^ 2 * r)) b ≤ B * q) : dist a b ≤ jump d q * B := by
  apply (compare_scales hr hq hq1.le u n a b).trans
  exact (add_le_add (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ q ^ d))
    (hb.trans (mul_le_of_le_one_right hB hq1.le))).trans_eq (by unfold jump; ring)

private lemma at_powers {q B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hr : 0 < r) (ha : n ≠ 0 → a ∈ ℝ ∙ n) (he : error u (patch n r) a ≤ B)
    (step : ∀ i : ℕ, ∀ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) →
      dist a b ≤ jump d q * B / (1 - q) →
      error u (patch n ((q ^ 2) ^ i * r)) b ≤ B * q ^ i →
      ∃ c, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n ((q ^ 2) ^ (i + 1) * r)) c ≤ B * q ^ (i + 1))
    (i : ℕ) : ∃ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) ∧
      dist a b ≤ jump d q * B / (1 - q) * (1 - q ^ i) ∧
      error u (patch n ((q ^ 2) ^ i * r)) b ≤ B * q ^ i := by
  induction i with
  | zero => exact ⟨a, ha, by simp, by simpa using he⟩
  | succ i ih =>
    obtain ⟨b, hb, hdist, herror⟩ := ih
    have hgap := sub_pos.mpr hq1
    have hJ := jump_pos d hq
    obtain ⟨c, hc, he'⟩ := step i b hb (hdist.trans
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))) herror
    refine ⟨c, hc, ?_, he'⟩
    rw [pow_succ (q ^ 2), mul_comm _ (q ^ 2), mul_assoc, pow_succ q i, ← mul_assoc B] at he'
    have had := adjacent hq hq1 (by positivity) (by positivity) herror he'
    apply (dist_triangle a b c).trans
    apply (add_le_add hdist had).trans_eq
    rw [pow_succ q i]
    field_simp
    ring

private lemma limit_at_powers {q B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hr : 0 < r) {b : ℕ → E d} (hb : ∀ i, n ≠ 0 → b i ∈ ℝ ∙ n)
    (he : ∀ i : ℕ, error u (patch n ((q ^ 2) ^ i * r)) (b i) ≤ B * q ^ i) :
    ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ Tendsto b atTop (𝓝 c) ∧
      ∀ i : ℕ, error u (patch n ((q ^ 2) ^ i * r)) c ≤
        (1 + jump d q / (1 - q)) * B * q ^ i := by
  have had (i : ℕ) : dist (b i) (b (i + 1)) ≤ jump d q * B * q ^ i := by
    have h := he (i + 1)
    rw [pow_succ (q ^ 2), mul_comm _ (q ^ 2), mul_assoc, pow_succ q i, ← mul_assoc B] at h
    rw [mul_assoc]
    exact adjacent hq hq1 (by positivity) (by positivity) (he i) h
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq1 had)
  refine ⟨c, fun hn => (ℝ ∙ n).isClosed_of_finiteDimensional.mem_of_tendsto hc
    (Eventually.of_forall fun i => hb i hn), hc, fun i => ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto _ _ hq1 had hc i
  rw [dist_eq_norm] at hd
  exact (shift_error (finite_patch n ((q ^ 2) ^ i * r)) (scale_pos n (by positivity)) u
    (b i) c).trans ((add_le_add (he i) hd).trans_eq (by ring))

private lemma intermediate_error {q B : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hr : 0 < r) {c : E d} (he : ∀ i : ℕ, error u (patch n ((q ^ 2) ^ i * r)) c ≤ B * q ^ i)
    {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    error u (patch n s) c ≤ B / (q ^ d * q) * √(s / r) := by
  obtain ⟨i, hi, hi'⟩ := exists_nat_pow_near_of_lt_one (div_pos hs hr) ((div_le_one hr).mpr hsr)
    (by positivity : 0 < q ^ 2) (by nlinarith)
  have hsmall := (lt_div_iff₀ hr).mp hi
  rw [pow_succ', mul_assoc] at hsmall
  have hbig := (div_le_iff₀ hr).mp hi'
  have hrad : q ^ i * q ≤ √(s / r) := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_succ, ← pow_mul, Nat.mul_comm, pow_mul]
    exact hi.le
  calc
    _ ≤ error u (patch n ((q ^ 2) ^ i * r)) c / q ^ d := nested_error u n c
      (by positivity) hq hsmall.le hbig
    _ ≤ B * q ^ i / q ^ d := div_le_div_of_nonneg_right (he i) (by positivity)
    _ = B / (q ^ d * q) * (q ^ i * q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrad (by positivity)

private lemma one_step {q B K M : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hr : 0 < r) (hK : 0 ≤ K)
    (hsmall : K * √r * (B + (‖a‖ + jump d q * B / (1 - q)) + M) ≤ q / 2 * B)
    (hstep : ∀ s ∈ Ioc 0 r, ∀ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) →
      ∃ c, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n (q ^ 2 * s)) c ≤
        q / 2 * error u (patch n s) b + K * √s * (error u (patch n s) b + ‖b‖ + M))
    (i : ℕ) (b : E d) (hb : n ≠ 0 → b ∈ ℝ ∙ n)
    (hd : dist a b ≤ jump d q * B / (1 - q))
    (he : error u (patch n ((q ^ 2) ^ i * r)) b ≤ B * q ^ i) :
    ∃ c, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n ((q ^ 2) ^ (i + 1) * r)) c ≤ B * q ^ (i + 1) := by
  let s := (q ^ 2) ^ i * r
  have hs : s ∈ Ioc 0 r := ⟨by unfold s; positivity, mul_le_of_le_one_left hr.le
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hq.le hq1.le))⟩
  obtain ⟨c, hc, h⟩ := hstep s hs b hb
  refine ⟨c, hc, ?_⟩
  rw [pow_succ' (q ^ 2), mul_assoc]
  apply h.trans
  have hroot : √s = √r * q ^ i := by
    unfold s
    rw [mul_comm, Real.sqrt_mul hr.le, ← pow_mul, Nat.mul_comm, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hnorm : ‖b‖ ≤ ‖a‖ + jump d q * B / (1 - q) := by
    rw [dist_comm, dist_eq_norm] at hd
    linarith [norm_sub_norm_le b a]
  have he' : error u (patch n s) b ≤ B := he.trans
    (mul_le_of_le_one_right hB (pow_le_one₀ hq.le hq1.le))
  rw [hroot]
  calc
    _ ≤ q / 2 * (B * q ^ i) + K * (√r * q ^ i) *
        (B + (‖a‖ + jump d q * B / (1 - q)) + M) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsmall (pow_nonneg hq.le i),
        show B * q ^ (i + 1) = B * q ^ i * q by ring]

/-- Iterate a gradient comparison at ratio `q²`, `0 < q < 1`, from radius `r > 0`. Assume
an initial error bound `B ≥ 0` from `a`, normal on a half-ball, and the displayed one-step
inequality for all smaller radii and admissible constants with nonnegative `K` and real `M`.
Under the stated smallness inequality there is one limiting constant, normal on the half-ball,
with the indicated square-root RMS bound for every radius `0 < s ≤ r`. -/
public theorem iterate {q B K M : ℝ} (hq : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hr : 0 < r) (hK : 0 ≤ K)
    (ha : n ≠ 0 → a ∈ ℝ ∙ n) (he : error u (patch n r) a ≤ B)
    (hsmall : K * √r * (B + (‖a‖ + ((q ^ d)⁻¹ + 1) * B / (1 - q)) + M) ≤ q / 2 * B)
    (hstep : ∀ s ∈ Ioc 0 r, ∀ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) →
      ∃ c, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n (q ^ 2 * s)) c ≤
        q / 2 * error u (patch n s) b + K * √s * (error u (patch n s) b + ‖b‖ + M)) :
    ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ dist a c ≤ ((q ^ d)⁻¹ + 1) * B / (1 - q) ∧
      ∀ s ∈ Ioc 0 r, error u (patch n s) c ≤
        ((1 + ((q ^ d)⁻¹ + 1) / (1 - q)) * B / (q ^ d * q)) * √(s / r) := by
  have hJ := jump_pos d hq
  have hgap := sub_pos.mpr hq1
  choose b hb hd h using at_powers hq hq1 hB hr ha he (one_step hq hq1 hB hr hK hsmall hstep)
  obtain ⟨c, hc, ht, hlim⟩ := limit_at_powers hq hq1 hB hr hb h
  refine ⟨c, hc, ?_, fun s hs => intermediate_error hq hq1 (by positivity) hr hlim hs.1 hs.2⟩
  apply le_of_tendsto (tendsto_const_nhds.dist ht)
  exact Eventually.of_forall fun i => (hd i).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

section LocalLoads

variable {V : Type} [NormedAddCommGroup V] {s : Set (E d)}

private def localLp (hs : MeasurableSet s) {g : E d → V} (hg : MemLp g 2 (volume.restrict s)) :
    Lp V 2 (volume : Measure (E d)) :=
  ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hg).toLp _

private lemma localLp_ae (hs : MeasurableSet s) {g : E d → V}
    (hg : MemLp g 2 (volume.restrict s)) : ⇑(localLp hs hg) =ᵐ[volume] s.indicator g :=
  MemLp.coeFn_toLp _

private lemma localLp_norm (hs : MeasurableSet s) {g : E d → V}
    (hg : MemLp g 2 (volume.restrict s)) : ‖localLp hs hg‖ = lpNorm g 2 (volume.restrict s) := by
  rw [localLp, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    toReal_eLpNorm]

private lemma localLp_bound (hs : MeasurableSet s) (ht : volume s ≠ ⊤) {g : E d → V}
    (hg : MemLp g 2 (volume.restrict s)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ x ∂volume.restrict s, ‖g x‖ ≤ B) : ‖localLp hs hg‖ ≤ B * scale s := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hc : MemLp (fun _ => B) 2 (volume.restrict s) := memLp_const _
  have hle := ENNReal.toReal_mono hc.eLpNorm_ne_top (eLpNorm_mono_ae hg.aestronglyMeasurable
    (hb.mono fun x hx => hx.trans (le_abs_self B)))
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const' (by norm_num) (by norm_num),
    Real.norm_of_nonneg hB, measureReal_restrict_apply_univ] at hle
  rw [localLp_norm]
  simpa [scale, Real.sqrt_eq_rpow] using hle

private lemma integral_constant (hr : 0 < r) (hw : w ∈ zeroTrace (patch n r)) (c : E d) :
    (∫ x, ⟪c, w.snd x⟫) = 0 := by
  let b : ContDiffBump (0 : E d) := ⟨r, r + 1, hr, by linarith⟩
  have hb : IsTestFunctionOn univ b := ⟨b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have h := weak_gradient hw b hb c
  have e : (∫ x, w.fst x * fderiv ℝ b x c) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [zero_outside hw] with x hx
    by_cases hy : x ∈ patch n r
    · have he := b.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hy.1)
      rw [he.fderiv_eq]
      simp
    · rw [(hx hy).1, zero_mul]; rfl
  rw [e, neg_zero] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [zero_outside hw] with x hx
  by_cases hy : x ∈ patch n r
  · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.1.le), mul_one]
  · simp [(hx hy).2]

private lemma flux_load {P : E d → E d} (hP : MemLp P 2 (volume.restrict (patch n r)))
    (hz : w ∈ zeroTrace (patch n r)) :
    ⟪localLp (open_patch n r).measurableSet hP, w.snd⟫ = ∫ x, ⟪P x, w.snd x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localLp_ae (open_patch n r).measurableSet hP, zero_outside hz] with x hx hz'
  rw [hx]
  by_cases hy : x ∈ patch n r
  · rw [indicator_of_mem hy]
  · simp [(hz' hy).2]

private lemma local_pair_integrable {P : E d → E d}
    (hP : MemLp P 2 (volume.restrict (patch n r))) (hz : w ∈ zeroTrace (patch n r)) :
    Integrable (fun x => ⟪P x, w.snd x⟫) := by
  let hs := (open_patch n r).measurableSet
  apply (L2.integrable_inner (𝕜 := ℝ) (localLp hs hP) w.snd).congr
  filter_upwards [localLp_ae hs hP, zero_outside hz] with x hx hz'
  rw [hx]
  by_cases hy : x ∈ patch n r
  · rw [indicator_of_mem hy]
  · simp [(hz' hy).2]

variable {B : E d → E d →L[ℝ] E d} {F : E d → E d} {b : E d → ℝ} {K M : ℝ}

private lemma variation_load (hr : 0 < r) (u : Jet d) (hK : 0 ≤ K)
    (hB : ContinuousOn B (patch n r)) (hv : ∀ x ∈ patch n r, ‖A - B x‖ ≤ K) :
    MemLp (fun x => (A - B x) (u.snd x)) 2 (volume.restrict (patch n r)) ∧
    ∃ D : Lp (E d) 2 (volume : Measure (E d)),
      ‖D‖ ≤ K * (error u (patch n r) a + ‖a‖) * scale (patch n r) ∧
      ∀ z ∈ zeroTrace (patch n r), ⟪D, z.snd⟫ =
        ∫ x, ⟪(A - B x) (u.snd x), z.snd x⟫ := by
  let s := patch n r
  have hs := (open_patch n r).measurableSet
  have hu : MemLp ⇑u.snd 2 (volume.restrict s) := (Lp.memLp _).mono_measure Measure.restrict_le_self
  let P := fun x => (A - B x) (u.snd x)
  have hp : AEStronglyMeasurable P (volume.restrict s) :=
    (ContinuousLinearMap.apply ℝ (E d)).aestronglyMeasurable_comp₂ hu.aestronglyMeasurable
      ((continuousOn_const.sub hB).aestronglyMeasurable hs)
  have hle : ∀ᵐ x ∂volume.restrict s, ‖P x‖ ≤ ‖(K • ⇑u.snd) x‖ := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hK]
    exact ((A - B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hv x hx) (norm_nonneg _))
  have hm := (hu.const_smul K).mono hp hle
  refine ⟨hm, localLp hs hm, ?_, fun _ hz => flux_load hm hz⟩
  have ht := finite_patch n r
  have hn := ENNReal.toReal_mono (hu.const_smul K).eLpNorm_ne_top (eLpNorm_mono_ae hp hle)
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg hK] at hn
  have h0 := shift_error ht (scale_pos n hr) u a 0
  simp only [error, sub_zero] at h0
  have hh := (div_le_iff₀ (scale_pos n hr)).mp h0
  rw [localLp_norm, mul_assoc]
  exact hn.trans (mul_le_mul_of_nonneg_left hh hK)

private lemma make_load (hr : 0 < r) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB : ContinuousOn B (patch n r)) (hv : ∀ x ∈ patch n r, ‖A - B x‖ ≤ K * √r)
    (hb : AEStronglyMeasurable b (volume.restrict (patch n r)))
    (hb' : ∀ᵐ x ∂volume.restrict (patch n r), ‖b x‖ ≤ M)
    (hF : ContinuousOn F (patch n r)) (hF' : ∀ x ∈ patch n r, ‖F x - F 0‖ ≤ M * √r)
    (he : ∀ z ∈ zeroTrace (patch n r),
      (∫ x, ⟪B x (u.snd x) - F x, z.snd x⟫) = ∫ x, b x * z.fst x) :
    ∃ f : Jet d, ‖f.fst‖ ≤ M * scale (patch n r) ∧
      ‖f.snd‖ ≤ (K * √r * (error u (patch n r) a + ‖a‖) + M * √r) * scale (patch n r) ∧
      ∀ z ∈ zeroTrace (patch n r), (∫ x, ⟪A (u.snd x), z.snd x⟫) = ⟪f, z⟫ := by
  let s := patch n r
  have hs := (open_patch n r).measurableSet
  have ht := finite_patch n r
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hbm : MemLp b 2 (volume.restrict s) := MemLp.of_bound hb M hb'
  have hFm : MemLp (fun x => F x - F 0) 2 (volume.restrict s) :=
    MemLp.of_bound ((hF.sub continuousOn_const).aestronglyMeasurable hs) (M * √r)
      ((ae_restrict_mem hs).mono hF')
  obtain ⟨hP, D, hD, hd⟩ := variation_load (a := a) hr u (by positivity) hB hv
  let f : Jet d := WithLp.toLp 2 (localLp hs hbm, D + localLp hs hFm)
  refine ⟨f, localLp_bound hs ht hbm hM hb', ?_, ?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hD (localLp_bound hs ht hFm (by positivity)
      ((ae_restrict_mem hs).mono hF')))
  intro z hz
  have hf : ⟪f, z⟫ = ⟪localLp hs hbm, z.fst⟫ + ⟪D + localLp hs hFm, z.snd⟫ :=
    WithLp.prod_inner_apply _ _
  have hbint : ⟪localLp hs hbm, z.fst⟫ = ∫ x, b x * z.fst x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [localLp_ae hs hbm, zero_outside hz] with x hx hz'
    by_cases h : x ∈ s
    · rw [hx, indicator_of_mem h, Real.inner_apply]
    · simp [(hz' h).1]
  rw [hf, hbint, ← he z hz, inner_add_left, hd z hz, flux_load hFm hz]
  have h1 := gradient_integrable A u z
  have h2 := local_pair_integrable hP hz
  have h3 := local_pair_integrable hFm hz
  have h4 := local_pair_integrable (memLp_const (F 0) (p := 2)) hz
  have heq (x : E d) : ⟪B x (u.snd x) - F x, z.snd x⟫ = ⟪A (u.snd x), z.snd x⟫ -
      (⟪(A - B x) (u.snd x), z.snd x⟫ + ⟪F x - F 0, z.snd x⟫) - ⟪F 0, z.snd x⟫ := by
    simp only [sub_apply, inner_sub_left]; ring
  simp_rw [heq]
  have h23 : Integrable (fun x => ⟪(A - B x) (u.snd x), z.snd x⟫ +
      ⟪F x - F 0, z.snd x⟫) := h2.add h3
  have h123 : Integrable (fun x => ⟪A (u.snd x), z.snd x⟫ -
      (⟪(A - B x) (u.snd x), z.snd x⟫ + ⟪F x - F 0, z.snd x⟫)) := h1.sub h23
  rw [integral_sub h123 h4, integral_constant hr hz,
    integral_sub h1 h23, integral_add h2 h3, sub_zero, sub_add_cancel]

private lemma load_scale {α C q X Y Z R : ℝ} (hα : 0 < α) (hC : 0 < C)
    (hq : 0 < q) (hr : 0 < r) (hr1 : r ≤ 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hR : 0 < R)
    (h1 : Z ≤ M * R) {W : ℝ} (h2 : W ≤ (K * √r * (X + Y) + M * √r) * R) :
    (C * q ^ 2 + (√((q ^ 2) ^ d))⁻¹) * ((2 * r * Z + W) / α / R) ≤
      ((C * q ^ 2 + (√((q ^ 2) ^ d))⁻¹) * (K + 3) / α) * √r * (X + Y + M) := by
  have ht : r ≤ √r := (Real.le_sqrt hr.le hr.le).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_right ht hM
  have h3 : 2 * r * M + (K * √r * (X + Y) + M * √r) ≤ (K + 3) * √r * (X + Y + M) := by
    nlinarith only [hm, mul_nonneg (Real.sqrt_nonneg r) (add_nonneg hX hY),
      mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg r)) hM]
  have he : (2 * r * Z + W) / α / R ≤ (K + 3) * √r * (X + Y + M) / α := by
    rw [div_right_comm, div_le_div_iff_of_pos_right hα, div_le_iff₀ hR]
    refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h2).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 hR.le)
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

private lemma freeze_step {L α C q : ℝ} (hC : 0 < C) (hq : 0 < q)
    (hθ : q ^ 2 ∈ Ioo 0 (min 1 (1 / (2 * L ^ 2)))) (habs : C * q ^ 2 ≤ q / 2)
    (hα : 0 < α) (hr : 0 < r) (hr1 : r ≤ 1) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hB : ContinuousOn B (patch n r)) (hv : ∀ x ∈ patch n r, ‖A - B x‖ ≤ K * √r)
    (hb : AEStronglyMeasurable b (volume.restrict (patch n r)))
    (hb' : ∀ᵐ x ∂volume.restrict (patch n r), ‖b x‖ ≤ M)
    (hF : ContinuousOn F (patch n r)) (hF' : ∀ x ∈ patch n r, ‖F x - F 0‖ ≤ M * √r)
    (he : ∀ z ∈ zeroTrace (patch n r),
      (∫ x, ⟪B x (u.snd x) - F x, z.snd x⟫) = ∫ x, b x * z.fst x)
    (hcomp : ∀ f : Jet d,
      (∀ z ∈ zeroTrace (patch n r), (∫ x, ⟪A (u.snd x), z.snd x⟫) = ⟪f, z⟫) →
      ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ ∀ θ ∈ Ioo 0 (min 1 (1 / (2 * L ^ 2))),
        error u (patch n (θ * r)) c ≤ C * θ * error u (patch n r) a +
          (C * θ + (√(θ ^ d))⁻¹) * ((2 * r * ‖f.fst‖ + ‖f.snd‖) / α / scale (patch n r))) :
    ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n (q ^ 2 * r)) c ≤
      q / 2 * error u (patch n r) a + ((C * q ^ 2 + (√((q ^ 2) ^ d))⁻¹) * (K + 3) / α) *
        √r * (error u (patch n r) a + ‖a‖ + M) := by
  obtain ⟨f, h1, h2, h3⟩ := make_load (a := a) hr hK hM hB hv hb hb' hF hF' he
  obtain ⟨c, hc, h⟩ := hcomp f h3
  exact ⟨c, hc, (h _ hθ).trans (add_le_add (mul_le_mul_of_nonneg_right habs (error_nn _ _ _))
    (load_scale hα hC hq hr hr1 hK hM (error_nn _ _ _) (norm_nonneg a) (scale_pos n hr) h1 h2))⟩

private lemma choose_ratio {L C : ℝ} (hL : 0 < L) (hC : 0 < C) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q ^ 2 ∈ Ioo 0 (min 1 (1 / (2 * L ^ 2))) ∧
      C * q ^ 2 ≤ q / 2 := by
  obtain ⟨q, hq, hq'⟩ := exists_between (show 0 < min (min 1 (1 / (2 * L ^ 2)))
    (1 / (2 * C)) by positivity)
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hq'
  have hq1 := (lt_min_iff.mp h1).1
  refine ⟨q, hq, hq1, ⟨by positivity, lt_trans (by nlinarith : q ^ 2 < q) h1⟩, ?_⟩
  have h := (lt_div_iff₀ (by positivity : 0 < 2 * C)).mp h2
  nlinarith [mul_le_mul_of_nonneg_right h.le hq.le]

private lemma uniform_iteration {q H : ℝ} (hq : 0 < q) (hq1 : q < 1) (hH : 0 < H) (d : ℕ) :
    ∃ R P : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < P ∧ ∀ (u : Jet d) (n a : E d) (r M : ℝ),
      r ∈ Ioc 0 R → 0 ≤ M → (n ≠ 0 → a ∈ ℝ ∙ n) →
      (∀ s ∈ Ioc 0 r, ∀ b : E d, (n ≠ 0 → b ∈ ℝ ∙ n) →
        ∃ c, (n ≠ 0 → c ∈ ℝ ∙ n) ∧ error u (patch n (q ^ 2 * s)) c ≤
          q / 2 * error u (patch n s) b + H * √s * (error u (patch n s) b + ‖b‖ + M)) →
      ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧
        dist a c ≤ P * (error u (patch n r) a + √r * (‖a‖ + M)) ∧
        ∀ s ∈ Ioc 0 r, error u (patch n s) c ≤
          P * (error u (patch n r) a + √r * (‖a‖ + M)) * √(s / r) := by
  let D := jump d q / (1 - q)
  let T := 1 + 4 * H / q
  have hJ := jump_pos d hq
  have hgap := sub_pos.mpr hq1
  have hD : 0 < D := div_pos hJ hgap
  have hT : 0 < T := by unfold T; positivity
  let R := min 1 ((q / (4 * H * (1 + D))) ^ 2)
  let W := (1 + D) / (q ^ d * q)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨R, (D + W) * T, by unfold R; positivity, min_le_left _ _, by positivity, ?_⟩
  intro u n a r M hr hM ha hstep
  let X := error u (patch n r) a + √r * (‖a‖ + M)
  let B := T * X
  have he := error_nn u (patch n r) a
  have hX : 0 ≤ X := by unfold X; positivity
  have hB : 0 ≤ B := mul_nonneg hT.le hX
  have hbe : error u (patch n r) a ≤ B := by
    have heX : error u (patch n r) a ≤ X := le_add_of_nonneg_right (by positivity)
    exact heX.trans (le_mul_of_one_le_left hX (le_add_of_nonneg_right (by positivity)))
  have hr' : √r ≤ q / (4 * H * (1 + D)) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, hr.2.trans (min_le_right _ _)⟩
  have h1 : H * √r * (1 + D) * B ≤ q / 4 * B := by
    apply mul_le_mul_of_nonneg_right _ hB
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * H * (1 + D))).mp hr']
  have h2 : H * √r * (‖a‖ + M) ≤ q / 4 * B := by
    have haux : H * (√r * (‖a‖ + M)) ≤ H * X :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) hH.le
    have heq : q / 4 * B = q / 4 * X + H * X := by unfold B T; field_simp
    rw [heq, mul_assoc]
    exact haux.trans (le_add_of_nonneg_left (by positivity))
  have hsmall : H * √r * (B + (‖a‖ + jump d q * B / (1 - q)) + M) ≤ q / 2 * B := by
    rw [show jump d q * B / (1 - q) = D * B by unfold D; ring]
    linarith only [h1, h2]
  obtain ⟨c, hc, hd, he'⟩ := iterate hq hq1 hB hr.1 hH.le ha hbe hsmall hstep
  refine ⟨c, hc, ?_, fun s hs => (he' s hs).trans ?_⟩
  · have h : dist a c ≤ D * B := by
      change dist a c ≤ jump d q * B / (1 - q) at hd
      exact hd.trans_eq (by unfold D; ring)
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW.le) hB)
  · apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le : W ≤ D + W) hB)
    change (1 + D) * B / (q ^ d * q) ≤ W * B
    exact le_of_eq (by unfold W; ring)

/-- Uniform gradient approximation on balls and flat half-balls in dimension `d > 0`.
The central matrix is `S S†` with factor and inverse norms at most `L > 0` and ellipticity
lower bound `α > 0`. On the initial patch the continuous matrix and vector data differ from
their central values by at most `K √‖x‖` and `M √‖x‖`, respectively, where `K,M ≥ 0`.
The measurable scalar datum is bounded by `M` almost everywhere. Given a zero-trace pair on
a set agreeing with the patch inside the ball, satisfying the weak equation on the patch,
and an initial comparison `a` normal in the half-ball case, a single limiting constant controls
every smaller RMS error. The radius threshold and loss depend only on `d,L,α,K`. -/
public theorem approximation (hd : 0 < d) {L α K : ℝ} (hL : 0 < L) (hα : 0 < α) (hK : 0 ≤ K) :
    ∃ R P : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < P ∧ ∀ (S : E d ≃L[ℝ] E d),
      ‖(S : E d →L[ℝ] E d)‖ ≤ L → ‖(S.symm : E d →L[ℝ] E d)‖ ≤ L →
      let T := (S : E d →L[ℝ] E d).comp ((S : E d →L[ℝ] E d)†)
      (∀ v, α * ‖v‖ ^ 2 ≤ ⟪T v, v⟫) → ∀ (U : Set (E d)) (u : Jet d) (n a : E d) (r M : ℝ)
        (B : E d → E d →L[ℝ] E d) (b : E d → ℝ) (F : E d → E d),
      r ∈ Ioc 0 R → 0 ≤ M → u ∈ zeroTrace U →
      (∀ x, ‖x‖ < r → (x ∈ U ↔ n = 0 ∨ 0 < ⟪n, x⟫)) →
      ContinuousOn B (patch n r) → (∀ x ∈ patch n r, ‖T - B x‖ ≤ K * √‖x‖) →
      AEStronglyMeasurable b (volume.restrict (patch n r)) →
      (∀ᵐ x ∂volume.restrict (patch n r), ‖b x‖ ≤ M) →
      ContinuousOn F (patch n r) → (∀ x ∈ patch n r, ‖F x - F 0‖ ≤ M * √‖x‖) →
      (∀ z ∈ zeroTrace (patch n r),
        (∫ x, ⟪B x (u.snd x) - F x, z.snd x⟫) = ∫ x, b x * z.fst x) →
      (n ≠ 0 → a ∈ ℝ ∙ n) → ∃ c : E d, (n ≠ 0 → c ∈ ℝ ∙ n) ∧
        dist a c ≤ P * (error u (patch n r) a + √r * (‖a‖ + M)) ∧
        ∀ s ∈ Ioc 0 r, error u (patch n s) c ≤
          P * (error u (patch n r) a + √r * (‖a‖ + M)) * √(s / r) := by
  obtain ⟨C, hC, hcomp⟩ := comparison hd hL
  obtain ⟨q, hq, hq1, hθ, habs⟩ := choose_ratio hL hC
  let H := (C * q ^ 2 + (√((q ^ 2) ^ d))⁻¹) * (K + 3) / α
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨R, P, hR, hR1, hP, hiter⟩ := uniform_iteration hq hq1 hH d
  refine ⟨R, P, hR, hR1, hP, ?_⟩
  intro S hS hi T hell U u n a r M B b F hr hM hu hU hB hv hb hb' hF hF' he ha
  apply hiter u n a r M hr hM ha
  intro s hs v hv'
  have hsub : patch n s ⊆ patch n r := fun x hx => ⟨hx.1.trans_le hs.2, hx.2⟩
  have hres := Measure.restrict_mono hsub (le_refl (volume : Measure (E d)))
  have hco (x : E d) (hx : x ∈ patch n s) : ‖T - B x‖ ≤ K * √s :=
    (hv _ (hsub hx)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1.le) hK)
  have hvec (x : E d) (hx : x ∈ patch n s) : ‖F x - F 0‖ ≤ M * √s :=
    (hF' _ (hsub hx)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1.le) hM)
  exact freeze_step hC hq hθ habs hα hs.1 (hs.2.trans (hr.2.trans hR1)) hK hM
    (hB.mono hsub) hco (hb.mono_measure hres) (ae_mono hres hb') (hF.mono hsub) hvec
    (fun z hz => he z (restrict_graph hsub hz)) (fun f hf =>
      hcomp S hS hi α hα hell U u f n v s hs.1 hu (fun x hx => hU x (hx.trans_le hs.2)) hf hv')

end LocalLoads

end MathlibExt.Analysis.PDE.DirichletRegularity.Excess
