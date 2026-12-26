/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MathlibExt.GroupTheory.LeftInvariantMean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.WithTopology

/-!
# Reiter's condition for amenability of discrete groups

For a discrete group `G` and an exponent `1 ≤ p < ∞`, existence of a left-invariant mean is
equivalent to Reiter's condition `(P_p)`: for every finite `F ⊆ G` and `ε > 0` there is a
finitely supported nonnegative `f ∈ ℓ^p(G)` with `‖f‖ = 1` and `‖g • f - f‖ < ε` for `g ∈ F`.

## Main results

* `MathlibExt.GroupTheory.ReiterConditionWanted.leftTranslate`: left translation on `ℓ^p(G)`.
* `MathlibExt.GroupTheory.ReiterConditionWanted.nonempty_leftInvariantMean_iff_reiterCondition`:
  Reiter's condition `(P_p)` characterizes amenability.

## References

* Hans Reiter, *On some properties of locally compact groups* (1965), pp. 697–701.
* Alan L. T. Paterson, *Amenability* (1988), Chapters 0 and 4.
* Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)* (2008),
  Appendix G, Theorem G.3.2.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ReiterConditionWanted

open scoped ENNReal

/-- For a group `G`, `1 ≤ p < ∞`, `g ∈ G` and `f ∈ ℓ^p(G; ℝ)`, the left translate of `f` by `g` is
the function in `ℓ^p(G; ℝ)` given by `(g · f)(x) = f(g⁻¹ * x)`. -/
def leftTranslate {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (f : lp (fun _ : G ↦ ℝ) p) : lp (fun _ : G ↦ ℝ) p :=
  ⟨fun x ↦ f (g⁻¹ * x), by
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos_iff.mpr
      ⟨lt_of_lt_of_le zero_lt_one Fact.out, hp⟩
    exact memℓp_gen ((Equiv.mulLeft g⁻¹).summable_iff.mpr ((lp.memℓp f).summable hp0))⟩

open BoundedContinuousFunction Filter MetaMathlibExt WithTopology
open scoped Filter Topology

/-- Evaluation of `MathlibExt.GroupTheory.ReiterConditionWanted.leftTranslate` at a point. -/
@[simp]
private theorem leftTranslate_apply {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (f : lp (fun _ : G ↦ ℝ) p) (x : G) :
    leftTranslate p hp g f x = f (g⁻¹ * x) := rfl

/-- `MathlibExt.GroupTheory.ReiterConditionWanted.leftTranslate` preserves addition. -/
private theorem leftTranslate_add {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (f₁ f₂ : lp (fun _ : G ↦ ℝ) p) :
    leftTranslate p hp g (f₁ + f₂) = leftTranslate p hp g f₁ + leftTranslate p hp g f₂ := by
  ext x
  simp [leftTranslate_apply]

/-- `MathlibExt.GroupTheory.ReiterConditionWanted.leftTranslate` preserves scalar multiplication. -/
private theorem leftTranslate_smul {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (c : ℝ) (f : lp (fun _ : G ↦ ℝ) p) :
    leftTranslate p hp g (c • f) = c • leftTranslate p hp g f := by
  ext x
  simp [leftTranslate_apply]

/-- `MathlibExt.GroupTheory.ReiterConditionWanted.leftTranslate` preserves the norm. -/
private theorem leftTranslate_norm {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (f : lp (fun _ : G ↦ ℝ) p) :
    ‖leftTranslate p hp g f‖ = ‖f‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one Fact.out, hp⟩
  rw [lp.norm_eq_tsum_rpow hp0, lp.norm_eq_tsum_rpow hp0]
  have h : ∀ x : G, ‖leftTranslate p hp g f x‖ ^ p.toReal =
      ‖f ((Equiv.mulLeft g⁻¹) x)‖ ^ p.toReal := by
    intro x
    rw [leftTranslate_apply]
    rfl
  simp_rw [h]
  congr 1
  exact Equiv.tsum_eq (Equiv.mulLeft g⁻¹) (fun x ↦ ‖f x‖ ^ p.toReal)

/-- The `ℓ^1` norm is the sum of the pointwise norms. -/
private theorem norm_one_eq_tsum_norm {G : Type*} (f : lp (fun _ : G ↦ ℝ) 1) :
    ‖f‖ = ∑' x : G, ‖f x‖ := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [lp.norm_eq_tsum_rpow h1, ENNReal.toReal_one]
  simp only [div_one, Real.rpow_one]

/-- Power estimate transferring almost-invariance from `ℓ^1` to `ℓ^p`: for `a b ≥ 0` and
`r ≥ 1`, `|a ^ r⁻¹ - b ^ r⁻¹| ^ r ≤ |a - b|`. -/
private theorem rpow_sub_rpow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} (hr : 1 ≤ r) :
    |a ^ r⁻¹ - b ^ r⁻¹| ^ r ≤ |a - b| := by
  have hsuper : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c ^ r + d ^ r ≤ (c + d) ^ r := by
    intro c d hc hd
    set a : NNReal := ⟨c, hc⟩ with ha
    set b : NNReal := ⟨d, hd⟩ with hb
    have h := NNReal.add_rpow_le_rpow_add a b hr
    have h2 : ((a ^ r + b ^ r : NNReal) : ℝ) ≤ (((a + b) ^ r : NNReal) : ℝ) := by
      exact_mod_cast h
    have ha' : (a : ℝ) = c := rfl
    have hb' : (b : ℝ) = d := rfl
    simpa [NNReal.coe_add, NNReal.coe_rpow, ha', hb'] using h2
  have hcase : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ y → |x ^ r⁻¹ - y ^ r⁻¹| ^ r ≤ |x - y| := by
    intro x y hx hy hxy
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hrs : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hrpos)
    have hle : x ^ r⁻¹ ≤ y ^ r⁻¹ :=
      Real.rpow_le_rpow hx hxy (inv_nonneg.mpr (le_of_lt hrpos))
    rw [abs_sub_comm (x ^ r⁻¹) (y ^ r⁻¹), abs_sub_comm x y]
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h1 := hsuper (y ^ r⁻¹ - x ^ r⁻¹) (x ^ r⁻¹)
      (sub_nonneg.mpr hle) (Real.rpow_nonneg hx _)
    rw [sub_add_cancel] at h1
    have hx' : (x ^ r⁻¹) ^ r = x := by rw [← Real.rpow_mul hx, hrs, Real.rpow_one]
    have hy' : (y ^ r⁻¹) ^ r = y := by rw [← Real.rpow_mul hy, hrs, Real.rpow_one]
    rw [hx', hy'] at h1
    linarith
  rcases le_total a b with hab | hab
  · exact hcase a b ha hb hab
  · rw [abs_sub_comm (a ^ r⁻¹) (b ^ r⁻¹), abs_sub_comm a b]
    exact hcase b a hb ha hab

/-- Transfer a Reiter witness from exponent `1` to exponent `p` by taking `p.toReal⁻¹` powers. -/
private theorem transfer_of_one {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (h1 : (1 : ℝ≥0∞) < ∞) (F : Finset G) (ε : ℝ) (hε : 0 < ε)
    (f : lp (fun _ : G ↦ ℝ) 1)
    (hsupp : (Function.support f).Finite)
    (hnn : ∀ x : G, 0 ≤ f x)
    (hnorm : ‖f‖ = 1)
    (happrox : ∀ g ∈ F, ‖leftTranslate 1 h1 g f - f‖ < ε ^ p.toReal) :
    ∃ K : lp (fun _ : G ↦ ℝ) p, (Function.support K).Finite ∧ (∀ x : G, 0 ≤ K x) ∧
      ‖K‖ = 1 ∧ ∀ g ∈ F, ‖leftTranslate p hp g K - K‖ < ε := by
  have hr1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono (ne_of_lt hp) (Fact.out : (1 : ℝ≥0∞) ≤ p)
    rwa [ENNReal.toReal_one] at h
  have hrpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr1
  have hsr : p.toReal⁻¹ * p.toReal = 1 := inv_mul_cancel₀ (ne_of_gt hrpos)
  have hksum : Summable (fun x : G ↦ ‖(f x) ^ p.toReal⁻¹‖ ^ p.toReal) := by
    have hfsum : Summable (fun x : G ↦ f x) := (lp.memℓp f).summable_of_one
    have hpt : ∀ x : G, ‖(f x) ^ p.toReal⁻¹‖ ^ p.toReal = f x := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn x) _)]
      rw [← Real.rpow_mul (hnn x), hsr, Real.rpow_one]
    simpa only [hpt] using hfsum
  set K : lp (fun _ : G ↦ ℝ) p :=
    ⟨fun x ↦ (f x) ^ p.toReal⁻¹, memℓp_gen hksum⟩ with hKdef
  have hKfun : (K : G → ℝ) = fun x ↦ (f x) ^ p.toReal⁻¹ := by simp only [hKdef, lp.coe_mk]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · simp only [hKfun]
    refine hsupp.subset (fun x hx ↦ ?_)
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    rw [h0]
    exact Real.zero_rpow (inv_ne_zero (ne_of_gt hrpos))
  · simp only [hKfun]
    intro x
    exact Real.rpow_nonneg (hnn x) _
  · have hsum1 : (∑' x : G, f x) = 1 := by
      have h := norm_one_eq_tsum_norm f
      rw [hnorm] at h
      have hcongr : (∑' x : G, ‖f x‖) = ∑' x : G, f x := by
        apply tsum_congr
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      rw [← hcongr]
      exact h.symm
    have hpt : ∀ x : G, ‖(f x) ^ p.toReal⁻¹‖ ^ p.toReal = f x := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn x) _)]
      rw [← Real.rpow_mul (hnn x), hsr, Real.rpow_one]
    rw [lp.norm_eq_tsum_rpow hrpos]
    simp only [hKfun, hpt, hsum1, Real.one_rpow]
  · intro g hg
    have hE := happrox g hg
    have hle : ‖leftTranslate p hp g K - K‖ ^ p.toReal ≤ ‖leftTranslate 1 h1 g f - f‖ := by
      have hD : ∀ x : G, ‖(leftTranslate p hp g K - K) x‖ ^ p.toReal =
          |(f (g⁻¹ * x)) ^ p.toReal⁻¹ - (f x) ^ p.toReal⁻¹| ^ p.toReal := by
        intro x
        simp only [lp.coeFn_sub, Pi.sub_apply, leftTranslate_apply, hKfun, Real.norm_eq_abs]
      have hE' : ∀ x : G, ‖(leftTranslate 1 h1 g f - f) x‖ = |f (g⁻¹ * x) - f x| := by
        intro x
        simp only [lp.coeFn_sub, Pi.sub_apply, leftTranslate_apply, Real.norm_eq_abs]
      have hDsumm : Summable (fun x : G ↦ ‖(leftTranslate p hp g K - K) x‖ ^ p.toReal) :=
        (lp.memℓp _).summable hrpos
      have hEsumm : Summable (fun x : G ↦ ‖(leftTranslate 1 h1 g f - f) x‖) := by
        have h := (lp.memℓp (leftTranslate 1 h1 g f - f)).summable (by simp)
        simpa only [ENNReal.toReal_one, Real.rpow_one] using h
      rw [lp.norm_rpow_eq_tsum hrpos, norm_one_eq_tsum_norm]
      have hcommon : ∀ x : G, ‖(leftTranslate p hp g K - K) x‖ ^ p.toReal ≤
          ‖(leftTranslate 1 h1 g f - f) x‖ := by
        intro x
        rw [hD, hE']
        exact rpow_sub_rpow_le (hnn _) (hnn _) hr1
      exact hasSum_le hcommon hDsumm.hasSum hEsumm.hasSum
    have hlt : ‖leftTranslate p hp g K - K‖ ^ p.toReal < ε ^ p.toReal :=
      lt_of_le_of_lt hle hE
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hrpos).mp hlt

/-- Mean-value estimate for `rpow`: for `a b ≥ 0`, `r ≥ 1` and `max a b ≤ M`,
`|a ^ r - b ^ r| ≤ r * M ^ (r - 1) * |a - b|`. -/
private theorem rpow_abs_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {r : ℝ} (hr : 1 ≤ r)
    {M : ℝ} (hM : max a b ≤ M) :
    |a ^ r - b ^ r| ≤ r * M ^ (r - 1) * |a - b| := by
  have hcase : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x < y → y ≤ M →
      |x ^ r - y ^ r| ≤ r * M ^ (r - 1) * |x - y| := by
    intro x y hx hy hxy hyM
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc x y) :=
      continuousOn_id.rpow_const (fun t _ ↦ Or.inr (le_of_lt hrpos))
    have hderiv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt (fun t : ℝ ↦ t ^ r) (r * t ^ (r - 1)) t := by
      intro t _
      exact Real.hasDerivAt_rpow_const (Or.inr hr)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope _ _ hxy hcont hderiv
    change r * c ^ (r - 1) = (y ^ r - x ^ r) / (y - x) at hc_eq
    have hc0 : 0 ≤ c := le_trans hx (le_of_lt hc_mem.1)
    have hcM : c ≤ M := le_trans (le_of_lt hc_mem.2) hyM
    have hcr : c ^ (r - 1) ≤ M ^ (r - 1) :=
      Real.rpow_le_rpow hc0 hcM (sub_nonneg.mpr hr)
    have hyx : (0 : ℝ) < y - x := sub_pos.mpr hxy
    have hne : y - x ≠ 0 := ne_of_gt hyx
    have hmain : y ^ r - x ^ r = r * c ^ (r - 1) * (y - x) := by
      have h2 := congrArg (fun t ↦ t * (y - x)) hc_eq
      rw [div_mul_cancel₀ _ hne] at h2
      exact h2.symm
    have hrpow_le : x ^ r ≤ y ^ r := Real.rpow_le_rpow hx (le_of_lt hxy) (le_of_lt hrpos)
    rw [abs_sub_comm (x ^ r) (y ^ r), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hrpow_le), abs_of_nonneg (sub_nonneg.mpr (le_of_lt hxy))]
    rw [hmain]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hyx)
    exact mul_le_mul_of_nonneg_left hcr (le_of_lt hrpos)
  rcases lt_trichotomy a b with hab | hab | hab
  · exact hcase a b ha hb hab (le_trans (le_max_right a b) hM)
  · subst hab
    simp
  · rw [abs_sub_comm (a ^ r) (b ^ r), abs_sub_comm a b]
    exact hcase b a hb ha hab (le_trans (le_max_left a b) hM)

/-- Transfer a Reiter witness from exponent `p > 1` to exponent `1` by taking `p.toReal` powers,
using Hölder's inequality for the almost-invariance estimate. -/
private theorem transfer_to_one {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (hp1 : 1 < p) (h1 : (1 : ℝ≥0∞) < ∞) (F : Finset G) (ε : ℝ)
    (f : lp (fun _ : G ↦ ℝ) p)
    (hsupp : (Function.support f).Finite)
    (hnn : ∀ x : G, 0 ≤ f x)
    (hnorm : ‖f‖ = 1)
    (happrox : ∀ g ∈ F,
      ‖leftTranslate p hp g f - f‖ < ε / (p.toReal * 2 ^ ((p.toReal - 1) / p.toReal))) :
    ∃ H : lp (fun _ : G ↦ ℝ) 1, (Function.support H).Finite ∧ (∀ x : G, 0 ≤ H x) ∧
      ‖H‖ = 1 ∧ ∀ g ∈ F, ‖leftTranslate 1 h1 g H - H‖ < ε := by
  have hr1 : 1 ≤ p.toReal := by
    have h := ENNReal.toReal_mono (ne_of_lt hp) (Fact.out : (1 : ℝ≥0∞) ≤ p)
    rwa [ENNReal.toReal_one] at h
  have hrpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr1
  have hr1' : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by simp) (ne_of_lt hp)).mpr hp1
    rwa [ENNReal.toReal_one] at h
  have hrsub : 0 < p.toReal - 1 := sub_pos.mpr hr1'
  have hr_ne : p.toReal ≠ 0 := ne_of_gt hrpos
  have hsub_ne : p.toReal - 1 ≠ 0 := ne_of_gt hrsub
  have hHsum : Summable (fun x : G ↦ ‖(f x) ^ p.toReal‖ ^ (1 : ℝ≥0∞).toReal) := by
    have hfsum : Summable (fun x : G ↦ ‖f x‖ ^ p.toReal) := (lp.memℓp f).summable hrpos
    have hpt : ∀ x : G, ‖(f x) ^ p.toReal‖ ^ (1 : ℝ≥0∞).toReal = ‖f x‖ ^ p.toReal := by
      intro x
      rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (hnn x) _), Real.norm_eq_abs,
        abs_of_nonneg (hnn x)]
    simpa only [hpt] using hfsum
  set H : lp (fun _ : G ↦ ℝ) 1 :=
    ⟨fun x ↦ (f x) ^ p.toReal, memℓp_gen hHsum⟩ with hHdef
  have hHfun : (H : G → ℝ) = fun x ↦ (f x) ^ p.toReal := by simp only [hHdef, lp.coe_mk]
  have hsum1 : (∑' x : G, (f x) ^ p.toReal) = 1 := by
    have h := lp.norm_rpow_eq_tsum hrpos f
    rw [hnorm, Real.one_rpow] at h
    have hcongr : (∑' x : G, ‖f x‖ ^ p.toReal) = ∑' x : G, (f x) ^ p.toReal := by
      apply tsum_congr
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    rw [← hcongr]
    exact h.symm
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · simp only [hHfun]
    refine hsupp.subset (fun x hx ↦ ?_)
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    rw [h0]
    exact Real.zero_rpow hr_ne
  · simp only [hHfun]
    intro x
    exact Real.rpow_nonneg (hnn x) _
  · rw [norm_one_eq_tsum_norm]
    simp only [hHfun]
    have hcongr : (∑' x : G, ‖(f x) ^ p.toReal‖) = ∑' x : G, (f x) ^ p.toReal := by
      apply tsum_congr
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn x) _)]
    rw [hcongr, hsum1]
  · intro g hg
    have hD := happrox g hg
    have hgf_nn : ∀ x : G, 0 ≤ (leftTranslate p hp g f) x := by
      intro x
      rw [leftTranslate_apply]
      exact hnn _
    set s : ℝ := p.toReal / (p.toReal - 1) with hs_def
    have hs_pos : 0 < s := div_pos hrpos hrsub
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hsmul : (p.toReal - 1) * s = p.toReal := by
      rw [hs_def]
      field_simp
    have hsinv : s⁻¹ = (p.toReal - 1) / p.toReal := by
      rw [hs_def, inv_div]
    have hs1 : 1 ≤ s := by
      rw [hs_def, le_div_iff₀ hrsub, one_mul]
      linarith
    have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hs1⟩
    have hpq : p.toReal.HolderConjugate (ENNReal.ofReal s).toReal := by
      rw [ENNReal.toReal_ofReal (le_of_lt hs_pos)]
      refine Real.HolderTriple.mk ?_ hrpos hs_pos
      rw [hsinv, inv_one]
      field_simp
      ring
    have hq0 : 0 < (ENNReal.ofReal s).toReal := by
      rw [ENNReal.toReal_ofReal (le_of_lt hs_pos)]
      exact hs_pos
    set M : G → ℝ := fun x ↦ max ((leftTranslate p hp g f) x) (f x) with hMdef
    have hMnn : ∀ x, 0 ≤ M x := by
      intro x
      simp only [hMdef]
      exact le_trans (hgf_nn x) (le_max_left _ _)
    have hleft_summ : Summable (fun x : G ↦ ((leftTranslate p hp g f) x) ^ p.toReal) := by
      have h := (lp.memℓp (leftTranslate p hp g f)).summable hrpos
      have hpt2 : ∀ x : G, ‖(leftTranslate p hp g f) x‖ ^ p.toReal =
          ((leftTranslate p hp g f) x) ^ p.toReal := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hgf_nn x)]
      simpa only [hpt2] using h
    have hright_summ : Summable (fun x : G ↦ (f x) ^ p.toReal) := by
      have h := (lp.memℓp f).summable hrpos
      have hpt2 : ∀ x : G, ‖f x‖ ^ p.toReal = (f x) ^ p.toReal := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      simpa only [hpt2] using h
    have hsum1' : Summable (fun x : G ↦
        ((leftTranslate p hp g f) x) ^ p.toReal + (f x) ^ p.toReal) :=
      hleft_summ.add hright_summ
    have hle : ∀ x : G, M x ^ p.toReal ≤
        ((leftTranslate p hp g f) x) ^ p.toReal + (f x) ^ p.toReal := by
      intro x
      simp only [hMdef]
      rcases le_total ((leftTranslate p hp g f) x) (f x) with hle' | hle'
      · rw [max_eq_right hle']
        exact le_add_of_nonneg_left (Real.rpow_nonneg (hgf_nn x) _)
      · rw [max_eq_left hle']
        exact le_add_of_nonneg_right (Real.rpow_nonneg (hnn x) _)
    have hMsum : Summable (fun x : G ↦ M x ^ p.toReal) :=
      Summable.of_nonneg_of_le (fun x ↦ Real.rpow_nonneg (hMnn x) _) hle hsum1'
    have hAsum : Summable (fun x : G ↦ ‖M x ^ (p.toReal - 1)‖ ^ (ENNReal.ofReal s).toReal) := by
      rw [ENNReal.toReal_ofReal (le_of_lt hs_pos)]
      have hpt : ∀ x : G, ‖M x ^ (p.toReal - 1)‖ ^ s = M x ^ p.toReal := by
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hMnn x) _)]
        rw [← Real.rpow_mul (hMnn x), hsmul]
      simpa only [hpt] using hMsum
    set A : lp (fun _ : G ↦ ℝ) (ENNReal.ofReal s) :=
      ⟨fun x ↦ M x ^ (p.toReal - 1), memℓp_gen hAsum⟩ with hAdef
    have hAfun : (A : G → ℝ) = fun x ↦ M x ^ (p.toReal - 1) := by simp only [hAdef, lp.coe_mk]
    have htsum_gf : (∑' x : G, ((leftTranslate p hp g f) x) ^ p.toReal) = 1 := by
      have h := lp.norm_rpow_eq_tsum hrpos (leftTranslate p hp g f)
      rw [leftTranslate_norm, hnorm, Real.one_rpow] at h
      have hcongr : (∑' x : G, ‖(leftTranslate p hp g f) x‖ ^ p.toReal) =
          ∑' x : G, ((leftTranslate p hp g f) x) ^ p.toReal := by
        apply tsum_congr
        intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (hgf_nn x)]
      rw [← hcongr]
      exact h.symm
    have htsum_f : (∑' x : G, (f x) ^ p.toReal) = 1 := hsum1
    have hMsum_le : (∑' x : G, M x ^ p.toReal) ≤ 2 := by
      have h2eq : (∑' x : G, (((leftTranslate p hp g f) x) ^ p.toReal + (f x) ^ p.toReal)) = 2 := by
        rw [Summable.tsum_add hleft_summ hright_summ, htsum_gf, htsum_f]
        norm_num
      rw [← h2eq]
      exact hasSum_le hle hMsum.hasSum hsum1'.hasSum
    have hAnorm : ‖A‖ ^ s ≤ 2 := by
      have h := lp.norm_rpow_eq_tsum hq0 A
      rw [ENNReal.toReal_ofReal (le_of_lt hs_pos)] at h
      rw [h]
      have hptA : ∀ x : G, ‖A x‖ ^ s = M x ^ p.toReal := by
        intro x
        simp only [hAfun]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hMnn x) _)]
        rw [← Real.rpow_mul (hMnn x), hsmul]
      simp only [hptA]
      exact hMsum_le
    have hA_le : ‖A‖ ≤ (2 : ℝ) ^ (1 / s) := by
      have h2pow : ((2 : ℝ) ^ (1 / s)) ^ s = 2 := by
        rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hs_ne, Real.rpow_one]
      rw [← h2pow] at hAnorm
      have hiff := Real.rpow_le_rpow_iff (norm_nonneg A)
        (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (1 / s)) hs_pos
      exact hiff.mp hAnorm
    have hptwise : ∀ x : G, |(leftTranslate 1 h1 g H) x - H x| ≤
        p.toReal * (‖A x‖ * ‖(leftTranslate p hp g f - f) x‖) := by
      intro x
      have h1x : (leftTranslate 1 h1 g H) x - H x =
          (f (g⁻¹ * x)) ^ p.toReal - (f x) ^ p.toReal := by
        simp only [leftTranslate_apply, hHfun]
      have h2x : ‖A x‖ = M x ^ (p.toReal - 1) := by
        simp only [hAfun]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hMnn x) _)]
      have h3x : ‖(leftTranslate p hp g f - f) x‖ = |f (g⁻¹ * x) - f x| := by
        simp only [lp.coeFn_sub, Pi.sub_apply, leftTranslate_apply, Real.norm_eq_abs]
      rw [h1x, h2x, h3x]
      have hM' : max (f (g⁻¹ * x)) (f x) ≤ M x := by
        simp [hMdef, leftTranslate_apply]
      have hMVT := rpow_abs_sub_le (hnn (g⁻¹ * x)) (hnn x) hr1 (M := M x) hM'
      calc |(f (g⁻¹ * x)) ^ p.toReal - (f x) ^ p.toReal|
          ≤ p.toReal * M x ^ (p.toReal - 1) * |f (g⁻¹ * x) - f x| := hMVT
        _ = p.toReal * (M x ^ (p.toReal - 1) * |f (g⁻¹ * x) - f x|) := by ring
    have hnorm1 : ‖leftTranslate 1 h1 g H - H‖ =
        ∑' x : G, |(leftTranslate 1 h1 g H) x - H x| := by
      rw [norm_one_eq_tsum_norm]
      apply tsum_congr
      intro x
      simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hsum_le : (∑' x : G, |(leftTranslate 1 h1 g H) x - H x|) ≤
        p.toReal * (∑' x : G, ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖) := by
      have hsum1'' : Summable (fun x : G ↦ |(leftTranslate 1 h1 g H) x - H x|) := by
        have h := (lp.memℓp (leftTranslate 1 h1 g H - H)).summable (by simp)
        simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
          lp.coeFn_sub, Pi.sub_apply] using h
      have hDA : Summable (fun x : G ↦
          ‖(leftTranslate p hp g f - f) x‖ * ‖A x‖) :=
        lp.summable_mul hpq (leftTranslate p hp g f - f) A
      have hAD : Summable (fun x : G ↦
          ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖) := by
        have hptc : ∀ x : G, ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖ =
            ‖(leftTranslate p hp g f - f) x‖ * ‖A x‖ := fun x ↦ mul_comm _ _
        simpa only [hptc] using hDA
      have hsum2 : Summable (fun x : G ↦
          p.toReal * (‖A x‖ * ‖(leftTranslate p hp g f - f) x‖)) := hAD.mul_left _
      have hle2 := hasSum_le hptwise hsum1''.hasSum hsum2.hasSum
      rwa [tsum_mul_left] at hle2
    have hHolder2' : (∑' x : G, ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖) ≤
        ‖A‖ * ‖leftTranslate p hp g f - f‖ := by
      have hHolder2 := (lp.tsum_mul_le_mul_norm hpq (leftTranslate p hp g f - f) A).2
      have hptc : ∀ x : G, ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖ =
          ‖(leftTranslate p hp g f - f) x‖ * ‖A x‖ := fun x ↦ mul_comm _ _
      simp only [hptc]
      rw [mul_comm ‖A‖]
      exact hHolder2
    have hCpos : 0 < (2 : ℝ) ^ (1 / s) := Real.rpow_pos_of_pos (by norm_num) _
    have hs_eq : 1 / s = (p.toReal - 1) / p.toReal := by
      rw [hs_def]
      field_simp
    rw [← hs_eq] at hD
    calc ‖leftTranslate 1 h1 g H - H‖
        = ∑' x : G, |(leftTranslate 1 h1 g H) x - H x| := hnorm1
      _ ≤ p.toReal * (∑' x : G, ‖A x‖ * ‖(leftTranslate p hp g f - f) x‖) := hsum_le
      _ ≤ p.toReal * (‖A‖ * ‖leftTranslate p hp g f - f‖) :=
          mul_le_mul_of_nonneg_left hHolder2' (le_of_lt hrpos)
      _ ≤ p.toReal * ((2 : ℝ) ^ (1 / s) * ‖leftTranslate p hp g f - f‖) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hrpos)
          exact mul_le_mul_of_nonneg_right hA_le (norm_nonneg _)
      _ < ε := by
          have hCpos' : 0 < (2 : ℝ) ^ (1 / s) := hCpos
          calc p.toReal * ((2 : ℝ) ^ (1 / s) * ‖leftTranslate p hp g f - f‖)
              < p.toReal * ((2 : ℝ) ^ (1 / s) * (ε / (p.toReal * (2 : ℝ) ^ (1 / s)))) := by
                apply mul_lt_mul_of_pos_left _ hrpos
                exact mul_lt_mul_of_pos_left hD hCpos'
            _ = ε := by
                have hr_ne' : p.toReal ≠ 0 := ne_of_gt hrpos
                have hCne' : (2 : ℝ) ^ (1 / s) ≠ 0 := ne_of_gt hCpos'
                field_simp

/-- A bounded real net along an ultrafilter converges to its `limUnder`. -/
private theorem tendsto_limUnder_of_bounded {ι : Type*} (w : Ultrafilter ι) {f : ι → ℝ} {C : ℝ}
    (hbound : ∀ i, |f i| ≤ C) : Filter.Tendsto f ↑w (𝓝 (Filter.limUnder ↑w f)) := by
  have hmaps : Filter.map f ↑w ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [le_principal_iff]
    have hmem : {i | f i ∈ Set.Icc (-C) C} ∈ (↑w : Filter ι) := by
      have huniv : {i | f i ∈ Set.Icc (-C) C} = Set.univ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Set.mem_Icc]
        exact ⟨neg_le_of_abs_le (hbound i), le_of_abs_le (hbound i)⟩
      rw [huniv]
      exact Filter.univ_mem
    exact mem_map.mpr hmem
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_mapClusterPt hmaps
  have hTend : Filter.Tendsto f ↑w (𝓝 x) := by
    have hcl : ClusterPt x (Filter.map f ↑w) := hx
    rw [← Ultrafilter.coe_map] at hcl
    have hle := Ultrafilter.clusterPt_iff.mp hcl
    rwa [Ultrafilter.coe_map] at hle
  exact tendsto_nhds_limUnder ⟨x, hTend⟩

/-- Build a left-invariant mean from Reiter `(P_1)` witnesses via an ultrafilter limit. -/
private theorem mean_of_reiter_one {G : Type*} [Group G] (h1 : (1 : ℝ≥0∞) < ∞)
    (H : ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ f : lp (fun _ : G ↦ ℝ) 1, (Function.support f).Finite ∧ (∀ x : G, 0 ≤ f x) ∧
        ‖f‖ = 1 ∧ ∀ g ∈ F, ‖leftTranslate 1 h1 g f - f‖ < ε) :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) := by
  classical
  have Hidx : ∀ i : Finset G × ℕ, ∃ fi : lp (fun _ : G ↦ ℝ) 1,
      (Function.support fi).Finite ∧ (∀ x, 0 ≤ fi x) ∧ ‖fi‖ = 1 ∧
      ∀ g ∈ i.1, ‖leftTranslate 1 h1 g fi - fi‖ < 1 / ((i.2 : ℝ) + 1) := by
    intro i
    exact H i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  choose fi hsupp hnn hnorm happrox using Hidx
  have hsumm_fin : ∀ (g : G → ℝ) (S : Finset G), (∀ x ∉ S, g x = 0) → Summable g :=
    fun g S h0 ↦ HasSum.summable (hasSum_sum_of_ne_finset_zero (s := S) h0)
  have hsupp_mem : ∀ (i : Finset G × ℕ) (S : Finset G),
      ↑S = Function.support (fi i) → ∀ x ∉ S, (fi i) x = 0 := by
    intro i S hS x hx
    have hmem : x ∉ Function.support (fi i) := by
      rw [← hS]
      exact fun h ↦ hx (Finset.mem_coe.mp h)
    exact not_ne_iff.mp (fun h ↦ hmem (Function.mem_support.mpr h))
  set mi : (Finset G × ℕ) → (WithDiscreteTopology G →ᵇ ℝ) → ℝ :=
    fun i φ ↦ ∑' x : G, (fi i) x * φ (toTopology _ x) with hmi_def
  have hsumm : ∀ (i : Finset G × ℕ) (φ : WithDiscreteTopology G →ᵇ ℝ),
      Summable (fun x : G ↦ (fi i) x * φ (toTopology _ x)) := by
    intro i φ
    obtain ⟨S, hS⟩ := (hsupp i).exists_finset_coe
    exact hsumm_fin _ S (fun x hx ↦ by rw [hsupp_mem i S hS x hx, zero_mul])
  have hsum1 : ∀ i, (∑' x : G, (fi i) x) = 1 := by
    intro i
    have h := norm_one_eq_tsum_norm (fi i)
    rw [hnorm i] at h
    have hcongr : (∑' x : G, ‖(fi i) x‖) = ∑' x : G, (fi i) x := by
      apply tsum_congr
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn i x)]
    rw [← hcongr]
    exact h.symm
  have hmi_add : ∀ i φ ψ, mi i (φ + ψ) = mi i φ + mi i ψ := by
    intro i φ ψ
    simp only [hmi_def]
    have hpt : ∀ x : G, (fi i) x * (φ + ψ) (toTopology _ x) =
        (fi i) x * φ (toTopology _ x) + (fi i) x * ψ (toTopology _ x) := by
      intro x
      change (fi i) x * (φ (toTopology _ x) + ψ (toTopology _ x)) = _
      ring
    simp only [hpt]
    exact Summable.tsum_add (hsumm i φ) (hsumm i ψ)
  have hmi_smul : ∀ i (c : ℝ) φ, mi i (c • φ) = c * mi i φ := by
    intro i c φ
    simp only [hmi_def]
    have hpt : ∀ x : G, (fi i) x * (c • φ) (toTopology _ x) =
        c * ((fi i) x * φ (toTopology _ x)) := by
      intro x
      change (fi i) x * (c • φ (toTopology _ x)) = _
      rw [smul_eq_mul]
      ring
    simp only [hpt, tsum_mul_left]
  have hmi_bound : ∀ i φ, |mi i φ| ≤ ‖φ‖ := by
    intro i φ
    simp only [hmi_def]
    have hnorm_summ : Summable
        (fun x : G ↦ ‖(fi i) x * φ (toTopology _ x)‖) := by
      obtain ⟨S, hS⟩ := (hsupp i).exists_finset_coe
      exact hsumm_fin _ S (fun x hx ↦ by rw [hsupp_mem i S hS x hx]; simp)
    have h2 := norm_tsum_le_tsum_norm hnorm_summ
    have hpt : ∀ x : G, ‖(fi i) x * φ (toTopology _ x)‖ ≤ (fi i) x * ‖φ‖ := by
      intro x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hnn i x)]
      apply mul_le_mul_of_nonneg_left _ (hnn i x)
      rw [← Real.norm_eq_abs]
      exact φ.norm_coe_le_norm _
    have h4 : (∑' x : G, ‖(fi i) x * φ (toTopology _ x)‖) ≤
        ∑' x : G, (fi i) x * ‖φ‖ := by
      have hRHS : Summable (fun x : G ↦ (fi i) x * ‖φ‖) := by
        obtain ⟨S, hS⟩ := (hsupp i).exists_finset_coe
        exact hsumm_fin _ S (fun x hx ↦ by rw [hsupp_mem i S hS x hx, zero_mul])
      exact hasSum_le hpt hnorm_summ.hasSum hRHS.hasSum
    have h5 : (∑' x : G, (fi i) x * ‖φ‖) = ‖φ‖ := by
      rw [tsum_mul_right, hsum1 i, one_mul]
    rw [← Real.norm_eq_abs]
    rw [h5] at h4
    exact le_trans h2 h4
  have hmi_nonneg : ∀ i φ, (∀ x, 0 ≤ φ x) → 0 ≤ mi i φ := by
    intro i φ hφ
    simp only [hmi_def]
    apply tsum_nonneg
    intro x
    exact mul_nonneg (hnn i x) (hφ _)
  have hmi_one : ∀ i, mi i 1 = 1 := by
    intro i
    simp only [hmi_def]
    have hpt : ∀ x : G, (fi i) x * (1 : WithDiscreteTopology G →ᵇ ℝ) (toTopology _ x) =
        (fi i) x := by
      intro x
      change (fi i) x * 1 = (fi i) x
      exact mul_one _
    simp only [hpt, hsum1 i]
  have hmi_translate : ∀ (i : Finset G × ℕ) (g : G) (φ : WithDiscreteTopology G →ᵇ ℝ),
      |mi i (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
        continuous_of_discreteTopology⟩) - mi i φ| ≤
        ‖φ‖ * ‖leftTranslate 1 h1 g⁻¹ (fi i) - fi i‖ := by
    intro i g φ
    obtain ⟨S, hS⟩ := (hsupp i).exists_finset_coe
    have happly : ∀ x : G, (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
          continuous_of_discreteTopology⟩) ((toTopology _ x : WithDiscreteTopology G)) =
        φ (toTopology _ (g⁻¹ * x)) := by
      intro x
      change φ (toTopology _ (g⁻¹ * ofTopology (toTopology _ x))) = _
      rw [ofTopology_toTopology]
    have hreindex : (∑' x : G, (fi i) x * φ (toTopology _ (g⁻¹ * x))) =
        ∑' y : G, (fi i) (g * y) * φ (toTopology _ y) := by
      have h := Equiv.tsum_eq (Equiv.mulLeft g⁻¹)
        (fun y : G ↦ (fi i) (g * y) * φ (toTopology _ y))
      rw [← h]
      apply tsum_congr
      intro c
      change (fi i) c * φ (toTopology _ (g⁻¹ * c)) =
        (fi i) (g * (g⁻¹ * c)) * φ (toTopology _ (g⁻¹ * c))
      rw [mul_inv_cancel_left]
    have hmem_map : ∀ y : G, y ∉ S.map (Equiv.mulLeft g⁻¹).toEmbedding → g * y ∉ S := by
      intro y hy hcon
      apply hy
      rw [Finset.mem_map]
      exact ⟨g * y, hcon, inv_mul_cancel_left g y⟩
    have hsumA : Summable (fun y : G ↦ (fi i) (g * y) * φ (toTopology _ y)) :=
      hsumm_fin _ _ (fun y hy ↦ by
        rw [hsupp_mem i S hS (g * y) (hmem_map y hy), zero_mul])
    have hsub : mi i (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
          continuous_of_discreteTopology⟩) - mi i φ =
        ∑' y : G, (((fi i) (g * y) - (fi i) y) * φ (toTopology _ y)) := by
      simp only [hmi_def]
      have hpt1 : ∀ x : G, (fi i) x *
          (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
            continuous_of_discreteTopology⟩) ((toTopology _ x : WithDiscreteTopology G)) =
          (fi i) x * φ (toTopology _ (g⁻¹ * x)) := fun x ↦ by rw [happly]
      simp only [hpt1, hreindex, ← Summable.tsum_sub hsumA (hsumm i φ)]
      apply tsum_congr
      intro y
      ring
    have hbound : |∑' y : G, (((fi i) (g * y) - (fi i) y) * φ (toTopology _ y))| ≤
        ‖φ‖ * ‖leftTranslate 1 h1 g⁻¹ (fi i) - fi i‖ := by
      have hΔ0 : ∀ y ∉ S ∪ S.map (Equiv.mulLeft g⁻¹).toEmbedding,
          ((fi i) (g * y) - (fi i) y) * φ (toTopology _ y) = 0 := by
        intro y hy
        simp only [Finset.mem_union, Finset.mem_map] at hy
        have hy1 : y ∉ S := fun h ↦ hy (Or.inl h)
        have hy2 : g * y ∉ S := by
          intro hcon
          apply hy
          right
          exact ⟨g * y, hcon, inv_mul_cancel_left g y⟩
        have h1' : (fi i) y = 0 := hsupp_mem i S hS y hy1
        have h2' : (fi i) (g * y) = 0 := hsupp_mem i S hS (g * y) hy2
        rw [h1', h2', sub_self, zero_mul]
      have hnorm0 : ∀ y ∉ S ∪ S.map (Equiv.mulLeft g⁻¹).toEmbedding,
          ‖((fi i) (g * y) - (fi i) y) * φ (toTopology _ y)‖ = 0 := by
        intro y hy
        rw [hΔ0 y hy, norm_zero]
      have hnorm_summ : Summable
          (fun y : G ↦ ‖((fi i) (g * y) - (fi i) y) * φ (toTopology _ y)‖) :=
        hsumm_fin _ _ hnorm0
      have hΔy : ∀ y : G, (leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y =
          (fi i) (g * y) - (fi i) y := by
        intro y
        simp only [lp.coeFn_sub, Pi.sub_apply, leftTranslate_apply, inv_inv]
      have hpt : ∀ y : G, ‖((fi i) (g * y) - (fi i) y) * φ (toTopology _ y)‖ ≤
          ‖(leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y‖ * ‖φ‖ := by
        intro y
        rw [hΔy, norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)
      have hΔlp_summ : Summable
          (fun y : G ↦ ‖(leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y‖) := by
        have h := Memℓp.summable (p := (1 : ℝ≥0∞))
          (by simp : 0 < (1 : ℝ≥0∞).toReal)
          (lp.memℓp (leftTranslate 1 h1 g⁻¹ (fi i) - fi i))
        simpa only [ENNReal.toReal_one, Real.rpow_one] using h
      have hRHS_summ : Summable (fun y : G ↦
          ‖(leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y‖ * ‖φ‖) := hΔlp_summ.mul_right _
      have h4 : (∑' y : G, ‖((fi i) (g * y) - (fi i) y) * φ (toTopology _ y)‖) ≤
          ∑' y : G, ‖(leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y‖ * ‖φ‖ :=
        hasSum_le hpt hnorm_summ.hasSum hRHS_summ.hasSum
      have h5 : (∑' y : G, ‖(leftTranslate 1 h1 g⁻¹ (fi i) - fi i) y‖ * ‖φ‖) =
          ‖φ‖ * ‖leftTranslate 1 h1 g⁻¹ (fi i) - fi i‖ := by
        rw [tsum_mul_right, norm_one_eq_tsum_norm, mul_comm]
      rw [← Real.norm_eq_abs]
      have h2 := norm_tsum_le_tsum_norm hnorm_summ
      rw [h5] at h4
      exact le_trans h2 h4
    rw [hsub]
    exact hbound
  have hdirI : IsDirectedOrder (Finset G × ℕ) :=
    ⟨fun a b ↦ ⟨(a.1 ∪ b.1, max a.2 b.2), ⟨Finset.subset_union_left, le_max_left _ _⟩,
      ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  have hneI : Nonempty (Finset G × ℕ) := ⟨(∅, 0)⟩
  have hatTopI : (Filter.atTop : Filter (Finset G × ℕ)).NeBot := atTop_neBot
  set u : Ultrafilter (Finset G × ℕ) := Ultrafilter.of Filter.atTop with hu_def
  set mfun : (WithDiscreteTopology G →ᵇ ℝ) → ℝ :=
    fun φ ↦ Filter.limUnder ↑u (fun i ↦ mi i φ) with hm_def
  have hTend : ∀ φ, Filter.Tendsto (fun i ↦ mi i φ) ↑u (𝓝 (mfun φ)) := by
    intro φ
    exact tendsto_limUnder_of_bounded u (fun i ↦ hmi_bound i φ)
  have hadd : ∀ φ ψ, mfun (φ + ψ) = mfun φ + mfun ψ := by
    intro φ ψ
    have h3 := (hTend φ).add (hTend ψ)
    have h4 : Filter.Tendsto (fun i ↦ mi i (φ + ψ)) ↑u (𝓝 (mfun φ + mfun ψ)) := by
      have hpt : ∀ i, mi i (φ + ψ) = mi i φ + mi i ψ := fun i ↦ hmi_add i φ ψ
      simpa only [hpt] using h3
    exact tendsto_nhds_unique (hTend (φ + ψ)) h4
  have hsmul : ∀ (c : ℝ) φ, mfun (c • φ) = c • mfun φ := by
    intro c φ
    have h3 := (hTend φ).const_mul c
    have h4 : Filter.Tendsto (fun i ↦ mi i (c • φ)) ↑u (𝓝 (c * mfun φ)) := by
      have hpt : ∀ i, mi i (c • φ) = c * mi i φ := fun i ↦ hmi_smul i c φ
      simpa only [hpt] using h3
    have heq := tendsto_nhds_unique (hTend (c • φ)) h4
    rw [smul_eq_mul]
    exact heq
  have hpos : ∀ φ : WithDiscreteTopology G →ᵇ ℝ, (∀ x, 0 ≤ φ x) → 0 ≤ mfun φ := by
    intro φ hφ
    apply ge_of_tendsto (hTend φ)
    filter_upwards with i
    exact hmi_nonneg i φ hφ
  have hone : mfun 1 = 1 := by
    have hconst : Filter.Tendsto (fun _ : Finset G × ℕ ↦ (1 : ℝ)) ↑u (𝓝 1) :=
      tendsto_const_nhds
    have h2 : Filter.Tendsto (fun i ↦ mi i 1) ↑u (𝓝 1) := by
      have hcongr : ∀ i, mi i 1 = 1 := fun i ↦ hmi_one i
      simpa only [hcongr] using hconst
    exact tendsto_nhds_unique (hTend 1) h2
  have hinv : ∀ (g : G) (φ : WithDiscreteTopology G →ᵇ ℝ),
      mfun (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
        continuous_of_discreteTopology⟩) = mfun φ := by
    intro g φ
    have hsub : Filter.Tendsto (fun i ↦ mi i (φ.compContinuous ⟨fun x ↦
          toTopology _ (g⁻¹ * ofTopology x), continuous_of_discreteTopology⟩) - mi i φ) ↑u
        (𝓝 (mfun (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
          continuous_of_discreteTopology⟩) - mfun φ)) :=
      (hTend _).sub (hTend _)
    have hzero : Filter.Tendsto (fun i ↦ mi i (φ.compContinuous ⟨fun x ↦
          toTopology _ (g⁻¹ * ofTopology x), continuous_of_discreteTopology⟩) - mi i φ) ↑u
        (𝓝 0) := by
      have hat : {i : Finset G × ℕ | g⁻¹ ∈ i.1} ∈ Filter.atTop := by
        rw [mem_atTop_sets]
        exact ⟨({g⁻¹}, 0), fun b hb ↦ by
          have hsub' : ({g⁻¹} : Finset G) ⊆ b.1 := hb.1
          exact hsub' (Finset.mem_singleton_self g⁻¹)⟩
      have hev : ∀ᶠ i : Finset G × ℕ in Filter.atTop,
          ‖mi i (φ.compContinuous ⟨fun x ↦ toTopology _ (g⁻¹ * ofTopology x),
            continuous_of_discreteTopology⟩) - mi i φ‖ ≤ ‖φ‖ / ((i.2 : ℝ) + 1) := by
        filter_upwards [hat] with i hi
        rw [Real.norm_eq_abs]
        have htr := hmi_translate i g φ
        have h2 := happrox i g⁻¹ hi
        have h3 : ‖φ‖ * ‖leftTranslate 1 h1 g⁻¹ (fi i) - fi i‖ ≤
            ‖φ‖ * (1 / ((i.2 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        have h4 : ‖φ‖ * (1 / ((i.2 : ℝ) + 1)) = ‖φ‖ / ((i.2 : ℝ) + 1) := by ring
        rw [← h4]
        exact le_trans htr h3
      have hboundT : Filter.Tendsto (fun i : Finset G × ℕ ↦ ‖φ‖ / ((i.2 : ℝ) + 1))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ ‖φ‖ / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
          have h : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 := h.const_mul ‖φ‖
          simp only [mul_zero] at h2
          have hpt : ∀ n : ℕ, ‖φ‖ / ((n : ℝ) + 1) = ‖φ‖ * (1 / ((n : ℝ) + 1)) :=
            fun n ↦ div_eq_mul_one_div _ _
          simpa only [hpt] using h2
        have h2 : Filter.Tendsto Prod.snd (Filter.atTop : Filter (Finset G × ℕ))
            (Filter.atTop : Filter ℕ) := by
          rw [← prod_atTop_atTop_eq]
          exact tendsto_snd
        exact h1.comp h2
      have hTend0 := squeeze_zero_norm' hev hboundT
      exact hTend0.mono_left (Ultrafilter.of_le _)
    have heq := tendsto_nhds_unique hsub hzero
    exact sub_eq_zero.mp heq
  have hsmul' : ∀ (m : ℝ) (x : WithDiscreteTopology G →ᵇ ℝ),
      mfun (m • x) = (RingHom.id ℝ m) • mfun x := fun m x ↦ by
    simpa using hsmul m x
  exact ⟨LeftInvariantMean.mk (PositiveLinearMap.mk₀
    { toFun := mfun, map_add' := hadd, map_smul' := hsmul' } hpos) hone hinv⟩

/-- The linear map sending an `ℓ^1` function to its family of translate differences over
a finite set. -/
private noncomputable def PhiSub {G : Type*} [Group G] (F : Finset G)
    (h1 : (1 : ℝ≥0∞) < ∞) :
    lp (fun _ : G ↦ ℝ) 1 →ₗ[ℝ] (↥(↑F : Set G) → lp (fun _ : G ↦ ℝ) 1) where
  toFun f g := leftTranslate 1 h1 g.1 f - f
  map_add' f h := by
    funext g
    change leftTranslate 1 h1 g.1 (f + h) - (f + h) =
      (leftTranslate 1 h1 g.1 f - f) + (leftTranslate 1 h1 g.1 h - h)
    rw [leftTranslate_add]
    abel
  map_smul' c f := by
    funext g
    change leftTranslate 1 h1 g.1 (c • f) - c • f = c • (leftTranslate 1 h1 g.1 f - f)
    rw [leftTranslate_smul, smul_sub]

/-- Evaluation of `MathlibExt.GroupTheory.ReiterConditionWanted.PhiSub` at a point. -/
private theorem PhiSub_apply {G : Type*} [Group G] (F : Finset G) (h1 : (1 : ℝ≥0∞) < ∞)
    (f : lp (fun _ : G ↦ ℝ) 1) (g : ↥(↑F : Set G)) :
    PhiSub F h1 f g = leftTranslate 1 h1 g.1 f - f := rfl

open scoped Classical in
/-- A left-invariant mean yields Reiter's condition `(P_1)`. -/
private theorem reiter_one_of_mean {G : Type*} [Group G]
    (M : MetaMathlibExt.LeftInvariantMean G) (h1 : (1 : ℝ≥0∞) < ∞)
    (F : Finset G) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : lp (fun _ : G ↦ ℝ) 1,
      (Function.support f).Finite ∧ (∀ x : G, 0 ≤ f x) ∧ ‖f‖ = 1 ∧
        ∀ g ∈ F, ‖leftTranslate 1 h1 g f - f‖ < ε := by
  have hδnorm : ∀ x : G, ‖(lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1)‖ = 1 := by
    intro x
    have h : ‖(lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1)‖ = ‖(1 : ℝ)‖ :=
      lp.norm_single (by simp) _ _
    rw [h, norm_one]
  have hδnonneg : ∀ x y : G, 0 ≤ (lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1) y := by
    intro x y
    by_cases h : y = x
    · subst h
      rw [lp.single_apply_self]
      exact zero_le_one
    · rw [lp.single_apply_ne _ _ _ h]
  have hδsupp : ∀ x : G,
      (Function.support (lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1)).Finite := by
    intro x
    have hsub : Function.support (lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1) ⊆ {x} := by
      intro y hy
      simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hy ⊢
      by_contra hne
      exact hy (lp.single_apply_ne 1 x 1 hne)
    exact (Set.finite_singleton x).subset hsub
  set P : Set (lp (fun _ : G ↦ ℝ) 1) :=
    {f | (Function.support f).Finite ∧ (∀ x : G, 0 ≤ f x) ∧ ‖f‖ = 1} with hP_def
  have hδmem : ∀ x : G, (lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1) ∈ P :=
    fun x ↦ ⟨hδsupp x, hδnonneg x, hδnorm x⟩
  have hδtranslate : ∀ (g x : G),
      leftTranslate 1 h1 g (lp.single 1 x (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1) =
        (lp.single 1 (g * x) (1 : ℝ) : lp (fun _ : G ↦ ℝ) 1) := by
    intro g x
    ext y
    simp only [leftTranslate_apply, lp.single_apply, Pi.single_apply]
    have hiff : g⁻¹ * y = x ↔ y = g * x :=
      ⟨fun hh ↦ by rw [← hh, mul_inv_cancel_left], fun hh ↦ by rw [hh, inv_mul_cancel_left]⟩
    rw [hiff]
  have hP_convex : Convex ℝ P := by
    intro f hf g hg c d hc hd hcd
    obtain ⟨hsf, hfn, hfnorm⟩ := hf
    obtain ⟨hsg, hgn, hgnorm⟩ := hg
    have hsumf : (∑' x : G, f x) = 1 := by
      have hpt : ∀ x : G, f x = ‖f x‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
      rw [tsum_congr hpt, ← norm_one_eq_tsum_norm f, hfnorm]
    have hsumg : (∑' x : G, g x) = 1 := by
      have hpt : ∀ x : G, g x = ‖g x‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn x)]
      rw [tsum_congr hpt, ← norm_one_eq_tsum_norm g, hgnorm]
    refine ⟨?_, ?_, ?_⟩
    · refine (hsf.union hsg).subset (fun x hx ↦ ?_)
      simp only [Function.mem_support, ne_eq, Set.mem_union] at hx ⊢
      by_contra hcon
      have h1 : (f : G → ℝ) x = 0 := by
        by_contra h1'
        exact hcon (Or.inl h1')
      have h2 : (g : G → ℝ) x = 0 := by
        by_contra h2'
        exact hcon (Or.inr h2')
      apply hx
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h1, h2, mul_zero, add_zero]
    · intro x
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc (hfn x)) (mul_nonneg hd (hgn x))
    · have hpt0 : ∀ x : G, (c • f + d • g) x = c * f x + d * g x := fun x ↦ by
        simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hnn : ∀ x : G, 0 ≤ (c • f + d • g) x := fun x ↦ by
        rw [hpt0 x]
        exact add_nonneg (mul_nonneg hc (hfn x)) (mul_nonneg hd (hgn x))
      have hsum : (∑' x : G, (c • f + d • g) x) = 1 := by
        simp_rw [hpt0]
        have hf' : Summable (fun x : G ↦ (f : G → ℝ) x) := (lp.memℓp f).summable_of_one
        have hg' : Summable (fun x : G ↦ (g : G → ℝ) x) := (lp.memℓp g).summable_of_one
        rw [(hf'.mul_left c).tsum_add (hg'.mul_left d)]
        have e1 : (∑' x : G, c * f x) = c * ∑' x : G, f x := Summable.tsum_mul_left c hf'
        have e2 : (∑' x : G, d * g x) = d * ∑' x : G, g x := Summable.tsum_mul_left d hg'
        rw [e1, e2, hsumf, hsumg, mul_one, mul_one, hcd]
      have hpt1 : ∀ x : G, ‖(c • f + d • g) x‖ = (c • f + d • g) x :=
        fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      rw [norm_one_eq_tsum_norm]
      simp_rw [hpt1]
      exact hsum
  have hΦP : Convex ℝ (⇑(PhiSub F h1) '' P) := hP_convex.linear_image (PhiSub F h1)
  have hT_convex : Convex ℝ (closure (⇑(PhiSub F h1) '' P)) := hΦP.closure
  have hT_closed : IsClosed (closure (⇑(PhiSub F h1) '' P)) := isClosed_closure
  by_cases h0 : (0 : ↥(↑F : Set G) → lp (fun _ : G ↦ ℝ) 1) ∈
      closure (⇑(PhiSub F h1) '' P)
  · obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp h0 ε hε
    obtain ⟨f, hfP, hfy⟩ := hy_mem
    refine ⟨f, hfP.1, hfP.2.1, hfP.2.2, ?_⟩
    intro g hg
    have hgb : ‖(PhiSub F h1 f) ⟨g, Finset.mem_coe.mpr hg⟩‖ < ε := by
      calc ‖(PhiSub F h1 f) ⟨g, Finset.mem_coe.mpr hg⟩‖ ≤ ‖PhiSub F h1 f‖ :=
            norm_le_pi_norm _ _
        _ = ‖y‖ := by rw [hfy]
        _ = dist y 0 := by rw [dist_eq_norm, sub_zero]
        _ < ε := by rwa [dist_comm]
    have heq : (PhiSub F h1 f) ⟨g, Finset.mem_coe.mpr hg⟩ =
        leftTranslate 1 h1 g f - f := PhiSub_apply F h1 f _
    rw [← heq]
    exact hgb
  · obtain ⟨L, u, hLu, hL⟩ := geometric_hahn_banach_point_closed hT_convex hT_closed h0
    have hu_pos : 0 < u := by
      have hL0 : L (0 : ↥(↑F : Set G) → lp (fun _ : G ↦ ℝ) 1) = 0 := map_zero L
      rw [hL0] at hLu
      exact hLu
    have hLb : ∀ f ∈ P, u < L (PhiSub F h1 f) := by
      intro f hfP
      apply hL
      exact subset_closure ⟨f, hfP, rfl⟩
    set Lg : ↥(↑F : Set G) → (lp (fun _ : G ↦ ℝ) 1 →L[ℝ] ℝ) := fun g ↦
      L.comp (ContinuousLinearMap.single ℝ (fun _ : ↥(↑F : Set G) ↦ lp (fun _ : G ↦ ℝ) 1) g)
    have hdecomp : ∀ f : lp (fun _ : G ↦ ℝ) 1,
        L (PhiSub F h1 f) = ∑ g : ↥(↑F : Set G), Lg g ((PhiSub F h1 f) g) := fun f ↦
      (ContinuousLinearMap.sum_comp_single ℝ _ L (PhiSub F h1 f)).symm
    set δ : G → lp (fun _ : G ↦ ℝ) 1 := fun x ↦ lp.single 1 x 1
    have hδnorm' : ∀ x : G, ‖δ x‖ = 1 := hδnorm
    have hδmem' : ∀ x : G, δ x ∈ P := hδmem
    have hδtr' : ∀ (g x : G), leftTranslate 1 h1 g (δ x) = δ (g * x) := hδtranslate
    have hψbound : ∀ g : ↥(↑F : Set G), ∀ x y : WithDiscreteTopology G,
        dist (Lg g (δ x.ofTopology)) (Lg g (δ y.ofTopology)) ≤ 2 * ‖Lg g‖ := by
      intro g x y
      rw [dist_eq_norm, ← map_sub]
      calc ‖Lg g (δ x.ofTopology - δ y.ofTopology)‖
            ≤ ‖Lg g‖ * (‖δ x.ofTopology‖ + ‖δ y.ofTopology‖) := by
              refine le_trans ((Lg g).le_opNorm _)
                (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              exact norm_sub_le _ _
          _ = 2 * ‖Lg g‖ := by simp only [hδnorm']; ring
    set ψ : ↥(↑F : Set G) → (WithDiscreteTopology G →ᵇ ℝ) := fun g ↦
      BoundedContinuousFunction.mkOfDiscrete
        (fun x : WithDiscreteTopology G ↦ Lg g (δ x.ofTopology))
        (2 * ‖Lg g‖) (hψbound g)
    have hψ_apply : ∀ (g : ↥(↑F : Set G)) (y : G),
        (ψ g) (toTopology _ y) = Lg g (δ y) := fun g y ↦ rfl
    set T : ↥(↑F : Set G) → (WithDiscreteTopology G →ᵇ ℝ) := fun g ↦
      (ψ g).compContinuous ⟨fun x ↦ toTopology _ (g.1 * ofTopology x),
        continuous_of_discreteTopology⟩
    have hT_apply : ∀ (g : ↥(↑F : Set G)) (y : G),
        (T g) (toTopology _ y) = (ψ g) (toTopology _ (g.1 * y)) := fun g y ↦ rfl
    have hTg : ∀ g : ↥(↑F : Set G),
        M.toPositiveLinearMap (T g) = M.toPositiveLinearMap (ψ g) := by
      intro g
      have hTeq : T g = (ψ g).compContinuous ⟨fun x ↦ toTopology _ ((g.1⁻¹)⁻¹ * ofTopology x),
          continuous_of_discreteTopology⟩ := by
        ext x
        change (ψ g) (toTopology _ (g.1 * ofTopology x)) =
          (ψ g) (toTopology _ ((g.1⁻¹)⁻¹ * ofTopology x))
        rw [inv_inv]
      rw [hTeq]
      exact M.invariant g.1⁻¹ (ψ g)
    set S : WithDiscreteTopology G →ᵇ ℝ :=
      ∑ g : ↥(↑F : Set G), (T g - ψ g) with hS_def
    have hS_apply : ∀ y : G, S (toTopology _ y) =
        ∑ g : ↥(↑F : Set G), ((T g) (toTopology _ y) - (ψ g) (toTopology _ y)) := by
      intro y
      simp only [hS_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sub, Pi.sub_apply]
    have hsum : ∀ x : G, u < ∑ g : ↥(↑F : Set G), (Lg g (δ (g.1 * x)) - Lg g (δ x)) := by
      intro x
      have h := hLb (δ x) (hδmem' x)
      rw [hdecomp] at h
      simp only [PhiSub_apply] at h
      simp only [hδtr'] at h
      simp only [map_sub] at h
      exact h
    have hS_ge : ∀ x : WithDiscreteTopology G, u ≤ S x := by
      intro x
      have hx : x = toTopology _ x.ofTopology := (toTopology_ofTopology _ x).symm
      rw [hx, hS_apply]
      have hpt : ∀ g : ↥(↑F : Set G),
          (T g) (toTopology _ x.ofTopology) - (ψ g) (toTopology _ x.ofTopology) =
          Lg g (δ (g.1 * x.ofTopology)) - Lg g (δ x.ofTopology) := by
        intro g
        rw [hT_apply, hψ_apply, hψ_apply]
      simp_rw [hpt]
      exact le_of_lt (hsum x.ofTopology)
    have hM_ge : u ≤ M.toPositiveLinearMap S := by
      have hnn : (0 : WithDiscreteTopology G →ᵇ ℝ) ≤ S - u • 1 := by
        change ∀ x, (0 : WithDiscreteTopology G →ᵇ ℝ) x ≤ (S - u • 1) x
        intro x
        change (0:ℝ) ≤ S x - u • 1
        rw [smul_eq_mul, mul_one, sub_nonneg]
        exact hS_ge x
      have h := PositiveLinearMap.map_nonneg M.toPositiveLinearMap hnn
      rw [map_sub] at h
      have h1' : M.toPositiveLinearMap (u • 1) = u := by
        rw [map_smul, M.map_one, smul_eq_mul, mul_one]
      rw [h1', sub_nonneg] at h
      exact h
    have hM_eq : M.toPositiveLinearMap S = 0 := by
      rw [hS_def, map_sum]
      simp only [map_sub, hTg, sub_self, Finset.sum_const_zero]
    exfalso
    linarith [hM_ge, hM_eq, hu_pos]

/-- **Reiter's condition `(P_p)` characterizes amenability.** For any discrete group `G`
and any real exponent `1 ≤ p < ∞`, a left-invariant mean exists if and only if, for every
finite subset `F` and every `ε > 0`, there is a finitely supported, pointwise nonnegative
real `ℓ^p(G)` function `f` of norm one with `‖g · f - f‖ < ε` for every `g ∈ F`.
Here `(g · f)(x) = f(g⁻¹ * x)`. Finite support is included as in the cited theorem.

Sources: Hans Reiter, *On some properties of locally compact groups* (1965), pp. 697–701;
Alan L. T. Paterson, *Amenability* (1988), Chapters 0 and 4; Bachir Bekka, Pierre de la Harpe,
and Alain Valette, *Kazhdan's Property (T)* (2008), Appendix G, Theorem G.3.2. -/
public theorem nonempty_leftInvariantMean_iff_reiterCondition
    (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞) :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) ↔
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ f : lp (fun _ : G ↦ ℝ) p,
          (Function.support f).Finite ∧
          (∀ x : G, 0 ≤ f x) ∧
          ‖f‖ = 1 ∧
          ∀ g ∈ F, ‖leftTranslate p hp g f - f‖ < ε
    := by
    rcases eq_or_ne p 1 with rfl | hne
    · constructor
      · intro hM F ε hε
        obtain ⟨M⟩ := hM
        exact reiter_one_of_mean M hp F ε hε
      · intro hR
        exact mean_of_reiter_one hp hR
    · have hp1 : 1 < p := lt_of_le_of_ne' Fact.out hne
      have h1 : (1 : ℝ≥0∞) < ∞ := lt_trans hp1 hp
      constructor
      · intro hM F ε hε
        obtain ⟨M⟩ := hM
        have hεrpow : 0 < ε ^ p.toReal := Real.rpow_pos_of_pos hε _
        obtain ⟨f, hsupp, hnn, hnorm, happrox⟩ :=
          reiter_one_of_mean M h1 F _ hεrpow
        exact transfer_of_one p hp h1 F ε hε f hsupp hnn hnorm happrox
      · intro hR
        apply mean_of_reiter_one h1
        intro F ε hε
        have hr1' : 1 < p.toReal :=
          (ENNReal.toReal_lt_toReal (by simp) (ne_of_lt hp)).mpr hp1
        have hdenom_pos : 0 < p.toReal * 2 ^ ((p.toReal - 1) / p.toReal) :=
          mul_pos (zero_lt_one.trans hr1') (Real.rpow_pos_of_pos (by norm_num) _)
        obtain ⟨f, hsupp, hnn, hnorm, happrox⟩ :=
          hR F (ε / (p.toReal * 2 ^ ((p.toReal - 1) / p.toReal))) (div_pos hε hdenom_pos)
        exact transfer_to_one p hp hp1 h1 F ε f hsupp hnn hnorm happrox

end MathlibExt.GroupTheory.ReiterConditionWanted
