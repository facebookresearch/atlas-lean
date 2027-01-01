/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Volterra
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
# The two equations with square-root weights

To recover a function from its Abel integral, integrate `f (u - x² - y²)` on the plane.
Cartesian integration sees the Abel integral, whereas polar integration sees a primitive
of `f`. This works for both components at once.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)
open MeasureTheory Set Filter Topology
open scoped Real ContDiff

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ℝ} {f : ℝ → E}

private lemma transverse_zero (hf : Continuous f) (h0 : ∀ x ≤ a, f x = 0)
    (he : ∀ u ∈ Icc a 1, abel a f u = 0) {w : ℝ} (hw : w ≤ 1) :
    (∫ y : ℝ, f (w - y ^ 2)) = 0 := by
  let g (y : ℝ) := f (w - y ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  let R := √(w - a)
  have hs : Function.support g ⊆ Ioc (-R) R := by
    intro y hy
    have hlt : y ^ 2 < w - a := by
      by_contra! h
      exact hy (h0 _ (by linarith))
    exact ⟨neg_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hlt)),
      (Real.lt_sqrt_of_sq_lt hlt).le⟩
  have hp : (∫ y in (0 : ℝ)..R, g y) = 0 := by
    rcases le_total a w with h|h
    · exact he w ⟨h, hw⟩
    · simp [R, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
  have hm := intervalIntegral.integral_comp_neg (a := 0) (b := R) g
  simp only [neg_zero, show (fun y => g (-y)) = g by funext y; simp [g], hp] at hm
  change (∫ y : ℝ, g y) = _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-R) 0)
      (hg.intervalIntegrable 0 R), ← hm, hp, add_zero]

private lemma radial_zero (hf : Continuous f) (h0 : ∀ x ≤ a, f x = 0)
    (he : ∀ u ∈ Icc a 1, abel a f u = 0) {u : ℝ} (hu : u ∈ Icc a 1) :
    (∫ r in Ioi (0 : ℝ), r • f (u - r ^ 2)) = 0 := by
  let F (p : ℝ × ℝ) := f (u - p.1 ^ 2 - p.2 ^ 2)
  let R := √(u - a)
  have hc : Continuous F := by unfold F; fun_prop
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -R) (b := R)))
    intro p hp
    have hlt : p.1 ^ 2 + p.2 ^ 2 < u - a := by
      by_contra! h
      exact hp (h0 _ (by linarith))
    have hle (t : ℝ) (ht : t ^ 2 < u - a) : t ∈ Icc (-R) R :=
      ⟨(neg_lt.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact ht))).le,
        (Real.lt_sqrt_of_sq_lt ht).le⟩
    exact ⟨hle _ (by linarith [sq_nonneg p.2]), hle _ (by linarith [sq_nonneg p.1])⟩
  have hcart : (∫ p, F p) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod F (hc.integrable_of_hasCompactSupport hs)]
    have hx (x : ℝ) : (∫ y, F (x, y)) = 0 := transverse_zero hf h0 he
      ((sub_le_self u (sq_nonneg x)).trans hu.2)
    simp_rw [hx, integral_zero]
  have hpolar (p : ℝ × ℝ) : F (polarCoord.symm p) = f (u - p.1 ^ 2) := by
    simp only [F, polarCoord_symm_apply, mul_pow]
    congr 1
    linear_combination -p.1 ^ 2 * Real.sin_sq_add_cos_sq p.2
  rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hcart
  simp_rw [hpolar] at hcart
  rw [integral_fun_fst (fun r : ℝ => r • f (u - r ^ 2)), smul_eq_zero] at hcart
  refine hcart.resolve_left ?_
  rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, Real.volume_real_Ioo]
  exact (lt_max_of_lt_left (by linarith [Real.pi_pos] : 0 < π - -π)).ne'

private lemma primitive_zero (hf : Continuous f) (h0 : ∀ x ≤ a, f x = 0)
    (he : ∀ u ∈ Icc a 1, abel a f u = 0) {u : ℝ} (hu : u ∈ Icc a 1) :
    (∫ t in a..u, f t) = 0 := by
  let R := √(u - a)
  have hr : (∫ r in (0 : ℝ)..R, r • f (u - r ^ 2)) = 0 := by
    have hh : (∫ r in Ioc (0 : ℝ) R, r • f (u - r ^ 2) ∂volume.restrict (Ioi 0)) =
        ∫ r in Ioi (0 : ℝ), r • f (u - r ^ 2) := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr hn
      have hle := le_of_not_ge (show ¬r ≤ R from fun h => hn ⟨hr, h⟩)
      rw [h0 _ (by linarith [(Real.sqrt_le_iff.mp hle).2]), smul_zero]
    rw [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self] at hh
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _), hh, radial_zero hf h0 he hu]
  have hd (r : ℝ) : HasDerivAt (fun x => u - x ^ 2) ((-2 : ℝ) * r) r := by
    simpa [neg_mul] using ((hasDerivAt_id' r).pow 2).const_sub u
  have h := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := R)
    (fun r _ => hd r) (by fun_prop) hf
  simp only [Function.comp_apply, mul_smul, intervalIntegral.integral_smul, hr, smul_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  rw [show R ^ 2 = u - a from Real.sq_sqrt (sub_nonneg.mpr hu.1), sub_sub_cancel,
    intervalIntegral.integral_symm, eq_neg_iff_add_eq_zero, zero_add] at h
  exact h

/-- A continuous function into a real Banach space that vanishes up to `a < 1` and
whose Abel integral vanishes on `[a,1]` vanishes there as well. -/
theorem eq_zero_of_abel [CompleteSpace E] (ha : a < 1) (hf : Continuous f)
    (h0 : ∀ x ≤ a, f x = 0) (he : ∀ u ∈ Icc a 1, abel a f u = 0) :
    ∀ u ∈ Icc a 1, f u = 0 := by
  have h : EqOn f (fun _ => 0) (Ioo a 1) := by
    intro u hu
    have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a u)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
    apply hd.unique
    apply (hasDerivAt_const u (0 : E)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv using
      primitive_zero hf h0 he (Ioo_subset_Icc_self hv)
  have hc := h.closure hf continuous_const
  rw [closure_Ioo ha.ne] at hc
  exact fun _ hu => hc hu

end Inversion

local notation "P" => ℝ × ℝ
local notation "Kernel" => ℝ × ℝ × ℝ × P × P → P

private lemma regular_angle {a : ℝ} {K : Kernel} (h : RegularDiagonal a K) (m : ℕ) :
    RegularDiagonal a (angleKernel m K) := by
  obtain ⟨c, hc, he⟩ := angleKernel_diag (E := P) (T := ℝ × P × P) m
  have hcol (u e : ℝ) (x : P) : columns (angleKernel m K) u e x = c • columns K u e x := by
    ext <;> simp only [columns, he, Prod.smul_fst, Prod.smul_snd, smul_sub]
  intro u hu
  constructor
  · rw [hcol]
    have hscale (p q : P) : det2 (c • p) (c • q) = c ^ 2 * det2 p q := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact (hscale _ _).symm ▸ mul_pos (sq_pos_of_pos hc) (h u hu).1
  · intro e x v
    rw [he, he, hcol, (h u hu).2]
    simp only [smul_add, Prod.smul_fst, Prod.smul_snd]
    rw [smul_comm c v.1, smul_comm c v.2]

private lemma abel_fixed {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Icc a 1) {g : ℝ → P}
    (hg : Continuous g) (hz : ∀ t ≤ a, g t = 0) :
    abel a g u = ∫ t in (0 : ℝ)..1, g (u - t ^ 2) := by
  have h : √(u - a) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hu.2]⟩
  have hc : Continuous (fun t => g (u - t ^ 2)) := by fun_prop
  have he : (∫ t in √(u - a)..1, g (u - t ^ 2)) = ∫ _ in √(u - a)..1, (0 : P) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h] at ht
    exact hz _ (by linarith [(Real.sqrt_le_iff.mp ht.1).2])
  unfold abel
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 √(u - a))
    (hc.intervalIntegrable √(u - a) 1), he]
  simp

private lemma recover_odd {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (m : ℕ)
    {K : Kernel} (hK : Continuous K) {Y : ℝ → ℝ × P × P} (hY : Continuous Y)
    {g : ℝ → P} (hg : Continuous g) (hz : ∀ t ≤ a, g t = 0)
    (he : ∀ u ∈ Icc a 1, history a (m + 1) (angleKernel m K) Y u =
      ∫ t in (0 : ℝ)..1, g (u - t ^ 2)) :
    ∀ u ∈ Icc a 1, (∫ v in a..u, √(u - v) ^ (2 * m + 1) • K (u, v, Y v)) = g u := by
  let f (u : ℝ) := ∫ v in a..u, √(u - v) ^ (2 * m + 1) • K (u, v, Y v)
  have hf : Continuous f := by unfold f; fun_prop
  have hzero (x : ℝ) (hx : x ≤ a) : (f - g) x = 0 := by
    rw [Pi.sub_apply, hz x hx, sub_zero]
    have heq : f x = ∫ _ in a..x, (0 : P) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_ge hx] at hv
      simp [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hv.1)]
    simp [heq]
  have haeq (u : ℝ) (hu : u ∈ Icc a 1) : abel a (f - g) u = 0 := by
    have h1 : Continuous (fun t => f (u - t ^ 2)) := by fun_prop
    have h2 : Continuous (fun t => g (u - t ^ 2)) := by fun_prop
    have hh : abel a (f - g) u = abel a f u - abel a g u :=
      intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
    rw [hh, abel_fixed ha hu hg hz, sub_eq_zero]
    exact (abel_eq_history m hK hY hu.1).trans (he u hu)
  exact fun u hu => sub_eq_zero.mp (eq_zero_of_abel ha' (hf.sub hg) hzero haeq u hu)

/-- For `0 ≤ a < b`, `a < 1`, and `r > 0`, the displacement and velocity equations with kernel
weight `√(u - v) ^ n` have small continuous solutions on `[a,1]` for all sufficiently
small real parameters. The joint kernel must be smooth, vanish at the reference state,
and satisfy `RegularDiagonal a K`. The smooth forcing must vanish at parameter zero
and for arguments up to `b`, independently of the parameter. The kernel at zero displacement
and velocity vanishes for both arguments below `b`. The changes are zero initially, and
the velocity is smooth with derivative bounded by `r` on the interior. -/
theorem exists_root_history {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hab : a < b) (n : ℕ)
    {K : Kernel} (hK : ContDiff ℝ ∞ K) (hd : RegularDiagonal a K)
    (hz : ∀ u v : ℝ, K (u, v, 0, 0, 0) = 0)
    (hKb : ∀ u < b, ∀ v < b, ∀ e, K (u, v, e, 0, 0) = 0)
    {G : ℝ × ℝ → P} (hG : ContDiff ℝ ∞ G) (hG0 : ∀ u, G (u, 0) = 0)
    (hGb : ∀ t ≤ b, ∀ e, G (t, e) = 0)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ e : ℝ in 𝓝 0, ∃ X V : ℝ → P, Continuous X ∧ Continuous V ∧
      Controlled a r X V ∧ ∀ u ∈ Icc a 1, ‖X u‖ ≤ r ∧ ‖V u‖ ≤ r ∧ X u = (∫ v in a..u, V v) ∧
        (∫ v in a..u, √(u - v) ^ n • K (u, v, e, X v, V v)) = G (u, e) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · filter_upwards [exists_moment_history ha ha' hab m hK hd hz hKb hG hG0
      (fun t ht => hGb t ht.le) hr] with e he
    obtain ⟨X, V, hX, hV, hctl, he⟩ := he
    refine ⟨X, V, hX, hV, hctl, fun u hu => ?_⟩
    obtain ⟨hx, hv, hint, heq⟩ := he u hu
    refine ⟨hx, hv, hint, Eq.trans ?_ heq⟩
    apply intervalIntegral.integral_congr
    intro v hv'
    rw [uIcc_of_le hu.1] at hv'
    simp only [hm, ← two_mul, pow_mul, Real.sq_sqrt (sub_nonneg.mpr hv'.2)]
  · let A (z : ℝ × ℝ) := ∫ t in (0 : ℝ)..1, G (z.1 - t ^ 2, z.2)
    have hA : ContDiff ℝ ∞ A := ContDiff.parametric_intervalIntegral (μ := volume)
      (a := 0) (b := 1) (hG.comp (by fun_prop :
        ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (z.1.1 - z.2 ^ 2, z.1.2))))
    have hA0 (u : ℝ) : A (u, 0) = 0 := by simp [A, hG0]
    have hAa (t : ℝ) (ht : t < b) (e : ℝ) : A (t, e) = 0 := by
      have he (x : ℝ) := hGb (t - x ^ 2) ((sub_le_self t (sq_nonneg x)).trans ht.le) e
      simp [A, he]
    have hk (u v : ℝ) : angleKernel m K (u, v, 0, 0, 0) = 0 := by simp [angleKernel, hz]
    have hkb (u : ℝ) (hu : u < b) (v : ℝ) (hv : v < b) (e : ℝ) :
        angleKernel m K (u, v, e, 0, 0) = 0 := by
      have hk' (t : ℝ) : K (u - (u - v) * Real.sin t ^ 2, v, e, 0, 0) = 0 := by
        apply hKb _ _ v hv e
        rcases le_total v u with h|h
        · exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))) hu
        · have hsin : Real.sin t ^ 2 ≤ 1 := by
            linarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
          nlinarith [mul_le_mul_of_nonneg_left hsin (sub_nonneg.mpr h)]
      simp [angleKernel, hk']
    filter_upwards [exists_moment_history ha ha' hab (m + 1) (smooth_angleKernel m hK)
      (regular_angle hd m) hk hkb hA hA0 hAa hr] with e he
    obtain ⟨X, V, hX, hV, hctl, he⟩ := he
    have hY : Continuous (fun v => (e, X v, V v)) := by fun_prop
    have hg : Continuous (fun u => G (u, e)) :=
      hG.continuous.comp (continuous_id.prodMk continuous_const)
    have h := recover_odd ha ha' m hK.continuous hY hg
      (fun t ht => hGb t (ht.trans hab.le) e) (fun u hu => (he u hu).2.2.2)
    rw [hm]
    exact ⟨X, V, hX, hV, hctl, fun u hu =>
      ⟨(he u hu).1, (he u hu).2.1, (he u hu).2.2.1, h u hu⟩⟩

end MathlibExt.Geometry.UlamWanted.Ulam
