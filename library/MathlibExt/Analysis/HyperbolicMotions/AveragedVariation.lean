/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.Minimizer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Averaged tent variations

Suppose a finite family of continuous linear maps between finite-dimensional real
inner product spaces admits a `Shift`. For an `Optimal` control, every separation is
nonzero at every positive time. We add the inequalities for opposite admissible tent
perturbations and bound the contribution outside the admissible disk by a clipped moment.
-/

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {L : ι → F →L[ℝ] E} {x v : F} {u : Control F} {R a c b : ℝ}

/-- Let `L` be a finite family of continuous linear maps from a finite-dimensional real inner
product space to a real inner product space. Suppose `Optimal L x v u R` and `0 < a < c < b`.
For every direction `e` and real scale `s` with `‖u + s • bump a c b e‖ ≤ R`, the perturbation
cannot decrease the kinetic term plus the potential integral over `(a,b]`. -/
public lemma Optimal.tent_compare [FiniteDimensional ℝ F] (h : Optimal L x v u R)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) (e : F) (s : ℝ)
    (hs : ‖u + s • bump a c b e‖ ≤ R) :
    kinetic u + (∫⁻ t in Ioc a b, potential L (path x v u t)) ≤
      kinetic (u + s • bump a c b e) +
        (∫⁻ t in Ioc a b, potential L (path x v u t + (s * tent a c b t) • e)) := by
  have he (t : ℝ) (ht : 0 < t) : path x v (u + s • bump a c b e) t =
      path x v u t + (s * tent a c b t) • e := by
    rw [path, path, prim_add _ _ ht.le, prim_smul _ _ ht.le,
      prim_bump ha.le (ha.trans hac).le ht.le, smul_smul, ← add_assoc (x + t • v)]
  refine (h.compare a b ha _ hs ?_).trans (le_of_eq (congrArg (_ + ·) ?_))
  · intro t ht hout
    rw [he t ht, tent_outside hac hcb hout, mul_zero, zero_smul, add_zero]
  · exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ congrArg _ (he t (ha.trans ht.1))

private lemma cancel_linear (w : Control F) {V A B : ℝ≥0∞}
    (hp : kinetic u + V ≤ kinetic (u + w) + A)
    (hm : kinetic u + V ≤ kinetic (u - w) + B) :
    V + V ≤ A + B + ENNReal.ofReal (‖w‖ ^ 2) := by
  have hk : kinetic (u + w) + kinetic (u - w) =
      kinetic u + kinetic u + ENNReal.ofReal (‖w‖ ^ 2) := by
    unfold kinetic
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), norm_add_sq_real, norm_sub_sq_real]
    congr 1
    ring
  have ht : kinetic u + kinetic u ≠ ∞ := by unfold kinetic; finiteness
  have h := add_le_add hp hm
  rw [add_add_add_comm, add_add_add_comm (kinetic (u + w)), hk, add_assoc (kinetic u + kinetic u)
    (ENNReal.ofReal (‖w‖ ^ 2)), add_comm (ENNReal.ofReal (‖w‖ ^ 2))] at h
  exact (ENNReal.add_le_add_iff_left ht).mp h

private def comparison (L : ι → F →L[ℝ] E) (x v : F) (u : Control F)
    (a c b s : ℝ) (P : Shift L) (y : ℂ) (t : ℝ) :=
  potential L (path x v u t + (s * tent a c b t) • P.B y)

private lemma comparison_meas (P : Shift L) (s : ℝ) :
    Measurable (Function.uncurry (comparison L x v u a c b s P)) := by
  apply Continuous.measurable
  unfold Function.uncurry comparison
  fun_prop

private lemma clipped_estimate {V : ℝ≥0∞} (hV : V < ∞) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r)
    (A : ℂ → ℝ≥0∞) (h : ∀ y, K * ‖y‖ ≤ r → V ≤ A y + ENNReal.ofReal ((K * ‖y‖) ^ 2)) :
    ∃ C > 0, ∀ y, V ≤ A y + ENNReal.ofReal C * ENNReal.ofReal (min (‖y‖ ^ 2) 1) := by
  let ρ := min 1 (r / (K + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  let C := K ^ 2 + V.toReal / ρ ^ 2 + 1
  have hc : 0 < C := by unfold C; positivity
  have hv := ENNReal.toReal_nonneg (a := V)
  refine ⟨C, hc, fun y ↦ ?_⟩
  rw [← ENNReal.ofReal_mul hc.le]
  rcases le_total ‖y‖ ρ with hy | hy
  · have he : ‖y‖ ≤ 1 := hy.trans (min_le_left _ _)
    have hf := (le_div_iff₀ (by positivity : 0 < K + 1)).mp (hy.trans (min_le_right _ _))
    refine (h y (by nlinarith [norm_nonneg y])).trans (add_le_add_right ?_ _)
    apply ENNReal.ofReal_le_ofReal
    rw [min_eq_left (by nlinarith [norm_nonneg y] : ‖y‖ ^ 2 ≤ 1), mul_pow]
    have hle : K ^ 2 ≤ C := by
      unfold C
      linarith [show 0 ≤ V.toReal / ρ ^ 2 by positivity]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.ofReal_toReal hV.ne]
    apply ENNReal.ofReal_le_ofReal
    have hm : ρ ^ 2 ≤ min (‖y‖ ^ 2) 1 := by
      have : ρ ≤ 1 := min_le_left _ _
      exact le_min (by nlinarith) (by nlinarith)
    exact ((div_le_iff₀ (by positivity : 0 < ρ ^ 2)).mp
      (show V.toReal / ρ ^ 2 ≤ C by unfold C; nlinarith)).trans (mul_le_mul_of_nonneg_left hm hc.le)

variable [FiniteDimensional ℝ F]

private lemma compare_pair (P : Shift L) (h : Optimal L x v u R)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    let V := ∫⁻ t in Ioc a b, potential L (path x v u t)
    ∃ C > 0, ∀ y : ℂ, V + V ≤
      (∫⁻ t in Ioc a b, comparison L x v u a c b 1 P y t) +
      (∫⁻ t in Ioc a b, comparison L x v u a c b (-1) P y t) +
      ENNReal.ofReal C * ENNReal.ofReal (min (‖y‖ ^ 2) 1) := by
  intro V
  let K := (|(c - a)⁻¹| * √(c - a) + |(b - c)⁻¹| * √(b - c)) * ‖P.B‖
  have hv : V < ∞ := h.finite a b ha
  refine clipped_estimate (ENNReal.add_lt_top.mpr ⟨hv, hv⟩) (K := K) (by unfold K; positivity)
    (sub_pos.mpr h.interior) _ (fun y hy ↦ ?_)
  let w := bump a c b (P.B y)
  have hw : ‖w‖ ≤ K * ‖y‖ := by
    unfold K
    rw [mul_assoc]
    exact (norm_bump hac hcb _).trans (mul_le_mul_of_nonneg_left (P.B.le_opNorm y) (by positivity))
  have hs (s : ℝ) (hs : |s| = 1) : ‖u + s • w‖ ≤ R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hs, one_mul]
    linarith
  have hp := h.tent_compare ha hac hcb (P.B y) 1 (hs 1 abs_one)
  have hm := h.tent_compare ha hac hcb (P.B y) (-1) (hs _ (by norm_num))
  rw [one_smul] at hp
  rw [neg_one_smul, ← sub_eq_add_neg] at hm
  refine (cancel_linear w hp hm).trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
  exact pow_le_pow_left₀ (norm_nonneg _) hw 2

private def cut (L : ι → F →L[ℝ] E) (z : F) (r : ℝ) : ℝ≥0∞ :=
  ∑ i, (ENNReal.ofReal (max ‖L i z‖ r))⁻¹

omit [FiniteDimensional ℝ F] in
private lemma cut_le (z : F) (r : ℝ) : cut L z r ≤ potential L z := by
  refine Finset.sum_le_sum fun i _ ↦ ENNReal.inv_le_inv.mpr ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

variable [FiniteDimensional ℝ E]

private lemma average_pair (P : Shift L) (h : Optimal L x v u R)
    (ha : 0 < a) (hac : a < c) (hcb : c < b) :
    let V := ∫⁻ t in Ioc a b, potential L (path x v u t)
    ∃ C > 0, ∀ d > 0, V ≤
      (∫⁻ t in Ioc a b, cut L (path x v u t) (|tent a c b t| * d)) + ENNReal.ofReal (C * d) := by
  intro V
  obtain ⟨C, hc, hC⟩ := compare_pair P h ha hac hcb
  refine ⟨C * 16, by positivity, fun d hd ↦ ?_⟩
  have := planeLaw_prob hd
  let M := ∫⁻ t in Ioc a b, cut L (path x v u t) (|tent a c b t| * d)
  let f := fun s ↦ comparison L x v u a c b s P
  let g (s : ℝ) (y : ℂ) := ∫⁻ t in Ioc a b, f s y t
  have hf (s : ℝ) : Measurable (Function.uncurry (f s)) := comparison_meas P s
  have hg (s : ℝ) (hs : |s| = 1) : ∫⁻ y, g s y ∂planeLaw d ≤ M := by
    unfold g
    rw [lintegral_lintegral_swap (hf s).aemeasurable]
    refine lintegral_mono fun t ↦ ?_
    simpa only [f, comparison, cut, abs_mul, hs, one_mul] using
      mean_bound L P hd (path x v u t) (s * tent a c b t)
  have ht : V + V ≤ M + V + ENNReal.ofReal (C * 16 * d) := by
    have hm : M ≤ V := lintegral_mono fun t ↦ cut_le _ _
    have he := lintegral_mono (μ := planeLaw d) hC
    change (∫⁻ _ : ℂ, V + V ∂planeLaw d) ≤ ∫⁻ y, g 1 y + g (-1) y +
      ENNReal.ofReal C * ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂planeLaw d at he
    have hm' (s : ℝ) : Measurable (g s) := (hf s).lintegral_prod_right
    rw [lintegral_const, measure_univ, mul_one, lintegral_add_right _ (by fun_prop),
      lintegral_add_left (hm' 1), lintegral_const_mul _ (by fun_prop)] at he
    refine he.trans (add_le_add (add_le_add (hg 1 abs_one) ((hg _ (by norm_num)).trans hm)) ?_)
    rw [mul_assoc C, ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_right (planeLaw_cost hd) _
  rw [add_right_comm M V] at ht
  exact (ENNReal.add_le_add_iff_right (h.finite a b ha).ne).mp ht

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma cut_gain (z : F) (i : ι) {r d : ℝ} (hd : 0 < d)
    (hr : d / 2 ≤ r) (hz : ‖L i z‖ ≤ d / 4) :
    cut L z r + ENNReal.ofReal (2 / d) ≤ potential L z := by
  classical
  have h (j : ι) : (ENNReal.ofReal (max ‖L j z‖ r))⁻¹ ≤ (‖L j z‖ₑ)⁻¹ := by
    rw [← ofReal_norm]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  unfold cut potential
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j ↦ (‖L j z‖ₑ)⁻¹) (Finset.mem_univ i), add_assoc]
  refine add_le_add (Finset.sum_le_sum fun j _ ↦ h j) ?_
  rw [← ofReal_norm]
  calc
    _ ≤ (ENNReal.ofReal (d / 2))⁻¹ + ENNReal.ofReal (2 / d) :=
      add_le_add_left (ENNReal.inv_le_inv.mpr
        (ENNReal.ofReal_le_ofReal (hr.trans (le_max_right _ _)))) _
    _ = (ENNReal.ofReal (d / 4))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
      congr 1
      field_simp
      ring
    _ ≤ _ := ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hz)

omit [FiniteDimensional ℝ E] in
private lemma short_interval (M : F →L[ℝ] E) (h : M (path x v u c) = 0)
    (hcb : c < b) {K : ℝ} (hk : 0 < K) :
    ∃ d > 0, c + (K * d) ^ 2 ≤ (c + b) / 2 ∧
      ∀ t ∈ Ioc c (c + (K * d) ^ 2), ‖M (path x v u t)‖ ≤ d / 4 := by
  let ε := 1 / (8 * (‖M‖ + 1) * K)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨e, he, hu⟩ := prim_small u c hε
  let r := min ((b - c) / 2) (min (e - c) ((ε / (‖v‖ + 1)) ^ 2))
  have hr : 0 < r := by unfold r; exact lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have h1 : r ≤ (b - c) / 2 := min_le_left _ _
  have h2 : r ≤ e - c := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : r ≤ (ε / (‖v‖ + 1)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨√r / K, by positivity, ?_⟩
  rw [mul_div_cancel₀ _ hk.ne', sq_sqrt hr.le]
  refine ⟨by linarith, fun t ht ↦ ?_⟩
  obtain ⟨ht, ht'⟩ := ht
  have hle : √(t - c) ≤ √r := sqrt_le_sqrt (by linarith)
  have hsmall : √(t - c) * ‖v‖ ≤ ε := by
    have hs := hle.trans ((sqrt_le_sqrt h3).trans_eq (sqrt_sq (by positivity)))
    nlinarith [(le_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hs, sqrt_nonneg (t - c)]
  have ht0 : 0 ≤ t - c := by linarith
  have hm : ‖(t - c) • v‖ ≤ √(t - c) * ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    nlinarith [mul_le_mul_of_nonneg_left hsmall (sqrt_nonneg (t - c)),
      congrArg (fun s ↦ s * ‖v‖) (sq_sqrt ht0)]
  rw [← sub_zero (M (path x v u t)), ← h, ← map_sub,
    show path x v u t - path x v u c = (t - c) • v + (prim u t - prim u c) by
      unfold path; rw [sub_smul]; abel]
  refine (M.le_opNorm _).trans ?_
  calc
    _ ≤ ‖M‖ * (√(t - c) * ε + √(t - c) * ε) := by
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add hm (hu t ht.le (by linarith)))) (norm_nonneg _)
    _ ≤ (‖M‖ + 1) * (√r * ε + √r * ε) := by gcongr; linarith
    _ = _ := by unfold ε; field_simp; ring

/-- For a finite family of continuous linear maps `L` between finite-dimensional real inner
product spaces, if `L` admits a `Shift` and `Optimal L x v u R` holds, then every separation
`L i` along `path x v u` is nonzero at every positive time. -/
public theorem Optimal.separated (h : Optimal L x v u R) (P : Shift L) (hc : 0 < c) (i : ι) :
    L i (path x v u c) ≠ 0 := by
  intro hzero
  let a := c / 2
  let b := c + 1
  have ha : 0 < a := by unfold a; positivity
  have hac : a < c := by unfold a; linarith
  have hcb : c < b := by unfold b; linarith
  obtain ⟨C, hC, hcost⟩ := average_pair P h ha hac hcb
  let K := C + 1
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨d, hd, hend, hsmall⟩ := short_interval (L i) hzero hcb hk
  let J := Ioc c (c + (K * d) ^ 2)
  let f (t : ℝ) := cut L (path x v u t) (|tent a c b t| * d)
  have hJ : J ⊆ Ioc a b := fun _ ht ↦ ⟨hac.trans ht.1, ht.2.trans (by linarith)⟩
  have hle : (∫⁻ t in Ioc a b, f t) + ENNReal.ofReal (2 * K ^ 2 * d) ≤
      ∫⁻ t in Ioc a b, potential L (path x v u t) := by
    let g := J.indicator fun _ ↦ ENNReal.ofReal (2 / d)
    have hg : Measurable g := measurable_const.indicator measurableSet_Ioc
    have he : ∫⁻ t in Ioc a b, g t = ENNReal.ofReal (2 * K ^ 2 * d) := by
      unfold g
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hJ,
        setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    rw [← he, ← lintegral_add_right _ hg]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ J
    · rw [show g t = ENNReal.ofReal (2 / d) from indicator_of_mem ht _]
      refine cut_gain _ i hd ?_ (hsmall t ht)
      rw [tent_right hac hcb (show t ∈ Icc c b from ⟨ht.1.le, (hJ ht).2⟩),
        div_eq_inv_mul d]
      apply mul_le_mul_of_nonneg_right _ hd.le
      refine le_trans ?_ (le_abs_self _)
      rw [le_div_iff₀ (by linarith : 0 < b - c)]
      linarith [ht.2]
    · rw [show g t = 0 from indicator_of_notMem ht _, add_zero]
      exact cut_le _ _
  have hf : (∫⁻ t in Ioc a b, f t) ≠ ∞ :=
    (lt_of_le_of_lt (le_self_add.trans hle) (h.finite a b ha)).ne
  have he := (ENNReal.add_le_add_iff_left hf).mp (hle.trans (hcost d hd))
  have he' := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * d)).mp he
  have hlt : C < 2 * K ^ 2 := by unfold K; nlinarith
  exact (mul_lt_mul_of_pos_right hlt hd).not_ge he'

end HyperbolicMotions
