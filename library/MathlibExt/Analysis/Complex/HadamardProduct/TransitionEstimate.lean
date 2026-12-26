/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.KoebeBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Finite variations under subordination

For nested disk maps with derivative ratio `1 - h` and `0 < h ≤ 1/2`, write the
transition as `z (1 - h p(z))`, with `p(0) = 1`.
Removing a Taylor coefficient by a divided difference gives a recursion for the
change under composition. Logarithmic differentiation gives another recursion for
the change in the logarithm of the transition factor. Both changes divided by `h`
extend continuously to `h = 0` as functions of the input coefficients.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "𝔻" => Metric.ball (0 : ℂ) 1
local notation "J" => Complex.wimanTaylorCoefficient

private def compInc (h : ℝ) (p : ℕ → ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => compInc h p (fun i => a (i + 1)) n +
      ∑ i : Fin (n + 1),
        (a (i.val + 1) - h * compInc h p (fun j => a (j + 1)) i.val) * p (n - i.val)
termination_by n => n
decreasing_by all_goals omega

private def logInc (h : ℝ) (p : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (p (n + 1) / 2 + h * (∑ i : Fin n,
      ((i.val : ℂ) + 1) * logInc h p (i.val + 1) * p (n - i.val)) / ((n : ℂ) + 1)) /
      (max (1 - h) (1 / 2) : ℝ)
termination_by n => n
decreasing_by omega

private lemma compInc_cont {α : Type} [TopologicalSpace α] {h : α → ℝ} {p a : α → ℕ → ℂ}
    (hh : Continuous h) (hp : Continuous p) (ha : Continuous a) (n : ℕ) :
    Continuous fun x => compInc (h x) (p x) (a x) n := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    cases n with
    | zero => simp only [compInc]; exact continuous_const
    | succ n =>
      simp only [compInc]
      have hs : Continuous (fun x i => a x (i + 1)) := by fun_prop
      refine (ih n (by omega) hs).add (continuous_finsetSum _ fun i hi => ?_)
      have h' := ih i.val i.isLt hs
      exact (((continuous_apply (i.val + 1)).comp ha).sub
        ((Complex.continuous_ofReal.comp hh).mul h')).mul ((continuous_apply _).comp hp)

private lemma logInc_cont {α : Type} [TopologicalSpace α] {h : α → ℝ} {p : α → ℕ → ℂ}
    (hh : Continuous h) (hp : Continuous p) (n : ℕ) :
    Continuous fun x => logInc (h x) (p x) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp only [logInc]; exact continuous_const
    | succ n =>
      conv => arg 1; ext x; rw [logInc]
      refine Continuous.div ?_ (by fun_prop) (fun x => Complex.ofReal_ne_zero.mpr ?_)
      · refine Continuous.add (by fun_prop) ((Continuous.mul (by fun_prop)
          (continuous_finsetSum _ fun i hi => ?_)).div_const _)
        exact (continuous_const.mul
          (ih (i.val + 1) (Nat.succ_lt_succ i.isLt))).mul
          ((continuous_apply _).comp hp)
      · exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'

private lemma compInc_zero (p a : ℕ → ℂ) (k : ℕ) :
    compInc 0 p a k = ∑ i ∈ Finset.range (k + 1), (i : ℂ) * a i * p (k - i) := by
  induction k generalizing a with
  | zero => simp [compInc]
  | succ k ih =>
    rw [compInc, ih, Finset.sum_range_succ' (fun i => (i : ℂ) * a i * p (k + 1 - i))]
    rw [Fin.sum_univ_eq_sum_range (fun i => (a (i + 1) - (↑(0 : ℝ) : ℂ) *
      compInc 0 p (fun j => a (j + 1)) i) * p (k - i))]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Nat.cast_zero, add_zero, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_add_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {G w p L : ℂ → ℂ} {h : ℝ}

/-- Constant multiplication commutes with taking a coefficient by
`iteratedDeriv_const_mul_field`. -/
private lemma const_coeff_mul (c : ℂ) (F : ℂ → ℂ) (k : ℕ) :
    J (fun z => c * F z) k = c * J F k := by
  rw [Complex.wimanTaylorCoefficient, Complex.wimanTaylorCoefficient,
    iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma compInc_spec (hG : AnalyticAt ℂ G 0) (hw : AnalyticAt ℂ w 0)
    (hp : AnalyticAt ℂ p 0) (hw' : ∀ z, w z = z * (1 - h * p z)) (k : ℕ) :
    J (G ∘ w) k = J G k - h * compInc h (J p) (J G) k := by
  have hw₀ : w 0 = 0 := by rw [hw']; simp
  induction k using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    cases k with
    | zero => simp [coeff_zero, hw₀, compInc]
    | succ n =>
      let D := dslope G 0 ∘ w
      have hD : AnalyticAt ℂ D 0 := ((hw₀.symm ▸ hG : AnalyticAt ℂ G (w 0)).dslope 0).comp hw
      have hgw : AnalyticAt ℂ (G ∘ w) 0 := (show AnalyticAt ℂ G (w 0) by rw [hw₀]; exact hG).comp hw
      have ha : AnalyticAt ℂ (fun z => (h : ℂ) * (D z * p z)) 0 :=
        analyticAt_const.mul (hD.mul hp)
      have he : (fun z => z * dslope (G ∘ w) 0 z) =
          (fun z => z * (D z - h * (D z * p z))) := by
        funext z
        have h1 := sub_smul_dslope (G ∘ w) 0 z
        have h2 := sub_smul_dslope G 0 (w z)
        simp only [Function.comp_apply, hw₀, sub_zero, smul_eq_mul] at h1 h2
        rw [h1, ← h2]
        change w z * D z = _
        rw [hw' z]
        ring
      have hcoeff (i : ℕ) (hi : i < n + 1) :
          J D i = J G (i + 1) - h * compInc h (J p) (fun j => J G (j + 1)) i := by
        have hds : J (dslope G 0) = fun j => J G (j + 1) := funext (coeff_dslope hG)
        simpa only [hds] using ih i hi (hG.dslope 0)
      rw [← coeff_dslope hgw n, ← coeff_shift (hgw.dslope 0), he,
        coeff_shift (f := fun z => D z - h * (D z * p z)) (hD.sub ha),
        coeff_sub hD ha, const_coeff_mul, coeff_mul hD hp, hcoeff _ (Nat.lt_succ_self n),
        compInc.eq_2 h (J p) (J G) n, Fin.sum_univ_eq_sum_range (fun i =>
          (J G (i + 1) - h * compInc h (J p) (fun j => J G (j + 1)) i) * J p (n - i))]
      rw [Finset.sum_congr (s₂ := Finset.range (n + 1)) rfl
        (fun i hi => congrArg (· * J p (n - i)) (hcoeff i (Finset.mem_range.mp hi)))]
      ring

private lemma deriv_relation (hL : AnalyticAt ℂ L 0) (hp : AnalyticAt ℂ p 0)
    (he : ∀ᶠ z in nhds (0 : ℂ), Complex.exp (2 * L z) * (1 - h * p z) = 1 - h) :
    Filter.EventuallyEq (nhds 0)
      (fun z => deriv L z - (h : ℂ) * (deriv L z * p z))
      (fun z => ((h : ℂ) / 2) * deriv p z) := by
  filter_upwards [hL.eventually_analyticAt, hp.eventually_analyticAt,
    eventually_eventually_nhds.mpr he]
    with z h₁ h₂ hz
  have hd := ((h₁.differentiableAt.hasDerivAt.const_mul 2).cexp).mul
    ((h₂.differentiableAt.hasDerivAt.const_mul (h : ℂ)).const_sub 1)
  have hzero := hd.unique ((hasDerivAt_const z (1 - (h : ℂ))).congr_of_eventuallyEq hz)
  apply mul_left_cancel₀ (Complex.exp_ne_zero (2 * L z))
  linear_combination hzero / 2

private lemma logInc_spec (hL : AnalyticAt ℂ L 0) (hp : AnalyticAt ℂ p 0)
    (he : ∀ᶠ z in nhds (0 : ℂ), Complex.exp (2 * L z) * (1 - h * p z) = 1 - h)
    (hp₀ : p 0 = 1) (hh : h ≤ 1 / 2) (n : ℕ) :
    J L (n + 1) = h * logInc h (J p) (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hl : AnalyticAt ℂ (fun z => (h : ℂ) * (deriv L z * p z)) 0 :=
      analyticAt_const.mul (hL.deriv.mul hp)
    have hc := coeff_congr (deriv_relation hL hp he) n
    rw [coeff_sub hL.deriv hl, const_coeff_mul, const_coeff_mul, coeff_mul hL.deriv hp,
      Finset.sum_range_succ, Nat.sub_self, coeff_zero, hp₀, mul_one, coeff_deriv, coeff_deriv] at hc
    have hs : ∑ i ∈ Finset.range n, J (deriv L) i * J p (n - i) =
        h * ∑ i : Fin n, ((i.val : ℂ) + 1) * logInc h (J p) (i.val + 1) * J p (n - i.val) := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_deriv, ih i.val i.isLt]
      ring
    rw [hs] at hc
    have h1 : (1 : ℂ) - h ≠ 0 := by
      exact_mod_cast (by linarith : 1 - h ≠ 0)
    have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [logInc, max_eq_left (by linarith : 1 / 2 ≤ 1 - h), Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    linear_combination 2 * hc

private lemma factor_log {f g : ℂ → ℂ} {d e : ℝ} (hf : DiskMap f d) (hg : DiskMap g e)
    (hw : Set.MapsTo w 𝔻 𝔻) (hw₀ : w 0 = 0) (hfw : ∀ z ∈ 𝔻, g (w z) = f z)
    (hw' : ∀ z, w z = z * (1 - h * p z)) (hp₀ : p 0 = 1) (he : 1 - h = d / e) :
    ∀ᶠ z in nhds (0 : ℂ), Complex.exp (2 * (halfLog g e (w z) - halfLog f d z)) *
      (1 - h * p z) = 1 - h := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hz' : (1 : ℂ) - h = (d : ℂ) / e := by exact_mod_cast he
  by_cases hn : z = 0
  · simp [hn, hw₀, hg.halfLog_zero, hf.halfLog_zero, hp₀]
  have h₁ := sub_smul_dslope f 0 z
  have h₂ := sub_smul_dslope g 0 (w z)
  simp only [sub_zero, smul_eq_mul, hf.zero, hg.zero, hfw z hz] at h₁ h₂
  have hq : dslope g 0 (w z) * (1 - h * p z) = dslope f 0 z := by
    apply mul_left_cancel₀ hn
    rw [← mul_assoc, mul_right_comm, ← hw' z, h₂, h₁]
  have hn' : dslope f 0 z ≠ 0 := fun heq => hn (hf.inj hz (Metric.mem_ball_self zero_lt_one)
    (by rw [hf.zero, ← h₁, heq, mul_zero]))
  rw [mul_sub (2 : ℂ) (halfLog g e (w z)), Complex.exp_sub, hg.exp_halfLog (hw hz),
    hf.exp_halfLog hz, hz']
  have hd' := Complex.ofReal_ne_zero.mpr hf.pos.ne'
  have he' := Complex.ofReal_ne_zero.mpr hg.pos.ne'
  field_simp
  exact hq

private lemma transition_param {f g : ℂ → ℂ} {d e : ℝ} (hf : DiskMap f d) (hg : DiskMap g e)
    (hs : f '' 𝔻 ⊆ g '' 𝔻) (hh : 0 < h) (he : 1 - h = d / e) :
    ∃ p w : ℂ → ℂ, DifferentiableOn ℂ p 𝔻 ∧ p 0 = 1 ∧ (∀ z ∈ 𝔻, 0 ≤ (p z).re) ∧
      AnalyticAt ℂ w 0 ∧ (∀ z, w z = z * (1 - h * p z)) ∧
      ∀ᶠ z in nhds (0 : ℂ), Complex.exp (2 * (halfLog g e (w z) - halfLog f d z)) *
        (1 - h * p z) = 1 - h := by
  obtain ⟨w, hw, hm, h0, hwD, hwg⟩ := hg.transition hf.holo hf.zero hf.deriv hs
  let P : ℂ → ℂ := fun z => (1 - dslope w 0 z) / h
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hP : P 0 = 1 := by
    unfold P
    rw [dslope_same, hwD.deriv, ← he, Complex.ofReal_sub,
      Complex.ofReal_one, sub_sub_cancel, div_self hn]
  have heq (z : ℂ) : w z = z * (1 - h * P z) := by
    unfold P
    rw [mul_div_cancel₀ _ hn, sub_sub_cancel]
    simpa only [sub_zero, smul_eq_mul, h0] using (sub_smul_dslope w 0 z).symm
  have hb := Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
  refine ⟨P, w, ?_, hP, ?_, hw.analyticAt hb, heq, factor_log hf hg hm h0 hwg heq hP he⟩
  · exact ((differentiableOn_const (1 : ℂ)).sub
      ((Complex.differentiableOn_dslope hb).mpr hw)).div_const _
  · intro z hz
    have h := Complex.norm_dslope_le_div_of_mapsTo_ball hw
      (show Set.MapsTo w 𝔻 (Metric.closedBall (w 0) 1) by
        rw [h0]
        exact hm.mono_right Metric.ball_subset_closedBall) hz
    rw [div_one] at h
    unfold P
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
    exact div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans h)) hh.le

/-- There is a continuous coefficient increment `Δ` for nested disk maps. For derivatives
`d` and `e` of the inner and outer maps, assume `0 < h ≤ 1/2` and `1 - h = d/e`. At
each positive order the outer half-logarithm coefficient minus the inner one is `h Δ`.
The inputs to `Δ` are `h`, the coefficients of a single holomorphic function on the
open unit disk with nonnegative real part there and value one at zero, and the
coefficients of the outer half logarithm. At `h = 0` and positive order `k`, `Δ` is
`p k / 2` plus the convolution of `i a i` with `p` at `k`. -/
public theorem exists_increment :
    ∃ Δ : ℝ → (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℂ,
      (∀ k, Continuous fun u : ℝ × (ℕ → ℂ) × (ℕ → ℂ) => Δ u.1 u.2.1 u.2.2 k) ∧
      (∀ p a k, 0 < k → Δ 0 p a k =
        p k / 2 + ∑ i ∈ Finset.range (k + 1), (i : ℂ) * a i * p (k - i)) ∧
      ∀ {f g : ℂ → ℂ} {d e h : ℝ}, DiskMap f d → DiskMap g e → f '' 𝔻 ⊆ g '' 𝔻 →
        0 < h → h ≤ 1 / 2 → 1 - h = d / e →
        ∃ p : ℂ → ℂ, DifferentiableOn ℂ p 𝔻 ∧ p 0 = 1 ∧ (∀ z ∈ 𝔻, 0 ≤ (p z).re) ∧
          ∀ k, 0 < k → J (halfLog f d) k = J (halfLog g e) k -
            h * Δ h (J p) (J (halfLog g e)) k := by
  refine ⟨fun h p a k => logInc h p k + compInc h p a k, fun k => ?_, ?_, ?_⟩
  · exact (logInc_cont continuous_fst continuous_snd.fst k).add
      (compInc_cont continuous_fst continuous_snd.fst continuous_snd.snd k)
  · rintro p a (_ | k) hk
    · omega
    · dsimp only
      rw [logInc, compInc_zero, max_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1 - 0)]
      simp
  · intro f g d e h hf hg hs hh hh' he
    obtain ⟨p, w, hp, hp₀, hpos, hw, hw', hL⟩ := transition_param hf hg hs hh he
    refine ⟨p, hp, hp₀, hpos, ?_⟩
    rintro (_ | n) hk
    · omega
    have hw₀ : w 0 = 0 := by rw [hw']; simp
    have ha := hp.analyticAt (Metric.ball_mem_nhds _ zero_lt_one)
    have hb : AnalyticAt ℂ (halfLog g e ∘ w) 0 :=
      (show AnalyticAt ℂ (halfLog g e) (w 0) by rw [hw₀]; exact hg.analytic_halfLog).comp hw
    have hc := logInc_spec (L := fun z => halfLog g e (w z) - halfLog f d z)
      (hb.sub hf.analytic_halfLog) ha hL hp₀ hh' n
    change J (fun z => (halfLog g e ∘ w) z - halfLog f d z) _ = _ at hc
    rw [coeff_sub hb hf.analytic_halfLog, compInc_spec hg.analytic_halfLog hw ha hw'] at hc
    linear_combination -hc

end MathlibExt.Analysis.Complex.HadamardProduct
