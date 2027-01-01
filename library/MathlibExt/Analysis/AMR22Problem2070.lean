/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 2070
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Analysis.AMR22Problem2070.Asymptotics
public import MathlibExt.Analysis.AMR22Problem2070.Descent
import MathlibExt.Analysis.AMR22Problem2070.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import MathlibExt.Analysis.Ramanujan.Chudnovsky.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem2070Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2070`), CC BY 4.0. -/
open _root_.Complex Filter Set
open scoped Topology

/-- The supremum (not necessarily attained) of `‖f z‖` over the closed disc `‖z‖ ≤ r`, taken as a
real `sSup`; it is `sSup`'s junk value when that set is empty or unbounded above. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖f z‖) '' {z : ℂ | ‖z‖ ≤ r})

/-- The growth quotient `log (log (maxModulus f r)) / log r` used to define the order, set to `0`
unless both `r` and `maxModulus f r` exceed `e`. -/
noncomputable def orderGrowth (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r > Real.exp 1 ∧ maxModulus f r > Real.exp 1 then
    Real.log (Real.log (maxModulus f r)) / Real.log r
  else 0

/-- The order of `f`: `Filter.limsup` of `fun r => orderGrowth f r` along `atTop`, taken in
`WithTop ℝ`. -/
noncomputable def entireOrder (f : ℂ → ℂ) : WithTop ℝ :=
  Filter.limsup (fun r : ℝ => (orderGrowth f r : WithTop ℝ)) Filter.atTop

/-- The exponent of convergence of the nonzero zeros of `f`: the infimum in `WithTop ℝ` of the
`α > 0` for which `‖z‖ ^ (-α)` is summable over the set of nonzero zeros, or `⊤` when no such
`α` exists. Each zero is counted once, without multiplicity. -/
noncomputable def exponentOfConvergence (f : ℂ → ℂ) : WithTop ℝ :=
  sInf ((fun α : ℝ => (α : WithTop ℝ)) '' {α : ℝ | 0 < α ∧ Summable (fun (z : {z : ℂ // f z = 0
    ∧ z ≠ 0}) => (Real.rpow ‖(z : ℂ)‖ α)⁻¹)})

/-- `f` solves `f'' + H f = 0` on `ℂ`: both `f` and `H` are entire and
`deriv (deriv f) z + H z * f z = 0` for every `z`. -/
def SolvesODE (H f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Differentiable ℂ H ∧ ∀ z : ℂ, deriv (deriv f) z + H z * f z = 0

/-- `f₁` and `f₂` are each not identically zero and are linearly independent over `ℂ`: the only
coefficients with `c₁ * f₁ z + c₂ * f₂ z = 0` for all `z` are `c₁ = c₂ = 0`. -/
def AreLinearlyIndependent (f₁ f₂ : ℂ → ℂ) : Prop :=
  f₁ ≠ (fun _ => 0) ∧ f₂ ≠ (fun _ => 0) ∧
  ∀ c₁ c₂ : ℂ, (∀ z : ℂ, c₁ * f₁ z + c₂ * f₂ z = 0) → c₁ = 0 ∧ c₂ = 0

/-- The Bank-Laine statement as encoded: for every entire `H` that is not a polynomial function and
whose `entireOrder` is not `⊤` and differs from every natural number, every pair of entire,
linearly independent solutions `f₁`, `f₂` of `f'' + H f = 0` has
`exponentOfConvergence (f₁ * f₂) = ⊤`. -/
def conjecture : Prop :=
  ∀ (H : ℂ → ℂ), Differentiable ℂ H →
    (¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, H z = p.eval z) →
    entireOrder H ≠ ⊤ →
    (∀ n : ℕ, entireOrder H ≠ (↑(n : ℝ) : WithTop ℝ)) →
    ∀ (f₁ f₂ : ℂ → ℂ), Differentiable ℂ f₁ → Differentiable ℂ f₂ →
      SolvesODE H f₁ → SolvesODE H f₂ →
      AreLinearlyIndependent f₁ f₂ →
      exponentOfConvergence (fun z => f₁ z * f₂ z) = ⊤

open _root_.Complex MeasureTheory MathlibExt.Analysis.ConformalWelding
open MathlibExt.Analysis.Ramanujan.Chudnovsky
open MathlibExt.Analysis.BankLaine

noncomputable section

private theorem primitives : ∃ W : Pair, Sewn W := by
  obtain ⟨m, hm, he, B, hB, hosc, hnear⟩ := modelEnergy
  obtain ⟨hd, -, hl, hu, -⟩ := seam_bounds
  obtain ⟨W, hw, K, hK, hk⟩ := corrected_model seamIso hd seam_chart
    (by norm_num : (0 : ℝ) < 1 / 6) hl hu hm he hB hosc
  refine ⟨W, hw, K + B, add_nonneg hK hB, fun p => ?_⟩
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (physical seam m p) _).trans
    (add_le_add (hk p) ((hnear p).trans ?_))
  exact le_mul_of_one_le_right hB (Real.le_sqrt_of_sq_le (by linarith [norm_nonneg p]))

private theorem escape {W : Pair} (hw : Sewn W) :
    ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R ≤ ‖z‖ → ‖z‖ ≤ ‖W.1 z‖ ^ 2 := by
  obtain ⟨S, hs⟩ := hw.lower_bound
  obtain ⟨R, hr⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (sub_pos.mpr beta_bounds.1)).eventually_ge_atTop (2 * argumentFactor))
  refine ⟨max S (max R 1), fun z hz he => ?_⟩
  rw [max_le_iff, max_le_iff] at he
  obtain ⟨hS, hR, h₁⟩ := he
  have hn : 0 < ‖z‖ := by linarith
  have ht := hr ‖z‖ hR
  rw [Real.rpow_sub hn, le_div_iff₀ (by positivity), ← Real.sqrt_eq_rpow] at ht
  have hb := ht.trans (hs z hS)
  rw [ConformalWelding.join, ite_eq_left hz] at hb
  have h₆ := le_of_mul_le_mul_left hb (by unfold argumentFactor; positivity)
  exact (Real.sq_sqrt hn.le).symm.trans_le (pow_le_pow_left₀ (by positivity) h₆ 2)

private def H (F : ℂ → ℂ) (z : ℂ) := schwarzian F z / 2

private theorem logDerivative {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hn : ∀ z, deriv F z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, exp (h z) = deriv F z) ∧
      (∀ z, deriv (deriv F) z = deriv F z * deriv h z) ∧
      (∀ z, H F z = (deriv (deriv h) z - deriv h z ^ 2 / 2) / 2) := by
  let g := deriv F
  have hg : Differentiable ℂ g := hd.deriv
  obtain ⟨p, hp⟩ := (hg.deriv.div hg hn).isExactOn_univ
  let h (z : ℂ) := p z - p 0 + log (g 0)
  have hh (z : ℂ) : HasDerivAt h (deriv g z / g z) z :=
    ((hp z trivial).sub_const _).add_const _
  have hzero (z : ℂ) : HasDerivAt (fun x => g x * exp (-h x)) 0 z := by
    have h₁ := ((hg z).hasDerivAt.mul (hh z).neg.cexp)
    refine h₁.congr_deriv ?_
    have hz : g z ≠ 0 := hn z
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hexp (z : ℂ) : exp (h z) = g z := by
    have hconst := is_const_of_deriv_eq_zero
      (fun z => (hzero z).differentiableAt) (fun z => (hzero z).deriv) z 0
    have hz : g 0 ≠ 0 := hn 0
    rw [show h 0 = log (g 0) by simp [h], exp_neg, exp_neg, exp_log hz, mul_inv_cancel₀ hz,
      ← div_eq_mul_inv, div_eq_one_iff_eq (exp_ne_zero _)] at hconst
    exact hconst.symm
  have h₁ : Differentiable ℂ h := fun z => (hh z).differentiableAt
  have h₂ (z : ℂ) : deriv g z = g z * deriv h z := by
    rw [(hh z).deriv, mul_div_cancel₀ _ (show g z ≠ 0 from hn z)]
  refine ⟨h, h₁, hexp, h₂, fun z => ?_⟩
  have h₃ : deriv (deriv g) z = deriv g z * deriv h z + g z * deriv (deriv h) z := by
    rw [show deriv g = g * deriv h from funext h₂]
    rw [deriv_mul (hg z) (h₁.deriv z)]
    simp [h₂]
  change (deriv (deriv g) z / g z - 3 / 2 * (deriv g z / g z) ^ 2) / 2 = _
  rw [h₃, h₂]
  have hne : g z ≠ 0 := hn z
  field_simp
  ring

private theorem solutions {F : ℂ → ℂ} (hd : Differentiable ℂ F) (hn : ∀ z, deriv F z ≠ 0) :
    ∃ f g h : ℂ → ℂ, SolvesODE (H F) f ∧ SolvesODE (H F) g ∧ AreLinearlyIndependent f g ∧
      (∀ z, f z * g z = 0 ↔ F z = 0) ∧ Differentiable ℂ h ∧
      (∀ z, exp (h z) = deriv F z) ∧ (∀ z, f z = exp (-h z / 2)) ∧
      (∀ z, H F z = (deriv (deriv h) z - deriv h z ^ 2 / 2) / 2) := by
  obtain ⟨h, hh, hlog, hF, hH⟩ := logDerivative hd hn
  let f (z : ℂ) := exp (-h z / 2)
  have hf (z : ℂ) : f z ≠ 0 := exp_ne_zero _
  have hf₁ (z : ℂ) : HasDerivAt f (f z * (-deriv h z / 2)) z :=
    ((hh z).hasDerivAt.neg.div_const _).cexp
  have df : Differentiable ℂ f := fun z => (hf₁ z).differentiableAt
  have dH : Differentiable ℂ (H F) := by
    rw [show H F = fun z => (deriv (deriv h) z - deriv h z ^ 2 / 2) / 2 from funext hH]
    exact (hh.deriv.deriv.sub ((hh.deriv.pow 2).div_const _)).div_const _
  have ef (z : ℂ) : deriv (deriv f) z + H F z * f z = 0 := by
    have he : deriv f = fun t => f t * (-deriv h t / 2) := funext fun t => (hf₁ t).deriv
    have hv := (hf₁ z).mul ((hh.deriv z).hasDerivAt.neg.div_const 2)
    rw [he, hH]
    have hv' : deriv (fun t => f t * (-deriv h t / 2)) z = _ := hv.deriv
    rw [hv']
    simp only [Pi.neg_apply]
    ring
  have eg (z : ℂ) : deriv (deriv (F * f)) z + H F z * (F * f) z = 0 := by
    have he : deriv (F * f) = deriv F * f + F * deriv f :=
      funext fun t => deriv_mul (hd t) (df t)
    rw [he, deriv_add ((hd.deriv.mul df) z) ((hd.mul df.deriv) z),
      deriv_mul (hd.deriv z) (df z), deriv_mul (hd z) (df.deriv z), hF, Pi.mul_apply]
    have e := ef z
    rw [show deriv (deriv f) z = -(H F z * f z) from eq_neg_of_add_eq_zero_left e, (hf₁ z).deriv]
    ring
  have lin (a b : ℂ) (hab : ∀ z, a * f z + b * (F * f) z = 0) : a = 0 ∧ b = 0 := by
    have hlin (z : ℂ) : a + b * F z = 0 := by
      apply (mul_eq_zero.mp (show (a + b * F z) * f z = 0 by
        rw [add_mul, mul_assoc]; exact hab z)).resolve_right (hf z)
    have hb : b = 0 := by
      have e := ((hd 0).hasDerivAt.const_mul b).const_add a
      have he : (fun z => a + b * F z) = fun _ => 0 := funext hlin
      have hzero : HasDerivAt (fun z => a + b * F z) 0 0 := by rw [he]; exact hasDerivAt_const _ _
      exact (mul_eq_zero.mp (e.unique hzero)).resolve_right (hn 0)
    exact ⟨by simpa [hb] using hlin 0, hb⟩
  refine ⟨f, F * f, h, ⟨df, dH, ef⟩, ⟨hd.mul df, dH, eg⟩, ⟨?_, ?_, lin⟩, ?_,
    hh, hlog, fun _ => rfl, hH⟩
  · exact fun e => hf 0 (congrFun e 0)
  · intro e
    exact one_ne_zero (lin 0 1 (fun z => by rw [zero_mul, one_mul, zero_add, e])).2
  · intro z
    simp [hf]

private lemma log_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => Real.log (c * r ^ ρ) / Real.log r) atTop (𝓝 ρ) := by
  have h := tendsto_const_nhds (x := Real.log c) |>.div_atTop Real.tendsto_log_atTop
  have ht := h.add (tendsto_const_nhds (x := ρ))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hr' : 0 < r := by linarith
  rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow hr', add_div,
    mul_div_cancel_right₀ _ (Real.log_pos hr).ne']

private theorem growth {A : ℂ → ℂ} (ha : Continuous A)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop, ∀ M : ℝ, 0 ≤ M →
      (∀ z, ‖z‖ ≤ r → ‖A z‖ ≤ M) → Real.exp (c * r ^ ρ) ≤ M)
    (hu : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z, ‖z‖ ≤ r → ‖A z‖ ≤ Real.exp (C * r ^ ρ)) :
    (¬ ∃ p : Polynomial ℂ, ∀ z, A z = p.eval z) ∧ entireOrder A = (ρ : WithTop ℝ) := by
  obtain ⟨c, hc, h₁⟩ := hl
  obtain ⟨C, hC, h₂⟩ := hu
  constructor
  · rintro ⟨p, hp⟩
    let S := Finset.range (p.natDegree + 1)
    let K := ∑ i ∈ S, ‖p.coeff i‖
    obtain ⟨r, hr, hlow, hlt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (h₁.and (beats_power hc K p.natDegree))).exists
    apply (not_le.mpr hlt) (hlow _ (by unfold K; positivity) ?_)
    intro z hz
    rw [hp, Polynomial.eval_eq_sum_range]
    unfold K
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hz i).trans
      (pow_le_pow_right₀ hr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (norm_nonneg _)
  · have hρ : 0 < ρ := by linarith [orderBounds.1]
    have hb : ∀ᶠ r : ℝ in atTop,
        Real.log (c * r ^ ρ) / Real.log r ≤ orderGrowth A r ∧
        orderGrowth A r ≤ Real.log (C * r ^ ρ) / Real.log r := by
      filter_upwards [h₁, h₂, eventually_gt_atTop (Real.exp 1), eventually_gt_atTop (1 : ℝ),
        (tendsto_rpow_atTop hρ).eventually_gt_atTop (1 / c)] with r hl' hu' hr hr' hrc
      have hr₀ : 0 < r := by linarith
      have hs : {z : ℂ | ‖z‖ ≤ r} = Metric.closedBall 0 r := by
        ext z; simp [Metric.mem_closedBall]
      have hk : IsCompact {z : ℂ | ‖z‖ ≤ r} := hs.symm ▸ isCompact_closedBall _ _
      have hle (z : ℂ) (hz : ‖z‖ ≤ r) : ‖A z‖ ≤ maxModulus A r :=
        le_csSup (hk.bddAbove_image ha.norm.continuousOn) ⟨z, hz, rfl⟩
      have hm : 0 ≤ maxModulus A r := (norm_nonneg _).trans (hle 0 (by simpa using hr₀.le))
      have hlo := hl' _ hm hle
      have hup : maxModulus A r ≤ Real.exp (C * r ^ ρ) := by
        refine csSup_le ⟨_, 0, by simpa using hr₀.le, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact hu' z hz
      have hcr : 1 < c * r ^ ρ := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hrc
      have hmax : Real.exp 1 < maxModulus A r := (Real.exp_lt_exp.mpr hcr).trans_le hlo
      have hlog := Real.log_le_log (Real.exp_pos _) hlo
      have hlog' := Real.log_le_log ((Real.exp_pos _).trans hmax) hup
      rw [Real.log_exp] at hlog hlog'
      rw [orderGrowth, ite_eq_left (show r > Real.exp 1 ∧ maxModulus A r > Real.exp 1 from
        ⟨hr, hmax⟩)]
      have hpos : 0 < c * r ^ ρ := by positivity
      exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hpos hlog) (Real.log_pos hr').le,
        div_le_div_of_nonneg_right (Real.log_le_log (hpos.trans_le hlog) hlog')
          (Real.log_pos hr').le⟩
    have ht : Tendsto (orderGrowth A) atTop (𝓝 ρ) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_limit hc) (log_limit hC)
        (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
    exact ((WithTop.continuous_coe.tendsto ρ).comp ht).limsup_eq

private def liftRoot (a : ℂ) (n : ℤ) : ℂ := log a + n * (2 * Real.pi * I)

private lemma upper_zero {z : ℂ} (h : upper z = 0) :
    (∃ n : ℤ, z = liftRoot (1 + I) n) ∨ ∃ n : ℤ, z = liftRoot (1 - I) n := by
  have he := (mul_eq_zero.mp h).resolve_right (exp_ne_zero _)
  have hfac : (exp z - (1 + I)) * (exp z - (1 - I)) = 0 := by
    linear_combination 2 * he - I_sq
  rcases mul_eq_zero.mp hfac with h' | h'
  · left
    have e := sub_eq_zero.mp h'
    have hn : 1 + I ≠ 0 := e ▸ exp_ne_zero z
    exact exp_eq_exp_iff_exists_int.mp (e.trans (exp_log hn).symm)
  · right
    have e := sub_eq_zero.mp h'
    have hn : 1 - I ≠ 0 := e ▸ exp_ne_zero z
    exact exp_eq_exp_iff_exists_int.mp (e.trans (exp_log hn).symm)

private def mass (W : Pair) (z : ℂ) : ℝ :=
  if 0 < z.im then (Real.rpow ‖W.1 z‖ 4)⁻¹ else 0

private lemma mass_summable {W : Pair} (hw : Sewn W) (a : ℂ) :
    Summable (fun n : ℤ => mass W (liftRoot a n)) := by
  obtain ⟨R, hR⟩ := escape hw
  have ht : Tendsto (fun n : ℤ => |(n : ℝ)|) cofinite atTop :=
    tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite
  apply Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow (b := 2) (by norm_num))
  filter_upwards [ht.eventually_ge_atTop R, ht.eventually_ge_atTop ‖log a‖,
    ht.eventually_gt_atTop 0] with n hn hn' hn₀
  have hb : |(n : ℝ)| ≤ ‖liftRoot a n‖ := by
    have h₁ := norm_sub_le (liftRoot a n) (log a)
    rw [liftRoot, add_sub_cancel_left, norm_mul, norm_intCast, norm_mul, norm_I, mul_one,
      norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h₁
    unfold liftRoot
    nlinarith [Real.pi_gt_three]
  unfold mass
  split
  next h =>
    have h₁ := hb.trans (hR _ h (hn.trans hb))
    change ‖(‖W.1 (liftRoot a n)‖ ^ (4 : ℝ))⁻¹‖ ≤ |(n : ℝ)| ^ (-(2 : ℝ))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg _),
      Real.rpow_ofNat, Real.rpow_two]
    apply inv_anti₀ (sq_pos_of_pos hn₀)
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ hn₀.le h₁ 2
  next =>
    rw [norm_zero]
    positivity

private theorem zeroSeries {F f : ℂ → ℂ} {W : Pair} (hw : Sewn W)
    (hu : ∀ z : ℂ, 0 < z.im → F (W.1 z) = upper z)
    (hl : ∀ z : ℂ, z.im ≤ 0 → F (W.2 z) = lower z) (ho : Function.Surjective (join W))
    (hz : ∀ z, f z = 0 ↔ F z = 0) : exponentOfConvergence f ≠ ⊤ := by
  let Z := {z : ℂ // f z = 0 ∧ z ≠ 0}
  let r := Sum.elim (liftRoot (1 + I)) (liftRoot (1 - I))
  have hr (z : Z) : ∃ n : ℤ ⊕ ℤ, 0 < (r n).im ∧ W.1 (r n) = z.val := by
    have hF := (hz z.val).mp z.property.1
    obtain ⟨u, he⟩ := ho z.val
    rw [← he, ConformalWelding.join] at hF
    split at hF
    next h =>
      rw [hu _ h] at hF
      rw [ConformalWelding.join, ite_eq_left h] at he
      rcases upper_zero hF with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨.inl n, h, he⟩
      · exact ⟨.inr n, h, he⟩
    next h =>
      rw [hl _ (le_of_not_gt h)] at hF
      exact (exp_ne_zero _ hF).elim
  choose k hk hk' using hr
  have hin : Function.Injective k := by
    intro z w he
    exact Subtype.ext ((hk' z).symm.trans ((congrArg (W.1 ∘ r) he).trans (hk' w)))
  have hm : Summable (fun n : ℤ ⊕ ℤ => mass W (r n)) :=
    Summable.sum _ (mass_summable hw (1 + I)) (mass_summable hw (1 - I))
  have hsum : Summable (fun z : Z => (Real.rpow ‖z.val‖ 4)⁻¹) := by
    refine (hm.comp_injective hin).congr fun z => ?_
    simp only [Function.comp_apply, mass, ite_eq_left (hk z), hk' z]
  apply ne_of_lt
  refine lt_of_le_of_lt (b := ((4 : ℝ) : WithTop ℝ)) ?_ (WithTop.coe_lt_top _)
  apply csInf_le
  · refine ⟨((0 : ℝ) : WithTop ℝ), ?_⟩
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    exact WithTop.coe_le_coe.mpr hx.le
  · exact ⟨4, ⟨by norm_num, hsum⟩, rfl⟩

end

-- Carried source audit `UM-02302070-Q001` (see the Moved/ record).

/--
Resolved false: Bank-Laine conjecture as formalized (every transcendental entire H of finite
non-integer order and every independent solution pair have lambda(f1 f2)=infinity) is refuted.
Bergweiler-Eremenko (JEMS 2017) give A of order 1+log^2(p/q)/(4 pi^2) (p,q odd; non-integer,
e.g. p=3,q=1 gives ~1.03) with solutions w1, w2 where lambda(w1)=rho(A) and w2 is zero-free, so
lambda(E)=rho(A)<infinity; their 2019 paper extends to every order >1/2. Checked the Lean
encoding: maxModulus/order limsup, exponent of convergence as inf of alpha>0 with summable
|z|^-alpha over zeros (zeros of E are simple, finite exponent gives a non-top value), polynomial
exclusion, order != top and != every natural number. The counterexample satisfies every
hypothesis, so the target is false. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: W. Bergweiler, A. Eremenko, On the
Bank-Laine conjecture, J. Eur. Math. Soc. 19 (2017) 1899-1909, https://arxiv.org/abs/1408.2400;
W. Bergweiler, A. Eremenko, Quasiconformal surgery and linear differential equations, J. Anal.
Math. 137 (2019), https://arxiv.org/abs/1510.05731; Hayman-Lingham, Research Problems in
Function Theory, Problem 2.70 and Update 2.70, https://arxiv.org/html/1809.07200. Moved from
`OpenConjectures/Analysis/AMR22Problem2070`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨W, hw⟩ := primitives
  obtain ⟨F, hF, hn, hu, hl, hs⟩ := hw.descend
  obtain ⟨f, g, hL, hf, hg, hi, hz, hh, he, hf', hH⟩ := solutions hF hn
  obtain ⟨hp, hρ⟩ := growth hf.2.1.continuous
    (coefficient_lower hw hl hF hh he hf.1 hf' hf.2.2)
    (coefficient_upper hw hu hl hs hF hh he hH)
  apply zeroSeries (f := fun z => f z * g z) hw hu hl hs hz
  refine h _ hf.2.1 hp (by rw [hρ]; exact WithTop.coe_ne_top) ?_ f g hf.1 hg.1 hf hg hi
  intro n heq
  have heq' : ρ = (n : ℝ) := WithTop.coe_injective (hρ.symm.trans heq)
  obtain ⟨h₁, h₂⟩ := orderBounds
  rw [heq'] at h₁ h₂
  have h₃ : 1 < n := by exact_mod_cast h₁
  have h₄ : n < 2 := by exact_mod_cast h₂
  omega

end MathlibExt.Analysis.AMR22Problem2070Wanted
