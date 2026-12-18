/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CompartmentKinetics.Absorption.Model
public import Domains.Biology.Biophysics.Absorption.AUC
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Neighborhoods
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Bi-exponential and alpha-function synaptic conductance kernels

For distinct positive rise and decay time constants, the two-stage synaptic
conductance filter has a unique closed-form bi-exponential impulse response with
an exact peak time; the confluent equal-time-constant limit is the alpha-function
kernel.

## Main results

* `WantedExt.Biology.SynapticKernel.synaptic_biexponential_alpha`: the
  bi-exponential kernel is the distinct-rate central amount of oral absorption,
  solves the filter, is its unique solution from rest, is strictly positive, has
  total charge `A` and a unique global maximum at `biexpPeak`; the alpha function
  is the equal-rate central amount, the unique solution at equal time constants,
  has total charge `A`, unique maximum `A / (e * τ)` at `τ`, and is the confluent
  limit of the bi-exponential kernel.

The uniqueness statements use only derivative information on `[0, ∞)`: the
exponentially weighted difference of two solutions has zero right derivative,
hence is constant. The peak bounds come from the tangent-line inequality
`x + 1 ≤ exp x`, strict for `x ≠ 0`, and the confluent limit is the slope of
`s ↦ exp (-t / s)` at `τ`.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SynapticKernel

/-- The synaptic filter input `u(t) = (A / τr) * exp (-t / τr)`. Defined for all real
inputs; the intended domain is `A > 0`, `τr > 0` and `t ≥ 0`. -/
noncomputable def synInput (A τr t : ℝ) : ℝ :=
  (A / τr) * Real.exp (-t / τr)

/-- The bi-exponential synaptic conductance kernel
`g(t) = A / (τd - τr) * (exp (-t / τd) - exp (-t / τr))` for distinct rise and
decay time constants. Defined for all real inputs (with `x / 0 = 0` it is `0`
when `τr = τd`); the intended domain is `A > 0`, `τr > 0`, `τd > 0`,
`τr ≠ τd` and `t ≥ 0`. -/
noncomputable def biexpKernel (A τr τd t : ℝ) : ℝ :=
  A / (τd - τr) * (Real.exp (-t / τd) - Real.exp (-t / τr))

/-- The alpha-function synaptic conductance kernel
`gα(t) = A / τ ^ 2 * t * exp (-t / τ)`. Defined for all real inputs; the
intended domain is `A > 0`, `τ > 0` and `t ≥ 0`. -/
noncomputable def alphaKernel (A τ t : ℝ) : ℝ :=
  A / τ ^ 2 * t * Real.exp (-t / τ)

/-- The bi-exponential peak time
`t_peak = τr * τd / (τd - τr) * log (τd / τr)`. Defined for all real inputs
(with `log 0 = 0` and `x / 0 = 0`); the intended domain is `τr > 0`, `τd > 0`
with `τr ≠ τd`. -/
noncomputable def biexpPeak (τr τd : ℝ) : ℝ :=
  τr * τd / (τd - τr) * Real.log (τd / τr)

section Helpers

open MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model

/-- A function decaying at rate `1 / τ` on `[0, ∞)` and vanishing at `0` vanishes there. -/
private lemma eq_zero_of_decay {f : ℝ → ℝ} {τ : ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-(f t) / τ) t) (h0 : f 0 = 0) :
    ∀ t : ℝ, 0 ≤ t → f t = 0 := by
  intro t ht
  have hw : ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun x => Real.exp (x / τ) * f x) 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (x / τ)) (Real.exp (s / τ) * (1 / τ)) s :=
      ((hasDerivAt_id' s).div_const τ).exp
    convert h1.mul (hf s hs) using 1
    ring
  have hcont : ContinuousOn (fun x => Real.exp (x / τ) * f x) (Set.Icc 0 t) :=
    fun s hs => (hw s hs.1).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hw s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simp only [h0, mul_zero] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _)

/-- Two solutions of the two-stage filter with the same initial data agree on `[0, ∞)`. -/
private lemma filter_unique {τ₁ τ₂ : ℝ} {u g U G : ℝ → ℝ}
    (hu : ∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τ₁) t)
    (hg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τ₂) t)
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U (-(U t) / τ₁) t)
    (hG : ∀ t : ℝ, 0 ≤ t → HasDerivAt G ((-(G t) + U t) / τ₂) t)
    (hu0 : u 0 = U 0) (hg0 : g 0 = G 0) :
    ∀ t : ℝ, 0 ≤ t → g t = G t := by
  have hdu : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun x => u x - U x) (-(u t - U t) / τ₁) t := by
    intro t ht
    convert (hu t ht).sub (hU t ht) using 1
    ring
  have huU : ∀ t : ℝ, 0 ≤ t → u t - U t = 0 :=
    eq_zero_of_decay (f := fun x => u x - U x) hdu (by rw [hu0, sub_self])
  have hdg : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun x => g x - G x) (-(g t - G t) / τ₂) t := by
    intro t ht
    have h : u t = U t := sub_eq_zero.mp (huU t ht)
    convert (hg t ht).sub (hG t ht) using 1
    rw [h]
    ring
  intro t ht
  exact sub_eq_zero.mp
    (eq_zero_of_decay (f := fun x => g x - G x) hdg (by rw [hg0, sub_self]) t ht)

private lemma synInput_hasDerivAt (A τ t : ℝ) :
    HasDerivAt (synInput A τ) (-(synInput A τ t) / τ) t := by
  have h : HasDerivAt (fun x : ℝ => (A / τ) * Real.exp (-x / τ))
      ((A / τ) * (Real.exp (-t / τ) * (-1 / τ))) t :=
    (((hasDerivAt_id' t).neg.div_const τ).exp).const_mul (A / τ)
  change HasDerivAt (fun x : ℝ => (A / τ) * Real.exp (-x / τ)) _ t
  convert h using 1
  unfold synInput
  ring

private lemma biexp_hasDerivAt {A τr τd : ℝ} (hτr : τr ≠ 0) (hτd : τd ≠ 0)
    (hne : τd - τr ≠ 0) (t : ℝ) :
    HasDerivAt (biexpKernel A τr τd)
      ((-(biexpKernel A τr τd t) + synInput A τr t) / τd) t := by
  have h : HasDerivAt (fun x : ℝ => A / (τd - τr) * (Real.exp (-x / τd) - Real.exp (-x / τr)))
      (A / (τd - τr) * (Real.exp (-t / τd) * (-1 / τd) - Real.exp (-t / τr) * (-1 / τr))) t :=
    ((((hasDerivAt_id' t).neg.div_const τd).exp).sub
      (((hasDerivAt_id' t).neg.div_const τr).exp)).const_mul (A / (τd - τr))
  change HasDerivAt (fun x : ℝ => A / (τd - τr) * (Real.exp (-x / τd) - Real.exp (-x / τr))) _ t
  convert h using 1
  unfold biexpKernel synInput
  field_simp
  ring

private lemma alpha_hasDerivAt {A τ : ℝ} (hτ : τ ≠ 0) (t : ℝ) :
    HasDerivAt (alphaKernel A τ) ((-(alphaKernel A τ t) + synInput A τ t) / τ) t := by
  have h : HasDerivAt (fun x : ℝ => A / τ ^ 2 * x * Real.exp (-x / τ))
      (A / τ ^ 2 * 1 * Real.exp (-t / τ) +
        A / τ ^ 2 * t * (Real.exp (-t / τ) * (-1 / τ))) t :=
    ((hasDerivAt_id' t).const_mul (A / τ ^ 2)).mul ((hasDerivAt_id' t).neg.div_const τ).exp
  change HasDerivAt (fun x : ℝ => A / τ ^ 2 * x * Real.exp (-x / τ)) _ t
  convert h using 1
  unfold alphaKernel synInput
  field_simp
  ring

private lemma biexp_eq_central {A τr τd : ℝ} (hτr : τr ≠ 0) (hτd : τd ≠ 0)
    (hne : τd - τr ≠ 0) (t : ℝ) :
    biexpKernel A τr τd t = centralAmount 1 (A / τd) (1 / τr) (1 / τd) t := by
  unfold biexpKernel centralAmount
  rw [show -(1 / τd) * t = -t / τd by ring, show -(1 / τr) * t = -t / τr by ring,
    show 1 / τr - 1 / τd = (τd - τr) / (τr * τd) by field_simp]
  field_simp

private lemma alpha_eq_central (A τ t : ℝ) :
    alphaKernel A τ t = centralAmountEqual 1 (A / τ) (1 / τ) t := by
  unfold alphaKernel centralAmountEqual
  rw [show -(1 / τ) * t = -t / τ by ring]
  ring

private lemma biexp_symm (A τr τd t : ℝ) : biexpKernel A τr τd t = biexpKernel A τd τr t := by
  unfold biexpKernel
  rw [show τr - τd = -(τd - τr) by ring, div_neg]
  ring

private lemma peak_symm (τr τd : ℝ) : biexpPeak τr τd = biexpPeak τd τr := by
  unfold biexpPeak
  rw [show τr - τd = -(τd - τr) by ring, div_neg, show τr / τd = (τd / τr)⁻¹ by rw [inv_div],
    Real.log_inv]
  ring

private lemma biexp_pos_of_lt {A τr τd t : ℝ} (hA : 0 < A) (hτr : 0 < τr) (hlt : τr < τd)
    (ht : 0 < t) : 0 < biexpKernel A τr τd t := by
  have hτd : 0 < τd := hτr.trans hlt
  have h1 : t / τd < t / τr := by
    rw [div_lt_div_iff₀ hτd hτr]
    exact mul_lt_mul_of_pos_left hlt ht
  have h2 : Real.exp (-t / τr) < Real.exp (-t / τd) := by
    apply Real.exp_lt_exp.mpr
    rw [neg_div, neg_div]
    linarith
  exact mul_pos (div_pos hA (by linarith)) (by linarith)

private lemma biexp_pos {A τr τd t : ℝ} (hA : 0 < A) (hτr : 0 < τr) (hτd : 0 < τd)
    (hne : τr ≠ τd) (ht : 0 < t) : 0 < biexpKernel A τr τd t := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact biexp_pos_of_lt hA hτr h ht
  · rw [biexp_symm]
    exact biexp_pos_of_lt hA hτd h ht

private lemma peak_pos_of_lt {τr τd : ℝ} (hτr : 0 < τr) (hlt : τr < τd) :
    0 < biexpPeak τr τd := by
  have hτd : 0 < τd := hτr.trans hlt
  unfold biexpPeak
  exact mul_pos (div_pos (mul_pos hτr hτd) (by linarith))
    (Real.log_pos ((one_lt_div hτr).mpr hlt))

private lemma peak_pos {τr τd : ℝ} (hτr : 0 < τr) (hτd : 0 < τd) (hne : τr ≠ τd) :
    0 < biexpPeak τr τd := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact peak_pos_of_lt hτr h
  · rw [peak_symm]
    exact peak_pos_of_lt hτd h

/-- The tangent-line inequality behind the peak bound. -/
private lemma core_ineq {τr τd s : ℝ} (hτr : 0 < τr) (hlt : τr < τd) (hs : s ≠ 0) :
    τd * Real.exp (-s / τd) - τr * Real.exp (-s / τr) < τd - τr := by
  have hτd : 0 < τd := hτr.trans hlt
  have hY : Real.exp (-s / τr) = Real.exp (-s / τd) * Real.exp (-s / τr + s / τd) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hZ := Real.add_one_le_exp (-s / τr + s / τd)
  have hE : Real.exp (-s / τd) * Real.exp (s / τd) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hlt' : s / τd + 1 < Real.exp (s / τd) := Real.add_one_lt_exp (div_ne_zero hs hτd.ne')
  have hXpos : 0 < Real.exp (-s / τd) := Real.exp_pos _
  have step1 : τr * (Real.exp (-s / τd) * (-s / τr + s / τd + 1)) ≤
      τr * (Real.exp (-s / τd) * Real.exp (-s / τr + s / τd)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ hXpos.le) hτr.le
  have step2 : (τd - τr) * (Real.exp (-s / τd) * (s / τd + 1)) <
      (τd - τr) * (Real.exp (-s / τd) * Real.exp (s / τd)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt' hXpos) (by linarith)
  have key : τd * Real.exp (-s / τd) - τr * (Real.exp (-s / τd) * (-s / τr + s / τd + 1)) =
      (τd - τr) * (Real.exp (-s / τd) * (s / τd + 1)) := by
    field_simp
    ring
  rw [hE] at step2
  rw [hY]
  linarith

private lemma biexp_lt_peak_of_lt {A τr τd t : ℝ} (hA : 0 < A) (hτr : 0 < τr) (hlt : τr < τd)
    (ht : t ≠ biexpPeak τr τd) :
    biexpKernel A τr τd t < biexpKernel A τr τd (biexpPeak τr τd) := by
  have hτd : 0 < τd := hτr.trans hlt
  have hsub : τd - τr ≠ 0 := (sub_pos.mpr hlt).ne'
  have hrel : Real.exp (-biexpPeak τr τd / τr) =
      τr / τd * Real.exp (-biexpPeak τr τd / τd) := by
    have h1 : -biexpPeak τr τd / τr = -biexpPeak τr τd / τd + -Real.log (τd / τr) := by
      unfold biexpPeak
      field_simp
      ring
    rw [h1, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos hτd hτr), inv_div]
    ring
  have hcore := core_ineq hτr hlt (sub_ne_zero.mpr ht)
  have e1 : Real.exp (-t / τd) =
      Real.exp (-biexpPeak τr τd / τd) * Real.exp (-(t - biexpPeak τr τd) / τd) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have e2 : Real.exp (-t / τr) =
      Real.exp (-biexpPeak τr τd / τr) * Real.exp (-(t - biexpPeak τr τd) / τr) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hK : 0 < A / (τd - τr) * Real.exp (-biexpPeak τr τd / τd) / τd :=
    div_pos (mul_pos (div_pos hA (sub_pos.mpr hlt)) (Real.exp_pos _)) hτd
  have hmul := mul_lt_mul_of_pos_left hcore hK
  unfold biexpKernel
  rw [e1, e2, hrel]
  calc _ = A / (τd - τr) * Real.exp (-biexpPeak τr τd / τd) / τd *
        (τd * Real.exp (-(t - biexpPeak τr τd) / τd) -
          τr * Real.exp (-(t - biexpPeak τr τd) / τr)) := by
        field_simp
    _ < A / (τd - τr) * Real.exp (-biexpPeak τr τd / τd) / τd * (τd - τr) := hmul
    _ = _ := by
        field_simp

private lemma biexp_lt_peak {A τr τd t : ℝ} (hA : 0 < A) (hτr : 0 < τr) (hτd : 0 < τd)
    (hne : τr ≠ τd) (ht : t ≠ biexpPeak τr τd) :
    biexpKernel A τr τd t < biexpKernel A τr τd (biexpPeak τr τd) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact biexp_lt_peak_of_lt hA hτr h ht
  · rw [peak_symm] at ht ⊢
    rw [biexp_symm A τr τd t, biexp_symm A τr τd (biexpPeak τd τr)]
    exact biexp_lt_peak_of_lt hA hτd h ht

private lemma alpha_peak_val {A τ : ℝ} (hτ : τ ≠ 0) :
    alphaKernel A τ τ = A / (Real.exp 1 * τ) := by
  unfold alphaKernel
  rw [neg_div, div_self hτ, Real.exp_neg]
  field_simp

private lemma alpha_lt_peak {A τ t : ℝ} (hA : 0 < A) (hτ : 0 < τ) (ht : t ≠ τ) :
    alphaKernel A τ t < alphaKernel A τ τ := by
  have hu : t / τ - 1 ≠ 0 := by
    intro h
    apply ht
    rw [sub_eq_zero, div_eq_one_iff_eq hτ.ne'] at h
    exact h
  have h1 := Real.add_one_lt_exp hu
  have hE : Real.exp (t / τ - 1) * Real.exp (-(t / τ - 1)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hK : 0 < A / τ ^ 2 * Real.exp (-τ / τ) * τ := by positivity
  have h2 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 (Real.exp_pos (-(t / τ - 1)))) hK
  rw [hE] at h2
  have e : Real.exp (-t / τ) = Real.exp (-τ / τ) * Real.exp (-(t / τ - 1)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  unfold alphaKernel
  rw [e]
  calc A / τ ^ 2 * t * (Real.exp (-τ / τ) * Real.exp (-(t / τ - 1)))
      = A / τ ^ 2 * Real.exp (-τ / τ) * τ * ((t / τ - 1 + 1) * Real.exp (-(t / τ - 1))) := by
        rw [sub_add_cancel]
        field_simp
    _ < A / τ ^ 2 * Real.exp (-τ / τ) * τ * 1 := h2
    _ = A / τ ^ 2 * τ * Real.exp (-τ / τ) := by ring

private lemma biexp_tendsto_alpha {A τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    Tendsto (fun s => biexpKernel A s τ t) (𝓝[{s | s ≠ τ}] τ) (𝓝 (alphaKernel A τ t)) := by
  have hφ : HasDerivAt (fun s : ℝ => Real.exp (-t * s⁻¹))
      (Real.exp (-t * τ⁻¹) * (-t * -(τ ^ 2)⁻¹)) τ :=
    ((hasDerivAt_inv hτ.ne').const_mul (-t)).exp
  have hlim := hφ.tendsto_slope.const_mul A
  have hval : A * (Real.exp (-t * τ⁻¹) * (-t * -(τ ^ 2)⁻¹)) = alphaKernel A τ t := by
    unfold alphaKernel
    rw [div_eq_mul_inv (-t) τ]
    ring
  rw [hval] at hlim
  have hset : {s : ℝ | s ≠ τ} = {τ}ᶜ := by
    ext s
    simp
  rw [hset]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - τ ≠ 0 := sub_ne_zero.mpr hs
  rw [slope_def_field]
  unfold biexpKernel
  rw [show τ - s = -(s - τ) by ring, div_neg, div_eq_mul_inv (-t) τ, div_eq_mul_inv (-t) s]
  ring

end Helpers

/-- **Bi-exponential and alpha-function synaptic conductance kernels.** Let `τr > 0`
and `τd > 0` be rise and decay time constants and `A > 0`. For the causal linear
second-order synaptic filter `τr * u' = -u`, `u(0) = A / τr`, `τd * g' = -g + u`,
`g(0) = 0` on `[0, ∞)`: if `τr ≠ τd` the unique solution is the bi-exponential
kernel `biexpKernel`, strictly positive on `(0, ∞)`, with total charge `A` and
unique global maximum at `biexpPeak`; the confluent limit and the direct solution
at `τr = τd = τ` is the alpha function `alphaKernel`, with total charge `A` and
unique maximum `A / (e * τ)` at `τ`.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001,
Ch. 5, §5.8, Eqs. (5.34)–(5.37)
(https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/); G. B. Ermentrout
and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010,
Ch. 7, §7.1 (https://doi.org/10.1007/978-0-387-87708-2). -/
public theorem synaptic_biexponential_alpha :
  (∀ (τr τd A : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) (hA : 0 < A) (hne : τr ≠ τd),
    (∀ t : ℝ, biexpKernel A τr τd t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
        1 (A / τd) (1 / τr) (1 / τd) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τr) (-(synInput A τr t) / τr) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (biexpKernel A τr τd) ((-(biexpKernel A τr τd t) + synInput A τr t) / τd) t) ∧
    (synInput A τr 0 = A / τr) ∧
    (biexpKernel A τr τd 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τr) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τd) t) →
      u 0 = A / τr → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = biexpKernel A τr τd t) ∧
    (∀ t : ℝ, 0 < t → 0 < biexpKernel A τr τd t) ∧
    MeasureTheory.IntegrableOn (biexpKernel A τr τd) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, biexpKernel A τr τd t = A) ∧
    (0 < biexpPeak τr τd) ∧
    (∀ t : ℝ, 0 < t → biexpKernel A τr τd t ≤ biexpKernel A τr τd (biexpPeak τr τd)) ∧
    (∀ t : ℝ, 0 < t →
      biexpKernel A τr τd t = biexpKernel A τr τd (biexpPeak τr τd) → t = biexpPeak τr τd)) ∧
  (∀ (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ),
    (∀ t : ℝ, alphaKernel A τ t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
        1 (A / τ) (1 / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τ) (-(synInput A τ t) / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (alphaKernel A τ) ((-(alphaKernel A τ t) + synInput A τ t) / τ) t) ∧
    (synInput A τ 0 = A / τ) ∧
    (alphaKernel A τ 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τ) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τ) t) →
      u 0 = A / τ → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = alphaKernel A τ t) ∧
    MeasureTheory.IntegrableOn (alphaKernel A τ) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, alphaKernel A τ t = A) ∧
    (alphaKernel A τ τ = A / (Real.exp 1 * τ)) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t ≤ alphaKernel A τ τ) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t = alphaKernel A τ τ → t = τ) ∧
    (∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto (fun s => biexpKernel A s τ t) (nhdsWithin τ {s | s ≠ τ})
        (nhds (alphaKernel A τ t))))
    := by
  refine ⟨fun τr τd A hτr hτd hA hne => ?_, fun A τ hA hτ => ?_⟩
  · have hτr0 := hτr.ne'
    have hτd0 := hτd.ne'
    have hsub : τd - τr ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hfun : biexpKernel A τr τd =
        MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
          1 (A / τd) (1 / τr) (1 / τd) :=
      funext (biexp_eq_central hτr0 hτd0 hsub)
    have hrate : 1 / τr ≠ 1 / τd := by
      rwa [Ne, one_div, one_div, inv_inj]
    have hauc := MathlibExt.Biology.Biophysics.Absorption.AUC.auc_distinct_amount
      (F := 1) (D := A / τd) (one_div_pos.mpr hτr) (one_div_pos.mpr hτd) hrate
    refine ⟨biexp_eq_central hτr0 hτd0 hsub, fun t _ => synInput_hasDerivAt A τr t,
      fun t _ => biexp_hasDerivAt hτr0 hτd0 hsub t, by simp [synInput], by simp [biexpKernel],
      ?_, fun t ht => biexp_pos hA hτr hτd hne ht, ?_, ?_, peak_pos hτr hτd hne,
      fun t _ => ?_, fun t _ h => ?_⟩
    · intro u g hu hg hu0 hg0
      exact filter_unique hu hg (fun t _ => synInput_hasDerivAt A τr t)
        (fun t _ => biexp_hasDerivAt hτr0 hτd0 hsub t) (by rw [hu0]; simp [synInput])
        (by rw [hg0]; simp [biexpKernel])
    · rw [hfun]
      exact hauc.1
    · rw [hfun]
      refine hauc.2.trans ?_
      field_simp
    · by_cases h : t = biexpPeak τr τd
      · rw [h]
      · exact (biexp_lt_peak hA hτr hτd hne h).le
    · by_contra h'
      exact (biexp_lt_peak hA hτr hτd hne h').ne h
  · have hτ0 := hτ.ne'
    have hfun : alphaKernel A τ =
        MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
          1 (A / τ) (1 / τ) :=
      funext (alpha_eq_central A τ)
    have hauc := MathlibExt.Biology.Biophysics.Absorption.AUC.auc_equal_amount
      (F := 1) (D := A / τ) (one_div_pos.mpr hτ)
    refine ⟨alpha_eq_central A τ, fun t _ => synInput_hasDerivAt A τ t,
      fun t _ => alpha_hasDerivAt hτ0 t, by simp [synInput], by simp [alphaKernel], ?_, ?_, ?_,
      alpha_peak_val hτ0, fun t _ => ?_, fun t _ h => ?_, fun t _ => biexp_tendsto_alpha hτ t⟩
    · intro u g hu hg hu0 hg0
      exact filter_unique hu hg (fun t _ => synInput_hasDerivAt A τ t)
        (fun t _ => alpha_hasDerivAt hτ0 t) (by rw [hu0]; simp [synInput])
        (by rw [hg0]; simp [alphaKernel])
    · rw [hfun]
      exact hauc.1
    · rw [hfun]
      refine hauc.2.trans ?_
      field_simp
    · by_cases h : t = τ
      · rw [h]
      · exact (alpha_lt_peak hA hτ h).le
    · by_contra h'
      exact (alpha_lt_peak hA hτ h').ne h

end WantedExt.Biology.SynapticKernel
