/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import MathlibExt.Analysis.ODE.Duhamel

/-!
# Controllability of linear control systems

For the time-invariant linear control system `ẋ = A x + B u` (state space `E`, control space `U`),
this file defines controllability on a time interval `[0, T]` and the Kalman subspace for real
normed spaces, and the controllability Gramian for complete real inner product spaces. It proves
the two classical criteria that Coron attributes to Kalman, Ho and Narendra (1963), for a
finite-dimensional real inner product state space `E` and every horizon `T ≠ 0`:

* `isControllableOn_iff_bijective_gramian`: for a complete real inner product space `U`,
  controllable on `[0, T]` iff the controllability Gramian is invertible (Coron, *Control and
  Nonlinearity*, Theorem 1.11, time-invariant case);
* `isControllableOn_iff_kalman`: for every real inner product space `U`, controllable on `[0, T]`
  iff the Kalman rank condition holds (Coron, Theorem 1.16; Sontag, *Mathematical Control Theory*,
  2nd ed., Theorem 3).

Coron and Sontag state these for `T > 0` and `U = ℝ^m`; that setting is the special case. A
negative horizon reduces to `-T > 0` by reversing time, which replaces `(A, B)` by `(-A, -B)`.
For the Kalman criterion the control space reduces to the finite-dimensional range of `B`. At
`T = 0` a system with nonzero state space is never controllable, so `T ≠ 0` cannot be dropped from
the Kalman criterion.

Controls are continuous functions of time. Coron's Definition 1.2 uses `L^∞` controls. The two
notions agree for these time-invariant systems: an `L^∞`-controllable system has an invertible
Gramian by Coron's Theorem 1.11, and then the Gramian criterion proved here gives continuous
controls; conversely continuous controls on `[0, T]` are `L^∞` (compare Coron's Remark 1.3, which
treats `L²` and `L¹`).
-/

open MeasureTheory Set

@[expose] public section

namespace MathlibExt.Analysis.Control

variable {E U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup U]

section NormedSpace

variable [NormedSpace ℝ E] [NormedSpace ℝ U]

/-- **Controllability of a linear control system.** The system `ẋ = A x + B u` is
controllable on `[0, T]` if every state `x₀` can be steered to every state `x₁`: there is a
continuous control `u` and a solution `x` of `ẋ(t) = A x(t) + B u(t)` with `x 0 = x₀` and
`x T = x₁`. Here `E` and `U` are arbitrary real normed spaces and `T` is any real number. For
finite-dimensional `E` and `U` and `T > 0` this is Coron, *Control and Nonlinearity*, AMS 2007,
Definition 1.2, with continuous instead of `L^∞` controls; the notions agree by Coron's Theorem
1.11 together with the Gramian criterion `isControllableOn_iff_bijective_gramian`, compare his
Remark 1.3. -/
def IsControllableOn (A : E →L[ℝ] E) (B : U →L[ℝ] E) (T : ℝ) : Prop :=
  ∀ x₀ x₁ : E, ∃ u : ℝ → U, Continuous u ∧ ∃ x : ℝ → E, x 0 = x₀ ∧
    (∀ t, HasDerivAt x (A (x t) + B (u t)) t) ∧ x T = x₁

/-- **Kalman subspace.** The span of the vectors `A^i B u` for `u ∈ U` and
`0 ≤ i < dim E`, for real normed spaces `E` and `U` (`Module.finrank ℝ E = 0` when `E` is
infinite-dimensional, so the span is then `⊥`); the Kalman rank condition says that it is the
whole state space (Coron, Theorem 1.16, condition (1.29)). -/
def kalmanSubspace (A : E →L[ℝ] E) (B : U →L[ℝ] E) : Submodule ℝ E :=
  Submodule.span ℝ {x | ∃ i < Module.finrank ℝ E, ∃ u : U, x = (A ^ i) (B u)}

end NormedSpace

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ U]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Controllability Gramian.** For `ẋ = A x + B u` on `[0, T]`, with `E` and `U` complete
real inner product spaces (so that the adjoints exist), the operator
`W_T = ∫₀ᵀ e^{sA} B B* e^{sA*} ds`. This is Coron's Definition 1.10,
`C = ∫_{T₀}^{T₁} R(T₁, τ) B B^tr R(T₁, τ)^tr dτ` with resolvent `R(T₁, τ) = e^{(T₁ - τ) A}`,
after the change of variables `s = T₁ - τ` and with `[T₀, T₁] = [0, T]`. -/
noncomputable def gramian [CompleteSpace E] [CompleteSpace U] (A : E →L[ℝ] E) (B : U →L[ℝ] E)
    (T : ℝ) : E →L[ℝ] E :=
  ∫ s in (0 : ℝ)..T, NormedSpace.exp (s • A) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
    ContinuousLinearMap.adjoint (NormedSpace.exp (s • A))

private theorem continuous_exp_smul [CompleteSpace E] (A : E →L[ℝ] E) :
    Continuous fun s : ℝ => NormedSpace.exp (s • A) :=
  (differentiable_exp_smul_const ℝ A).continuous

/-- For a complete real inner product space `E` and a continuous linear endomorphism
`A : E →L[ℝ] E`, the map `s ↦ (e^{sA})*` is continuous on `ℝ`. -/
private theorem continuous_adjoint_exp_smul [CompleteSpace E] (A : E →L[ℝ] E) :
    Continuous fun s : ℝ => ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp (continuous_exp_smul A)

private theorem continuous_gramian_integrand [CompleteSpace E] [CompleteSpace U] (A : E →L[ℝ] E)
    (B : U →L[ℝ] E) :
    Continuous fun s : ℝ => NormedSpace.exp (s • A) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
      ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) :=
  (continuous_exp_smul A).clm_comp
    (continuous_const.clm_comp (continuous_const.clm_comp (continuous_adjoint_exp_smul A)))

/-- The endpoint of every solution with continuous control is given by the variation of
constants formula. -/
private theorem endpoint_eq [CompleteSpace E] (A : E →L[ℝ] E) (B : U →L[ℝ] E) (T : ℝ) (u : ℝ → U)
    (hu : Continuous u) (x : ℝ → E) (hx : ∀ t, HasDerivAt x (A (x t) + B (u t)) t) :
    x T = NormedSpace.exp (T • A) (x 0) +
      ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (B (u s)) := by
  obtain ⟨y, hy0, hy, -, huniq⟩ :=
    MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
      A (fun t => B (u t)) 0 (x 0) (B.continuous.comp hu)
  rw [huniq x rfl hx, hy T, hy0]
  simp

/-- Every continuous control has a solution from every initial state. -/
private theorem exists_solution [CompleteSpace E] (A : E →L[ℝ] E) (B : U →L[ℝ] E) (u : ℝ → U)
    (hu : Continuous u) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (A (x t) + B (u t)) t := by
  obtain ⟨y, hy0, -, hy, -⟩ := MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants
    A (fun t => B (u t)) 0 x₀ (B.continuous.comp hu)
  exact ⟨y, hy0, hy⟩

/-- **Quadratic form of the Gramian.** `⟪η, W_T η⟫ = ∫₀ᵀ ‖B* e^{sA*} η‖² ds`
(Coron, Remark 1.12), for complete real inner product spaces `E` and `U` and every `T`. -/
theorem inner_gramian_apply [CompleteSpace E] [CompleteSpace U] (A : E →L[ℝ] E) (B : U →L[ℝ] E)
    (T : ℝ) (η : E) :
    ⟪η, gramian A B T η⟫ = ∫ s in (0 : ℝ)..T, ‖ContinuousLinearMap.adjoint B
      (ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) η)‖ ^ 2 := by
  have hint := (continuous_gramian_integrand A B).intervalIntegrable (μ := volume) 0 T
  rw [gramian, ContinuousLinearMap.intervalIntegral_apply hint]
  have hint' : IntervalIntegrable (fun s : ℝ => (NormedSpace.exp (s • A) ∘L B ∘L
      ContinuousLinearMap.adjoint B ∘L ContinuousLinearMap.adjoint (NormedSpace.exp (s • A))) η)
      volume 0 T :=
    ((continuous_gramian_integrand A B).clm_apply continuous_const).intervalIntegrable 0 T
  have := (innerSL ℝ η).intervalIntegral_comp_comm hint'
  rw [innerSL_apply_apply] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [innerSL_apply_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]

/-- A function that is continuous and nonnegative on `[0, T]`, with zero integral over `[0, T]`,
vanishes on `[0, T]`. For `T < 0` the interval `Icc 0 T` is empty and the claim is trivial; it
fails at `T = 0` (take `f = 1`). -/
private theorem eqOn_zero_of_integral_eq_zero {f : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (hf : ContinuousOn f (Icc 0 T)) (hpos : ∀ s ∈ Icc 0 T, 0 ≤ f s)
    (hint : ∫ s in (0 : ℝ)..T, f s = 0) :
    ∀ s ∈ Icc 0 T, f s = 0 := by
  rcases hT.lt_or_gt with hT | hT
  · intro s hs
    exact absurd (hs.1.trans hs.2) (not_le.2 hT)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] f :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs =>
      hpos s (Ioc_subset_Icc_self hs))
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le hnn
    (hf.intervalIntegrable_of_Icc hT.le)).1 hint
  have hIoo : ∀ s ∈ Ioo 0 T, f s = 0 := by
    intro s hs
    by_contra hne
    have hfo : ContinuousOn f (Ioo 0 T) := hf.mono Ioo_subset_Icc_self
    obtain ⟨V, hVo, hVeq⟩ := (continuousOn_iff'.1 hfo) {0}ᶜ isOpen_compl_singleton
    set W := V ∩ Ioo 0 T
    have hWo : IsOpen W := hVo.inter isOpen_Ioo
    have hsW : s ∈ W := by
      have : s ∈ f ⁻¹' {0}ᶜ ∩ Ioo 0 T := ⟨hne, hs⟩
      rw [hVeq] at this
      exact this
    have hWpos : 0 < volume W := hWo.measure_pos volume ⟨s, hsW⟩
    have hzero : volume ({t | f t ≠ 0} ∩ Ioc 0 T) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioc]
      exact hae
    have hWsub : W ⊆ {t | f t ≠ 0} ∩ Ioc 0 T := by
      intro t ht
      have : t ∈ f ⁻¹' {0}ᶜ ∩ Ioo 0 T := by
        rw [hVeq]
        exact ht
      exact ⟨this.1, Ioo_subset_Ioc_self this.2⟩
    exact absurd (hzero ▸ measure_mono hWsub) (not_le.2 hWpos)
  exact EqOn.of_subset_closure hIoo hf continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo hT.ne).ge

/-- For complete real inner product spaces `E` and `U`, continuous linear maps
`A : E →L[ℝ] E` and `B : U →L[ℝ] E`, and a fixed vector `η : E`, the map `s ↦ B* (e^{sA})* η`
from `ℝ` to `U` is continuous. -/
private theorem continuous_adjoint_apply_adjoint_exp [CompleteSpace E] [CompleteSpace U]
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) (η : E) :
    Continuous fun s : ℝ => ContinuousLinearMap.adjoint B
      (ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) η) :=
  continuous_const.clm_apply ((continuous_adjoint_exp_smul A).clm_apply continuous_const)

/-- If `W_T η = 0` then `η` is orthogonal to `e^{sA} B v` for all `s ∈ [0, T]` and all `v`
(`T ≠ 0`; for `T < 0` the interval is empty, and at `T = 0` the Gramian vanishes). -/
private theorem inner_exp_eq_zero_of_gramian [CompleteSpace E] [CompleteSpace U] {A : E →L[ℝ] E}
    {B : U →L[ℝ] E} {T : ℝ} (hT : T ≠ 0) {η : E} (hη : gramian A B T η = 0) :
    ∀ s ∈ Icc 0 T, ∀ v : U, ⟪η, NormedSpace.exp (s • A) (B v)⟫ = 0 := by
  have hq := inner_gramian_apply A B T η
  rw [hη, inner_zero_right] at hq
  have hc := continuous_adjoint_apply_adjoint_exp A B η
  have h0 := eqOn_zero_of_integral_eq_zero hT (hc.norm.pow 2).continuousOn
    (fun s _ => sq_nonneg _) hq.symm
  intro s hs v
  have hs0 : ContinuousLinearMap.adjoint B
      (ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) η) = 0 := by
    have := h0 s hs
    simpa using this
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left, hs0,
    inner_zero_left]

/-- If `η` is orthogonal to `e^{sA} B v` for all `s ∈ [0, T]`, `T ≥ 0`, then it is orthogonal to
the contribution of every control to the endpoint (if the integrand is not integrable, the
integral is `0`). -/
private theorem inner_integral_eq_zero [CompleteSpace E] {A : E →L[ℝ] E} {B : U →L[ℝ] E} {T : ℝ}
    (hT : 0 ≤ T) {η : E} (h : ∀ s ∈ Icc 0 T, ∀ v : U, ⟪η, NormedSpace.exp (s • A) (B v)⟫ = 0)
    (u : ℝ → U) :
    ⟪η, ∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (B (u s))⟫ = 0 := by
  by_cases hi : IntervalIntegrable (fun s => NormedSpace.exp ((T - s) • A) (B (u s))) volume 0 T
  · have := (innerSL ℝ η).intervalIntegral_comp_comm hi
    rw [innerSL_apply_apply] at this
    rw [← this]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro s hs
    rw [uIcc_of_le hT] at hs
    simp only [innerSL_apply_apply]
    exact h (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (u s)
  · rw [intervalIntegral.integral_undef hi, inner_zero_right]

/-- Reversing time negates the Gramian: `W_{-T}(-A, -B) = -W_T(A, B)`. -/
private theorem gramian_neg [CompleteSpace E] [CompleteSpace U] (A : E →L[ℝ] E) (B : U →L[ℝ] E)
    (T : ℝ) : gramian (-A) (-B) (-T) = -gramian A B T := by
  unfold gramian
  have hf : ∀ s : ℝ, NormedSpace.exp (s • -A) ∘L (-B) ∘L ContinuousLinearMap.adjoint (-B) ∘L
      ContinuousLinearMap.adjoint (NormedSpace.exp (s • -A)) =
      (fun r : ℝ => NormedSpace.exp (r • A) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
        ContinuousLinearMap.adjoint (NormedSpace.exp (r • A))) (-s) := by
    intro s
    simp only [smul_neg, ← neg_smul, map_neg, ContinuousLinearMap.neg_comp,
      ContinuousLinearMap.comp_neg, neg_neg]
  simp_rw [hf]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := -T)
    (fun r : ℝ => NormedSpace.exp (r • A) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
        ContinuousLinearMap.adjoint (NormedSpace.exp (r • A)))
  rw [h, neg_neg, neg_zero, intervalIntegral.integral_symm]

/-- Time reversal: controllability on `[0, T]` for `(A, B)` gives controllability on `[0, -T]`
for `(-A, -B)`, via `x(t) ↦ x(-t)` and `u(t) ↦ u(-t)`. -/
private theorem isControllableOn_neg_of (A : E →L[ℝ] E) (B : U →L[ℝ] E) {T : ℝ}
    (h : IsControllableOn A B T) : IsControllableOn (-A) (-B) (-T) := by
  intro x₀ x₁
  obtain ⟨u, hu, x, hx0, hx, hxT⟩ := h x₀ x₁
  refine ⟨fun t => u (-t), hu.comp continuous_neg, fun t => x (-t), by simpa using hx0,
    fun t => ?_, by simpa using hxT⟩
  have := (hx (-t)).scomp t (hasDerivAt_neg t)
  refine this.congr_deriv ?_
  simp

/-- Time reversal: controllability for `(A, B)` on `[0, T]` is controllability for `(-A, -B)`
on `[0, -T]`. -/
private theorem isControllableOn_neg_iff (A : E →L[ℝ] E) (B : U →L[ℝ] E) (T : ℝ) :
    IsControllableOn A B T ↔ IsControllableOn (-A) (-B) (-T) :=
  ⟨isControllableOn_neg_of A B, fun h => by simpa using isControllableOn_neg_of (-A) (-B) h⟩

/-- **Gramian criterion for controllability** (Coron, *Control and Nonlinearity*, AMS 2007,
Theorem 1.11, here for time-invariant systems; Coron attributes it to Kalman, Ho and Narendra
1963, Theorem 5). Let `E` be a finite-dimensional and `U` a complete real inner product space.
For `T ≠ 0`, the system `ẋ = A x + B u` is controllable on `[0, T]` if and only if its
controllability Gramian `W_T` is invertible. Coron's theorem (`T > 0`, `U = ℝ^m`) is the special
case; for `T < 0`, reversing time replaces `(A, B)` by `(-A, -B)` and `W_T` by `-W_{-T}`. -/
theorem isControllableOn_iff_bijective_gramian [FiniteDimensional ℝ E] [CompleteSpace U]
    (A : E →L[ℝ] E) (B : U →L[ℝ] E) {T : ℝ} (hT : T ≠ 0) :
    IsControllableOn A B T ↔ Function.Bijective (gramian A B T) := by
  wlog hT' : 0 < T generalizing A B T
  · have hneg : 0 < -T := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hT') hT)
    rw [isControllableOn_neg_iff,
      this (A := -A) (B := -B) (T := -T) (hT := neg_ne_zero.2 hT) (hT' := hneg), gramian_neg]
    have e : ⇑(-gramian A B T) = Neg.neg ∘ ⇑(gramian A B T) := by
      funext x
      simp
    rw [e]
    constructor
    · intro h
      have := (neg_bijective (G := E)).comp h
      have e2 : (Neg.neg ∘ Neg.neg ∘ ⇑(gramian A B T)) = ⇑(gramian A B T) := by
        funext x
        simp
      rwa [e2] at this
    · intro h
      exact (neg_bijective (G := E)).comp h
  have hinj_iff : Function.Bijective (gramian A B T) ↔ Function.Injective (gramian A B T) := by
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, (LinearMap.injective_iff_surjective (f := (gramian A B T : E →ₗ[ℝ] E))).1 h⟩
  rw [hinj_iff]
  constructor
  · intro hc
    rw [injective_iff_map_eq_zero]
    intro η hη
    obtain ⟨u, hu, x, hx0, hx, hxT⟩ := hc 0 η
    have hend := endpoint_eq A B T u hu x hx
    rw [hxT, hx0, map_zero, zero_add] at hend
    have h0 := inner_integral_eq_zero hT'.le (inner_exp_eq_zero_of_gramian hT hη) u
    rw [← hend] at h0
    exact inner_self_eq_zero.1 h0
  · intro hinj x₀ x₁
    have hsurj : Function.Surjective (gramian A B T) :=
      (LinearMap.injective_iff_surjective (f := (gramian A B T : E →ₗ[ℝ] E))).1 hinj
    obtain ⟨ξ, hξ⟩ := hsurj (x₁ - NormedSpace.exp (T • A) x₀)
    set u : ℝ → U := fun s => ContinuousLinearMap.adjoint B
      (ContinuousLinearMap.adjoint (NormedSpace.exp ((T - s) • A)) ξ) with hu_def
    have hu : Continuous u :=
      (continuous_adjoint_apply_adjoint_exp A B ξ).comp (continuous_const.sub continuous_id)
    obtain ⟨x, hx0, hx⟩ := exists_solution A B u hu x₀
    refine ⟨u, hu, x, hx0, hx, ?_⟩
    rw [endpoint_eq A B T u hu x hx, hx0]
    have hW : (∫ s in (0 : ℝ)..T, NormedSpace.exp ((T - s) • A) (B (u s))) =
        gramian A B T ξ := by
      rw [gramian, ContinuousLinearMap.intervalIntegral_apply
        ((continuous_gramian_integrand A B).intervalIntegrable 0 T)]
      have := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := T)
        (fun s : ℝ => (NormedSpace.exp (s • A) ∘L B ∘L ContinuousLinearMap.adjoint B ∘L
          ContinuousLinearMap.adjoint (NormedSpace.exp (s • A))) ξ) T
      simp only [sub_self, sub_zero] at this
      rw [← this]
      rfl
    rw [hW, hξ]
    abel

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- `A^k x` lies in the span of `x, A x, …, A^{n-1} x`, `n = dim E` (Cayley–Hamilton). -/
private theorem pow_apply_mem_kalmanSubspace (A : E →L[ℝ] E) (B : U →L[ℝ] E) (k : ℕ) (v : U) :
    (A ^ k) (B v) ∈ kalmanSubspace A B := by
  set n := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : Subsingleton E := Module.finrank_zero_iff.1 hn
    rw [Subsingleton.elim ((A ^ k) (B v)) 0]
    exact Submodule.zero_mem _
  set f : Module.End ℝ E := (A : E →ₗ[ℝ] E)
  have hpow : ((A ^ k : E →L[ℝ] E) : E →ₗ[ℝ] E) = f ^ k := ContinuousLinearMap.toLinearMap_pow A k
  have hdeg : (Polynomial.X ^ k %ₘ f.charpoly).natDegree < n := by
    have hmon := LinearMap.charpoly_monic f
    have hne : f.charpoly ≠ 1 := by
      intro h
      have := LinearMap.charpoly_natDegree f
      rw [h, Polynomial.natDegree_one] at this
      omega
    have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) hmon hne
    rwa [LinearMap.charpoly_natDegree] at this
  have hk : (A ^ k) (B v) = ((f ^ k) (B v)) := by
    rw [← hpow]; rfl
  rw [hk, LinearMap.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' hdeg]
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, v, ?_⟩)
  rw [← ContinuousLinearMap.toLinearMap_pow]; rfl

/-- If `η ⊥ A^k B v` for all `k`, `v`, then `η ⊥ e^{sA} B v` for all `s`, `v`. -/
private theorem inner_exp_eq_zero_of_forall_pow {A : E →L[ℝ] E} {B : U →L[ℝ] E} {η : E}
    (h : ∀ k (v : U), ⟪η, (A ^ k) (B v)⟫ = 0) (s : ℝ) (v : U) :
    ⟪η, NormedSpace.exp (s • A) (B v)⟫ = 0 := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • A)
  have hmap := hs.mapL ((innerSL ℝ η).comp (ContinuousLinearMap.apply ℝ E (B v)))
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply] at hmap
  refine hmap.unique ?_
  convert hasSum_zero with k
  rw [smul_pow, smul_apply, smul_apply, inner_smul_right,
    inner_smul_right, h k v, mul_zero, mul_zero]

/-- **Kalman rank condition, dual form.** `Span {A^i B u : u ∈ U, 0 ≤ i < dim E} = E` if and
only if no nonzero vector is orthogonal to every `A^k B v`, `k ∈ ℕ`, `v ∈ U` (the powers `k ≥ dim E`
add nothing, by the Cayley–Hamilton theorem). -/
theorem kalmanSubspace_eq_top_iff (A : E →L[ℝ] E) (B : U →L[ℝ] E) :
    kalmanSubspace A B = ⊤ ↔ ∀ η : E, (∀ (k : ℕ) (v : U), ⟪η, (A ^ k) (B v)⟫ = 0) → η = 0 := by
  constructor
  · intro hK η hη
    have hspan : ∀ x ∈ kalmanSubspace A B, ⟪η, x⟫ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, -, v, rfl⟩ := hy
        exact hη i v
      | zero => exact inner_zero_right η
      | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
    exact inner_self_eq_zero.1 (hspan η (hK ▸ Submodule.mem_top))
  · intro h
    by_contra hne
    have hperp : (kalmanSubspace A B)ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨η, hηmem, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
    exact hη0 (h η fun k v =>
      Submodule.inner_left_of_mem_orthogonal (pow_apply_mem_kalmanSubspace A B k v) hηmem)

end FiniteDimensional

/-- If `η ⊥ e^{sA} B v` for all `s ∈ [0, T]` and `v`, then `η ⊥ e^{sA} A^k B v` as well, by
differentiating in `s` (`T ≠ 0`; for `T < 0` the interval is empty). -/
private theorem inner_exp_pow_eq_zero [CompleteSpace E] {A : E →L[ℝ] E} {B : U →L[ℝ] E} {T : ℝ}
    (hT : T ≠ 0) {η : E} (h : ∀ s ∈ Icc 0 T, ∀ v : U, ⟪η, NormedSpace.exp (s • A) (B v)⟫ = 0)
    (k : ℕ) :
    ∀ s ∈ Icc 0 T, ∀ v : U, ⟪η, NormedSpace.exp (s • A) ((A ^ k) (B v))⟫ = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro s hs v
    set w := (A ^ k) (B v) with hw
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪η, NormedSpace.exp (t • A) w⟫)
        ⟪η, NormedSpace.exp (t • A) (A w)⟫ t := by
      intro t
      have h1 := HasDerivAt.clm_apply (hasDerivAt_exp_smul_const A t) (hasDerivAt_const t w)
      have h2 := ((innerSL ℝ η).hasFDerivAt).comp_hasDerivAt t h1
      convert h2 using 1
      · rfl
      · simp [innerSL_apply_apply, mul_apply_eq_comp]
    have hc : Continuous fun t : ℝ => ⟪η, NormedSpace.exp (t • A) (A w)⟫ :=
      continuous_const.inner ((continuous_exp_smul A).clm_apply continuous_const)
    have hIoo : ∀ t ∈ Ioo 0 T, ⟪η, NormedSpace.exp (t • A) (A w)⟫ = 0 := by
      intro t ht
      have hev : (fun t : ℝ => ⟪η, NormedSpace.exp (t • A) w⟫) =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
        exact ih r (Ioo_subset_Icc_self hr) v
      exact (hderiv t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    have hmem := EqOn.of_subset_closure hIoo hc.continuousOn continuousOn_const
      Ioo_subset_Icc_self (closure_Ioo hT.symm).ge hs
    simpa [hw, pow_succ', mul_apply_eq_comp] using hmem

/-- Controllability through `B` is controllability through the inclusion of its range. -/
private theorem isControllableOn_iff_range [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (B : U →L[ℝ] E) (T : ℝ) :
    IsControllableOn A B T ↔
      IsControllableOn A (LinearMap.range (B : U →ₗ[ℝ] E)).subtypeL T := by
  set R := LinearMap.range (B : U →ₗ[ℝ] E)
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (B : U →ₗ[ℝ] E).rangeRestrict
    (LinearMap.range_rangeRestrict _)
  have hBg : ∀ r : R, B (g r) = (r : E) := fun r => by
    have := congrArg Subtype.val (LinearMap.congr_fun hg r)
    simpa using this
  let gL : R →L[ℝ] U := LinearMap.toContinuousLinearMap g
  constructor
  · intro h x₀ x₁
    obtain ⟨u, hu, x, hx0, hx, hxT⟩ := h x₀ x₁
    refine ⟨fun t => ⟨B (u t), LinearMap.mem_range_self _ _⟩,
      (B.continuous.comp hu).subtype_mk _, x, hx0, fun t => ?_, hxT⟩
    simpa using hx t
  · intro h x₀ x₁
    obtain ⟨r, hr, x, hx0, hx, hxT⟩ := h x₀ x₁
    refine ⟨fun t => gL (r t), gL.continuous.comp hr, x, hx0, fun t => ?_, hxT⟩
    have : B (gL (r t)) = (r t : E) := hBg (r t)
    rw [this]
    simpa using hx t

/-- The Kalman subspace of `(A, B)` is that of `A` and the inclusion of the range of `B`. -/
private theorem kalmanSubspace_range (A : E →L[ℝ] E) (B : U →L[ℝ] E) :
    kalmanSubspace A B = kalmanSubspace A (LinearMap.range (B : U →ₗ[ℝ] E)).subtypeL := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨i, hi, u, rfl⟩
    exact ⟨i, hi, ⟨B u, LinearMap.mem_range_self _ _⟩, rfl⟩
  · apply Submodule.span_mono
    rintro x ⟨i, hi, ⟨y, u, rfl⟩, rfl⟩
    exact ⟨i, hi, u, rfl⟩

/-- `(-A)^i ((-B) u) = A^i (B ((-1)^(i+1) • u))`. -/
private theorem neg_pow_apply_neg (A : E →L[ℝ] E) (B : U →L[ℝ] E) (i : ℕ) (u : U) :
    ((-A) ^ i) ((-B) u) = (A ^ i) (B (((-1 : ℝ) ^ (i + 1)) • u)) := by
  have key : ∀ i : ℕ, (-A) ^ i = ((-1 : ℝ) ^ i) • A ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, pow_succ, smul_mul_assoc, mul_neg, mul_neg_one, neg_smul,
        smul_neg]
  rw [key, smul_apply, map_smul, map_smul]
  simp [pow_succ]

/-- Reversing time does not change the Kalman subspace: `(-A, -B)` and `(A, B)` have the same
one. -/
private theorem kalmanSubspace_neg (A : E →L[ℝ] E) (B : U →L[ℝ] E) :
    kalmanSubspace (-A) (-B) = kalmanSubspace A B := by
  have hle : ∀ (A : E →L[ℝ] E) (B : U →L[ℝ] E), kalmanSubspace (-A) (-B) ≤ kalmanSubspace A B := by
    intro A B
    apply Submodule.span_mono
    rintro x ⟨i, hi, u, rfl⟩
    exact ⟨i, hi, _, neg_pow_apply_neg A B i u⟩
  exact le_antisymm (hle A B) (by simpa using hle (-A) (-B))

/-- **Kalman rank condition** (Coron, *Control and Nonlinearity*, AMS 2007, Theorem 1.16, which
Coron attributes to Kalman, Ho and Narendra 1963, Theorem 10; Sontag, *Mathematical Control
Theory*, 2nd ed., Theorem 3). Let `E` be a finite-dimensional and `U` any real inner product
space. For `T ≠ 0`, the system `ẋ = A x + B u` is controllable on `[0, T]` if and only if
`Span {A^i B u : u ∈ U, 0 ≤ i < dim E}` is the whole state space. In particular controllability
does not depend on `T ≠ 0`. Coron's and Sontag's theorem (`T > 0`, `U = ℝ^m`) is the special
case; `U` reduces to the finite-dimensional range of `B`, and `T < 0` to `-T` by reversing time.
`T = 0` is excluded: then a system with nonzero state space is never controllable. -/
theorem isControllableOn_iff_kalman [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (B : U →L[ℝ] E)
    {T : ℝ} (hT : T ≠ 0) :
    IsControllableOn A B T ↔ kalmanSubspace A B = ⊤ := by
  wlog hT' : 0 < T generalizing A B T
  · have hneg : 0 < -T := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hT') hT)
    rw [isControllableOn_neg_iff, ← kalmanSubspace_neg]
    exact this (A := -A) (B := -B) (T := -T) (hT := neg_ne_zero.2 hT) (hT' := hneg)
  rw [isControllableOn_iff_range, kalmanSubspace_range]
  generalize (LinearMap.range (B : U →ₗ[ℝ] E)).subtypeL = C
  refine (isControllableOn_iff_bijective_gramian A C hT).trans
    (Iff.trans ?_ (kalmanSubspace_eq_top_iff A C).symm)
  constructor
  · intro hbij η hpow
    have hB : ∀ s : ℝ, ContinuousLinearMap.adjoint C
        (ContinuousLinearMap.adjoint (NormedSpace.exp (s • A)) η) = 0 := by
      intro s
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        inner_zero_left]
      exact inner_exp_eq_zero_of_forall_pow hpow s v
    apply hbij.1
    rw [map_zero, gramian, ContinuousLinearMap.intervalIntegral_apply
      ((continuous_gramian_integrand A C).intervalIntegrable 0 T)]
    simp [hB]
  · intro h
    refine ⟨?_, (LinearMap.injective_iff_surjective
      (f := (gramian A C T : E →ₗ[ℝ] E))).1 ?_⟩ <;>
    · rw [injective_iff_map_eq_zero]
      intro η hη
      have h0 := inner_exp_pow_eq_zero hT (inner_exp_eq_zero_of_gramian hT hη)
      exact h η fun k v => by simpa using h0 k 0 ⟨le_rfl, hT'.le⟩ v

end MathlibExt.Analysis.Control
