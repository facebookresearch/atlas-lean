/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.FurstenbergKesten
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Separation.Hausdorff

/-! # Checks for the Furstenberg–Kesten theorem

On the one-point space `Fin 1` with the Dirac measure and `T = id` (which is ergodic), for a
constant `1 × 1` random matrix:

* `X = !![2]`: the orbit product is `!![2 ^ n]` and the growth rate is `γ = log 2` a.s.;
* `X = !![0]`: the orbit product is `0` for `n ≥ 1`, so `γ = -∞` a.s.

On the two-point space `Fin 2` with the mixture measure `μ = (1/2)(dirac 0 + dirac 1)` and
`T = id` (measure-preserving), for the non-constant `1 × 1` random matrix `X 0 = !![2]`,
`X 1 = !![3]`: the growth rate is `γ = log 2` at `0` and `γ = log 3` at `1` a.s., hence not
almost everywhere constant (so `T` is not ergodic).

On the same space with `T` the ergodic swap of the two atoms and the noncommuting factors
`X 0 = !![1, 0; 0, 0]`, `X 1 = !![0, 1; 0, 0]` (so `X 1 * X 0 = 0` but `X 0 * X 1 = X 1`), the
orbit product from `0` vanishes from step two on, so `γ = -∞` at both atoms; this checks the
multiplication order of `orbitProduct`. -/

open Filter Topology MeasureTheory
open WantedExt.Biology.Ecology.FurstenbergKestenWanted

namespace MathlibExtTest.Dynamics.Ergodic.FurstenbergKesten

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- The identity on a one-point space is ergodic. -/
private theorem ergodic_id_dirac : Ergodic (id : Fin 1 → Fin 1) (Measure.dirac 0) :=
  Ergodic.of_preimage_eq (MeasurePreserving.id _) fun _s _hs _ =>
    Filter.EventuallyConst.of_subsingleton_left

/-- The `ℓ∞` operator nnnorm of a `1 × 1` matrix is the nnnorm of its entry. -/
private theorem nnNorm_singleton (x : ℝ) : ‖!![x]‖₊ = ‖x‖₊ := by
  rw [Matrix.linfty_opNNNorm_def]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [huniv, Finset.sup_singleton, Finset.sum_singleton]
  congr 1

/-- For constant `X = !![2]`, the orbit product is `!![2 ^ n]`. -/
private theorem orbitProduct_const_two (ω : Fin 1) (n : ℕ) :
    orbitProduct id (fun _ => !![2]) n ω = !![((2 ^ n : ℝ))] := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
    simp only [pow_zero]
    ext i j
    fin_cases i; fin_cases j
    simp
  | succ n ih =>
    change (fun _ : Fin 1 => !![2]) ((id : Fin 1 → Fin 1)^[n] ω) *
        orbitProduct id (fun _ => !![2]) n ω = _
    rw [Function.iterate_id, id, ih]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, pow_succ']

/-- For constant `X = !![2]`, the scaled log-norms tend to `log 2` at every point. -/
private theorem tendsto_const_two (ω : Fin 1) :
    Tendsto (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct id (fun _ => !![2]) n ω)) atTop (𝓝 ((Real.log 2 : ℝ) : EReal)) := by
  have heq : (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        logNormProduct id (fun _ => !![2]) n ω)) =ᶠ[atTop]
      (fun _ : ℕ => ((Real.log 2 : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have horb : orbitProduct id (fun _ => !![2]) n ω = !![((2 ^ n : ℝ))] :=
      orbitProduct_const_two ω n
    have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
    have hcoe : ((‖((2 ^ n : ℝ))‖₊ : NNReal) : ℝ) = (2 ^ n : ℝ) := by
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hne : ‖((2 ^ n : ℝ))‖₊ ≠ 0 := by
      intro hz
      have hzR : ((‖((2 ^ n : ℝ))‖₊ : NNReal) : ℝ) = 0 := by exact_mod_cast hz
      rw [hcoe] at hzR
      have h2n : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
      linarith
    have hlog :
        logNormProduct id (fun _ => !![2]) n ω = ((((n : ℝ) * Real.log 2 : ℝ)) : EReal) := by
      unfold logNormProduct
      rw [horb, nnNorm_singleton, ENNReal.log_of_nnreal hne, hcoe, Real.log_pow]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have e1 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log 2) = Real.log 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    rw [hlog, ← EReal.coe_mul, e1]
  exact tendsto_const_nhds.congr' heq.symm

/-- For constant `X = !![2]`, the Furstenberg–Kesten limit is `log 2` almost surely. -/
private theorem gamma_two_eq (γ : Fin 1 → EReal)
    (hγ : ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω < ⊤ ∧ Tendsto
      (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct id (fun _ => !![2]) n ω))
      atTop (𝓝 (γ ω))) :
    ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = ((Real.log 2 : ℝ) : EReal) := by
  filter_upwards [hγ] with ω ⟨_, hω⟩
  exact tendsto_nhds_unique hω (tendsto_const_two ω)

/-- Constant `X = !![2]`: the growth rate is `log 2` a.s., and it is a.s. constant. -/
example : ∃ γ : Fin 1 → EReal,
    (∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = ((Real.log 2 : ℝ) : EReal)) ∧
    ∃ c : EReal, ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = c := by
  obtain ⟨γ, hconv, herg⟩ := furstenberg_kesten (Measure.dirac (0 : Fin 1)) id
    (MeasurePreserving.id _) (fun _ => !![2]) (fun i j => measurable_const)
    (integrable_const _)
  exact ⟨γ, gamma_two_eq γ hconv, herg ergodic_id_dirac⟩

/-- For constant `X = !![0]`, the orbit product vanishes after the first step. -/
private theorem orbitProduct_const_zero_succ (ω : Fin 1) (n : ℕ) :
    orbitProduct id (fun _ => !![0]) (n + 1) ω = 0 := by
  change (!![0] : Matrix (Fin 1) (Fin 1) ℝ) * orbitProduct id (fun _ => !![0]) n ω = 0
  have h0 : (!![0] : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [h0, zero_mul]

/-- For constant `X = !![0]`, the scaled log-norms tend to `-∞` at every point. -/
private theorem tendsto_const_zero (ω : Fin 1) :
    Tendsto (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct id (fun _ => !![0]) n ω)) atTop (𝓝 (⊥ : EReal)) := by
  have heq : (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        logNormProduct id (fun _ => !![0]) n ω)) =ᶠ[atTop] (fun _ : ℕ => (⊥ : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have horb : orbitProduct id (fun _ => !![0]) (m + 1) ω = 0 :=
      orbitProduct_const_zero_succ ω m
    have hlog : logNormProduct id (fun _ => !![0]) (m + 1) ω = ⊥ := by
      unfold logNormProduct
      rw [horb]
      have hnn : ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)‖₊ = 0 := nnNorm_zero
      rw [hnn, ENNReal.coe_zero, ENNReal.log_zero]
    rw [hlog]
    have hnpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have hcpos : (0 : EReal) < (((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ)) : EReal) := by
      rw [← EReal.coe_zero]
      exact_mod_cast hnpos
    exact EReal.mul_bot_of_pos hcpos
  exact tendsto_const_nhds.congr' heq.symm

/-- For constant `X = !![0]`, the Furstenberg–Kesten limit is `-∞` almost surely. -/
private theorem gamma_zero_eq (γ : Fin 1 → EReal)
    (hγ : ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω < ⊤ ∧ Tendsto
      (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct id (fun _ => !![0]) n ω))
      atTop (𝓝 (γ ω))) :
    ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = ⊥ := by
  filter_upwards [hγ] with ω ⟨_, hω⟩
  exact tendsto_nhds_unique hω (tendsto_const_zero ω)

/-- Constant `X = !![0]`: the growth rate is `-∞` a.s., and it is a.s. constant. -/
example : ∃ γ : Fin 1 → EReal, (∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = ⊥) ∧
    ∃ c : EReal, ∀ᵐ ω ∂(Measure.dirac (0 : Fin 1)), γ ω = c := by
  obtain ⟨γ, hconv, herg⟩ := furstenberg_kesten (Measure.dirac (0 : Fin 1)) id
    (MeasurePreserving.id _) (fun _ => !![0]) (fun i j => measurable_const)
    (integrable_const _)
  exact ⟨γ, gamma_zero_eq γ hconv, herg ergodic_id_dirac⟩

/-- The two-point mixture measure: each point has mass `1/2`. -/
private noncomputable def muTwo : Measure (Fin 2) :=
  (1/2 : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

/-- `muTwo` is a probability measure. -/
private instance : IsProbabilityMeasure muTwo := by
  constructor
  unfold muTwo
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, div_eq_mul_inv, one_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Almost-everywhere on `muTwo` means at both points. -/
private theorem ae_muTwo_iff {p : Fin 2 → Prop} (hp : MeasurableSet {ω | p ω}) :
    (∀ᵐ ω ∂muTwo, p ω) ↔ p 0 ∧ p 1 := by
  have h12 : (1/2 : ENNReal) ≠ 0 := by simp
  unfold muTwo
  rw [Measure.ae_ennreal_smul_measure_iff h12, ae_add_measure_iff,
    ae_dirac_iff hp, ae_dirac_iff hp]

/-- A non-constant `1 × 1` random matrix on `Fin 2`: `!![2]` at `0`, `!![3]` at `1`. -/
private def XTwo : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![2], !![3]]

/-- `XTwo` at `0` is `!![2]`. -/
private theorem XTwo_zero : XTwo 0 = !![2] := by simp [XTwo]

/-- `XTwo` at `1` is `!![3]`. -/
private theorem XTwo_one : XTwo 1 = !![3] := by simp [XTwo]

/-- At `0`, the orbit product is `!![2 ^ n]`. -/
private theorem orbitProduct_XTwo_zero (n : ℕ) :
    orbitProduct id XTwo n 0 = !![((2 ^ n : ℝ))] := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
    simp only [pow_zero]
    ext i j
    fin_cases i; fin_cases j
    simp
  | succ n ih =>
    change XTwo ((id : Fin 2 → Fin 2)^[n] 0) * orbitProduct id XTwo n 0 = _
    rw [Function.iterate_id, id, XTwo_zero, ih]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, pow_succ']

/-- At `1`, the orbit product is `!![3 ^ n]`. -/
private theorem orbitProduct_XTwo_one (n : ℕ) :
    orbitProduct id XTwo n 1 = !![((3 ^ n : ℝ))] := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
    simp only [pow_zero]
    ext i j
    fin_cases i; fin_cases j
    simp
  | succ n ih =>
    change XTwo ((id : Fin 2 → Fin 2)^[n] 1) * orbitProduct id XTwo n 1 = _
    rw [Function.iterate_id, id, XTwo_one, ih]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, pow_succ']

/-- At `0`, the scaled log-norms tend to `log 2`. -/
private theorem tendsto_XTwo_zero :
    Tendsto (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct id XTwo n 0)) atTop (𝓝 ((Real.log 2 : ℝ) : EReal)) := by
  have heq : (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        logNormProduct id XTwo n 0)) =ᶠ[atTop]
      (fun _ : ℕ => ((Real.log 2 : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have horb : orbitProduct id XTwo n 0 = !![((2 ^ n : ℝ))] :=
      orbitProduct_XTwo_zero n
    have hpos : (0 : ℝ) ≤ (2 ^ n : ℝ) := by positivity
    have hcoe : ((‖((2 ^ n : ℝ))‖₊ : NNReal) : ℝ) = (2 ^ n : ℝ) := by
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hne : ‖((2 ^ n : ℝ))‖₊ ≠ 0 := by
      intro hz
      have hzR : ((‖((2 ^ n : ℝ))‖₊ : NNReal) : ℝ) = 0 := by exact_mod_cast hz
      rw [hcoe] at hzR
      have h2n : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
      linarith
    have hlog : logNormProduct id XTwo n 0 = ((((n : ℝ) * Real.log 2 : ℝ)) : EReal) := by
      unfold logNormProduct
      rw [horb, nnNorm_singleton, ENNReal.log_of_nnreal hne, hcoe, Real.log_pow]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have e1 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log 2) = Real.log 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    rw [hlog, ← EReal.coe_mul, e1]
  exact tendsto_const_nhds.congr' heq.symm

/-- At `1`, the scaled log-norms tend to `log 3`. -/
private theorem tendsto_XTwo_one :
    Tendsto (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct id XTwo n 1)) atTop (𝓝 ((Real.log 3 : ℝ) : EReal)) := by
  have heq : (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) *
        logNormProduct id XTwo n 1)) =ᶠ[atTop]
      (fun _ : ℕ => ((Real.log 3 : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have horb : orbitProduct id XTwo n 1 = !![((3 ^ n : ℝ))] :=
      orbitProduct_XTwo_one n
    have hpos : (0 : ℝ) ≤ (3 ^ n : ℝ) := by positivity
    have hcoe : ((‖((3 ^ n : ℝ))‖₊ : NNReal) : ℝ) = (3 ^ n : ℝ) := by
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hpos]
    have hne : ‖((3 ^ n : ℝ))‖₊ ≠ 0 := by
      intro hz
      have hzR : ((‖((3 ^ n : ℝ))‖₊ : NNReal) : ℝ) = 0 := by exact_mod_cast hz
      rw [hcoe] at hzR
      have h3n : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
      linarith
    have hlog : logNormProduct id XTwo n 1 = ((((n : ℝ) * Real.log 3 : ℝ)) : EReal) := by
      unfold logNormProduct
      rw [horb, nnNorm_singleton, ENNReal.log_of_nnreal hne, hcoe, Real.log_pow]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have e1 : (n : ℝ)⁻¹ * ((n : ℝ) * Real.log 3) = Real.log 3 := by
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    rw [hlog, ← EReal.coe_mul, e1]
  exact tendsto_const_nhds.congr' heq.symm

/-- The target growth rates on the two-point space: `log 2` at `0`, `log 3` at `1`. -/
private noncomputable def fTwo : Fin 2 → EReal :=
  ![((Real.log 2 : ℝ) : EReal), ((Real.log 3 : ℝ) : EReal)]

/-- `fTwo` at `0` is `log 2`. -/
private theorem fTwo_zero : fTwo 0 = ((Real.log 2 : ℝ) : EReal) := by simp [fTwo]

/-- `fTwo` at `1` is `log 3`. -/
private theorem fTwo_one : fTwo 1 = ((Real.log 3 : ℝ) : EReal) := by simp [fTwo]

/-- The Furstenberg–Kesten limit on the two-point space is `log 2` at `0` and `log 3`
at `1`. -/
private theorem gamma_XTwo_eq (γ : Fin 2 → EReal)
    (hγ : ∀ᵐ ω ∂muTwo, γ ω < ⊤ ∧ Tendsto
      (fun n : ℕ => ((((n : ℝ)⁻¹ : ℝ) : EReal) * logNormProduct id XTwo n ω))
      atTop (𝓝 (γ ω))) :
    ∀ᵐ ω ∂muTwo, γ ω = fTwo ω := by
  rw [ae_muTwo_iff MeasurableSet.of_discrete]
  obtain ⟨h0, h1⟩ := (ae_muTwo_iff MeasurableSet.of_discrete).mp hγ
  constructor
  · obtain ⟨_, h0conv⟩ := h0
    rw [fTwo_zero]
    exact tendsto_nhds_unique h0conv tendsto_XTwo_zero
  · obtain ⟨_, h1conv⟩ := h1
    rw [fTwo_one]
    exact tendsto_nhds_unique h1conv tendsto_XTwo_one

/-- `log 2 ≠ log 3` as reals. -/
private theorem log_two_ne_log_three : Real.log 2 ≠ Real.log 3 := by
  have h : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  exact ne_of_lt h

/-- A limit taking the values `log 2` and `log 3` is not almost everywhere constant. -/
private theorem gamma_XTwo_not_const (γ : Fin 2 → EReal)
    (hγ : ∀ᵐ ω ∂muTwo, γ ω = fTwo ω) : ¬ ∃ c, ∀ᵐ ω ∂muTwo, γ ω = c := by
  rintro ⟨c, hc⟩
  have hfc : ∀ᵐ ω ∂muTwo, fTwo ω = c := by
    filter_upwards [hγ, hc] with ω h1 h2
    exact h1.symm.trans h2
  rw [ae_muTwo_iff MeasurableSet.of_discrete] at hfc
  obtain ⟨h0, h1⟩ := hfc
  rw [fTwo_zero] at h0
  rw [fTwo_one] at h1
  have heq : (Real.log 2 : ℝ) = Real.log 3 := EReal.coe_eq_coe_iff.mp (h0.trans h1.symm)
  exact log_two_ne_log_three heq

/-- On the two-point space with `T = id` and non-constant `X`, the growth rate is `log 2`
at `0` and `log 3` at `1` a.s., hence not a.s. constant; `T` is not ergodic. -/
example : ∃ γ : Fin 2 → EReal, (∀ᵐ ω ∂muTwo, γ ω = fTwo ω) ∧
    (¬ ∃ c : EReal, ∀ᵐ ω ∂muTwo, γ ω = c) ∧ ¬ Ergodic id muTwo := by
  obtain ⟨γ, hconv, herg⟩ := furstenberg_kesten muTwo id
    (MeasurePreserving.id _) XTwo (fun i j => measurable_of_countable _)
    (Integrable.of_finite)
  have hval := gamma_XTwo_eq γ hconv
  have hnc := gamma_XTwo_not_const γ hval
  exact ⟨γ, hval, hnc, mt herg hnc⟩

/-- The cyclic permutation of two atoms of equal mass. -/
private def flipState : Fin 2 → Fin 2 := ![1, 0]

/-- Swapping the two atoms is ergodic for `muTwo`. -/
private theorem ergodic_flipState : Ergodic flipState muTwo := by
  have hm : Measurable flipState := measurable_of_countable _
  apply Ergodic.of_preimage_eq (⟨hm, ?_⟩ : MeasurePreserving flipState muTwo muTwo)
  · intro s _ hs
    have h10 : (1 : Fin 2) ∈ s ↔ (0 : Fin 2) ∈ s := Set.ext_iff.mp hs 0
    rw [eventuallyEmptyOrUniv_iff]
    by_cases h0 : (0 : Fin 2) ∈ s
    · left
      apply Filter.Eventually.of_forall
      intro i
      fin_cases i
      · exact h0
      · exact h10.mpr h0
    · right
      apply Filter.Eventually.of_forall
      intro i
      fin_cases i
      · exact h0
      · exact fun h1 => h0 (h10.mp h1)
  · unfold muTwo
    rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
      Measure.map_dirac' hm, Measure.map_dirac' hm]
    exact congrArg ((1 / 2 : ENNReal) • ·) (add_comm (Measure.dirac (1 : Fin 2)) (Measure.dirac 0))

/-- The product of the two nonzero factors depends on their order: `B A = 0`, but `A B = B`. -/
private def factors : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 0; 0, 0], !![0, 1; 0, 0]]

/-- The two-step orbit products of `factors`: `0` from the first atom, `!![0, 1; 0, 0]` from the
second. -/
private theorem two_steps : orbitProduct flipState factors 2 0 = 0 ∧
    orbitProduct flipState factors 2 1 = !![(0 : ℝ), 1; 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [orbitProduct, flipState, factors, Matrix.mul_apply, Fin.sum_univ_two]

/-- From the first atom, every orbit product of length at least two vanishes. -/
private theorem zero_tail (k : ℕ) : orbitProduct flipState factors (k + 2) 0 = 0 := by
  induction k with
  | zero => exact two_steps.1
  | succ k ih =>
    change factors (flipState^[k + 2] 0) * orbitProduct flipState factors (k + 2) 0 = 0
    rw [ih, mul_zero]

/-- On the two-cycle, the noncommuting factors give different two-step products. The zero
product at the first atom forces growth rate `-∞` there; ergodicity gives the same rate at the
other atom. -/
example : ∃ γ : Fin 2 → EReal,
    (∀ᵐ ω ∂muTwo, Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct flipState factors n ω) atTop (𝓝 (γ ω))) ∧ γ 0 = ⊥ ∧ γ 1 = ⊥ := by
  obtain ⟨γ, hconv, herg⟩ := furstenberg_kesten muTwo flipState
    ergodic_flipState.toMeasurePreserving factors (fun _ _ => measurable_of_countable _)
    Integrable.of_finite
  have hlimit : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) *
      logNormProduct flipState factors n 0) atTop (𝓝 ⊥) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hpos : (0 : EReal) < ((((k + 2 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := by
      rw [← EReal.coe_zero]
      exact_mod_cast (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹)
    simp only [logNormProduct, zero_tail, nnNorm_zero, ENNReal.coe_zero, ENNReal.log_zero]
    exact (EReal.mul_bot_of_pos hpos).symm
  have h0 := ((ae_muTwo_iff MeasurableSet.of_discrete).mp hconv).1.2
  have hv : γ 0 = ⊥ := tendsto_nhds_unique h0 hlimit
  obtain ⟨c, hc⟩ := herg ergodic_flipState
  obtain ⟨hc0, hc1⟩ := (ae_muTwo_iff MeasurableSet.of_discrete).mp hc
  exact ⟨γ, hconv.mono (fun _ h => h.2), hv, hc1.trans (hc0.symm.trans hv)⟩

end MathlibExtTest.Dynamics.Ergodic.FurstenbergKesten
