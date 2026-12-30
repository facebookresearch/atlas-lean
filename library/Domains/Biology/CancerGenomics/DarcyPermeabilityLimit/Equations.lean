/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.Dual
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Passing the weak equations to a common subsequence

First pass the equations for a single smooth spatial test. Elliptic equalities then extend
simultaneously by density. The evolution identities include the initial data, and the
boundary integrals tend to zero before changing the nutrient test exponent.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Idx" => Fin 3 → ℕ
local notation "J" => Option (Fin 3)
local notation "Form" => J → Field3

variable {Ω : Set X} {T : ℝ} {w v : ℕ → Field3} {u z : Field3} {u₀ ζ : X → ℝ}
  {As Bs : ℕ → Form} {A B : Form} {μ : Measure ℝ} {ν : Measure X}

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "σ" => volume.restrict Ω
local notation "Q" => Measure.prod τ σ

/-- Convergence against bounded cylinder tests implies the stated convergence against smooth
compactly supported tests for the tumour model. -/
public theorem FieldLimit.against (h : FieldLimit τ σ w u) : TendstoAgainstTest Ω T w u := by
  intro ψ hψ
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h.pair (Function.uncurry ψ) (hψ.1.continuous.memLp_top_of_hasCompactSupport hψ.2.1 _)

/-- The identically zero sequence converges to zero against bounded product tests. -/
public theorem fieldLimit_zero (μ : Measure ℝ) (ν : Measure X) :
    FieldLimit μ ν (fun _ => 0) 0 :=
  ⟨measurable_zero, fun _ => MemLp.zero, MemLp.zero, fun _ _ => tendsto_const_nhds⟩

private theorem time_integral [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : FieldLimit μ ν w u) {θ : ℝ → ℝ} (hθ : MemLp θ ⊤ μ) :
    Tendsto (fun n => ∫ t, θ t * (∫ x, w n t x ∂ν) ∂μ) atTop
      (𝓝 (∫ t, θ t * (∫ x, u t x ∂ν) ∂μ)) := by
  have he {a : Field3} (ha : MemLp (Function.uncurry a) 1 (μ.prod ν)) :
      (∫ y, a y.1 y.2 * θ y.1 ∂μ.prod ν) = ∫ t, θ t * (∫ x, a t x ∂ν) ∂μ := by
    rw [integral_prod (fun y => a y.1 y.2 * θ y.1) (ha.integrable_mul (hθ.comp_fst ν))]
    simp only [integral_mul_const, mul_comm (θ _)]
  rw [← he h.limit]
  exact (h.pair _ (hθ.comp_fst ν)).congr' (Eventually.of_forall fun n => he (h.terms n))

private theorem equal_integrals [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : FieldLimit μ ν w u) (h' : FieldLimit μ ν v z)
    (he : ∀ n, ∀ᵐ t ∂μ, (∫ x, w n t x ∂ν) = ∫ x, v n t x ∂ν) :
    ∀ᵐ t ∂μ, (∫ x, u t x ∂ν) = ∫ x, z t x ∂ν := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (h.limit.integrable le_rfl).integral_prod_left (h'.limit.integrable le_rfl).integral_prod_left
  intro s hs _
  have h₁ := h.set_pair hs (memLp_top_const (1 : ℝ))
  have h₂ := h'.set_pair hs (memLp_top_const (1 : ℝ))
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun n =>
    integral_congr_ae (ae_restrict_of_ae (he n)))) h₂

/-- A vanishing spatial mean on almost every time slice passes to the field limit under
finite time and space measures. -/
public theorem FieldLimit.mean_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : FieldLimit μ ν w u) (he : ∀ n, ∀ᵐ t ∂μ, (∫ x, w n t x ∂ν) = 0) :
    ∀ᵐ t ∂μ, (∫ x, u t x ∂ν) = 0 := by
  simpa using equal_integrals h (fieldLimit_zero μ ν) (fun n => by simpa using he n)

private theorem smooth_slot (ν : Measure X) (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (j : J) : MemLp (slot ζ (fun m => mixedDeriv m ζ) j) ⊤ ν ∧
      Measurable (slot ζ (fun m => mixedDeriv m ζ) j) := by
  cases j with
  | none => exact ⟨hζ.continuous.memLp_top_of_hasCompactSupport hc ν, hζ.continuous.measurable⟩
  | some i =>
    have hd : Continuous (partialDeriv i ζ) :=
      (hζ.continuous_fderiv (by simp)).clm_apply continuous_const
    simp only [slot, Option.elim_some, mixedDeriv_single]
    exact ⟨hd.memLp_top_of_hasCompactSupport (hc.fderiv_apply ℝ _) ν, hd.measurable⟩

private theorem test_form [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha : ∀ j, FieldLimit μ ν (fun n => As n j) (A j))
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) :
    FieldLimit μ ν
      (fun n t x => ∑ j, As n j t x * slot ζ (fun m => mixedDeriv m ζ) j x)
      (fun t x => ∑ j, A j t x * slot ζ (fun m => mixedDeriv m ζ) j x) := by
  let P := fun j (_ : ℝ) => slot ζ (fun m => mixedDeriv m ζ) j
  have H := FieldLimit.sum (f := fun j n => As n j * P j) (g := fun j => A j * P j)
    Finset.univ (fun j _ => (ha j).mul_fixed (a := P j)
      ((smooth_slot ν hζ hc j).2.comp measurable_snd) ((smooth_slot ν hζ hc j).1.comp_snd μ))
  have he (Z : Form) : (∑ j, Z j * P j) = fun t x => ∑ j, Z j t x * P j t x := by
    ext t x
    simp only [Finset.sum_apply, Pi.mul_apply]
  simp_rw [he] at H
  exact H

/-- Suppose all four coefficients of each of two forms converge against bounded tests on
a bounded three-dimensional `C³` domain over `(0,T)`, with spatially square-integrable limit
slices almost everywhere. Suppose each approximating pair agrees at almost every time
simultaneously on all `H¹` tests. The limits then agree at almost every time simultaneously
on all such tests. -/
public theorem pass_elliptic (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, FieldLimit τ σ (fun n => As n j) (A j))
    (hb : ∀ j, FieldLimit τ σ (fun n => Bs n j) (B j))
    (hA : ∀ᵐ t ∂τ, ∀ j, MemLp (A j t) 2 σ)
    (hB : ∀ᵐ t ∂τ, ∀ j, MemLp (B j t) 2 σ)
    (he : ∀ n, ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (D : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ D →
      formValue Ω (As n) t ζ D = formValue Ω (Bs n) t ζ D) :
    ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (D : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ D →
      formValue Ω A t ζ D = formValue Ω B t ζ D := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  refine extend_forms hΩ hA hB (fun φ hd hc => ?_)
  exact equal_integrals (test_form ha hd hc) (test_form hb hd hc) (fun n =>
    (he n).mono fun _ ht => ht φ _ (smooth_witness Ω 2 hd hc))

/-! ### The two evolution equations -/

variable {θ : ℝ → ℝ} {D : Idx → X → ℝ} {ℓ s C : ℝ≥0∞}
  {d : ℕ → ℝ → (X → ℝ) → ℝ} {L : ℝ → (X → ℝ) → ℝ}

private theorem time_pair (hΩ : IsBoundedC3Domain Ω) (h : FieldLimit τ σ w u)
    (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hu : MemLp (Function.uncurry u) 2 Q) (hθ : MemLp θ ⊤ τ) (hζ : MemLp ζ 2 σ) :
    Tendsto (fun n => ∫ t, θ t * (∫ x in Ω, w n t x * ζ x) ∂τ) atTop
      (𝓝 (∫ t, θ t * (∫ x in Ω, u t x * ζ x) ∂τ)) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let ψ := fun y : ℝ × X => θ y.1 * ζ y.2
  have hψ : MemLp ψ 2 Q := (hθ.comp_fst σ).mul (hζ.comp_snd τ)
  have he {a : Field3} (ha : MemLp (Function.uncurry a) 2 Q) :
      (∫ y, a y.1 y.2 * ψ y ∂Q) = ∫ t, θ t * (∫ x in Ω, a t x * ζ x) ∂τ := by
    rw [integral_prod (fun y => a y.1 y.2 * ψ y) (ha.integrable_mul hψ)]
    simp only [ψ, mul_left_comm (a _ _) (θ _), integral_const_mul]
  rw [← he hu]
  exact (h.pair_two hC hb hu hψ).congr' (Eventually.of_forall fun n =>
    he (a := w n) ((hb n).trans_lt (lt_top_iff_ne_top.mpr hC)))

/-- For a sequence converging against bounded cylinder tests on a bounded three-dimensional
`C³` domain, with a uniform cylinder `L²` bound and a square-integrable limit, the integrated
weak derivative pairings converge for every fixed test with a first-order witness at the
original exponent `ℓ ≥ 2`. The weak time identities have the same initial datum. The limit
has both exponents two, and the smooth compact time test is supported below `T`. -/
public theorem time_pair_limit (hΩ : IsBoundedC3Domain Ω) (h : FieldLimit τ σ w u)
    (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hu : MemLp (Function.uncurry u) 2 Q) (hl : 2 ≤ ℓ)
    (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (hL : IsWeakTimeDerivDual 2 2 Ω T u u₀ L) (hζ : IsSobolevWitness 1 ℓ Ω ζ D)
    (hd : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Iio T) :
    Tendsto (fun n => ∫ t, θ t * d n t ζ ∂τ) atTop (𝓝 (∫ t, θ t * L t ζ ∂τ)) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have h₂ : IsSobolevWitness 1 2 Ω ζ D :=
    ⟨hζ.1.mono_exponent hl, fun m hm => ⟨(hζ.2 m hm).1.mono_exponent hl, (hζ.2 m hm).2⟩⟩
  have ht := time_pair hΩ h hC hb hu
    ((hd.continuous_deriv (by simp)).memLp_top_of_hasCompactSupport hc.deriv _) h₂.1
  rw [← hL.2.2.2.2.2.2 ζ D h₂ θ hd hc hs]
  exact (ht.neg.sub_const _).congr' (Eventually.of_forall fun n =>
    (hw n).2.2.2.2.2.2 ζ D hζ θ hd hc hs)

private theorem evolution_integral (hΩ : IsBoundedC3Domain Ω)
    (ha : ∀ j, FieldLimit τ σ (fun n => As n j) (A j))
    (hg : FieldLimit τ (surfaceMeasure Ω) v 0)
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (hθ : MemLp θ ⊤ τ)
    (he : ∀ n, ∀ᵐ t ∂τ, d n t ζ = formValue Ω (As n) t ζ (fun m => mixedDeriv m ζ) +
      ∫ x, v n t x * ζ x ∂surfaceMeasure Ω) :
    Tendsto (fun n => ∫ t, θ t * d n t ζ ∂τ) atTop
      (𝓝 (∫ t, θ t * formValue Ω A t ζ (fun m => mixedDeriv m ζ) ∂τ)) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have := finite_surfaceMeasure hΩ
  have hf := test_form ha hζ hc
  have hb := hg.mul_fixed (a := fun _ => ζ) (hζ.continuous.measurable.comp measurable_snd)
    ((hζ.continuous.memLp_top_of_hasCompactSupport hc (surfaceMeasure Ω)).comp_snd τ)
  have ht := (time_integral hf hθ).add (time_integral hb hθ)
  simp only [zero_mul, Pi.zero_apply, integral_zero, mul_zero, add_zero] at ht
  have hi {ν : Measure X} [IsFiniteMeasure ν] {a : Field3}
      (hm : MemLp (Function.uncurry a) 1 (Measure.prod τ ν)) :
      Integrable (fun t => θ t * ∫ x, a t x ∂ν) τ :=
    hθ.integrable_mul (memLp_one_iff_integrable.mpr (hm.integrable le_rfl).integral_prod_left)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  refine (integral_add (hi (hf.terms n)) (hi (hb.terms n))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [he n] with t ht'
  simp only [ht', mul_add, formValue, Pi.mul_apply]

/-- Pass the evolution equation to a zero boundary term on a bounded three-dimensional
`C³` domain. Assume convergence against bounded tests of the fields, the four form
coefficients and the boundary flux (to zero), with a uniform cylinder `L²` bound on the
fields and square-integrable limit field and coefficients. If the original time derivatives
have a common initial datum and, for each smooth compactly supported ambient test, satisfy
the form identity with boundary flux at almost every time, the limiting form represents
the weak time derivative in `L²` of the dual of `H¹`. -/
public theorem pass_evolution (hΩ : IsBoundedC3Domain Ω) (h : FieldLimit τ σ w u)
    (hC : C ≠ ⊤) (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hu : MemLp (Function.uncurry u) 2 Q) (hw : ∀ n, IsWeakTimeDerivDual ℓ s Ω T (w n) u₀ (d n))
    (ha : ∀ j, FieldLimit τ σ (fun n => As n j) (A j))
    (hA : ∀ j, MemLp (Function.uncurry (A j)) 2 Q) (hg : FieldLimit τ (surfaceMeasure Ω) v 0)
    (he : ∀ ζ : X → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → ∀ n, ∀ᵐ t ∂τ,
      d n t ζ = formValue Ω (As n) t ζ (fun m => mixedDeriv m ζ) +
        ∫ x, v n t x * ζ x ∂surfaceMeasure Ω) :
    IsWeakTimeDerivDual 2 2 Ω T u u₀ (dualAction Ω A) := by
  refine time_derivative_of_smooth hΩ hu (hw 0).1 hA ?_
  intro φ hφ hc θ hd hk hs
  have hleft := time_pair hΩ h hC hb hu
    ((hd.continuous_deriv (by simp)).memLp_top_of_hasCompactSupport hk.deriv _)
    (hφ.continuous.memLp_of_hasCompactSupport hc)
  have hright := evolution_integral hΩ ha hg hφ hc
    (hd.continuous.memLp_top_of_hasCompactSupport hk _) (he φ hφ hc)
  refine tendsto_nhds_unique ((hleft.neg.sub_const _).congr' ?_) hright
  exact Eventually.of_forall fun n => (hw n).2.2.2.2.2.2 φ _ (smooth_witness Ω ℓ hφ hc) θ hd hk hs

/-! ### Small parameters in the energy estimate -/

variable {M : Model 3} {χ : ℝ}

/-- A sequence of three-dimensional regular weak solutions with fixed data, domain, time
horizon and chemotaxis coefficient, and exponents `8/5, 5, 5/4, 8/5, 8/7`. Both permeability
and exchange are in `(0,1]` and tend to zero. The common `normSum` bound `C` is finite. -/
public structure Family (M : Model 3) (χ : ℝ) (Ω : Set X) (T : ℝ) (C : ℝ≥0∞) where
  K : ℕ → ℝ
  b : ℕ → ℝ
  φ : ℕ → Field3
  μ : ℕ → Field3
  nutrient : ℕ → Field3
  p : ℕ → Field3
  velocity : ℕ → Fin 3 → Field3
  sol : ∀ n, RegularWeakSolution M (K n) χ (b n) Ω T (8 / 5) 5 (5 / 4) (8 / 5) (8 / 7)
    (φ n) (μ n) (nutrient n) (p n) (velocity n)
  hK : ∀ n, 0 < K n ∧ K n ≤ 1
  hb : ∀ n, 0 < b n ∧ b n ≤ 1
  hK0 : Tendsto K atTop (𝓝 0)
  hb0 : Tendsto b atTop (𝓝 0)
  finite : C ≠ ⊤
  bounded : ∀ n, (sol n).normSum ≤ C

namespace Family

variable (W : Family M χ Ω T C)

/-- At each index of the family, `C` bounds the phase in `L^∞(H¹)` and `L²(H³)`, the
nutrient in `L^∞(L²)` and `L²(H¹)`, the chemical potential in `L²(H¹)`, and the pressure in
`L^(8/5)(H¹)` and `L^(8/7)(H²)`. It also bounds the time derivatives in `L^(8/5)((H¹)*)`
and `L^(5/4)((W^{1,5})*)`, respectively, and `√b` times the boundary `L²` norm of the
nutrient trace. The sum of the velocity component norms in `L²(L²)` and `L^(8/7)(H¹)`
is at most `√K C`. -/
public theorem estimates (n : ℕ) :
    let S := W.sol n
    bochnerSobolevNorm 1 2 ⊤ Ω T S.Dφ ≤ C ∧
    bochnerSobolevNorm 3 2 2 Ω T S.Dφ ≤ C ∧
    eLpNorm (fun t => dualNorm 2 Ω fun ζ _ => S.φt t ζ) (8 / 5) τ ≤ C ∧
    bochnerSobolevNorm 0 2 ⊤ Ω T S.Dσ ≤ C ∧
    eLpNorm (fun t => dualNorm 5 Ω fun ζ _ => S.σt t ζ) (5 / 4) τ ≤ C ∧
    bochnerSobolevNorm 1 2 2 Ω T S.Dσ ≤ C ∧
    bochnerSobolevNorm 1 2 2 Ω T S.Dμ ≤ C ∧
    ENNReal.ofReal (Real.sqrt (W.b n)) * eLpNorm
      (fun t => eLpNorm (S.trσ t) 2 (surfaceMeasure Ω)) 2 τ ≤ C ∧
    bochnerSobolevNorm 1 2 (8 / 5) Ω T S.Dp ≤ C ∧
    bochnerSobolevNorm 2 2 (8 / 7) Ω T S.Dp ≤ C ∧
    (∑ i, eLpNorm (fun t => eLpNorm (W.velocity n i t) 2 σ) 2 τ) +
      (∑ i, bochnerSobolevNorm 1 2 (8 / 7) Ω T (S.Dv i)) ≤
        ENNReal.ofReal (Real.sqrt (W.K n)) * C := by
  have h := W.bounded n
  unfold RegularWeakSolution.normSum at h
  let a := ENNReal.ofReal (Real.sqrt (W.K n))
  have hp := Real.sqrt_pos.mpr (W.hK n).1
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have htop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [one_div, ENNReal.ofReal_inv_of_pos hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_11 =>
    have ht := le_add_self.trans h
    have hv := mul_le_mul_right ht a
    rw [← mul_assoc, ENNReal.mul_inv_cancel ha htop, one_mul] at hv
    exact le_self_add.trans (le_self_add.trans hv)
  all_goals
    refine le_trans ?_ h
    repeat' first | exact le_rfl | exact le_add_self | refine le_trans ?_ le_self_add

/-- The sum of the mixed `L²` norms of velocity components and their `L^(8/7)(H¹)`
norms tends to zero along the whole sequence. -/
public theorem velocity_limit : Tendsto (fun n =>
    ∑ i, eLpNorm (fun t => eLpNorm (W.velocity n i t) 2 σ) 2 τ +
      ∑ i, bochnerSobolevNorm 1 2 (8 / 7) Ω T ((W.sol n).Dv i)) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal W.hK0.sqrt) (.inr W.finite)
  rw [Real.sqrt_zero, ENNReal.ofReal_zero, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) ?_
  intro n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hv⟩ := W.estimates n
  exact hv

/-- On a bounded three-dimensional domain with `C³` boundary, each velocity component
is square integrable on the cylinder and tends to zero in cylinder `L²`. -/
public theorem velocity_component (hΩ : IsBoundedC3Domain Ω) (i : Fin 3) :
    (∀ n, MemLp (Function.uncurry (W.velocity n i)) 2 Q) ∧
    Tendsto (fun n => eLpNorm (Function.uncurry (W.velocity n i)) 2 Q) atTop (𝓝 0) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  have he (n) : eLpNorm (Function.uncurry (W.velocity n i)) 2 Q =
      eLpNorm (fun t => eLpNorm (W.velocity n i t) 2 σ) 2 τ := by
    have hm := ((W.sol n).v_l2 i).1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
    exact cylinder_norm_eq hm (by norm_num) (by simp)
  refine ⟨fun n => (he n).trans_lt ((W.sol n).v_l2 i).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds W.velocity_limit
      (fun _ => zero_le) (fun n => ?_)⟩
  exact ((he n).le.trans (Finset.single_le_sum (f := fun j =>
    eLpNorm (fun t => eLpNorm (W.velocity n j t) 2 σ) 2 τ) (fun _ _ => zero_le)
    (Finset.mem_univ i))).trans le_self_add

/-- With the data assumptions on a bounded three-dimensional `C³` domain, the exchange
coefficient times the difference of the nutrient supply and trace tends to zero against all
bounded tests for the product of time and normalized surface measures. -/
public theorem exchange_limit (hΩ : IsBoundedC3Domain Ω) (hM : DataAssumptions M Ω T) :
    FieldLimit τ (surfaceMeasure Ω)
      (fun n t x => W.b n * (M.σInfty t x - (W.sol n).trσ t x)) 0 := by
  have := finite_surfaceMeasure hΩ
  let ρ := Measure.prod τ (surfaceMeasure Ω)
  let V := Function.uncurry M.σInfty
  let g := fun n => Function.uncurry (W.sol n).trσ
  let F := fun n => W.b n • (V - g n)
  have hv : MemLp V 2 ρ := by
    rw [memLp_iff, cylinder_norm_eq hM.2.2.2.1.aestronglyMeasurable (by norm_num) (by simp)]
    exact hM.2.2.2.2.1
  have ht (n) : ENNReal.ofReal (Real.sqrt (W.b n)) * eLpNorm (g n) 2 ρ ≤ C := by
    obtain ⟨-, -, -, -, -, -, -, htr, -⟩ := W.estimates n
    rw [cylinder_norm_eq (W.sol n).trσ_measurable.aestronglyMeasurable (by norm_num) (by simp)]
    exact htr
  let B := fun n => ENNReal.ofReal (W.b n) * eLpNorm V 2 ρ +
    ENNReal.ofReal (Real.sqrt (W.b n)) * C
  have hb (n) : eLpNorm (F n) 2 ρ ≤ B n := by
    have hp := (W.hb n).1
    unfold F B
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hp.le]
    refine (mul_le_mul_right (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_) (mul_le_mul_right (ht n) _))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq, Real.sq_sqrt hp.le]
  have hf (n) : MemLp (F n) 2 ρ := (hb n).trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top W.finite⟩))
  have hlim : Tendsto B atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, ENNReal.ofReal_zero, zero_mul, add_zero] using
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal W.hb0) (.inr hv.eLpNorm_ne_top)).add
        (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal W.hb0.sqrt) (.inr W.finite))
  have h₂ := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) hb
  have hm : ρ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h₁ := ENNReal.Tendsto.mul_const h₂ (.inr hm)
  rw [zero_mul] at h₁
  refine fieldLimit_of_L1 (fun n => (hf n).mono_exponent (by norm_num)) MemLp.zero
    measurable_zero ?_
  change Tendsto (fun n => eLpNorm (F n - 0) 1 ρ) atTop (𝓝 0)
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
    (fun _ => zero_le) (fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (by norm_num) zero_lt_one)

end Family

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
