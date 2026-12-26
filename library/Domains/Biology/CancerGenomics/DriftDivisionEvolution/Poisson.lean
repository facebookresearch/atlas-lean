/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Strong
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Poisson averages of the scaled resolvents

The discounted operator exponential is an average of the powers of a positive contraction
at nonnegative times. Its derivative uses the bounded generator at the same index.
-/

open MeasureTheory Set Filter Topology NormedSpace

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates

noncomputable section
local notation "E" => symmetricSpace
attribute [local instance] symmetricSpace_closed

variable {G : DaughterDensity} {m σ α t : ℝ} {x : E}

private def coeff (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * ((k.factorial : ℝ)⁻¹ * a ^ k)

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

private def discounted (T : A) (r s : ℝ) : A := Real.exp (-(s * r)) • exp (s • (r • T))

private theorem discounted_zero (T : A) (r : ℝ) : discounted T r 0 = 1 := by
  simp [discounted, exp_zero]

private theorem discounted_deriv [CompleteSpace A] (T : A) (r s : ℝ) :
    HasDerivAt (discounted T r) (discounted T r s * (r • (T - 1))) s := by
  have hc := ((hasDerivAt_id' s).mul_const r).fun_neg.exp
  have hd := hasDerivAt_exp_smul_const (r • T) s
  convert! hc.fun_smul hd using 1
  simp only [discounted, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, one_mul, smul_sub,
    smul_smul, mul_neg, neg_smul]
  rw [mul_comm r (Real.exp _), sub_eq_add_neg]

private theorem discounted_comm {T S : A} (hc : Commute T S) (r q s : ℝ) :
    Commute (r • (T - 1)) (discounted S q s) := by
  have he := (hc.sub_left (Commute.one_left _)).smul_left r
  exact ((he.smul_right q).smul_right s).exp_right.smul_right _

private theorem discounted_series [CompleteSpace A] (T : A) (r s : ℝ) :
    HasSum (fun k => coeff (s * r) k • T ^ k) (discounted T r s) := by
  have he := (expSeries_hasSum_exp (𝕂 := ℝ) (s • (r • T))).const_smul (Real.exp (-(s * r)))
  refine he.congr_fun fun k => ?_
  rw [expSeries_apply_eq, smul_smul s, smul_pow]
  simp only [coeff, smul_smul]

end

/-- The discounted operator exponential at real time `t` and rate `r = α + n`.
For `t ≥ 0` it is a Poisson average of the powers of `h.J n` with mean `t * r`. -/
public def U (h : Rates G m σ α) (n : ℕ) (t : ℝ) : E →L[ℝ] E :=
  discounted (h.J n) (rate α n) t

/-- The approximant starts at the identity. -/
public theorem U_zero (h : Rates G m σ α) (n : ℕ) : h.U n 0 = 1 := by
  exact discounted_zero (h.J n) (rate α n)

/-- The approximant is differentiable at every real time in operator norm. Its derivative
is the product with the bounded generator. -/
public theorem U_derivative (h : Rates G m σ α) (n : ℕ) (t : ℝ) :
    HasDerivAt (h.U n) (h.U n t * h.Y n) t := by
  exact discounted_deriv (h.J n) (rate α n) t

/-- Each bounded generator commutes with each approximant at every real time. -/
public theorem Y_commute_U (h : Rates G m σ α) (i j : ℕ) (t : ℝ) :
    Commute (h.Y i) (h.U j t) := by
  exact discounted_comm (T := h.J i) (S := h.J j) (h.J_commute i j) (rate α i) (rate α j) t

private theorem coeff_sum (a : ℝ) : HasSum (coeff a) 1 := by
  have he := (expSeries_hasSum_exp (𝕂 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  unfold coeff
  simp only [expSeries_apply_eq, smul_eq_mul] at he
  exact he

private theorem coeff_nonneg (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ coeff (t * rate α n) k := by
  have hr := h.rate_pos n
  unfold coeff
  positivity

private theorem series (h : Rates G m σ α) (n : ℕ) (t : ℝ) (x : E) :
    HasSum (fun k => coeff (t * rate α n) k • ((h.J n) ^ k) x) (h.U n t x) := by
  exact (ContinuousLinearMap.apply ℝ E x).hasSum (discounted_series (h.J n) (rate α n) t)

private theorem powers (h : Rates G m σ α) (n k : ℕ) (x : E) :
    ‖((h.J n) ^ k) x‖ ≤ ‖x‖ ∧ mass (((h.J n) ^ k) x).val = mass x.val ∧
    (IsPositive x.val → IsPositive (((h.J n) ^ k) x).val) ∧
    (α = m → PositiveData σ α x.val → PositiveData σ α (((h.J n) ^ k) x).val ∧
      weightedMass σ α (((h.J n) ^ k) x).val ≤ weightedMass σ α x.val) := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact ⟨le_rfl, rfl, id, fun _ hx => ⟨hx, le_rfl⟩⟩
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    refine ⟨(h.J_contracts n _).trans ih.1, (h.J_mass n _).trans ih.2.1,
      fun hx => h.J_positive n (ih.2.2.1 hx), fun he hx => ?_⟩
    obtain ⟨hp, hb⟩ := ih.2.2.2 he hx
    obtain ⟨hp', hb'⟩ := h.J_weighted n he hp
    exact ⟨hp', hb'.trans hb⟩

/-- Each Poisson average is contractive at nonnegative times. -/
public theorem U_contracts (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t) (x : E) :
    ‖h.U n t x‖ ≤ ‖x‖ := by
  have hs := (coeff_sum (t * rate α n)).mul_right ‖x‖
  rw [one_mul] at hs
  refine (h.series n t x).norm_le_of_bounded hs fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.coeff_nonneg n ht k)]
  exact mul_le_mul_of_nonneg_left (h.powers n k x).1 (h.coeff_nonneg n ht k)

/-- Each approximant preserves signed mass at every real time. -/
public theorem U_mass (h : Rates G m σ α) (n : ℕ) (t : ℝ) (x : E) :
    mass (h.U n t x).val = mass x.val := by
  have hs := (coeff_sum (t * rate α n)).mul_right (mass x.val)
  rw [one_mul] at hs
  have hm := (mass.comp symmetricSpace.subtypeL).hasSum (h.series n t x)
  refine hm.unique (hs.congr_fun fun k => ?_)
  change mass (coeff (t * rate α n) k • (((h.J n) ^ k) x).val) = _
  rw [map_smul, (h.powers n k x).2.1, smul_eq_mul]

/-- At nonnegative times the approximants preserve nonnegativity. -/
public theorem U_positive (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t) (hx : IsPositive x.val) :
    IsPositive (h.U n t x).val := by
  apply positive_limit (tendsto_subtype_rng.mp (h.series n t x).tendsto_sum_nat)
  intro N
  apply (Lp.coeFn_nonneg _).mpr
  rw [Submodule.coe_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  rw [Submodule.coe_smul]
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_smul (coeff (t * rate α n) k) (((h.J n) ^ k) x).val,
    (h.powers n k x).2.2.1 hx] with γ he hγ
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (h.coeff_nonneg n ht k) hγ

private theorem partial_weight (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t) (he : α = m)
    (hx : PositiveData σ α x.val) (N : ℕ) :
    let y := ∑ k ∈ Finset.range N, coeff (t * rate α n) k • ((h.J n) ^ k) x
    PositiveData σ α y.val ∧ weightedMass σ α y.val ≤
      (∑ k ∈ Finset.range N, coeff (t * rate α n) k) * weightedMass σ α x.val := by
  dsimp only
  induction N with
  | zero =>
    have hz := hx.smul (le_rfl : (0 : ℝ) ≤ 0)
    simp only [zero_smul, zero_mul] at hz
    simp only [Finset.range_zero, Finset.sum_empty, Submodule.coe_zero, zero_mul]
    exact ⟨hz.1, hz.2.le⟩
  | succ N ih =>
    obtain ⟨hp, hb⟩ := (h.powers n N x).2.2.2 he hx
    have hc := h.coeff_nonneg n ht N
    obtain ⟨hp', hb'⟩ := hp.smul hc
    obtain ⟨hp'', hb''⟩ := ih.1.add hp'
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Submodule.coe_add, Submodule.coe_smul]
    refine ⟨hp'', ?_⟩
    rw [hb'', hb', add_mul]
    exact add_le_add ih.2 (mul_le_mul_of_nonneg_left hb hc)

/-- When the exponential parameter equals the death rate, the approximants preserve
positive data and do not increase their weighted mass at nonnegative times. -/
public theorem U_weighted (h : Rates G m σ α) (n : ℕ) (ht : 0 ≤ t) (he : α = m)
    (hx : PositiveData σ α x.val) : PositiveData σ α (h.U n t x).val ∧
      weightedMass σ α (h.U n t x).val ≤ weightedMass σ α x.val := by
  have hs := tendsto_subtype_rng.mp (h.series n t x).tendsto_sum_nat
  have hb := (coeff_sum (t * rate α n)).tendsto_sum_nat.mul_const (weightedMass σ α x.val)
  rw [one_mul] at hb
  exact positiveData_limit h.size.le hs (fun N => (h.partial_weight n ht he hx N).1) hb
    (fun N => (h.partial_weight n ht he hx N).2)

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck.Rates
