/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral

/-!
# Network SIS with independent infection attempts and adaptive curing

The entry in row `v`, column `u` records a contact from `u` to `v`. The infection term uses
one minus the probability that **all** attempts fail, not the sum of individual risks.
`field_le_linear` gives the linear upper bound even when the cure rates differ across vertices.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.AdaptiveCureSIS

open MeasureTheory Set Matrix

variable {ι : Type*} [Fintype ι]

/-- The SIS rate of change at `v` for adjacency matrix `A`, per-contact transmission rate `γ`,
node-specific cure rates `β` and infection probabilities `x`. Only susceptible nodes can acquire
infection; with independent attempts the probability of no infection is the product of the
individual failure probabilities.

Source: ATLAS article `af_ab8a78f20933da143a61d662`, model, citing
[Xu et al., *Adaptive Epidemic Dynamics in Networks: Thresholds and Control*
(§2, equation (2))][xu2013adaptive] (not read; unverified). -/
noncomputable def field (A : Matrix ι ι ℝ) (γ : ℝ) (β x : ι → ℝ) (v : ι) : ℝ :=
  (1 - ∏ u, (1 - γ * A v u * x u)) * (1 - x v) - β v * x v

/-- For contact weights, transmission rate and infection probabilities in `[0,1]`, the SIS
field is bounded above componentwise by `(γ A - diag β) x`, for any cure vector `β`. -/
theorem field_le_linear [DecidableEq ι] {A : Matrix ι ι ℝ} {γ : ℝ} {x : ι → ℝ}
    (hA : ∀ v u, A v u ∈ Icc (0 : ℝ) 1) (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hx : ∀ v, x v ∈ Icc (0 : ℝ) 1) (β : ι → ℝ) :
    field A γ β x ≤ (γ • A - diagonal β) *ᵥ x := by
  intro v
  have h0 (u : ι) : 0 ≤ γ * A v u * x u :=
    mul_nonneg (mul_nonneg hγ.1 (hA v u).1) (hx u).1
  have h1 (u : ι) : γ * A v u * x u ≤ 1 :=
    (mul_le_of_le_one_left (hx u).1
      ((mul_le_of_le_one_left (hA v u).1 hγ.2).trans (hA v u).2)).trans (hx u).2
  rw [field, sub_mulVec, Pi.sub_apply, mulVec_diagonal]
  refine sub_le_sub ?_ le_rfl
  calc
    _ ≤ (∑ u, γ * A v u * x u) * (1 - x v) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hx v).2)
      exact MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.one_sub_prod_one_sub_le_sum
        Finset.univ (fun u _ => h0 u) (fun u _ => h1 u)
    _ ≤ ∑ u, γ * A v u * x u :=
      mul_le_of_le_one_right (Finset.sum_nonneg fun u _ => h0 u) (sub_le_self _ (hx v).1)
    _ = ((γ • A) *ᵥ x) v := rfl

/-- A forward network SIS solution with infection probabilities in `[0,1]`. Each component
satisfies the integral equation on every `[0,t]`, including integrability of the right-hand
side. This permits measurable rates without requiring a derivative at their jumps. -/
def IsSolution (A : ℝ → Matrix ι ι ℝ) (γ : ℝ → ℝ) (β i : ℝ → ι → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ v, i t v ∈ Icc (0 : ℝ) 1 ∧
    IntervalIntegrable (fun s => field (A s) (γ s) (β s) (i s) v) volume 0 t ∧
    i t v = i 0 v + ∫ s in 0..t, field (A s) (γ s) (β s) (i s) v

/-- The local cure rate with gain `ρ`: `ρ` times the cumulative infection at that vertex
since time zero. This is the integral form of `βᵥ(0) = 0`, `βᵥ' = ρ iᵥ` for continuous `i`.

Source: ATLAS article `af_ab8a78f20933da143a61d662`, fully adaptive defense, citing
[Xu et al., *Adaptive Epidemic Dynamics in Networks: Thresholds and Control*
(§2, Theorem 3)][xu2013adaptive] (not read; unverified). -/
noncomputable def adaptiveCure (ρ : ℝ) (i : ℝ → ι → ℝ) (t : ℝ) (v : ι) : ℝ :=
  ρ * ∫ s in 0..t, i s v

end Domains.Biology.Epidemiology.AdaptiveCureSIS
