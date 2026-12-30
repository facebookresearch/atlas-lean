/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Range

/-! # Positive scaled resolvents on the symmetric subspace -/

open MeasureTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

noncomputable section
local notation "E" => symmetricSpace

variable {G : DaughterDensity} {m σ α : ℝ} {x y : E}

/-- The increasing sequence of resolvent parameters starting at `α`. -/
@[expose] public def rate (α : ℝ) (n : ℕ) : ℝ := α + n

/-- Each resolvent parameter is at least `α` by `le_add_of_nonneg_right`. -/
public theorem le_rate (α : ℝ) (n : ℕ) : α ≤ rate α n := by
  exact le_add_of_nonneg_right (Nat.cast_nonneg n)

namespace Rates

/-- The resolvent parameters for these rates are positive. -/
public theorem rate_pos (h : Rates G m σ α) (n : ℕ) : 0 < rate α n := by
  exact h.exponent.trans_le (le_rate _ _)

private theorem exists_scaled (h : Rates G m σ α) (n : ℕ) :
    ∃ T : E →L[ℝ] E, ∀ x : E, ‖T x‖ ≤ ‖x‖ ∧
      ∀ p ∈ coreGraph G m, rhs (rate α n) p = x.val → (T x).val = rate α n • p.1 := by
  let r := rate α n
  choose a ha he using fun x : E => h.surjective (le_rate α n) x.property
  have hc (x) := coreGraph_subset h.death (ha x)
  have hu (x : E) (p) (hp : p ∈ coreGraph G m) (hx : rhs r p = x.val) : a x = p :=
    rhs_injective h.death (h.rate_pos n) (hc x) (coreGraph_subset h.death hp) ((he x).trans hx.symm)
  have hs (x) := (closure_properties h.death (hc x)).1
  let T : E →ₗ[ℝ] E :=
    { toFun := fun x => ⟨r • (a x).1, symmetricSpace.smul_mem r (hs x)⟩
      map_add' := by
        intro x y
        have heq : rhs r (a x + a y) = (x + y).val := by
          change rhs (rate α n) (a x + a y) = x.val + y.val
          rw [← he x, ← he y]
          simp only [rhs, Prod.fst_add, Prod.snd_add, smul_add, add_sub_add_comm]
        apply Subtype.ext
        change r • (a (x + y)).1 = r • (a x).1 + r • (a y).1
        rw [hu _ _ ((coreGraph G m).add_mem (ha x) (ha y)) heq, Prod.fst_add, smul_add]
      map_smul' := by
        intro c x
        have heq : rhs r (c • a x) = (c • x).val := by
          change rhs (rate α n) (c • a x) = c • x.val
          rw [← he x]
          simp only [rhs, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_comm (rate α n) c]
        apply Subtype.ext
        change r • (a (c • x)).1 = c • r • (a x).1
        rw [hu _ _ ((coreGraph G m).smul_mem c (ha x)) heq, Prod.smul_fst, smul_comm r c] }
  have hb (x : E) : ‖T x‖ ≤ ‖x‖ := by
    have hz := coreGraph_subset h.death (coreGraph G m).zero_mem
    have h' := rhs_estimate h.death (rate α n) (hc x) hz
    rw [he x, show rhs (rate α n) 0 = 0 by simp [rhs], sub_zero] at h'
    change ‖rate α n • (a x).1‖ ≤ ‖x.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.rate_pos n)]
    simpa using h'
  refine ⟨T.mkContinuous 1 (fun x => by simpa using hb x), fun x => ⟨hb x, ?_⟩⟩
  intro p hp hx
  change r • (a x).1 = r • p.1
  rw [hu x p hp hx]

/-- The scaled resolvent `r (r - L)⁻¹` on symmetric states at `r = α + n`. -/
public def J (h : Rates G m σ α) (n : ℕ) : E →L[ℝ] E := (h.exists_scaled n).choose

/-- Evaluating the scaled resolvent on a pair's right side recovers its first component
multiplied by the resolvent parameter. -/
public theorem J_eq (h : Rates G m σ α) (n : ℕ) {p : StateSpace × StateSpace}
    (hp : p ∈ coreGraph G m) (he : rhs (rate α n) p = x.val) :
    (h.J n x).val = rate α n • p.1 := by
  exact ((h.exists_scaled n).choose_spec x).2 p hp he

/-- Every scaled resolvent is a contraction in `L¹`. -/
public theorem J_contracts (h : Rates G m σ α) (n : ℕ) (x : E) : ‖h.J n x‖ ≤ ‖x‖ := by
  exact ((h.exists_scaled n).choose_spec x).1

/-- Every scaled resolvent preserves the signed mass. -/
public theorem J_mass (h : Rates G m σ α) (n : ℕ) (x : E) : mass (h.J n x).val = mass x.val := by
  obtain ⟨p, hp, he⟩ := h.surjective (le_rate α n) x.property
  have hz := (closure_properties h.death (coreGraph_subset h.death hp)).2.2
  rw [h.J_eq n hp he, ← he, rhs, map_sub, hz, sub_zero]

/-- Every scaled resolvent sends nonnegative symmetric states to nonnegative states. -/
public theorem J_positive (h : Rates G m σ α) (n : ℕ) (hx : IsPositive x.val) :
    IsPositive (h.J n x).val := by
  obtain ⟨p, hp, he, hp'⟩ := h.positive_range (le_rate α n) x.property hx
  rw [h.J_eq n hp he]
  filter_upwards [Lp.coeFn_smul (rate α n) p.1, hp'] with γ hγ hγ'
  rw [hγ, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (h.rate_pos n).le hγ'

/-- When `α = m`, every scaled resolvent preserves positive data and does not increase
weighted mass. -/
public theorem J_weighted (h : Rates G m σ α) (n : ℕ) (he : α = m)
    (hx : PositiveData σ α x.val) : PositiveData σ α (h.J n x).val ∧
      weightedMass σ α (h.J n x).val ≤ weightedMass σ α x.val := by
  obtain ⟨p, hp, heq, _, hw⟩ := h.weighted_range (le_rate α n) hx
  rw [h.J_eq n hp heq]
  exact hw he

/-- The bounded operator `r (J - I)` at `r = α + n`. -/
@[expose] public def Y (h : Rates G m σ α) (n : ℕ) : E →L[ℝ] E := rate α n • (h.J n - 1)

/-- The bounded operator applied to a vector equals the scaled resolvent increment. -/
public theorem Y_apply (h : Rates G m σ α) (n : ℕ) (x : E) :
    h.Y n x = rate α n • (h.J n x - x) := by
  rfl

/-- The scaled resolvent and bounded operator give a pair in the closed core graph. -/
public theorem J_pair (h : Rates G m σ α) (n : ℕ) (x : E) :
    ((h.J n x).val, (h.Y n x).val) ∈ coreGraph G m := by
  obtain ⟨p, hp, he⟩ := h.surjective (le_rate α n) x.property
  rw [h.Y_apply n, Submodule.coe_smul, Submodule.coe_sub, h.J_eq n hp he, ← he, rhs,
    sub_sub_cancel]
  exact (coreGraph G m).smul_mem _ hp

/-- On the first component of a closed core graph pair the bounded operator equals the
scaled resolvent on the second component. -/
public theorem Y_on_pair (h : Rates G m σ α) (n : ℕ) (hp : (x.val, y.val) ∈ coreGraph G m) :
    h.Y n x = h.J n y := by
  have he : h.J n (rate α n • x - y) = rate α n • x :=
    Subtype.ext (h.J_eq n hp rfl)
  rw [map_sub, map_smul] at he
  rw [h.Y_apply, smul_sub]
  exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

/-- A scaled resolvent is uniquely determined at a vector by its graph equation there. -/
public theorem J_unique (h : Rates G m σ α) (n : ℕ)
    (hp : (y.val, (rate α n • (y - x)).val) ∈ coreGraph G m) : h.J n x = y := by
  have he := h.Y_on_pair n hp
  rw [h.Y_apply, map_smul, map_sub] at he
  have h' := smul_right_injective E (h.rate_pos n).ne' he
  exact (sub_right_injective h').symm

/-- The scaled resolvents commute pairwise. -/
public theorem J_commute (h : Rates G m σ α) (i j : ℕ) : Commute (h.J i) (h.J j) := by
  apply ContinuousLinearMap.ext
  intro z
  change h.J i (h.J j z) = h.J j (h.J i z)
  apply h.J_unique i
  have hp := h.J_pair j (h.J i z)
  rw [h.Y_on_pair j (h.J_pair i z), h.Y_apply, map_smul, map_sub] at hp
  exact hp

end Rates

end

end Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck
