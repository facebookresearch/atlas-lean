/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionUnitDemand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

open Finset

/-! ### Clients -/

/-- Unit demand with nonnegative weights has gross substitutes. -/
example {M : Type*} [Fintype M] (w : M → ℝ) (_ : ∀ j, 0 ≤ w j) :
    IsGrossSubstitutes (unitDemand w) :=
  isGrossSubstitutes_unitDemand w

/-- Negative weights are allowed: every item is worthless and the outside option decides. -/
example : IsGrossSubstitutes (unitDemand (fun _ : Fin 3 => (-1 : ℝ))) :=
  isGrossSubstitutes_unitDemand _

/-! ### Two equally attractive goods, one price change, checked by hand -/

local notation "tie" => unitDemand (fun _ : Bool => (1 : ℝ))

private noncomputable def raiseTrue (b : Bool) : ℝ := if b then 1 / 2 else 0

private theorem raiseTrue_false : raiseTrue false = 0 := by simp [raiseTrue]

private theorem raiseTrue_nonneg (b : Bool) : 0 ≤ raiseTrue b := by
  unfold raiseTrue; split_ifs <;> norm_num

private theorem tie_le_one (T : Finset Bool) : tie T ≤ 1 :=
  unitDemand_le_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩

private theorem tie_singleton (b : Bool) : tie {b} = 1 := by
  simp [unitDemand_singleton]

private theorem tie_pair : tie {true, false} = 1 :=
  le_antisymm (tie_le_one _) (by
    simpa using le_unitDemand_of_mem (fun _ : Bool => (1 : ℝ))
      (mem_insert_self true ({false} : Finset Bool)))

/-- At zero prices both goods together are demanded. -/
example : ({true, false} : Finset Bool) ∈ demand tie 0 := by
  intro T
  simpa [tie_pair] using tie_le_one T

/-- After the price of `true` rises, the unchanged good `false` alone is demanded ... -/
example : ({false} : Finset Bool) ∈ demand tie raiseTrue := by
  intro T
  have h0 : 0 ≤ ∑ j ∈ T, raiseTrue j := sum_nonneg fun j _ => raiseTrue_nonneg j
  rw [tie_singleton, sum_singleton, raiseTrue_false]
  linarith [tie_le_one T]

/-- ... but the whole old bundle is not, so gross substitutes keep only unchanged items. -/
example : ({true, false} : Finset Bool) ∉ demand tie raiseTrue := by
  intro h
  have := h {false}
  rw [tie_singleton, tie_pair, sum_singleton, raiseTrue_false] at this
  have hpair : ∑ j ∈ ({true, false} : Finset Bool), raiseTrue j = 1 / 2 := by
    simp [raiseTrue]
  rw [hpair] at this
  norm_num at this

/-- The theorem supplies a new demanded bundle containing the unchanged good. -/
example : ∃ T ∈ demand tie raiseTrue, false ∈ T := by
  obtain ⟨T, hT, hsub⟩ := isGrossSubstitutes_unitDemand (fun _ : Bool => (1 : ℝ)) 0 raiseTrue
    (fun _ => le_rfl) raiseTrue_nonneg {true, false}
    (fun T => by simpa [tie_pair] using tie_le_one T)
  exact ⟨T, hT, hsub false (by simp) raiseTrue_false.symm⟩

/-! ### The outside option -/

/-- With negative weights a free good is demanded for the outside option value `0`, and stays
demanded when another price rises. -/
example : ({false} : Finset Bool) ∈ demand (unitDemand fun _ => (-1 : ℝ)) raiseTrue := by
  intro T
  have h0 : 0 ≤ ∑ j ∈ T, raiseTrue j := sum_nonneg fun j _ => raiseTrue_nonneg j
  have h1 : unitDemand (fun _ : Bool => (-1 : ℝ)) T ≤ 0 :=
    unitDemand_le_iff.2 ⟨le_rfl, fun _ _ => by norm_num⟩
  rw [unitDemand_singleton, sum_singleton, raiseTrue_false]
  have h2 : max (-1 : ℝ) 0 = 0 := by norm_num
  rw [h2]
  linarith

/-! ### Boundary: finitely many goods are needed -/

private noncomputable def harmonic (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

/-- On infinitely many goods of weight `1` priced `1 / (j + 1)`, no bundle is demanded: every
nonempty bundle is beaten by a single later good, and the empty bundle by good `1`. -/
private theorem demand_harmonic_eq_empty (T : Finset ℕ) :
    T ∉ demand (unitDemand fun _ => (1 : ℝ)) harmonic := by
  intro hT
  have hle : unitDemand (fun _ : ℕ => (1 : ℝ)) T ≤ 1 :=
    unitDemand_le_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩
  have hone : ∀ j, unitDemand (fun _ : ℕ => (1 : ℝ)) {j} = 1 := fun j => by
    simp [unitDemand_singleton]
  rcases T.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · have := hT {1}
    simp only [hone, sum_singleton, harmonic, unitDemand_empty, sum_empty] at this
    norm_num at this
  · have hj' : harmonic j ≤ ∑ i ∈ T, harmonic i :=
      single_le_sum (fun i _ => by unfold harmonic; positivity) hj
    have hlt : harmonic (j + 1) < harmonic j := by
      unfold harmonic
      push_cast
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith only)
    have := hT {j + 1}
    simp only [hone, sum_singleton] at this
    linarith

/-- Hence unit demand on infinitely many goods is not gross substitutes, although `{0}` is
demanded at zero prices. -/
example : ¬ IsGrossSubstitutes (unitDemand fun _ : ℕ => (1 : ℝ)) := by
  intro h
  have hS : ({0} : Finset ℕ) ∈ demand (unitDemand fun _ => (1 : ℝ)) 0 := by
    intro T
    have hle : unitDemand (fun _ : ℕ => (1 : ℝ)) T ≤ 1 :=
      unitDemand_le_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩
    simpa [unitDemand_singleton] using hle
  obtain ⟨T, hT, -⟩ := h 0 harmonic (fun _ => le_rfl)
    (fun j => by unfold harmonic; positivity) {0} hS
  exact demand_harmonic_eq_empty T hT

#print axioms isGrossSubstitutes_unitDemand

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
