/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FluxCouplingRules
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the linear programming tests and reduction rules for flux coupling
-/

namespace DomainsTest.Biology.FluxCouplingRules

open WantedExt.Biology.FluxCouplingWanted WantedExt.Biology.ReversibilityClassesWanted
open Domains.Biology.Dynamics.FluxCoupling

/-! ### A dead end, in a network whose only reaction is blocked -/

example : IsBlocked (!![1] : Matrix (Fin 1) (Fin 1) ℝ) {0} 0 :=
  isBlocked_of_isDeadEnd (k := 0) (Or.inl ⟨0, fun _ _ => Subsingleton.elim _ _⟩) (by simp)

-- Two reversible reactions that both produce a metabolite are not blocked, so it is no dead end.
example : ¬IsDeadEnd (!![1, 1] : Matrix (Fin 1) (Fin 2) ℝ) ∅ 0 := by
  intro h
  have h1 := isBlocked_of_isDeadEnd (j := 0) h (by simp) ![1, -1]
    ⟨by ext k; fin_cases k; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], by simp⟩
  simp at h1

/-! ### Two irreversible reactions: `v 0 = v 1 + v 2` -/

private def net : Matrix (Fin 1) (Fin 3) ℝ := !![1, -1, -1]

private theorem mem_net {v : Fin 3 → ℝ} : v ∈ fluxCone net Finset.univ ↔
    v 0 = v 1 + v 2 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 := by
  have h : net.mulVec v = 0 ↔ v 0 = v 1 + v 2 := by
    rw [funext_iff, Fin.forall_fin_one]
    simp only [net, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    simp
    constructor <;> intro h <;> linarith
  simp [fluxCone, h, Fin.forall_fin_succ]

private theorem flux₁ : ![1, 1, 0] ∈ fluxCone net Finset.univ := mem_net.mpr (by simp)

private theorem flux₂ : ![1, 0, 1] ∈ fluxCone net Finset.univ := mem_net.mpr (by simp)

-- The producer is unique, so it is coupled to a consumer; the second flux excludes the converse.
example : DirectionalCoupling net Finset.univ 0 1 :=
  directional_of_unique_producer (k := 0) (by simp)
    (by intro l; fin_cases l <;> simp [net]) (by simp [net])

example : ¬DirectionalCoupling net Finset.univ 1 0 := fun h => by
  simpa using h _ flux₂ (by simp)

-- The two minima are `1` and `0`.
example : IsLeast {x : ℝ | ∃ v ∈ fluxCone net Finset.univ, v 1 = 1 ∧ v 0 = x} 1 :=
  ⟨⟨_, flux₁, by simp, by simp⟩, by
    rintro x ⟨v, hv, h1, rfl⟩
    have := mem_net.mp hv
    linarith⟩

example : IsLeast {x : ℝ | ∃ v ∈ fluxCone net Finset.univ, v 0 = 1 ∧ v 1 = x} 0 :=
  ⟨⟨_, flux₂, by simp, by simp⟩, by
    rintro x ⟨v, hv, -, rfl⟩
    exact (mem_net.mp hv).2.2.1⟩

/-! ### Two reversible reactions: `v 0 = v 1` -/

private def pair : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]

private theorem ker_pair {v : Fin 2 → ℝ} : pair.mulVec v = 0 ↔ v 0 = v 1 := by
  rw [funext_iff, Fin.forall_fin_one]
  simp only [pair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  simp
  constructor <;> intro h <;> linarith

private theorem const_mem (a : ℝ) : (fun _ => a) ∈ fluxCone pair ∅ :=
  ⟨ker_pair.mpr rfl, by simp⟩

-- With `v 0 = 0` the zero flux is optimal, so the reactions are coupled in all three ways.
example : DirectionalCoupling pair ∅ 0 1 ∧ PartialCoupling pair ∅ 0 1 ∧
    FullyCoupled pair ∅ 0 1 := by
  have hf (k : Fin 2) : IsFullyReversible pair ∅ k :=
    ⟨by simp [reversibleReactions], _, const_mem 1, one_ne_zero, by simp⟩
  obtain ⟨h1, h2, -, -, h3⟩ := coupling_reversible (S := pair) (Irr := ∅) (i := 0) (j := 1)
    (fun k h => one_ne_zero (h _ (const_mem 1)))
    (fun k _ => ⟨⟨_, const_mem 1, one_pos⟩, _, const_mem (-1), neg_one_lt_zero⟩)
    (Or.inr ⟨hf 0, hf 1⟩)
  have hD := (h3 0 ⟨Matrix.mulVec_zero _, rfl, le_rfl, zero_le_one⟩ fun v hv =>
    ((ker_pair.mp hv.1).symm.trans hv.2.1).le).mpr rfl
  exact ⟨hD, h1.mp hD, h2.mp hD⟩

/-! ### An irreversible and a pseudo-irreversible reaction: `v 2 = v 0 - v 1` -/

private theorem mem_mixed {v : Fin 3 → ℝ} : v ∈ fluxCone net {0, 1} ↔
    v 0 = v 1 + v 2 ∧ 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  have h : net.mulVec v = 0 ↔ v 0 = v 1 + v 2 := by
    rw [funext_iff, Fin.forall_fin_one]
    simp only [net, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    simp
    constructor <;> intro h <;> linarith
  simp [fluxCone, h]

private theorem mixed₁ : ![2, 1, 1] ∈ fluxCone net {0, 1} := mem_mixed.mpr (by norm_num)

private theorem mixed₂ : ![0, 1, -1] ∈ fluxCone net {0, 1} := mem_mixed.mpr (by norm_num)

-- With `v 0 = 0` the maximum of `v 2` is `0`, but the minimum is `-1`, so there is no coupling.
example : ∃ a b, a = 0 ∧ b = -1 ∧
    IsGreatest {x : ℝ | ∃ v ∈ fluxCone net {0, 1}, v 0 = 0 ∧ |v 2| ≤ 1 ∧ v 2 = x} a ∧
    IsLeast {x : ℝ | ∃ v ∈ fluxCone net {0, 1}, v 0 = 0 ∧ |v 2| ≤ 1 ∧ v 2 = x} b ∧
    ¬DirectionalCoupling net {0, 1} 0 2 := by
  have hblk (k : Fin 3) : ¬IsBlocked net {0, 1} k := fun h => by
    have := h _ mixed₁
    fin_cases k <;> simp at this
  have hsign (k : Fin 3) (hk : k ∉ ({0, 1} : Finset (Fin 3))) :
      (∃ v ∈ fluxCone net {0, 1}, 0 < v k) ∧ ∃ v ∈ fluxCone net {0, 1}, v k < 0 := by
    obtain rfl : k = 2 := by fin_cases k <;> simp_all
    exact ⟨⟨_, mixed₁, by simp⟩, _, mixed₂, by simp⟩
  have hi : (0 : Fin 3) ∈ (reversibilityClasses 1 3 net {0, 1}).irev := by
    rw [irev_eq hblk hsign]
    simp
  have hj : (2 : Fin 3) ∈ (reversibilityClasses 1 3 net {0, 1}).prev := by
    refine ⟨⟨by simp [reversibleReactions], ?_⟩, _, mixed₁, _, mixed₂, by simp, by simp⟩
    rintro ⟨-, v, hv, hv2, h0⟩
    have h1 := (mem_mixed.mp hv).1
    rw [h0 0 (by simp), h0 1 (by simp), zero_add] at h1
    exact hv2 h1.symm
  obtain ⟨-, -, -, a, b, ha, hb, h⟩ := coupling_mixed hblk hsign hi hj
  have ha0 : a = 0 := by
    refine le_antisymm ?_ (ha.2 ⟨0, mem_mixed.mpr (by simp), rfl, by simp, rfl⟩)
    obtain ⟨v, hv, h0, -, rfl⟩ := ha.1
    have := mem_mixed.mp hv
    linarith
  have hb1 : b = -1 := by
    refine le_antisymm (hb.2 ⟨_, mixed₂, by simp, by simp, by simp⟩) ?_
    obtain ⟨v, -, -, h1, rfl⟩ := hb.1
    exact (abs_le.mp h1).1
  exact ⟨a, b, ha0, hb1, ha, hb, fun hD => by linarith [(h.mp hD).2]⟩

/-! ### Merging and removing reactions -/

-- In `v 0 = 2 * v 1` the two reactions merge to one reaction with a zero column.
example (i j : Fin 1) : SameCouplings (!![1, -2] : Matrix (Fin 1) (Fin 2) ℝ) {0, 1}
    (fun b x => !![1, -2] b ((0 : Fin 2).succAbove x) + if x = 0 then 2 * !![1, -2] b 0 else 0)
    (Finset.univ.filter fun x => (0 : Fin 2).succAbove x ∈ ({0, 1} : Finset (Fin 2)) ∨
      x = 0 ∧ (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) (0 : Fin 2).succAbove i j := by
  refine sameCouplings_merge two_pos (fun v hv => ?_) i j
  have h := congrFun hv.1 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  simp
  linarith

-- A network with two reversible reactions and no metabolite allows two removals.
private theorem dim_two : reversibleKernelDim (0 : Matrix (Fin 0) (Fin 2) ℝ) ∅ = 2 := by
  have hr (n : ℕ) (r : Fin (n + 1)) :
      IsFullyReversible (0 : Matrix (Fin 0) (Fin (n + 1)) ℝ) ∅ r :=
    ⟨by simp [reversibleReactions], fun _ => 1, ⟨Subsingleton.elim _ _, by simp⟩, one_ne_zero,
      by simp⟩
  have h2 := reversibleKernelDim_delete (hr 1 0)
  have h1 := reversibleKernelDim_delete (hr 0 0)
  have h0 : reversibleKernelDim (0 : Matrix (Fin 0) (Fin 0) ℝ) ∅ = 0 := by
    by_contra h
    obtain ⟨l, -⟩ := reversibleKernelDim_pos_iff.mp (Nat.pos_of_ne_zero h)
    exact l.elim0
  simp only [Finset.notMem_empty, Finset.filter_false, Matrix.submatrix_zero] at h1 h2
  simp only [Pi.zero_apply] at h1 h2
  omega

-- Both reactions are removed, and both are fully reversible.
example : ∃ (n' : ℕ) (c : Fin n' → Fin 2), n' = 0 ∧
    ∀ l ∉ Set.range c, IsFullyReversible (0 : Matrix (Fin 0) (Fin 2) ℝ) ∅ l := by
  obtain ⟨n', c, h, -, hdel, -⟩ := exists_delete_fullyReversible _ _ 2 dim_two.ge
  exact ⟨n', c, by omega, hdel⟩

end DomainsTest.Biology.FluxCouplingRules
