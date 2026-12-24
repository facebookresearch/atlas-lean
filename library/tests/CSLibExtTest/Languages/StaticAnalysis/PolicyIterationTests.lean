/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.PolicyIteration
import Mathlib.Data.EReal.Operations
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Min-policy systems and downward policy iteration: regression probes

The one-coordinate system `f(x) = min(0, 1 + 2x)` on `EReal` of Costan et al., Remark 2, with the
two policies `x ↦ 0` and `x ↦ 1 + 2x`; a constant system whose iteration takes one improvement
step; and a two-coordinate system that exercises the tie-breaking rule.
-/

open Cslib.StaticAnalysis

/-- On a complete linear order, the least of finitely many values is their infimum. -/
private theorem isLeast_range_iff_eq_iInf {α Q : Type*} [CompleteLinearOrder α] [Finite Q]
    [Nonempty Q] (f : Q → α) (a : α) : IsLeast (Set.range f) a ↔ a = ⨅ q, f q := by
  refine ⟨fun h => h.isGLB.unique isGLB_iInf, ?_⟩
  rintro rfl
  obtain ⟨q, hq⟩ := exists_eq_ciInf_of_finite (f := f)
  exact ⟨⟨q, hq⟩, Set.forall_mem_range.2 fun q => iInf_le f q⟩

/-- The two local maps of `f(x) = min(0, 1 + 2x)`: `false` is `x ↦ 0`, `true` is `x ↦ 1 + 2x`. -/
private noncomputable def localMap : ∀ _ : Unit, Bool → (∀ _ : Unit, EReal) →o EReal
  | _, false => OrderHom.const _ 0
  | _, true =>
    ⟨fun x => 1 + (x () + x ()), fun _ _ h => add_le_add le_rfl (add_le_add (h ()) (h ()))⟩

/-- The map `f(x) = min(0, 1 + 2x)` on one coordinate. -/
private noncomputable def remarkMap (x : ∀ _ : Unit, EReal) : ∀ _ : Unit, EReal :=
  fun _ => (1 + (x () + x ())) ⊓ 0

private theorem remarkMap_rep : IsMinPolicyRepresentation remarkMap localMap := by
  refine ⟨fun _ => inferInstance, fun _ => inferInstance, fun x i => ?_⟩
  rw [isLeast_range_iff_eq_iInf, iInf_bool_eq]
  rfl

/-- Some policy attains `f` at every point. -/
example (x : ∀ _ : Unit, EReal) : ∃ π : ∀ _ : Unit, Bool, policyHom localMap π x = remarkMap x :=
  exists_policyHom_eq remarkMap_rep x

/-- Downward min-policy iteration runs from every initial policy. -/
example (π₀ : ∀ _ : Unit, Bool) :
    ∃ (π : ℕ → ∀ _ : Unit, Bool) (x : ℕ → ∀ _ : Unit, EReal),
      π 0 = π₀ ∧ IsDownwardMinPolicyIteration remarkMap localMap π x :=
  exists_isDownwardMinPolicyIteration remarkMap_rep π₀

/-- The least fixed point of the policy `x ↦ 0` is `0`. -/
private theorem lfp_policyHom_false :
    OrderHom.lfp (policyHom localMap fun _ => false) = fun _ => (0 : EReal) :=
  (OrderHom.map_lfp (policyHom localMap fun _ => false)).symm

/-- Started from the policy `x ↦ 0`, the iteration stops at once at the fixed point `0` of `f`
(Costan et al., Remark 2). -/
example : IsDownwardMinPolicyIteration remarkMap localMap (fun _ _ => false)
    (fun _ _ => (0 : EReal)) := by
  have hfix : remarkMap (fun _ => (0 : EReal)) = fun _ => 0 := by
    funext i
    simp [remarkMap]
  intro k
  refine ⟨lfp_policyHom_false.symm, fun _ => rfl, fun h => absurd hfix h⟩

/-- Started from the policy `x ↦ 1 + 2x`, policy evaluation gives the least fixed point `⊥` of
`x ↦ 1 + 2x` (its greatest fixed point is `⊤`), and the iteration stops there. -/
example : IsDownwardMinPolicyIteration remarkMap localMap (fun _ _ => true)
    (fun _ _ => (⊥ : EReal)) := by
  have hlfp : OrderHom.lfp (policyHom localMap fun _ => true) = fun _ => (⊥ : EReal) :=
    le_antisymm (OrderHom.lfp_le _ fun _ => by
      change (1 : EReal) + ((⊥ : EReal) + ⊥) ≤ ⊥
      simp) bot_le
  have hfix : remarkMap (fun _ => (⊥ : EReal)) = fun _ => ⊥ := by
    funext i
    simp [remarkMap]
  intro k
  exact ⟨hlfp.symm, fun _ => rfl, fun h => absurd hfix h⟩

/-- The local maps `x ↦ 1` (`false`) and `x ↦ 0` (`true`) of `f(x) = min(1, 0) = 0`. -/
private noncomputable def constMap : ∀ _ : Unit, Bool → (∀ _ : Unit, EReal) →o EReal
  | _, false => OrderHom.const _ 1
  | _, true => OrderHom.const _ 0

private noncomputable def constMin (_ : ∀ _ : Unit, EReal) : ∀ _ : Unit, EReal := fun _ => 0

private theorem lfp_constMap (b : Bool) :
    OrderHom.lfp (policyHom constMap fun _ => b) = fun _ => (if b then 0 else 1 : EReal) := by
  cases b <;> exact (OrderHom.map_lfp _).symm

/-- From `x ↦ 1`, one improvement step switches to `x ↦ 0`, and the iteration stops at `0`. -/
example : IsDownwardMinPolicyIteration constMin constMap (fun k _ => decide (k ≠ 0))
    (fun k _ => if k = 0 then (1 : EReal) else 0) := by
  intro k
  rcases k with _ | k
  · refine ⟨by simp [lfp_constMap], fun h => ?_, fun _ => ⟨fun _ => rfl, fun _ h => ?_⟩⟩
    · simpa [constMin] using congrFun h ()
    · simp [constMin] at h
  · exact ⟨by simp [lfp_constMap], fun _ => by funext; simp,
      fun h => absurd (by funext; simp [constMin]) h⟩

/-- Keeping the policy `x ↦ 1` after `F (x 0) ≠ x 0` is not policy improvement. -/
example : ¬ IsDownwardMinPolicyIteration constMin constMap (fun _ _ => false)
    (fun _ _ => (1 : EReal)) := by
  intro h
  have h0 := ((h 0).2.2 fun hfix => by simpa [constMin] using congrFun hfix ()).1 ()
  simp [constMap, constMin] at h0

/-- Two coordinates: coordinate `false` has two choices, both `x ↦ 0`; coordinate `true` has
`x ↦ 1` (`false`) and `x ↦ 0` (`true`). -/
private noncomputable def tieMap : ∀ _ : Bool, Bool → (∀ _ : Bool, EReal) →o EReal
  | false, _ => OrderHom.const _ 0
  | true, false => OrderHom.const _ 1
  | true, true => OrderHom.const _ 0

private noncomputable def tieMin (_ : ∀ _ : Bool, EReal) : ∀ _ : Bool, EReal := fun _ => 0

/-- Improvement must keep the choice at coordinate `false`, where `x 0` is already fixed, even
though the other choice there also attains the minimum. -/
example : ¬ IsDownwardMinPolicyIteration tieMin tieMap (fun k _ => decide (k ≠ 0))
    (fun k i => if k = 0 ∧ i = true then (1 : EReal) else 0) := by
  intro h
  have h0 := ((h 0).2.2 fun hfix => by simpa [tieMin] using congrFun hfix true).2 false
    (by simp [tieMin])
  simp at h0
