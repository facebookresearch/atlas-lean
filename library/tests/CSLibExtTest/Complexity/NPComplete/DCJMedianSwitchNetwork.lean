/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DCJMedian.SwitchNetwork
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `CSLibExt.Complexity.NPComplete.DCJMedian.SwitchNetwork`
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Test

private theorem extPair_injective {V : ℕ} (wire : Equiv.Perm (Fin V × Fin 6)) :
    Function.Injective (extPair wire) := by
  rintro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
  have h1 : 60 * v₁.val + (outPort s₁).val = 60 * v₂.val + (outPort s₂).val :=
    congrArg Prod.fst h
  have hs1 := (outPort s₁).isLt
  have hs2 := (outPort s₂).isLt
  have hv : v₁ = v₂ := Fin.ext (by omega)
  have hs : outPort s₁ = outPort s₂ := Fin.ext (by omega)
  have hs' : s₁ = s₂ := by
    fin_cases s₁ <;> fin_cases s₂ <;> first | rfl | exact absurd hs (by decide)
  exact Prod.ext hv hs'

-- Realizing concrete permutations with `exists_netPerm`.
example : ∃ b : Fin 15 → Bool, netPerm b = 1 :=
  exists_netPerm 1

example : ∃ b : Fin 15 → Bool, netPerm b = Equiv.swap 0 5 :=
  exists_netPerm (Equiv.swap 0 5)

-- Degenerate `V = 0` case: `WellFormed` and `DCJMedianFeasible` with `K = 0`.
example :
    let inst : DCJMedianInstance := ([], [], [], [], 0)
    WellFormed inst ∧ DCJMedianFeasible inst := by
  have h := networkInstance_feasible_iff_triPartition (V := 0) (1 : Equiv.Perm (Fin 0 × Fin 6))
    (fun _ => true) (fun _ => 0) (fun p _ => p.1.elim0) (fun p _ => p.1.elim0)
    (by simp) [] List.nodup_nil (fun e => by simp) 0 (by simp)
  exact ⟨h.1, h.2.2 ⟨fun v => v.elim0, fun p _ => p.1.elim0, fun p _ => p.1.elim0⟩⟩

-- Concrete `V = 1` all-self-loop case: `L = 6, A = 0, K = 39`, well-formed and feasible.
example :
    let wire : Equiv.Perm (Fin 1 × Fin 6) := 1
    let extAdj := (List.finRange 6).map fun s => extPair wire (0, s)
    let inst : DCJMedianInstance :=
      (List.replicate (2 * (15 * 1)) true, pi1List (15 * 1), pi2List (15 * 1),
        networkIntList 1 ++ extAdj, 39)
    WellFormed inst ∧ DCJMedianFeasible inst := by
  intro wire extAdj inst
  have hnodup : extAdj.Nodup :=
    (List.nodup_finRange 6).map fun s₁ s₂ h =>
      (Prod.mk.inj (extPair_injective wire h)).2
  have hmem : ∀ e, e ∈ extAdj ↔ ∃ p : Fin 1 × Fin 6, e = extPair wire p := by
    intro e
    simp only [extAdj, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨(0, s), rfl⟩
    · rintro ⟨⟨v, s⟩, rfl⟩; fin_cases v; exact ⟨s, rfl⟩
  have h := networkInstance_feasible_iff_triPartition (V := 1) wire (fun _ => true) (fun _ => 0)
    (fun _ _ => rfl) (fun _ h => by cases h) (by decide) extAdj hnodup hmem 39 (by decide)
  exact ⟨h.1, h.2.2 ⟨fun _ => 1, fun _ _ => rfl, fun _ h => by cases h⟩⟩

private theorem card_slot0_filters (V : ℕ) :
    (Finset.univ.filter (fun p : Fin V × Fin 6 => decide (p.2 ≠ 0) = false)).card = V ∧
    (Finset.univ.filter (fun p : Fin V × Fin 6 => decide (p.2 ≠ 0) = true)).card = 5 * V := by
  have h1 : Finset.univ.filter (fun p : Fin V × Fin 6 => decide (p.2 ≠ 0) = false) =
      (Finset.univ : Finset (Fin V)) ×ˢ ({0} : Finset (Fin 6)) := by
    ext ⟨v, s⟩; simp; exact eq_comm
  have h2 : Finset.univ.filter (fun p : Fin V × Fin 6 => decide (p.2 ≠ 0) = true) =
      (Finset.univ : Finset (Fin V)) ×ˢ (Finset.univ.erase (0 : Fin 6)) := by
    ext ⟨v, s⟩; simp
  rw [h1, h2, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]
  omega

-- Concrete `V = 3` tripartite triangle (`0 → 1 → 2 → 0` on slot `0`): feasible at `K = 119`.
private def tri3Wire : Equiv.Perm (Fin 3 × Fin 6) where
  toFun p := if p.2 = 0 then (⟨(p.1.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, 0) else p
  invFun p := if p.2 = 0 then (⟨(p.1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, 0) else p
  left_inv p := by
    rcases p with ⟨v, s⟩
    by_cases hs : s = 0
    · subst hs; simp only [↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext (by dsimp only; omega)
    · simp [hs]
  right_inv p := by
    rcases p with ⟨v, s⟩
    by_cases hs : s = 0
    · subst hs; simp only [↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext (by dsimp only; omega)
    · simp [hs]

private def tri3ExtAdj : List (ℕ × ℕ) :=
  ((List.finRange 3).flatMap fun v => (List.finRange 6).map fun s => (v, s)).map (extPair tri3Wire)

example :
    let inst : DCJMedianInstance :=
      (List.replicate (2 * (15 * 3)) true, pi1List (15 * 3), pi2List (15 * 3),
        networkIntList 3 ++ tri3ExtAdj, 119)
    WellFormed inst ∧ DCJMedianFeasible inst := by
  intro inst
  have hsrc : ((List.finRange 3).flatMap fun v => (List.finRange 6).map fun s => (v, s)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (List.nodup_finRange 6).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact (List.nodup_finRange 3).imp fun hne p h1 h2 => by
      simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
      obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2
      exact hne (Prod.mk.inj h).1.symm
  have hnodup : tri3ExtAdj.Nodup := hsrc.map (extPair_injective tri3Wire)
  have hmem : ∀ e, e ∈ tri3ExtAdj ↔ ∃ p : Fin 3 × Fin 6, e = extPair tri3Wire p := by
    intro e
    simp only [tri3ExtAdj, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨⟨v, s⟩, rfl⟩; exact ⟨(v, s), ⟨v, s, rfl⟩, rfl⟩
  obtain ⟨hA, hL⟩ := card_slot0_filters 3
  have h := networkInstance_feasible_iff_triPartition (V := 3) tri3Wire (fun p => decide (p.2 ≠ 0))
    (fun v => (v.val : ZMod 3))
    (by
      rintro ⟨v, s⟩ hp
      have hs : s ≠ 0 := of_decide_eq_true hp
      change (if s = 0 then _ else (v, s)) = (v, s)
      simp [hs])
    (by
      rintro ⟨v, s⟩ hp
      have hs : s = 0 := not_not.mp (of_decide_eq_false hp)
      subst hs
      change (((v.val + 1) % 3 : ℕ) : ZMod 3) = (v.val : ZMod 3) + 1
      fin_cases v <;> decide)
    (by rw [hA]) tri3ExtAdj hnodup hmem 119 (by rw [hA, hL])
  refine ⟨h.1, h.2.2 ⟨fun _ => 1, fun _ _ => rfl, ?_⟩⟩
  rintro ⟨v, s⟩ hp
  have hs : s = 0 := not_not.mp (of_decide_eq_false hp)
  subst hs
  have hstep : ∀ w : Fin 3,
      netStep tri3Wire (fun _ => 1) (w, 0) =
        (⟨(w.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, 0) := by
    intro w; rfl
  rw [hstep, hstep, hstep]
  exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

-- Concrete `V = 6` tripartite 6-cycle (`0 → ... → 5 → 0` on slot `0`): infeasible at `K = 238`.
private def cyc6Wire : Equiv.Perm (Fin 6 × Fin 6) where
  toFun p := if p.2 = 0 then (⟨(p.1.val + 1) % 6, Nat.mod_lt _ (by decide)⟩, 0) else p
  invFun p := if p.2 = 0 then (⟨(p.1.val + 5) % 6, Nat.mod_lt _ (by decide)⟩, 0) else p
  left_inv p := by
    rcases p with ⟨v, s⟩
    by_cases hs : s = 0
    · subst hs; simp only [↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext (by dsimp only; omega)
    · simp [hs]
  right_inv p := by
    rcases p with ⟨v, s⟩
    by_cases hs : s = 0
    · subst hs; simp only [↓reduceIte, Prod.mk.injEq, and_true]
      exact Fin.ext (by dsimp only; omega)
    · simp [hs]

private def cyc6ExtAdj : List (ℕ × ℕ) :=
  ((List.finRange 6).flatMap fun v => (List.finRange 6).map fun s => (v, s)).map (extPair cyc6Wire)

example :
    let inst : DCJMedianInstance :=
      (List.replicate (2 * (15 * 6)) true, pi1List (15 * 6), pi2List (15 * 6),
        networkIntList 6 ++ cyc6ExtAdj, 238)
    WellFormed inst ∧ ¬ DCJMedianFeasible inst := by
  intro inst
  have hsrc : ((List.finRange 6).flatMap fun v => (List.finRange 6).map fun s => (v, s)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => (List.nodup_finRange 6).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    exact (List.nodup_finRange 6).imp fun hne p h1 h2 => by
      simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
      obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2
      exact hne (Prod.mk.inj h).1.symm
  have hnodup : cyc6ExtAdj.Nodup := hsrc.map (extPair_injective cyc6Wire)
  have hmem : ∀ e, e ∈ cyc6ExtAdj ↔ ∃ p : Fin 6 × Fin 6, e = extPair cyc6Wire p := by
    intro e
    simp only [cyc6ExtAdj, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨⟨v, s⟩, rfl⟩; exact ⟨(v, s), ⟨v, s, rfl⟩, rfl⟩
  obtain ⟨hA, hL⟩ := card_slot0_filters 6
  have h := networkInstance_feasible_iff_triPartition (V := 6) cyc6Wire (fun p => decide (p.2 ≠ 0))
    (fun v => (v.val : ZMod 3))
    (by
      rintro ⟨v, s⟩ hp
      have hs : s ≠ 0 := of_decide_eq_true hp
      change (if s = 0 then _ else (v, s)) = (v, s)
      simp [hs])
    (by
      rintro ⟨v, s⟩ hp
      have hs : s = 0 := not_not.mp (of_decide_eq_false hp)
      subst hs
      change (((v.val + 1) % 6 : ℕ) : ZMod 3) = (v.val : ZMod 3) + 1
      fin_cases v <;> decide)
    (by rw [hA]; decide) cyc6ExtAdj hnodup hmem 238 (by rw [hA, hL])
  refine ⟨h.1, fun hfeas => ?_⟩
  obtain ⟨σ, hfix, htri⟩ := h.2.1 hfeas
  have h0 : ∀ v : Fin 6, σ v 0 = 0 := by
    intro v
    by_contra hne
    have hfix' : σ v (σ v 0) = σ v 0 := hfix (v, σ v 0) (by simp [hne])
    exact hne ((σ v).injective hfix')
  have hstep : ∀ v : Fin 6,
      netStep cyc6Wire σ (v, 0) = (⟨(v.val + 1) % 6, Nat.mod_lt _ (by decide)⟩, 0) := by
    intro v
    simp [netStep, vertexPerm, h0 v, cyc6Wire]
  have h3 := htri (0, 0) (by decide)
  rw [hstep, hstep, hstep] at h3
  have hv := congrArg (fun p => p.1.val) h3
  exact absurd hv (by decide)

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Test
