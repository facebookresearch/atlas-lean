/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Motion

/-!
# Visiting the hubs of a cover

Split the remaining indices at each chosen vertex into the incident pairs and the
rest. This charges each pair at most once, even if both ends belong to the cover.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

variable {n : ℕ} {I : Instance} {t : Coeff n} {M : Model t I} {u : Fin n}

private theorem incident (ht : Clean t) (C : Core M (some u)) {G : Graph C.small}
    (hg : IsTriangulation C.small G) (hr : C.rim ≤ G) (E : Finset (Slot n))
    (hu : ∀ e ∈ E, u = e.lo ∨ u = e.hi) (b c : Slot n → Bool)
    (he : ∀ e ∉ E, b e = c e) : Moves I (C.stage G b) (C.stage G c) (E.card * price n) := by
  induction E using Finset.induction_on generalizing b with
  | empty =>
    obtain rfl : b = c := funext fun e => he _ (Finset.notMem_empty e)
    exact ⟨.nil,Nat.zero_le _⟩
  | @insert e E hn ih =>
    let d (f : Slot n) := if f = e then c f else b f
    have step : Moves I (C.stage G b) (C.stage G d) (price n) :=
      change_at ht e (hu e (Finset.mem_insert_self _ _)) C hg hr fun f h => by simp [d,h]
    have tail := ih (fun f h => hu f (Finset.mem_insert_of_mem h)) d (by
      intro f hf
      unfold d
      split
      · rfl
      · rename_i h
        exact he f (by simp [h,hf]))
    rw [Finset.card_insert_of_notMem hn, Nat.succ_mul, Nat.add_comm]
    exact step.add tail

variable (C : Core M none) {G : Graph C.small}

private theorem visit (ht : Clean t) (hn : 2 ≤ n) (hg : IsTriangulation C.small G) (hr : C.rim ≤ G)
    (S : Finset (Fin n)) (E : Finset (Slot n)) (hs : ∀ e ∈ E, e.lo ∈ S ∨ e.hi ∈ S)
    (b c : Slot n → Bool) (he : ∀ e ∉ E, b e = c e) :
    Moves I (C.stage G b) (C.stage G c) (2 * depth n * S.card + E.card * price n) := by
  induction S using Finset.induction_on generalizing E b with
  | empty =>
    have eq : b = c := funext fun e => he e (fun h => by simpa using hs e h)
    subst c
    exact ⟨.nil,Nat.zero_le _⟩
  | @insert u S hu ih =>
    let A := E.filter fun e => u = e.lo ∨ u = e.hi
    let B := E \ A
    let d (f : Slot n) := if f ∈ A then c f else b f
    obtain ⟨D⟩ := M.has_core (some u) hn
    obtain ⟨H,hH,hR,openAt⟩ := C.opening D ht hg hr
    have phase := incident ht D hH hR A (fun _ h => (Finset.mem_filter.mp h).2) b d
      (fun f h => by simp [d,h])
    have rest : ∀ e ∈ B, e.lo ∈ S ∨ e.hi ∈ S := by
      intro e h
      obtain ⟨he,ha⟩ := Finset.mem_sdiff.mp h
      have hne : ¬ (u = e.lo ∨ u = e.hi) := fun h => ha (Finset.mem_filter.mpr ⟨he,h⟩)
      have hmem := hs e he
      simp only [Finset.mem_insert] at hmem
      grind
    have follow := ih B rest d (by
      intro f hf
      by_cases hm : f ∈ A
      · simp [d,hm]
      · exact (ite_eq_right hm).trans (he f (fun he => hf (Finset.mem_sdiff.mpr ⟨he,hm⟩))))
    have path := (((openAt b).add phase).add (openAt d).reverse).add follow
    have eq : B.card + A.card = E.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [Finset.card_insert_of_notMem hu, ← eq]
    convert path using 1
    ring

/-- A cover of size at most `k` yields a walk within the allowance, starting with all
paths in their initial state and changing exactly the selected bits, for a clean
configuration on at least two source vertices and a closed triangulated core with rims. -/
theorem route (ht : Clean t) (hn : 2 ≤ n) (hg : IsTriangulation C.small G) (hr : C.rim ≤ G)
    {k : ℕ} (b : Slot n → Bool) (S : Finset (Fin n)) (hk : S.card ≤ k)
    (hs : ∀ e, b e = true → e.lo ∈ S ∨ e.hi ∈ S) :
    Moves I (C.stage G (fun _ => false)) (C.stage G b) (allowance n k) := by
  let E := Finset.univ.filter fun e => b e = true
  have he : ∀ e ∉ E, false = b e := by
    intro e h
    cases hb : b e
    · rfl
    · exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ e,hb⟩)).elim
  obtain ⟨p,hp⟩ := C.visit ht hn hg hr S E (fun e h => hs e (Finset.mem_filter.mp h).2)
    (fun _ => false) b he
  have hE : E.card ≤ pairsCount n := by simpa only [Slot,Fintype.card_fin] using E.card_le_univ
  exact ⟨p,hp.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hk)
    (Nat.mul_le_mul_right _ hE)).trans (total_cost n k))⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
