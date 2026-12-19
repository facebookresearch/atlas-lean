/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-! # Closest Gaps -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

-- Greedily fill the first open slot with the least unused position. Later
-- assigned slots need only leave enough space for these smaller choices.
def fillIncreasing (limit : ℕ) : List (Option ℕ) → ℕ → Option (List ℕ)
  | [], _ => some []
  | slot :: slots, lo =>
    let b := slot.getD lo
    if lo ≤ b ∧ b < limit then
      (fillIncreasing limit slots (b + 1)).map (b :: ·)
    else none

def IncreasingCompletion (limit : ℕ) : List (Option ℕ) → List ℕ → ℕ → Prop
  | [], [], _ => True
  | slot :: slots, a :: as, lo =>
    lo ≤ a ∧ a < limit ∧ (∀ b, slot = some b → a = b) ∧
      IncreasingCompletion limit slots as (a + 1)
  | _, _, _ => False

private lemma completion_of_lower_lower_bound {limit lo hi : ℕ} {p : List (Option ℕ)}
    {rs : List ℕ} (hle : lo ≤ hi) (h : IncreasingCompletion limit p rs hi) :
    IncreasingCompletion limit p rs lo := by
  cases p <;> cases rs <;> simp only [IncreasingCompletion] at h ⊢
  exact ⟨Nat.le_trans hle h.1, h.2⟩

lemma fillIncreasing_sound {limit lo : ℕ} (p : List (Option ℕ)) {rs : List ℕ}
    (h : fillIncreasing limit p lo = some rs) : IncreasingCompletion limit p rs lo := by
  induction p generalizing lo rs with
  | nil =>
    obtain rfl := Option.some.inj h
    trivial
  | cons slot slots ih =>
    unfold fillIncreasing at h
    dsimp only at h
    split at h
    · rename_i hguard
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨hguard.1, hguard.2, ?_, ih ht⟩
      intro b hb
      rw [hb]
      rfl
    · cases h

lemma fillIncreasing_complete {limit lo : ℕ} {p : List (Option ℕ)} {rs : List ℕ}
    (h : IncreasingCompletion limit p rs lo) : (fillIncreasing limit p lo).isSome := by
  induction p generalizing lo rs with
  | nil => rfl
  | cons slot slots ih =>
    cases rs with
    | nil => exact False.elim h
    | cons a as =>
      obtain ⟨hlo,ha,hs,hnext⟩ := h
      let b := slot.getD lo
      have hb : lo ≤ b ∧ b ≤ a := by
        change lo ≤ slot.getD lo ∧ slot.getD lo ≤ a
        cases hopt : slot with
        | none => exact ⟨Nat.le_refl lo,hlo⟩
        | some j =>
          have he := hs j hopt
          subst a
          exact ⟨hlo, Nat.le_refl j⟩
      have hb' : lo ≤ b ∧ b < limit := ⟨hb.1, Nat.lt_of_le_of_lt hb.2 ha⟩
      have hc := ih (completion_of_lower_lower_bound (Nat.succ_le_succ hb.2) hnext)
      change (if lo ≤ b ∧ b < limit then
        (fillIncreasing limit slots (b+1)).map (b :: ·) else none).isSome = true
      rw [ite_eq_left hb', Option.isSome_map]
      exact hc

lemma fillIncreasing_isSome_iff (limit lo : ℕ) (p : List (Option ℕ)) :
    (fillIncreasing limit p lo).isSome ↔ ∃ rs, IncreasingCompletion limit p rs lo := by
  constructor
  · intro h
    obtain ⟨rs,hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨rs, fillIncreasing_sound p hr⟩
  · rintro ⟨_, hr⟩
    exact fillIncreasing_complete hr

end Cslib.Complexity.PermutationConsensus.ClosestSearch
