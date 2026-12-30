/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Reserve

/-!
# Free decisions and the guarded problem
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ} {F : Frame n}

/-- Mark each token of the chosen variable by agreement with the chosen sign. -/
def choose (F : Frame n) (v : Fin n) (b : Bool) : Board n :=
  ⟨F,fun _ => True, fun x => if (F.label x).1 = v then some (decide ((F.label x).2 = b))
    else none⟩

/-- Mark a single token, an operation used on pure occurrences. -/
def chooseOne (F : Frame n) (t : F.T) (b : Bool) : Board n := by
  classical
  exact ⟨F,fun _ => True, fun x => if x = t then some b else none⟩

private theorem restore {m : F.T → Option Bool} {π : F.P ≃ F.T} {f : F.T → Prop}
    (h : (Board.mk F (fun _ => True) m).Can π f (fun _ => False))
    (hl : ∀ a : Fin n → Bool, ∃ a' : Fin n → Bool, ∀ x : F.T,
      (if m x = none then a (F.label x).1 = (F.label x).2 else f x) →
      a' (F.label x).1 = (F.label x).2) : F.Holds π := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨a',h'⟩ := hl a
  refine ⟨a',fun c => ?_⟩
  obtain ⟨p,hp,hx⟩ := ha c trivial id
  exact ⟨p,hp,h' _ hx⟩

private theorem restore_choose (v : Fin n) (b : Bool) (π : F.P ≃ F.T)
    (h : (choose F v b).Finish π true (fun _ => False)) : F.Holds π := by
  rcases h with h|⟨_,⟨t,ht,h⟩|⟨_,he,_⟩⟩
  · refine restore h fun a => ⟨Function.update a v b, ?_⟩
    intro x hx
    by_cases hv : (F.label x).1 = v
    · simpa [choose, hv, eq_comm] using hx
    · simpa [choose,hv] using hx
  · change F.T at t
    change (if (F.label t).1 = v then some (decide ((F.label t).2 = b)) else none) ≠ none at ht
    have hv : (F.label t).1 = v := by by_contra hn; simp [hn] at ht
    refine restore h fun a => ⟨Function.update a v (F.label t).2, ?_⟩
    intro x hx
    change (if (if (F.label x).1 = v then some (decide ((F.label x).2 = b)) else none) = none
      then a (F.label x).1 = (F.label x).2 else x = t) at hx
    by_cases he : (F.label x).1 = v
    · simp only [he, ↓reduceIte, reduceCtorEq] at hx
      subst x; simp [hv]
    · simpa [he] using hx
  · exact he.elim

private theorem restore_one (t : F.T) (b : Bool) (π : F.P ≃ F.T) (hp : (initial F).Pure t)
    (h : (chooseOne F t b).Finish π true (fun _ => False)) : F.Holds π := by
  classical
  have hc (f : F.T → Prop) (he : (chooseOne F t b).Can π f (fun _ => False)) : F.Holds π := by
    refine restore he fun a => ⟨Function.update a (F.label t).1 (F.label t).2, ?_⟩
    intro x hx
    by_cases h₀ : (F.label x).1 = (F.label t).1
    · rw [h₀, Function.update_self]; exact (hp x rfl h₀).symm
    · have hne : x ≠ t := fun hx => h₀ (congrArg (fun y => (F.label y).1) hx)
      simpa [chooseOne, hne, h₀] using hx
  rcases h with h|⟨_,⟨_,_,h⟩|⟨_,he,_⟩⟩
  · exact hc _ h
  · exact hc _ h
  · exact he.elim

private theorem risk_of_restore (F : Frame n) (m : F.T → Option Bool)
    (h : ∀ π : F.P ≃ F.T, (Board.mk F (fun _ => True) m).Finish π true (fun _ => False) →
      F.Holds π) : F.failure ≤ (Board.mk F (fun _ => True) m).risk true := by
  classical
  unfold Frame.failure risk
  refine expect_le_expect fun π _ => ?_
  have he := h π
  unfold Frame.loss cost
  split_ifs <;> norm_num
  exact (‹¬F.Holds π› (he ‹_›)).elim

-- The failure probability is bounded by the guarded risk after setting one variable.
theorem choose_bound (F : Frame n) (v : Fin n) (b : Bool) :
    F.failure ≤ (choose F v b).risk true := risk_of_restore F _ (restore_choose v b)

-- For a pure token, marking it alone also gives a guarded upper bound on failure.
theorem chooseOne_bound (F : Frame n) (t : F.T) (b : Bool) (hp : (initial F).Pure t) :
    F.failure ≤ (chooseOne F t b).risk true := risk_of_restore F _ (fun π => restore_one t b π hp)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board
