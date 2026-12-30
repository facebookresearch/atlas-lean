/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive statistics under a single exposure
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ} {B : Board n}

/-- Number of free tokens carrying the given variable and sign. -/
def deg (B : Board n) (v : Fin n) (b : Bool) : ℕ :=
  ∑ x, if B.mark x = none ∧ B.label x = (v,b) then 1 else 0

/-- Number of pending tokens of a chosen truth value. -/
def pending (B : Board n) (b : Bool) : ℕ := ∑ t, if B.mark t = some b then 1 else 0

open Classical in
/-- Number of live clauses of a given size. -/
def clauses (B : Board n) (d : ℕ) : ℕ :=
  ∑ c, if B.live c ∧ B.arity c = d then 1 else 0

open Classical in
/-- Number of remaining positions belonging to retired clauses. -/
def dust (B : Board n) : ℕ := ∑ p, if B.live (B.clause p) then 0 else 1

/-- Every live clause is binary or ternary. -/
def Proper (B : Board n) : Prop := ∀ c, B.live c → B.arity c = 2 ∨ B.arity c = 3

/-- Every remaining position is live. -/
def Clean (B : Board n) : Prop := ∀ p, B.live (B.clause p)

/-- Number of positions currently present. -/
def size (B : Board n) : ℕ := Fintype.card B.P

/-- Every live clause other than a particular singleton is binary or ternary. -/
def Single (B : Board n) (p : B.P) : Prop :=
  B.live (B.clause p) ∧ B.arity (B.clause p) = 1 ∧
    ∀ c, B.live c → c ≠ B.clause p → B.arity c = 2 ∨ B.arity c = 3

-- Exposing one pair removes exactly one position.
theorem cut_size (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop) :
    (B.cut p t m l).size + 1 = B.size := by
  classical
  have h := Fintype.card_congr (Equiv.optionSubtypeNe p)
  rw [Fintype.card_option] at h
  exact h

open Classical in
-- Only the clause containing the exposed position loses an occurrence.
private theorem cut_arity (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop) (c : B.C) :
    B.arity c = (if B.clause p = c then 1 else 0) + (B.cut p t m l).arity c := by
  classical
  unfold Frame.arity
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p]
  rfl

-- Removing a position from a clause leaves other arities unchanged.
private theorem cut_else (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop)
    {c : B.C} (hc : c ≠ B.clause p) : (B.cut p t m l).arity c = B.arity c := by
  simpa [Ne.symm hc] using (cut_arity p t m l c).symm

-- The clause of a position has at least that one occurrence.
theorem arity_pos (B : Board n) (p : B.P) : 0 < B.arity (B.clause p) := by
  classical
  unfold Frame.arity
  rw [Fintype.sum_eq_add_sum_subtype_ne _ p]
  simp

-- Discarding a position and retiring its clause preserves properness.
theorem Proper.discard {B : Board n} (h : B.Proper) (p : B.P) (t : B.T) :
    (B.discard p t).Proper := by
  intro c hc
  change B.live c ∧ c ≠ B.clause p at hc
  change (B.cut p t B.mark (B.dropAt p)).arity c = 2 ∨ _
  have he := cut_else p t B.mark (B.dropAt p) hc.2
  exact (h c hc.1).imp (he.trans ·) (he.trans ·)

-- Dropping the distinguished singleton leaves a proper board.
theorem Single.drop {B : Board n} {p : B.P} (h : B.Single p) (t : B.T) (m : B.T → Option Bool) :
    (B.cut p t m (B.dropAt p)).Proper := by
  intro c hc
  have he := cut_else p t m (B.dropAt p) hc.2
  exact (h.2.2 c hc.1 hc.2).imp (he.trans ·) (he.trans ·)

-- Dropping the distinguished singleton from a clean board preserves cleanliness.
theorem Single.clean {B : Board n} {p : B.P} (h : B.Single p) (hc : B.Clean) (t : B.T)
    (m : B.T → Option Bool) : (B.cut p t m (B.dropAt p)).Clean := by
  classical
  intro x
  refine ⟨hc x.val,?_⟩
  intro he
  have he' : B.clause x.val = B.clause p := he
  have hx := arity_pos (B.cut p t m (B.dropAt p)) x
  have hh := cut_arity p t m (B.dropAt p) (B.clause x.val)
  rw [he'] at hh
  simp only [h.2.1, ↓reduceIte] at hh
  change 0 < (B.cut p t m (B.dropAt p)).arity (B.clause x.val) at hx
  rw [he'] at hx
  omega

-- Shortening a ternary clause on a proper board preserves properness.
theorem Proper.shrink_three (h : B.Proper) (p : B.P) (t : B.T) (hp : B.arity (B.clause p) = 3) :
    (B.shrink p t).Proper := by
  intro c hc
  change B.C at c
  by_cases he : c = B.clause p
  · subst c
    have h' := cut_arity p t B.mark B.live (B.clause p)
    simp only [hp, ↓reduceIte] at h'
    left
    change (B.cut p t B.mark B.live).arity (B.clause p) = 2
    omega
  · have h' := cut_else p t B.mark B.live he
    exact (h c hc).imp (h'.trans ·) (h'.trans ·)

-- On a clean proper board, shortening a binary clause leaves a singleton in that clause.
theorem Proper.shrink_two (h : B.Proper) (hc : B.Clean) (p : B.P) (t : B.T)
    (hp : B.arity (B.clause p) = 2) :
    ∃ q : (B.shrink p t).P, (B.shrink p t).clause q = B.clause p ∧ (B.shrink p t).Single q := by
  classical
  let E := B.shrink p t
  have h' := cut_arity p t B.mark B.live (B.clause p)
  simp only [hp, ↓reduceIte] at h'
  have he : E.arity (B.clause p) = 1 := by
    change (B.cut p t B.mark B.live).arity (B.clause p) = 1
    omega
  have hex : ∃ q : E.P, E.clause q = B.clause p := by
    by_contra! hn
    have hz : E.arity (B.clause p) = 0 := sum_eq_zero fun q _ => by simp [hn q]
    omega
  obtain ⟨q,hq⟩ := hex
  refine ⟨q,hq,?_⟩
  change E.Single q
  unfold Single
  rw [hq]
  refine ⟨hc p, he, fun c hl hn => ?_⟩
  have hx := cut_else p t B.mark B.live hn
  exact (h c hl).imp (hx.trans ·) (hx.trans ·)

open Classical in
-- Track the size class of the hit clause when the live predicate is unchanged elsewhere.
theorem clauses_change (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop)
    (hl : ∀ c, c ≠ B.clause p → (l c ↔ B.live c)) (d : ℕ) :
    (B.cut p t m l).clauses d + (if B.live (B.clause p) ∧ B.arity (B.clause p) = d then 1 else 0) =
      B.clauses d + (if l (B.clause p) ∧ B.arity (B.clause p) = d+1 then 1 else 0) := by
  classical
  let c := B.clause p
  let E := B.cut p t m l
  have h₀ : B.arity c = E.arity c + 1 := by
    simpa [c, E, Nat.add_comm] using cut_arity p t m l (B.clause p)
  have hrest (x : Rest c) :
      (if E.live x.val ∧ E.arity x.val = d then (1 : ℕ) else 0) =
      (if B.live x.val ∧ B.arity x.val = d then 1 else 0) := by
    have he : E.live x.val ↔ B.live x.val := hl _ x.property
    have ha : E.arity x.val = B.arity x.val := cut_else p t m l x.property
    simp only [he,ha]
  have hsplit (G : Board n) (y : G.C) : G.clauses d =
      (if G.live y ∧ G.arity y = d then 1 else 0) +
        ∑ x : Rest y, if G.live x.val ∧ G.arity x.val = d then 1 else 0 :=
    Fintype.sum_eq_add_sum_subtype_ne (fun z => if G.live z ∧ G.arity z = d then 1 else 0) y
  change E.clauses d + _ = _
  rw [hsplit E c, hsplit B c]
  have was : (B.cut p t m l).live c ↔ l c := Iff.rfl
  have he : (B.cut p t m l).arity c = d ↔ B.arity c = d+1 := by change E.arity c = d ↔ _; omega
  have hh : (∑ x : Rest c, if E.live x.val ∧ E.arity x.val = d then (1 : ℕ) else 0) =
      ∑ x : Rest c, if B.live x.val ∧ B.arity x.val = d then (1 : ℕ) else 0 :=
    sum_congr rfl fun x _ => hrest x
  change (if E.live c ∧ E.arity c = d then 1 else 0) +
    (∑ x : Rest c, if E.live x.val ∧ E.arity x.val = d then (1 : ℕ) else 0) + _ = _
  rw [hh]
  change E.live c ↔ l c at was
  change E.arity c = d ↔ _ at he
  simp only [was,he,c]
  omega

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Board
