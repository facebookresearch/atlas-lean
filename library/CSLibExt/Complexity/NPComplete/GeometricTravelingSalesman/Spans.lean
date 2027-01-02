/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Board

/-!
# Paths in a tile

For either row state, a tile admits a path taking the upper or the lower detour.
A tile with a matching literal also admits a path taking both.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

-- Surcharge over six; an upper bound also for edges outside the board.
def fee (p q : Pt) : ℕ := if sq p q ≤ 36 then 0 else if sq p q ≤ 49 then 1 else sq p q

def fees : List Pt → ℕ
  | p :: q :: l => fee p q + fees (q :: l)
  | _ => 0

def Spans (ps : List Pt) (a b : Pt) (cost : ℕ) : Prop :=
  ∃ l : List Pt, l.Perm ps ∧ l.head? = some a ∧ l.getLast? = some b ∧ fees l = cost

theorem fee_comm (p q : Pt) : fee p q = fee q p := by
  have h : sq p q = sq q p := by unfold sq; rw [Nat.add_comm (p.1 - q.1), Nat.add_comm (p.2 - q.2)]
  simp [fee, h]

theorem fees_append {l r : List Pt} {p q : Pt} (hp : l.getLast? = some p)
    (hq : r.head? = some q) : fees (l ++ r) = fees l + fee p q + fees r := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp at hq
      | cons b r => simp at hp hq; subst p q; simp [fees]
    | cons b l =>
      have h : (b :: l).getLast? = some p := by simpa using hp
      change fee a b + fees ((b :: l) ++ r) = fee a b + fees (b :: l) + fee p q + fees r
      rw [ih h]; omega

theorem Spans.join {l r : List Pt} {p q u v : Pt} {n m : ℕ}
    (hl : Spans l p q n) (hr : Spans r u v m) (hs : sq q u ≤ 36) :
    Spans (l ++ r) p v (n + m) := by
  obtain ⟨a, ha, h₁, h₂, h₃⟩ := hl
  obtain ⟨b, hb, h₄, h₅, h₆⟩ := hr
  exact ⟨a ++ b, ha.append hb, by simp [List.head?_append, h₁],
    by simp [List.getLast?_append, h₅], by rw [fees_append h₂ h₄, h₃, h₆]; simp [fee, hs]⟩

theorem Spans.perm {l r : List Pt} {p q : Pt} {n : ℕ}
    (h : Spans l p q n) (hp : l.Perm r) : Spans r p q n := by
  obtain ⟨a, ha, hrest⟩ := h
  exact ⟨a, ha.trans hp, hrest⟩

theorem fees_reverse (l : List Pt) : fees l.reverse = fees l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      rw [List.reverse_cons, fees_append (p := q) (q := p) (by simp) rfl, ih, fee_comm q p]
      change fees (q :: l) + fee p q + 0 = fee p q + fees (q :: l)
      omega

theorem Spans.rev {l : List Pt} {p q : Pt} {n : ℕ} (h : Spans l p q n) : Spans l q p n := by
  obtain ⟨a, ha, h₁, h₂, h₃⟩ := h
  exact ⟨a.reverse, (List.reverse_perm _).trans ha, by simp [h₂], by simp [h₁],
    by rw [fees_reverse, h₃]⟩

theorem fees_shift (i j : ℕ) (l : List Pt) : fees (l.map (shift i j)) = fees l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l => rw [List.map_cons, List.map_cons, fees, fees, ← List.map_cons, ih];
                  simp [fee, shift_sq]

theorem Spans.shifted {l : List Pt} {p q : Pt} {n : ℕ} (h : Spans l p q n) (i j : ℕ) :
    Spans (l.map (shift i j)) (shift i j p) (shift i j q) n := by
  obtain ⟨a, ha, h₁, h₂, h₃⟩ := h
  exact ⟨_, ha.map (shift i j), by simp [h₁], by simp [h₂], by rw [fees_shift, h₃]⟩

def portY (b : Bool) : ℕ := if b then 38 else 32

def patch (s : Lamp) (up down : Bool) :=
  tile s ++ (if up then token else []) ++ (if down then token.map (shift 1 0) else [])

-- Indices 36–41 and 42–47 are the upper and lower tokens in clockwise order.
def visit : Bool → Bool → Bool → List ℕ
  | false, true, true =>
    [12, 18, 19, 20, 14, 13, 8, 4, 0, 1, 40, 41, 36, 37, 38, 39, 2, 3, 7, 6, 5, 9, 10, 11,
     16, 15, 21, 26, 30, 29, 25, 24, 28, 32, 33, 42, 47, 46, 45, 44, 43, 34, 35, 31, 27, 22, 23, 17]
  | true, true, true =>
    [18, 12, 13, 14, 20, 19, 24, 28, 32, 33, 42, 47, 46, 45, 44, 43, 34, 35, 31, 30, 29, 25,
     26, 27, 22, 21, 15, 10, 6, 5, 9, 8, 4, 0, 1, 40, 41, 36, 37, 38, 39, 2, 3, 7, 11, 16, 17, 23]
  | false, true, false =>
    [12, 18, 19, 20, 25, 24, 28, 32, 33, 29, 30, 34, 35, 31, 27, 26, 21, 15, 10, 6, 5, 9, 14,
     13, 8, 4, 0, 1, 40, 41, 36, 37, 38, 39, 2, 3, 7, 11, 16, 22, 23, 17]
  | true, true, false =>
    [18, 12, 13, 14, 20, 19, 24, 28, 32, 33, 29, 25, 26, 30, 34, 35, 31, 27, 22, 21, 15, 10,
     6, 5, 9, 8, 4, 0, 1, 40, 41, 36, 37, 38, 39, 2, 3, 7, 11, 16, 17, 23]
  | false, false, _ =>
    [12, 18, 19, 20, 14, 13, 8, 4, 0, 1, 5, 9, 10, 6, 2, 3, 7, 11, 16, 15, 21, 26, 30, 29, 25,
     24, 28, 32, 33, 42, 47, 46, 45, 44, 43, 34, 35, 31, 27, 22, 23, 17]
  | true, false, _ =>
    [18, 12, 13, 14, 9, 8, 4, 0, 1, 5, 6, 2, 3, 7, 11, 10, 15, 21, 26, 30, 29, 25, 20, 19, 24,
     28, 32, 33, 42, 47, 46, 45, 44, 43, 34, 35, 31, 27, 22, 16, 17, 23]

theorem patch_spans (s : Lamp) (b up down : Bool) (h : up || down)
    (hmatch : up → down → (if b then s.2 else s.1) = true) :
    Spans (patch s up down) (23, portY b) (55, portY b) (2 * (up.toNat + down.toNat)) := by
  refine ⟨(visit b up down).map fun k => (patch s true true).getD k (0, 0), ?_⟩
  revert h hmatch
  rcases s with ⟨_ | _, _ | _⟩ <;> cases b <;> cases up <;> cases down <;> decide +kernel

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
