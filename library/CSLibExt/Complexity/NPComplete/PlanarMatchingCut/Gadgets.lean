/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Drawing

/-!
# Reading a matching cut one piece at a time

Triangles do not contribute cut edges. The other pieces are disjoint, so checking
that the cut is a matching can be done separately in each piece.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

open Piece Mode MatchingCut

variable {m n x y i k : ℕ} {gs : List Gate} {g : Gate} {p q : Piece} {u v : Dot}

def Good (m n : ℕ) (p : Piece) :=
  (ends p).Nodup ∧ ∀ d ∈ ends p, Inside m n d

private theorem good_wire (hx : x + 3 ≤ width n) (hy : y ≤ 4 * m) {b : Bool}
    (hp : p ∈ drawWire x y b) : Good m n p := by
  cases b <;> simp only [drawWire, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hp <;> rcases hp with rfl | rfl <;>
    simp [Good, ends, Inside] <;> omega

private theorem good_idle (hx : x + 3 ≤ width n) (hp : p ∈ idle m x) : Good m n p := by
  obtain ⟨y, hy, h⟩ := mem_idle.mp hp
  exact good_wire hx hy h

private theorem mem_cell {o : Mode} : p ∈ cell x i o ↔
    p ∈ drawWire x (4 * i + 1) (offset o == 1) ∨ p ∈ drawWire x (4 * i + 2) (offset o == 2) ∨
    p ∈ drawWire x (4 * i + 3) (offset o == 3) ∨
    (o ≠ copy ∧ p = switchAt x (4 * i + offset o) (swaps o)) := by
  by_cases h : o = copy <;> simp [cell, h]

private theorem good_switch (hx : x + 3 ≤ width n) (hy : 0 < y) (ht : y < 4 * m) (b : Bool) :
    Good m n (switchAt x y b) := by
  cases b <;> simp [Good, switchAt, ends, Inside] <;> omega

theorem good_piece (hp : p ∈ pieces m gs) : Good m gs.length p := by
  rcases mem_pieces.mp hp with hp | ⟨k, hk, hp⟩ | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
  · exact good_idle (by unfold width; omega) hp
  · have hx : 6 * k + 3 + 3 ≤ width gs.length := by unfold width; omega
    rcases mem_stage.mp hp with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨_, i, hi, rfl⟩ | hp
    · exact good_wire hx (by omega) hp
    · rcases mem_cell.mp hp with h | h | h | ⟨h, rfl⟩
      · exact good_wire hx (by omega) h
      · exact good_wire hx (by omega) h
      · exact good_wire hx (by omega) h
      · have ho : 0 < offset (mode gs[k] i) ∧ offset (mode gs[k] i) ≤ 3 := by
          generalize mode gs[k] i = o at h ⊢
          cases o <;> first | decide | contradiction
        exact good_switch hx (by omega) (by omega) _
    · simp [contact, Good, ends, Inside]; omega
    · exact good_idle (by unfold width; omega) hp
  · simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Good, ends, Inside, width] <;> omega
  · have h : capSide gs.length i ≤ width gs.length := by unfold capSide; split <;> omega
    simp only [cap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [Good, ends, Inside] <;> omega

private theorem tie_wire {b : Bool} (h : p ∈ drawWire x y b) : IsTie p := by
  cases b <;> simp only [drawWire, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> trivial
  · subst p; trivial

private theorem tie_idle (h : p ∈ idle m x) : IsTie p := by
  obtain ⟨_, _, h⟩ := mem_idle.mp h
  exact tie_wire h

-- All possibly bichromatic pieces at a step have the same offset modulo four.
def shift : Gate → ℕ
  | .exchange .test => 4
  | .exchange .low => 1
  | .exchange .middle => 2
  | .exchange .high => 3
  | .mix s _ => if s then 3 else 1

def active (g : Gate) (k i : ℕ) : Piece :=
  if isTest g then contact (6 * k + 3) i
  else switchAt (6 * k + 3) (4 * i + shift g) (swaps (mode g i))

private theorem active_piece (hp : p ∈ pieces m gs) (hn : ¬ IsTie p) :
    ∃ k, ∃ hk : k < gs.length, ∃ i, p = active gs[k] k i := by
  rcases mem_pieces.mp hp with hp | ⟨k, hk, hp⟩ | ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
  · exact (hn (tie_idle hp)).elim
  · refine ⟨k, hk, ?_⟩
    rcases mem_stage.mp hp with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨h, i, hi, rfl⟩ | hp
    · exact (hn (tie_wire hp)).elim
    · rcases mem_cell.mp hp with h | h | h|⟨h, rfl⟩
      · exact (hn (tie_wire h)).elim
      · exact (hn (tie_wire h)).elim
      · exact (hn (tie_wire h)).elim
      refine ⟨i, ?_⟩
      generalize gs[k] = g at h ⊢
      cases g with
      | exchange e => cases e <;> simp_all [mode, active, shift, isTest, offset]
      | mix s en => cases s <;> cases he : en i <;>
          simp_all [mode, active, shift, isTest, offset]
    · exact ⟨i, by simp [active, h]⟩
    · exact (hn (tie_idle hp)).elim
  · simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hn trivial).elim
  · simp only [cap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact (hn trivial).elim

private theorem active_box (h : u ∈ ends (active g k i)) :
    6 * k + 3 ≤ u.1 ∧ u.1 ≤ 6 * k + 6 ∧ 4 * i + shift g ≤ u.2 + 1 ∧ u.2 ≤ 4 * i + shift g + 1 := by
  unfold active at h
  split at h
  · rename_i he
    have hs : shift g = 4 := by
      cases g with
      | exchange e => cases e <;> simp [isTest, shift] at he ⊢
      | mix s en => simp [isTest] at he
    simp only [contact, ends, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> dsimp <;> omega
  · unfold switchAt at h
    split at h <;> simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · rcases h with rfl | rfl | rfl <;> dsimp <;> omega

theorem pieces_separated (hp : p ∈ pieces m gs) (hq : q ∈ pieces m gs)
    (hp' : ¬ IsTie p) (hq' : ¬ IsTie q) (hu : u ∈ ends p) (hv : u ∈ ends q) : p = q := by
  obtain ⟨k, hk, i, rfl⟩ := active_piece hp hp'
  obtain ⟨l, hl, j, rfl⟩ := active_piece hq hq'
  have h := active_box hu
  have h' := active_box hv
  obtain rfl : k = l := by omega
  obtain rfl : i = j := by omega
  rfl

def Meets (p : Piece) (u v : Dot) := (u, v) ∈ edges p ∨ (v, u) ∈ edges p

theorem endpoints (h : Meets p u v) : u ∈ ends p ∧ v ∈ ends p := by
  cases p <;> simp [Meets, edges, ends] at * <;> grind

def Safe (p : Piece) (c : Dot → Bool) :=
  ∀ a b d, Meets p a b → Meets p a d → c b ≠ c a → c d ≠ c a → b = d

private theorem safe_iff (h : (ends p).Nodup) (c : Dot → Bool) : Safe p c ↔ Holds c p := by
  cases p with
  | tri a b d =>
    simp only [ends, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or] at h
    constructor
    · intro hs
      have ha := hs a b d (by simp [Meets, edges]) (by simp [Meets, edges])
      have hb := hs b d a (by simp [Meets, edges]) (by simp [Meets, edges])
      have hd := hs d a b (by simp [Meets, edges]) (by simp [Meets, edges])
      unfold Holds
      cases e₁ : c a <;> cases e₂ : c b <;> cases e₃ : c d <;> grind
    · simp [Holds, Safe, Meets, edges]; grind
  | path a b d =>
    simp only [ends, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or] at h
    constructor
    · intro hs
      have hb := hs b a d (by simp [Meets, edges]) (by simp [Meets, edges])
      simp [Holds, between]; grind
    · simp [Holds, Safe, Meets, edges, between]; grind
  | quad a b d e =>
    simp only [ends, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or] at h
    constructor
    · intro hs
      have ha := hs a e b (by simp [Meets, edges]) (by simp [Meets, edges])
      have hb := hs b a d (by simp [Meets, edges]) (by simp [Meets, edges])
      have hd := hs d b e (by simp [Meets, edges]) (by simp [Meets, edges])
      have he := hs e d a (by simp [Meets, edges]) (by simp [Meets, edges])
      simp [Holds, square, between]; grind
    · intro hc u v w huv huw hv hw
      simp only [Meets, edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv huw
      simp only [Holds, square, between] at hc
      rcases huv with (h | h | h | h)|(h | h | h | h) <;> grind

private theorem not_tie {c : Dot → Bool} (h : Holds c p) (he : Meets p u v) (hne : c v ≠ c u) :
    ¬ IsTie p := by
  cases p <;> simp [IsTie, Holds, Meets, edges] at *
  grind

abbrev Idx (m : ℕ) (gs : List Gate) := Fin (order m gs.length)

theorem board_adj {a b : Idx m gs} : (Graph (boardGraph m gs)).Adj a b ↔
    a ≠ b ∧ ∃ p ∈ pieces m gs, Meets p (point m a) (point m b) := by
  refine (canonical_adj (N := order m gs.length) (es := raw m gs) (u := a) (v := b)).trans ?_
  apply and_congr_right
  intro _
  have pair (x y : Idx m gs) : (x.val, y.val) ∈ raw m gs ↔
      ∃ p ∈ pieces m gs, (point m x, point m y) ∈ edges p := by
    simp only [raw, List.mem_map, List.mem_flatMap, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨p, hp, h⟩, ha, hb⟩
      have huv := endpoints (p := p) (u := u) (v := v) (.inl h)
      have hu := point_number ((good_piece hp).2 _ huv.1)
      have hv := point_number ((good_piece hp).2 _ huv.2)
      refine ⟨p, hp, ?_⟩
      change number m u = x.val at ha
      change number m v = y.val at hb
      rw [← ha, ← hb, hu, hv]
      exact h
    · rintro ⟨p, hp, h⟩
      exact ⟨_, ⟨p, hp, h⟩, number_point m _, number_point m _⟩
  rw [pair a b, pair b a]
  simp only [Meets, and_or_left, exists_or]

def Solution (m : ℕ) (gs : List Gate) := ∃ c : Dot → Bool,
  (∀ p ∈ pieces m gs, Holds c p) ∧ ∃ u, Inside m gs.length u ∧ c u ≠ c (0, 0)

theorem feasible_iff_solution (m : ℕ) (gs : List Gate) :
    MatchingCutFeasible (boardGraph m gs) ↔ Solution m gs := by
  classical
  have h0 : Inside m gs.length (0, 0) := .inl ⟨Nat.zero_le _, Nat.zero_le _⟩
  constructor
  · rintro ⟨c, ⟨u, hu⟩, ⟨v, hv⟩, hs⟩
    change Idx m gs at u v
    let f := fun d : Dot => if h : Inside m gs.length d then c ⟨number m d, number_lt h⟩ else false
    have hf (a : Idx m gs) : f (point m a) = c a := by
      dsimp only [f]
      rw [dite_eq_left (point_inside a.isLt)]
      exact congrArg c (Fin.ext (number_point m _))
    refine ⟨f, fun p hp => (safe_iff (good_piece hp).1 f).mp ?_, ?_⟩
    · intro a b d hab had hb hd
      have ha' := (good_piece hp).2 _ (endpoints hab).1
      have hb' := (good_piece hp).2 _ (endpoints hab).2
      have hd' := (good_piece hp).2 _ (endpoints had).2
      let A : Idx m gs := ⟨number m a, number_lt ha'⟩
      let B : Idx m gs := ⟨number m b, number_lt hb'⟩
      let D : Idx m gs := ⟨number m d, number_lt hd'⟩
      have ha₀ : point m A = a := point_number ha'
      have hb₀ : point m B = b := point_number hb'
      have hd₀ : point m D = d := point_number hd'
      rw [← hb₀, ← ha₀, hf, hf] at hb
      rw [← hd₀, ← ha₀, hf, hf] at hd
      have h := hs A B D (board_adj.mpr ⟨fun he => hb (congrArg c he.symm),
        p, hp, by rwa [ha₀, hb₀]⟩) (board_adj.mpr ⟨fun he => hd (congrArg c he.symm),
        p, hp, by rwa [ha₀, hd₀]⟩) hb hd
      exact hb₀.symm.trans ((congrArg (fun j : Idx m gs => point m j) h).trans hd₀)
    · by_cases h : f (0, 0) = true
      · exact ⟨point m v, point_inside v.isLt, by rw [hf, hv, h]; decide⟩
      · exact ⟨point m u, point_inside u.isLt, by rw [hf, hu]; exact Ne.symm h⟩
  · rintro ⟨c, hc, u, hu, h⟩
    let f := fun a : Idx m gs => c (point m a)
    let a : Idx m gs := ⟨number m u, number_lt hu⟩
    let b : Idx m gs := ⟨number m (0, 0), number_lt h0⟩
    have hne : f a ≠ f b := by simp only [f, a, b, point_number hu, point_number h0]; exact h
    have both (v : Bool) : ∃ x, f x = v := by
      by_cases h : f a = v
      · exact ⟨a, h⟩
      · exact ⟨b, by cases v <;> cases ha : f a <;> cases hb : f b <;> grind⟩
    refine ⟨f, both true, both false, ?_⟩
    intro a b d hab had hb hd
    obtain ⟨_, p, hp, he⟩ := board_adj.mp hab
    obtain ⟨_, q, hq, hf⟩ := board_adj.mp had
    have heq := pieces_separated hp hq (not_tie (hc p hp) he hb) (not_tie (hc q hq) hf hd)
      (endpoints he).1 (endpoints hf).1
    subst q
    have := (safe_iff (good_piece hp).1 c).mpr (hc p hp) _ _ _ he hf hb hd
    exact Fin.ext (by simpa only [number_point] using congrArg (number m) this)

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
