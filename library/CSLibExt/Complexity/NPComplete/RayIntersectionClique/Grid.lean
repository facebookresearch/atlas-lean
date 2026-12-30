/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Independent choices in a dense satisfiability tile

Each Boolean signal runs round an even cycle, with one pair of consecutive vertices per tap.
The other vertices form one clique per clause, linked to the falsifying values of its literals.
At full score each group contributes one vertex, and all taps of a signal have the same phase.
Fourteen NAND gates carry the north bit south and accumulate a clause from west to east.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Grid

/-- Sign and presence of a literal, and whether the west and east boundaries are pinned. -/
structure Mode where
  neg : Bool
  present : Bool
  left : Bool
  right : Bool

/-- The required east signal from the two inputs of a tile. -/
def east (m : Mode) (w n : Bool) : Bool := w || (m.present && (n ^^ m.neg))

/-- A choice of vertices contains no two endpoints of an edge in `es`. -/
def Safe (es : List (ℕ × ℕ)) (f : ℕ → Bool) : Prop :=
  ∀ e ∈ es, f e.1 = true → f e.2 = false

/-- The two positions of a Boolean tap starting at position `i` encode `b`. -/
def Tap (f : ℕ → Bool) (i : ℕ) (b : Bool) : Prop := f i = !b ∧ f (i + 1) = b

/-- Even positions of the taps for each of the seventeen signals, in cyclic order. -/
def rings : List (List ℕ) := [
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18],
  [20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40],
  [42, 44, 46, 48, 50, 52, 54],
  [56, 58, 60, 62, 64],
  [66, 68, 70, 72, 74],
  [76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96],
  [98, 100, 102, 104, 106, 108, 110],
  [112, 114, 116, 118, 120],
  [122, 124, 126, 128, 130],
  [132, 134, 136, 138, 140],
  [142, 144, 146, 148, 150, 152, 154],
  [156, 158, 160, 162, 164],
  [166, 168, 170, 172, 174],
  [176, 178, 180, 182],
  [184, 186, 188],
  [190, 192, 194, 196, 198],
  [200, 202, 204, 206, 208]]

/-- A literal vertex, the start of its tap, its signal's first tap and its polarity code. -/
abbrev Lit := ℕ × ℕ × ℕ × ℕ

/-- The clauses of the NAND gates, then the three unit clauses for the two borders and flag.
Polarity codes 0 and 1 indicate fixed falsifying bits, 2 and 3 toggle with the sign, and
4, 5 and 6 are the west, east and presence pins. -/
def clauses : List (List Lit) := [
  [(210, 16, 0, 1), (211, 20, 20, 1), (212, 54, 42, 1)],
  [(213, 14, 0, 0), (214, 42, 42, 0)],
  [(215, 22, 20, 0), (216, 52, 42, 0)],
  [(217, 12, 0, 1), (218, 44, 42, 1), (219, 64, 56, 1)],
  [(220, 10, 0, 0), (221, 56, 56, 0)],
  [(222, 46, 42, 0), (223, 62, 56, 0)],
  [(224, 24, 20, 1), (225, 50, 42, 1), (226, 74, 66, 1)],
  [(227, 26, 20, 0), (228, 72, 66, 0)],
  [(229, 48, 42, 0), (230, 66, 66, 0)],
  [(231, 60, 56, 1), (232, 68, 66, 1), (233, 94, 76, 1)],
  [(234, 58, 56, 0), (235, 96, 76, 0)],
  [(236, 70, 66, 0), (237, 92, 76, 0)],
  [(238, 28, 20, 1), (239, 90, 76, 1), (240, 110, 98, 1)],
  [(241, 30, 20, 0), (242, 108, 98, 0)],
  [(243, 88, 76, 0), (244, 98, 98, 0)],
  [(245, 32, 20, 1), (246, 106, 98, 1), (247, 120, 112, 1)],
  [(248, 34, 20, 0), (249, 118, 112, 0)],
  [(250, 104, 98, 0), (251, 112, 112, 0)],
  [(252, 86, 76, 1), (253, 100, 98, 1), (254, 130, 122, 1)],
  [(255, 84, 76, 0), (256, 122, 122, 0)],
  [(257, 102, 98, 0), (258, 128, 122, 0)],
  [(259, 114, 112, 1), (260, 126, 122, 1), (261, 138, 132, 1)],
  [(262, 116, 112, 0), (263, 136, 132, 0)],
  [(264, 124, 122, 0), (265, 140, 132, 0)],
  [(266, 8, 0, 1), (267, 76, 76, 1), (268, 150, 142, 1)],
  [(269, 6, 0, 0), (270, 152, 142, 0)],
  [(271, 78, 76, 0), (272, 148, 142, 0)],
  [(273, 4, 0, 1), (274, 154, 142, 1), (275, 162, 156, 1)],
  [(276, 2, 0, 0), (277, 164, 156, 0)],
  [(278, 142, 142, 0), (279, 160, 156, 0)],
  [(280, 80, 76, 1), (281, 146, 142, 1), (282, 172, 166, 1)],
  [(283, 82, 76, 0), (284, 170, 166, 0)],
  [(285, 144, 142, 0), (286, 174, 166, 0)],
  [(287, 158, 156, 1), (288, 166, 166, 1), (289, 180, 176, 1)],
  [(290, 156, 156, 0), (291, 182, 176, 0)],
  [(292, 168, 166, 0), (293, 178, 176, 0)],
  [(294, 38, 20, 3), (295, 188, 184, 1), (296, 196, 190, 1)],
  [(297, 36, 20, 2), (298, 198, 190, 0)],
  [(299, 184, 184, 0), (300, 194, 190, 0)],
  [(301, 134, 132, 0), (302, 190, 190, 1), (303, 206, 200, 1)],
  [(304, 132, 132, 1), (305, 208, 200, 0)],
  [(306, 192, 190, 0), (307, 204, 200, 0)],
  [(308, 0, 0, 4)],
  [(309, 200, 200, 5)],
  [(310, 186, 184, 6)]]

/-- Disjoint groups: a pair for each tap and a clique for each clause. -/
def groups : List (List ℕ) :=
  rings.flatten.map (fun u => [u, u + 1]) ++ clauses.map (List.map Prod.fst)

/-- Pair each list entry with every later entry in the group. -/
def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ pairs xs

/-- Every tap's true vertex conflicts with the next tap's false vertex. -/
def links (xs : List ℕ) :=
  (xs.zip (xs.rotate 1)).map fun p => (p.1 + 1, p.2)

/-- Codes 1 through 6 select conditions on the mode. All other codes enable the link
unconditionally. -/
def on (m : Mode) (k : ℕ) : Bool :=
  match k with
  | 1 => m.neg
  | 2 => !m.neg
  | 3 => m.left
  | 4 => m.right
  | 5 => m.present
  | 6 => !m.present
  | _ => true

/-- Tap endpoint and activation code for each possible falsifying choice. -/
def choices (code : ℕ) : List (Bool × ℕ) :=
  match code with
  | 0 => [(false, 0)]
  | 1 => [(true, 0)]
  | 2 => [(false, 2), (true, 1)]
  | 3 => [(false, 1), (true, 2)]
  | 4 => [(true, 3)]
  | 5 => [(false, 4)]
  | _ => [(false, 5), (true, 6)]

/-- Internal edges before routing, with the activation code in the last field. -/
def logical : List (ℕ × ℕ × ℕ) :=
  (groups.flatMap pairs ++ rings.flatMap links).map (fun p => (p.1, p.2, 0)) ++
    clauses.flatten.flatMap fun l => (choices l.2.2.2).map fun p =>
      (l.1, l.2.1 + p.1.toNat, p.2)

/-- Keep exactly the constraints enabled in the given tile. -/
def edges (m : Mode) := (logical.filter fun e => on m e.2.2).map fun e => (e.1, e.2.1)

/-- Concatenating the 150 groups gives exactly the first 311 vertex indices in order. -/
theorem cover : groups.flatten = List.range 311 ∧ groups.length = 150 := by decide +kernel

private theorem pair_bound {f : ℕ → Bool} {xs : List ℕ} (h : Safe (pairs xs) f) :
    xs.countP f ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons]
    by_cases hx : f x = true
    · have hzero : xs.countP f = 0 := by
        apply List.countP_eq_zero.mpr
        intro y hy
        have he := h (x, y) (by
          rw [pairs]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)) hx
        exact Bool.eq_false_iff.mp he
      simp [hzero, hx]
    · have := ih fun e he => h e (by rw [pairs]; exact List.mem_append_right _ he)
      simp [hx, this]

private theorem saturated {f : ℕ → Bool} {gs : List (List ℕ)}
    (h : ∀ xs ∈ gs, Safe (pairs xs) f) :
    gs.flatten.countP f ≤ gs.length ∧ (gs.length ≤ gs.flatten.countP f →
      ∀ xs ∈ gs, xs.countP f = 1) := by
  induction gs with
  | nil => simp
  | cons xs gs ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨hl, hs⟩ := ih h.2
    have := pair_bound h.1
    rw [List.flatten_cons, List.countP_append, List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, fun h => ⟨by omega, hs (by omega)⟩⟩

private theorem hard_edges {m : Mode} {f : ℕ → Bool} (h : Safe (edges m) f) :
    (∀ xs ∈ groups, Safe (pairs xs) f) ∧ (∀ xs ∈ rings, Safe (links xs) f) := by
  have hall : Safe (groups.flatMap pairs ++ rings.flatMap links) f := by
    intro e he
    apply h e
    exact List.mem_map.mpr ⟨(e.1, e.2, 0), List.mem_filter.mpr ⟨List.mem_append_left _
      (List.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩, rfl⟩
  exact ⟨fun xs hx e he => hall e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨xs, hx, he⟩)),
    fun xs hx e he => hall e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨xs, hx, he⟩))⟩

/-- No independent choice in the logical tile can exceed 150 vertices. -/
theorem score_le {m : Mode} {f : ℕ → Bool} (h : Safe (edges m) f) :
    (List.range 311).countP f ≤ 150 := by
  rw [← cover.1, ← cover.2]
  exact (saturated (hard_edges h).1).1

private theorem cycle_phase {f : ℕ → Bool} {r : List ℕ}
    (ht : ∀ i ∈ r, Tap f i (f (i + 1))) (he : Safe (links r) f) :
    ∀ i ∈ r, f (i + 1) = f (r.headD 0 + 1) := by
  have hmono (i j : ℕ) (h : (i, j) ∈ r.zip (r.rotate 1)) (hj : j ∈ r) :
      f (i + 1) = true → f (j + 1) = true := by
    have t := ht j hj
    have s := he (i + 1, j) (List.mem_map.mpr ⟨(i, j), h, rfl⟩)
    simp only [Tap] at t
    simpa [t.1] using s
  cases r with
  | nil => simp
  | cons u us =>
    have walk (a b : ℕ) (l : List ℕ)
        (h : (a :: l).zip (l ++ [b]) ⊆ (u :: us).zip ((u :: us).rotate 1))
        (hs : l ++ [b] ⊆ u :: us) (ha : f (a + 1) = true) :
        ∀ i ∈ l ++ [b], f (i + 1) = true := by
      induction l generalizing a with
      | nil => simpa using hmono a b (h (by simp)) (hs (by simp)) ha
      | cons x xs ih =>
        rw [List.cons_append, List.forall_mem_cons]
        have hx := hmono a x (h (by simp)) (hs (by simp)) ha
        refine ⟨hx, ih x ?_ ?_ hx⟩
        · exact fun _ he => h (List.Mem.tail _ he)
        · exact fun _ he => hs (List.Mem.tail _ he)
    have hrot : (u :: us).rotate 1 = us ++ [u] := by simp
    have hh := walk u u us (by rw [hrot]) (by intro i hi; simp at hi ⊢; tauto)
    intro i hi
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    apply Bool.eq_iff_iff.mpr
    refine ⟨fun h => ?_, fun h => hh h i (List.mem_append_left _ hi)⟩
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hi
    have hsub : (i :: r).zip (r ++ [u]) ⊆
        (u :: (l ++ i :: r)).zip ((u :: (l ++ i :: r)).rotate 1) := by
      rw [hrot, List.append_assoc, List.cons_append]
      have e : u :: (l ++ i :: r) = (u :: l) ++ i :: r := rfl
      rw [e, show l ++ i :: (r ++ [u]) = (l ++ [i]) ++ (r ++ [u]) by simp,
        List.zip_append (by simp : (u :: l).length = (l ++ [i]).length)]
      exact List.subset_append_right _ _
    exact walk i u r hsub (by intro j hj; simp at hj ⊢; tauto) h u (by simp)

private def gates : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (0, 20, 42, 1, 0),
  (0, 42, 56, 1, 0),
  (20, 42, 66, 1, 0),
  (56, 66, 76, 1, 0),
  (20, 76, 98, 1, 0),
  (20, 98, 112, 1, 0),
  (76, 98, 122, 1, 0),
  (112, 122, 132, 1, 0),
  (0, 76, 142, 1, 0),
  (0, 142, 156, 1, 0),
  (76, 142, 166, 1, 0),
  (156, 166, 176, 1, 0),
  (20, 184, 190, 3, 2),
  (132, 190, 200, 0, 1)]

private def gate (g : ℕ × ℕ × ℕ × ℕ × ℕ) : List (List (ℕ × ℕ)) :=
  let (a, b, z, pos, neg) := g
  [[(a, pos), (b, 1), (z, 1)], [(a, neg), (z, 0)], [(b, 0), (z, 0)]]

private def rule (m : Mode) (b : Bool) (code : ℕ) : Prop :=
  ∀ p ∈ choices code, on m p.2 = true → b ≠ p.1

private def Holds (m : Mode) (b : ℕ → Bool) (c : List (ℕ × ℕ)) : Prop :=
  ∃ p ∈ c, rule m (b p.1) p.2

private theorem read_gate (m : Mode) (b : ℕ → Bool) (a d z u v : ℕ)
    (hp : (u, v) = (1, 0) ∨ (u, v) = (0, 1) ∨ (u, v) = (3, 2))
    (h : ∀ c ∈ gate (a, d, z, u, v), Holds m b c) :
    b z = !((if u = 1 then b a else if u = 0 then !(b a) else b a ^^ m.neg) && b d) := by
  rcases hp with h' | h' | h' <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h' <;>
    simp only [gate, List.forall_mem_cons, Holds, List.exists_mem_cons_iff, List.not_mem_nil,
      false_and, exists_const_iff, rule, choices, on] at h <;>
    cases hn : m.neg <;> simp [hn] at h ⊢ <;> grind

private theorem circuit (m : Mode) (b : ℕ → Bool)
    (h : ∀ c ∈ gates.flatMap gate, Holds m b c) :
    b 176 = b 20 ∧ b 200 = (b 0 || (b 184 && (b 20 ^^ m.neg))) := by
  have hs (a d z u v : ℕ) (hg : (a, d, z, u, v) ∈ gates)
      (hp : (u, v) = (1, 0) ∨ (u, v) = (0, 1) ∨ (u, v) = (3, 2)) :=
    read_gate m b a d z u v hp (fun c hc => h c (List.mem_flatMap.mpr ⟨_, hg, hc⟩))
  have e0 := hs 0 20 42 1 0 (by decide) (by decide)
  have e1 := hs 0 42 56 1 0 (by decide) (by decide)
  have e2 := hs 20 42 66 1 0 (by decide) (by decide)
  have e3 := hs 56 66 76 1 0 (by decide) (by decide)
  have e4 := hs 20 76 98 1 0 (by decide) (by decide)
  have e5 := hs 20 98 112 1 0 (by decide) (by decide)
  have e6 := hs 76 98 122 1 0 (by decide) (by decide)
  have e7 := hs 112 122 132 1 0 (by decide) (by decide)
  have e8 := hs 0 76 142 1 0 (by decide) (by decide)
  have e9 := hs 0 142 156 1 0 (by decide) (by decide)
  have e10 := hs 76 142 166 1 0 (by decide) (by decide)
  have e11 := hs 156 166 176 1 0 (by decide) (by decide)
  have e12 := hs 20 184 190 3 2 (by decide) (by decide)
  have e13 := hs 132 190 200 0 1 (by decide) (by decide)
  simp only [e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0, ↓reduceIte]
  cases b 0 <;> cases b 20 <;> cases b 184 <;> cases m.neg <;> decide

private theorem sound_logic {m : Mode} {f : ℕ → Bool} (h : Safe (edges m) f)
    (hscore : 150 ≤ (List.range 311).countP f) :
    ∃ w n, Tap f 18 w ∧ Tap f 40 n ∧ Tap f 176 n ∧ Tap f 202 (east m w n) ∧
      (m.left → w = false) ∧ (m.right → east m w n = true) := by
  have full := (saturated (hard_edges h).1).2 (by rw [cover.1, cover.2]; exact hscore)
  let b := fun i => f (i + 1)
  have ht {r : List ℕ} (hr : r ∈ rings) (i : ℕ) (hi : i ∈ r) : Tap f i (b (r.headD 0)) := by
    have hp (j : ℕ) (hj : j ∈ r) : Tap f j (f (j + 1)) := by
      have h₀ := full [j, j + 1] (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_flatten.mpr ⟨r, hr, hj⟩, rfl⟩))
      unfold Tap
      cases e : f j <;> cases e' : f (j + 1) <;> simp [e, e'] at h₀ ⊢
    unfold b
    rw [← cycle_phase hp ((hard_edges h).2 r hr) i hi]
    exact hp i hi
  have trace : clauses.flatten.all (fun l => rings.any fun r =>
      r.headD 0 == l.2.2.1 && r.contains l.2.1) = true := by decide +kernel
  have sat : ∀ c ∈ clauses.map (List.map fun l => (l.2.2.1, l.2.2.2)), Holds m b c := by
    rintro c hc
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hc
    have htone := full _ (List.mem_append_right _ (List.mem_map.mpr ⟨ls, hls, rfl⟩))
    have hpos : 0 < (ls.map Prod.fst).countP f := by rw [htone]; decide
    obtain ⟨v, hv, hv'⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    have hl' := List.mem_flatten.mpr ⟨ls, hls, hl⟩
    obtain ⟨r, hr, htest⟩ := List.any_eq_true.mp (List.all_eq_true.mp trace l hl')
    obtain ⟨hhead, hmem⟩ := Bool.and_eq_true_iff.mp htest
    have ht' := ht hr l.2.1 (List.contains_iff_mem.mp hmem)
    rw [beq_iff_eq.mp hhead] at ht'
    refine ⟨(l.2.2.1, l.2.2.2), List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
    intro p hp ha he
    have hz := h (l.1, l.2.1 + p.1.toNat) (by
      apply List.mem_map.mpr
      refine ⟨(l.1, l.2.1 + p.1.toNat, p.2), List.mem_filter.mpr ⟨?_, ha⟩, rfl⟩
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨l, hl', List.mem_map.mpr ⟨p, hp, rfl⟩⟩)) hv'
    change b l.2.2.1 = p.1 at he
    rw [he] at ht'
    cases he' : p.1 <;> simp [Tap, he'] at ht' hz <;> grind
  have heq : clauses.map (List.map fun l => (l.2.2.1, l.2.2.2)) =
      gates.flatMap gate ++ [[(0, 4)], [(200, 5)], [(184, 6)]] := by decide +kernel
  rw [heq, List.forall_mem_append] at sat
  obtain ⟨hc, hpin⟩ := sat
  obtain ⟨hs, he⟩ := circuit m b hc
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hpin
  have hW : m.left → b 0 = false := by simpa [Holds, rule, choices, on] using hpin.1
  have hE : m.right → b 200 = true := by simpa [Holds, rule, choices, on] using hpin.2.1
  have hd : b 184 = m.present := by
    have := hpin.2.2
    cases h₁ : m.present <;> cases h₂ : b 184 <;> simp [Holds, rule, choices, on, h₁, h₂] at *
  rw [hd] at he
  change b 200 = east m (b 0) (b 20) at he
  refine ⟨b 0, b 20, ?_, ?_, ?_, ?_, hW, fun h => he.symm.trans (hE h)⟩
  · exact ht (r := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18]) (by decide) 18 (by decide)
  · exact ht (r := [20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40]) (by decide) 40 (by decide)
  · rw [← hs]
    exact ht (r := [176, 178, 180, 182]) (by decide) 176 (by decide)
  · rw [← he]
    exact ht (r := [200, 202, 204, 206, 208]) (by decide) 202 (by decide)

-- A compact witness for each choice of the two inputs, sign and presence flag.
private def pattern (m : Mode) (w n : Bool) : ℕ :=
  match m.neg, m.present, w, n with
  | false, false, false, false =>
    0x7594563163456316345631634555aa9555aaaaaaaa955aaaaaaaa955555aaaaaaaa95555555555
  | false, false, false, true =>
    0x7592a52c62c564a94b252c62c555aa95aa556aaaaa955aaaaa5556aaaaa556aaaaaaaaaaa55555
  | false, false, true, false =>
    0x7634564a94b252c62c58b1592aaaaa9555aaaaa5556aa556aaaaaaaaaaaaa955aaa955555aaaaa
  | false, false, true, true =>
    0x763298b159298b1592964a94b2aaaa95aaaa955aaaaaaaa955aaa955555aaaaa5556aaaaaaaaaa
  | false, true, false, false =>
    0x758c563163456316345631634555aaaa55aaaaaaaa955aaaaaaaa955555aaaaaaaa95555555555
  | false, true, false, true =>
    0x794b252c62c564a94b252c62c6aa556aaa556aaaaa955aaaaa5556aaaaa556aaaaaaaaaaa55555
  | false, true, true, false =>
    0x762c564a94b252c62c58b1592aaaaaaa55aaaaa5556aa556aaaaaaaaaaaaa955aaa955555aaaaa
  | false, true, true, true =>
    0x7a2b18b159298b1592964a94b2aa556aaaaa955aaaaaaaa955aaa955555aaaaa5556aaaaaaaaaa
  | true, false, false, false =>
    0x7592963163456316345631634555aa9555aaaaaaaa955aaaaaaaa955555aaaaaaaa95555555555
  | true, false, false, true =>
    0x7594652c62c564a94b252c62c555aa95aa556aaaaa955aaaaa5556aaaaa556aaaaaaaaaaa55555
  | true, false, true, false =>
    0x7632964a94b252c62c58b1592aaaaa9555aaaaa5556aa556aaaaaaaaaaaaa955aaa955555aaaaa
  | true, false, true, true =>
    0x763458b159298b1592964a94b2aaaa95aaaa955aaaaaaaa955aaa955555aaaaa5556aaaaaaaaaa
  | true, true, false, false =>
    0x794b1631634563163456316346aa556a55aaaaaaaa955aaaaaaaa955555aaaaaaaa95555555555
  | true, true, false, true =>
    0x758c652c62c564a94b252c62c555aaaaaa556aaaaa955aaaaa5556aaaaa556aaaaaaaaaaa55555
  | true, true, true, false =>
    0x7a2b164a94b252c62c58b1592aaa556a55aaaaa5556aa556aaaaaaaaaaaaa955aaa955555aaaaa
  | true, true, true, true =>
    0x762c58b159298b1592964a94b2aaaaaaaaaa955aaaaaaaa955aaa955555aaaaa5556aaaaaaaaaa

private def witness (m : Mode) (w n : Bool) (i : ℕ) : Bool := (pattern m w n).testBit i

private def checkWitness (m : Mode) (w n : Bool) : Bool :=
  let f := witness m w n
  let ok (u : ℕ) (b : Bool) := (f u == !b) && (f (u + 1) == b)
  ((m.left && w) || (m.right && !east m w n)) ||
    ((edges m).all (fun e => !(f e.1 && f e.2)) &&
      (List.range 311).countP f == 150 && ok 18 w && ok 40 n && ok 176 n && ok 202 (east m w n))

private theorem checked (m : Mode) (w n : Bool) : checkWitness m w n = true := by
  obtain ⟨a, b, c, d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;> cases w <;> cases n <;> decide +kernel

/-- For any mode, an independent selection of at least 150 of the first 311 vertices has west
and north phases at 18 and 40, repeats north at 176, and computes `east` at 202, respecting
both active pins. Conversely every pair of inputs respecting the pins admits such a selection
of exactly 150 vertices. -/
theorem tile (m : Mode) :
    (∀ f, Safe (edges m) f → 150 ≤ (List.range 311).countP f →
      ∃ w n, Tap f 18 w ∧ Tap f 40 n ∧ Tap f 176 n ∧ Tap f 202 (east m w n) ∧
        (m.left → w = false) ∧ (m.right → east m w n = true)) ∧
    (∀ w n, (m.left → w = false) → (m.right → east m w n = true) →
      ∃ f, Safe (edges m) f ∧ (List.range 311).countP f = 150 ∧
        Tap f 18 w ∧ Tap f 40 n ∧ Tap f 176 n ∧ Tap f 202 (east m w n)) := by
  refine ⟨fun _ => sound_logic, fun w n hw he => ⟨witness m w n, ?_⟩⟩
  have h := checked m w n
  have h₁ : (m.left && w) = false := by cases e : m.left <;> simp [hw, e] at *
  have h₂ : (m.right && !east m w n) = false := by cases e : m.right <;> simp [he, e] at *
  simp only [checkWitness, h₁, h₂, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at h
  simp only [and_assoc] at h
  refine ⟨?_, by simpa only [Tap, and_assoc] using h.2⟩
  intro e he hx
  simpa [hx] using h.1 e he

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Grid
