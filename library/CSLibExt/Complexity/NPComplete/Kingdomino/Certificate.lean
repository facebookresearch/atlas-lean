/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Grow

/-!
# Local placement certificates for KINGDOMINO

A selector is specified once in relative coordinates. Translate it by a multiple of twelve,
relabel its nonzero colors, and retain color zero for the common rail. A rank on local
coordinates witnesses connectivity independently of the order of placement.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local

open Selector

/-- Local position and color of one cell. -/
abbrev Dot := (ℤ × ℤ) × ℕ

/-- Horizontal displacement of a selector position. -/
def shift (i : ℕ) (u : ℤ × ℤ) := (12 * (i : ℤ) + u.1, u.2)

/-- Color zero is shared by all selectors. -/
def ink (i x : ℕ) := if x = 0 then 0 else 10000 * i + x

/-- A local cell translated to selector `i`. -/
def put (i : ℕ) (d : Dot) : PlacedCell := (shift i d.1, ink i d.2, ink i d.2 % 2)

/-- Read a local placement diagram as a sequence of dominoes. -/
def tiles (i : ℕ) (L : List (Dot × Dot)) := L.map fun d => tile (ink i d.1.2) (ink i d.2.2)

/-- The local cells in placement order. -/
def dots (L : List (Dot × Dot)) := L.flatMap fun d => [d.1, d.2]

/-- Relative side adjacency. -/
abbrev Side (u v : ℤ × ℤ) : Prop :=
  (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∧ u.2 = v.2 ∨
    (u.2 + 1 = v.2 ∨ v.2 + 1 = u.2) ∧ u.1 = v.1

/-- A local side remains a side on the final board. -/
theorem side {u v} (i : ℕ) (h : Side u v) : boardGraph.Adj (shift i u) (shift i v) := by
  apply adj_of_step
  simp only [shift]
  unfold Side at h
  omega

/-- The position `(x, y)` lies in the strip `4 ≤ x ≤ 10` at height `y > 0`. -/
abbrev InRect (u : ℤ × ℤ) := 4 ≤ u.1 ∧ u.1 ≤ 10 ∧ 0 < u.2

/-- There exists a cell in `L` of the same color as `p` sharing a side with `p`. -/
abbrev Match (L : List Dot) (p : Dot) := ∃ q ∈ L, p.2 = q.2 ∧ Side p.1 q.1

/-- The empty list passes. For each pair, check that the endpoints share a side, both lie in
`InRect`, neither position occurs in `L`, and at least one endpoint shares a side with a
same-color cell of `L`. Check the rest after appending the pair to `L`. -/
def legal (L : List Dot) : List (Dot × Dot) → Bool
  | [] => true
  | (p, q) :: t =>
    decide (Side p.1 q.1 ∧ InRect p.1 ∧ InRect q.1 ∧
      (∀ z ∈ L, z.1 ≠ p.1 ∧ z.1 ≠ q.1) ∧ (Match L p ∨ Match L q)) &&
      legal (L ++ [p, q]) t

variable {i : ℕ} {B : List PlacedCell} {L : List Dot}

private theorem match_board {p} (h : Match L p) (sub : L.map (put i) ⊆ B) :
    Touches B (shift i p.1) (ink i p.2) := by
  obtain ⟨q, hq, e, a⟩ := h
  exact Or.inr ⟨_, sub (List.mem_map.mpr ⟨_, hq, rfl⟩), side i a, congrArg (ink i) e.symm⟩

/-- The old board contains each prescribed cell and leaves the rest of the rectangle vacant. -/
def Supports (i : ℕ) (L : List Dot) (B : List PlacedCell) :=
  L.map (put i) ⊆ B ∧ ∀ u, InRect u → (∀ z ∈ L, z.1 ≠ u) → Free B (shift i u)

/-- **Soundness of local moves.** Suppose `B` supports `L` at offset `i`: it contains the
translated cells of `L` and leaves every other site of the translated rectangle free. If
`legal L t` succeeds, the tiles of `t` can be played from `B` at that offset, appending
exactly the translated cells of `t` in order. -/
theorem play {t : List (Dot × Dot)} (init : Supports i L B) (ok : legal L t) :
    Plays B (tiles i t) (B ++ (dots t).map (put i)) := by
  induction t generalizing B L with
  | nil => simp only [dots, List.flatMap_nil, List.map_nil, List.append_nil]; exact .nil
  | cons a t ih =>
    obtain ⟨p, q⟩ := a
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hadj, hp, hq, vacant, touch⟩, tail⟩ := ok
    obtain ⟨sub, free⟩ := init
    have fp := free _ hp (fun z h => (vacant z h).1)
    have fq := free _ hq (fun z h => (vacant z h).2)
    have move : Move B (tile (ink i p.2) (ink i q.2)) (B ++ [put i p, put i q]) :=
      .put ⟨side i hadj, fp.1, fq.1, fun c hc => ⟨fp.2 c hc, fq.2 c hc⟩,
        touch.imp (fun h => match_board h sub) (fun h => match_board h sub)⟩
    have next : Supports i (L ++ [p, q]) (B ++ [put i p, put i q]) := by
      constructor
      · rw [List.map_append]
        intro c hc
        exact List.mem_append.mpr ((List.mem_append.mp hc).imp_left fun h => sub h)
      · intro u hu z
        simp only [List.forall_mem_append, List.forall_mem_cons] at z
        apply Free.extend (free _ hu z.1)
        · simp only [shift, Ne, Prod.ext_iff] at z ⊢
          exact fun e => z.2.1 ⟨by omega, e.2⟩
        · simp only [shift, Ne, Prod.ext_iff] at z ⊢
          exact fun e => z.2.2.1 ⟨by omega, e.2⟩
    have h := ih next tail
    rw [List.append_assoc] at h
    exact .cons move h

/-- The rank of `(x, y)` is `(x + 10 * y).toNat`. -/
def rank (u : ℤ × ℤ) := (u.1 + 10 * u.2).toNat

/-- The cell has a same-color neighbor with smaller rank. -/
abbrev down (L : List Dot) (p : Dot) : Prop :=
  ∃ r ∈ L, r.2 = p.2 ∧ Side p.1 r.1 ∧ rank r.1 < rank p.1

/-- Every two different cells of a scored color admit a descent from one of the two. -/
def linked (L : List Dot) : Bool := decide (∀ p ∈ L, ∀ q ∈ L, p.2 % 2 ≠ 0 → p.2 = q.2 →
  p.1 = q.1 ∨ down L p ∨ down L q)

/-- Translating a selector preserves distinctions between colors. -/
theorem ink_inj (i : ℕ) : Function.Injective (ink i) := by
  intro x y e
  unfold ink at e
  split_ifs at e <;> omega

private theorem path (ok : linked L) (i : ℕ) (p q : Dot) (hp : p ∈ L) (hq : q ∈ L)
    (h : p.2 % 2 ≠ 0) (e : p.2 = q.2) :
    Route (Occupied (L.map (put i)) (ink i p.2)) (shift i p.1) (shift i q.1) := by
  have occ (r : Dot) (hr : r ∈ L) (er : p.2 = r.2) :
      Occupied (L.map (put i)) (ink i p.2) (shift i r.1) := by
    rw [er]
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  have link : ∀ p ∈ L, ∀ q ∈ L, p.2 % 2 ≠ 0 → p.2 = q.2 →
      p.1 = q.1 ∨ down L p ∨ down L q := of_decide_eq_true ok
  rcases link p hp q hq h e with he | ⟨r, hr, er, a, lt⟩ | ⟨r, hr, er, a, lt⟩
  · rw [he]; exact .refl
  · have t := path ok i r q hr hq (by rwa [er]) (er.trans e)
    rw [er] at t
    exact Relation.ReflTransGen.head ⟨occ _ hp rfl, occ _ hr er.symm, side _ a⟩ t
  · have t := path ok i p r hp hr h (e.trans er.symm)
    exact Relation.ReflTransGen.tail t ⟨occ _ hr (e.trans er.symm), occ _ hq e, (side _ a).symm⟩
termination_by rank p.1 + rank q.1
decreasing_by all_goals omega

/-- **Soundness of local descent.** If `linked L` succeeds, then at every offset the translated
cells have crown counts given by color parity and every crowned color is connected. -/
theorem fits (ok : linked L) (i : ℕ) : Fits (L.map (put i)) := by
  constructor
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hd
    rfl
  · intro c hc hn d hd e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    refine path ok i p q hp hq ?_ (ink_inj i e)
    change ink i p.2 % 2 ≠ 0 at hn
    unfold ink at hn
    split at hn <;> omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction.Local
