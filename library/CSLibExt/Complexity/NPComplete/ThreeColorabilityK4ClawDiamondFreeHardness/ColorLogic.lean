/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFreeHardness.Ports

/-!
# The circuit of Boolean constraints for a list of edges

There is a line of copies for every possible color of each vertex. Position zero
feeds the vertex test and positions `2j + 1`, `2j + 2` feed the two ends of edge
occurrence `j`. No choice of ordering or multiplicity of the input edges matters.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open Cslib.Complexity.Karp

/-- A circuit component indexed by its role at a vertex or edge, with color and position indices
where needed. -/
inductive Box
  | tap (v c i : ℕ)
  | first (v : ℕ)
  | second (v : ℕ)
  | truth (v : ℕ)
  | test (j c : ℕ)
  | unit (j c : ℕ)
  | chain (v c i : ℕ)
  | feed (v c : ℕ)
  | join (v : ℕ)
  | force (v : ℕ)
  | left (j c : ℕ)
  | right (j c : ℕ)
  | fix (j c : ℕ)

/-- A function assigning a pair of vertex labels to each natural-number edge index. -/
abbrev Input := ℕ → ℕ × ℕ

/-- Taps use `copy`. The `first`, `second`, and `test` boxes use `perm`, while `truth` and `unit`
use `one`. The `left` and `right` wires negate signals, and the remaining wires preserve them. -/
def Box.kind : Box → Kind
  | .tap .. => .copy
  | .first .. | .second .. | .test .. => .perm
  | .truth .. | .unit .. => .one
  | .left .. | .right .. => .negated
  | _ => .pos

/-- The box and port to which a wire end connects for input `e`. Ports of other boxes map to
themselves. -/
def Box.port (e : Input) (b : Box) (i : ℕ) : Box × ℕ :=
  match b with
  | .chain v c t => if i = 0 then (.tap v c t, 1) else (.tap v c (t + 1), 0)
  | .feed v c => if i = 0 then (.tap v c 0, 2) else
      if c = 2 then (.second v, 1) else (.first v, c)
  | .join v => if i = 0 then (.first v, 2) else (.second v, 0)
  | .force v => if i = 0 then (.second v, 2) else (.truth v, 0)
  | .left j c => if i = 0 then (.tap (e j).1 c (2 * j + 1), 2) else (.test j c, 0)
  | .right j c => if i = 0 then (.tap (e j).2 c (2 * j + 2), 2) else (.test j c, 1)
  | .fix j c => if i = 0 then (.test j c, 2) else (.unit j c, 0)
  | _ => (b, i)

/-- The list of vertex components followed by edge components for `n` vertices, `m` edges, and
three colors. -/
def boxes (n m : ℕ) : List Box :=
  ((List.range n).flatMap fun v =>
    [.first v, .second v, .truth v, .join v, .force v] ++
    (List.range 3).flatMap fun c =>
      [.feed v c] ++ (List.range (2 * m + 1)).map (.tap v c) ++
        (List.range (2 * m)).map (.chain v c)) ++
  ((List.range m).flatMap fun j => (List.range 3).flatMap fun c =>
    [.test j c, .unit j c, .left j c, .right j c, .fix j c])

/-- Vertex, edge, and color indices are below `n`, `m`, and `3` where present. Tap positions are
at most `2 * m`, and chain positions are strictly below `2 * m`. -/
def Box.InRange (n m : ℕ) : Box → Prop
  | .tap v c i => v < n ∧ c < 3 ∧ i < 2 * m + 1
  | .chain v c i => v < n ∧ c < 3 ∧ i < 2 * m
  | .feed v c => v < n ∧ c < 3
  | .first v | .second v | .truth v | .join v | .force v => v < n
  | .test j c | .unit j c | .left j c | .right j c | .fix j c => j < m ∧ c < 3

/-- Both endpoints of every input edge with index below `m` are below `n`. -/
def Bounded (n m : ℕ) (e : Input) := ∀ j < m, (e j).1 < n ∧ (e j).2 < n

/-- A component occurs in `boxes n m` exactly when its indices are in range for `n` and `m`. -/
theorem mem_boxes {n m : ℕ} {b : Box} : b ∈ boxes n m ↔ b.InRange n m := by
  cases b <;> simp [boxes, Box.InRange]

/-- `List.nodup_flatMap` for a range of pairwise disjoint lists without repetitions. -/
private theorem ranged {n : ℕ} {f : ℕ → List Box} (h : ∀ i < n, (f i).Nodup)
    (g : ∀ i j, i ≠ j → ∀ b ∈ f i, b ∉ f j) : ((List.range n).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => h i (List.mem_range.mp hi), ?_⟩
  exact List.nodup_range.imp fun {i j} hij => List.disjoint_left.mpr fun {a} => g i j hij a

set_option maxHeartbeats 1000000 in
-- Check disjointness at the vertex, color, and position loops separately.
/-- The list of circuit components for `n` vertices and `m` edges has no repetitions. -/
theorem boxes_nodup (n m : ℕ) : (boxes n m).Nodup := by
  unfold boxes
  apply List.Nodup.append
  · apply ranged
    · intro v _
      apply List.Nodup.append
      · simp
      · apply ranged
        · intro c _
          simp [List.nodup_append, List.nodup_map_iff_inj_on List.nodup_range]
        · simp
          grind
      · simp [List.disjoint_left]
    · simp
      grind
  · apply ranged
    · intro j _
      apply ranged
      · simp
      · simp
    · simp
      grind
  · simp [List.disjoint_left]
    grind

/-- For bounded input, each valid port of a listed box maps to a valid port of a listed box that
is not a wire. -/
theorem port_bound {n m : ℕ} {e : Input} (he : Bounded n m e) {b : Box} (hb : b ∈ boxes n m)
    {i : ℕ} (hi : i < b.kind.ports) :
    (b.port e i).1 ∈ boxes n m ∧ (b.port e i).1.kind.wire = false ∧
      (b.port e i).2 < (b.port e i).1.kind.ports := by
  rw [mem_boxes] at hb ⊢
  unfold Bounded at he
  cases b <;> simp only [Box.InRange] at hb <;>
    simp only [Box.port, Box.kind, Kind.ports] at hi ⊢
  all_goals try split_ifs
  all_goals
    simp [Kind.wire, Box.InRange]
    grind

set_option maxHeartbeats 2000000 in
-- There are seven kinds of wire, with two possible ends apiece.
/-- For any input, if two ends of listed wires map to the same port, both the wires and their end
indices in `{0, 1}` coincide. -/
theorem port_unique {n m : ℕ} (e : Input) {a b : Box} (ha : a ∈ boxes n m) (hb : b ∈ boxes n m)
    (hwa : a.kind.wire = true) (hwb : b.kind.wire = true) {i j : ℕ} (hi : i < 2) (hj : j < 2)
    (h : a.port e i = b.port e j) : a = b ∧ i = j := by
  rw [mem_boxes] at ha hb
  cases a <;> simp only [Box.kind, Kind.wire, Bool.false_eq_true] at hwa <;>
    cases b <;> simp only [Box.kind, Kind.wire, Bool.false_eq_true] at hwb
  all_goals
    simp only [Box.InRange] at ha hb
    simp only [Box.port] at h
    split_ifs at h <;> simp_all only [Prod.mk.injEq, Box.tap.injEq, Box.first.injEq,
      Box.second.injEq, Box.truth.injEq, Box.test.injEq, Box.unit.injEq, false_and,
      and_false, reduceCtorEq, and_true, true_and] <;> grind

/-- Every listed box accepts the Boolean signals that `s` assigns to its connected ports. -/
def Satisfies (n m : ℕ) (e : Input) (s : Box × ℕ → Bool) :=
  ∀ b ∈ boxes n m, b.kind.Accepts (s ∘ b.port e)

private theorem read_bits {n m : ℕ} {e : Input} (he : Bounded n m e)
    {s : Box × ℕ → Bool} (hs : Satisfies n m e s) :
    ∃ f : Paint, ∀ j < m, f (e j).1 ≠ f (e j).2 := by
  let p (v c : ℕ) := s (.tap v c 0, 2)
  have tap (v c : ℕ) (hv : v < n) (hc : c < 3) (i : ℕ) (hi : i < 2 * m + 1) :
      s (.tap v c i, 2) = p v c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h₁ : Agree (s (.tap v c i, 0)) (s (.tap v c i, 1)) (s (.tap v c i, 2)) :=
        hs (.tap v c i) (mem_boxes.mpr ⟨hv, hc, by omega⟩)
      have h₂ : Agree (s (.tap v c (i + 1), 0)) (s (.tap v c (i + 1), 1))
          (s (.tap v c (i + 1), 2)) := hs (.tap v c (i + 1)) (mem_boxes.mpr ⟨hv, hc, hi⟩)
      have h₃ : s (.tap v c i, 1) = s (.tap v c (i + 1), 0) :=
        hs (.chain v c i) (mem_boxes.mpr ⟨hv, hc, by omega⟩)
      rw [← h₂.2, ← h₂.1, ← h₃, h₁.2]
      exact ih (by omega)
  have pick (v : ℕ) : ∃ c : Color, v < n → p v c.val = true := by
    by_cases hv : v < n
    · have h₀ : p v 0 = s (.first v, 0) := hs (.feed v 0) (mem_boxes.mpr ⟨hv, by decide⟩)
      have h₁ : p v 1 = s (.first v, 1) := hs (.feed v 1) (mem_boxes.mpr ⟨hv, by decide⟩)
      have h₂ : p v 2 = s (.second v, 1) := hs (.feed v 2) (mem_boxes.mpr ⟨hv, by decide⟩)
      have h₃ : s (.first v, 2) = s (.second v, 0) := hs (.join v) (mem_boxes.mpr hv)
      have h₄ : s (.second v, 2) = s (.truth v, 0) := hs (.force v) (mem_boxes.mpr hv)
      have h₅ : s (.truth v, 0) = true := hs (.truth v) (mem_boxes.mpr hv)
      have a : Permits (s (.first v, 0)) (s (.first v, 1)) (s (.first v, 2)) :=
        hs (.first v) (mem_boxes.mpr hv)
      have b : Permits (s (.second v, 0)) (s (.second v, 1)) (s (.second v, 2)) :=
        hs (.second v) (mem_boxes.mpr hv)
      rcases Bool.or_eq_true_iff.mp (b.2.2 (h₄.trans h₅)) with hz | h
      · rcases Bool.or_eq_true_iff.mp (a.2.2 (h₃.trans hz)) with h | h
        · exact ⟨0, fun _ => h₀.trans h⟩
        · exact ⟨1, fun _ => h₁.trans h⟩
      · exact ⟨2, fun _ => h₂.trans h⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using pick
  refine ⟨f, fun j hj h => ?_⟩
  let c := (f (e j).2).val
  have hc : c < 3 := (f (e j).2).isLt
  have h₁ : s (.tap (e j).1 c (2 * j + 1), 2) = !s (.test j c, 0) :=
    hs (.left j c) (mem_boxes.mpr ⟨hj, hc⟩)
  have h₂ : s (.tap (e j).2 c (2 * j + 2), 2) = !s (.test j c, 1) :=
    hs (.right j c) (mem_boxes.mpr ⟨hj, hc⟩)
  have h₃ : s (.test j c, 2) = s (.unit j c, 0) := hs (.fix j c) (mem_boxes.mpr ⟨hj, hc⟩)
  have h₄ : s (.unit j c, 0) = true := hs (.unit j c) (mem_boxes.mpr ⟨hj, hc⟩)
  have ht : Permits (s (.test j c, 0)) (s (.test j c, 1)) (s (.test j c, 2)) :=
    hs (.test j c) (mem_boxes.mpr ⟨hj, hc⟩)
  have ha := hf _ (he j hj).1
  rw [h] at ha
  rw [tap _ _ (he j hj).1 hc _ (by omega), ha] at h₁
  rw [tap _ _ (he j hj).2 hc _ (by omega), hf _ (he j hj).2] at h₂
  have := ht.2.2 (h₃.trans h₄)
  grind

private def assign (e : Input) (f : Paint) (p : Box × ℕ) : Bool :=
  match p.1 with
  | .tap v c _ => decide ((f v).val = c)
  | .first v => if p.2 = 2 then decide ((f v).val ≠ 2) else decide ((f v).val = p.2)
  | .second v => if p.2 = 0 then decide ((f v).val ≠ 2) else
      if p.2 = 1 then decide ((f v).val = 2) else true
  | .test j c => if p.2 = 0 then decide ((f (e j).1).val ≠ c) else
      if p.2 = 1 then decide ((f (e j).2).val ≠ c) else true
  | _ => true

private theorem assign_ok {n m : ℕ} {e : Input} {f : Paint}
    (hf : ∀ j < m, f (e j).1 ≠ f (e j).2) : Satisfies n m e (assign e f) := by
  intro b hb
  rw [mem_boxes] at hb
  have h (v : ℕ) := (f v).isLt
  have ne (j : ℕ) (hj : j < m) := Fin.val_injective.ne (hf j hj)
  cases b <;> simp [Box.InRange] at hb <;>
    simp [Box.kind, Kind.Accepts, Box.port, assign, Permits, Agree] <;> grind

/-- For bounded input, a satisfying signal assignment exists exactly when some assignment of three
colors gives different colors to the endpoints of every edge indexed below `m`. -/
theorem satisfies_iff {n m : ℕ} {e : Input} (he : Bounded n m e) :
    (∃ s, Satisfies n m e s) ↔ ∃ f : Paint, ∀ j < m, f (e j).1 ≠ f (e j).2 :=
  ⟨fun ⟨_, h⟩ => read_bits he h, fun ⟨f, hf⟩ => ⟨assign e f, assign_ok hf⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
