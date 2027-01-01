/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Exterior

/-!
# The grid and its straight labels

Write the rectangular array by two nested ranges. Labels of the two
straight portions of a wire record its direction and the parity of the
coordinate that stays constant. The low digit distinguishes these portions from each
other and from seeds, switches and the endpoints. In particular a repeated
label on disjoint intervals in a row or column cannot create a turn.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Board

/-- Rows and columns in the order used by the instance encoder. -/
def write (h w : ℕ) (s z : ℕ × ℕ) (ink : ℕ × ℕ → ℕ × ℕ) : OrientalHouseInstance :=
  (s, z, (List.range h).map fun r => (List.range w).map fun c => ink (r, c))

variable {h w : ℕ} {s z : ℕ × ℕ} {ink : ℕ × ℕ → ℕ × ℕ}

lemma height : rows (write h w s z ink) = h := by
  simp [write, rows]

lemma width (hh : 0 < h) : cols (write h w s z ink) = w := by
  have h₀ : 0 < (List.range h).length := by simpa
  simp [cols, write, List.headD_eq_head?_getD, List.head?_eq_getElem?,
    List.getElem?_eq_getElem h₀]

/-- In a nonempty array, reading any cell recovers the ink at its coordinates. -/
theorem read (hh : 0 < h) (x : Cell (write h w s z ink)) :
    entry (write h w s z ink) x = ink (coords x) := by
  have hr : x.1.val < h := by simpa only [height] using x.1.isLt
  have hc : x.2.val < w := by simpa only [width hh] using x.2.isLt
  simp only [entry, write, coords]
  rw [List.getD_eq_getElem _ [] (by simpa using hr), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- Rectangular output is well formed when the two distinct endpoints are in
bounds, all arrows are in range and both endpoint labels are exclusive. -/
theorem wellFormed (hs : s.1 < h ∧ s.2 < w) (hz : z.1 < h ∧ z.2 < w) (hne : s ≠ z)
    (spec : ∀ a : ℕ × ℕ, a.1 < h → a.2 < w →
      (ink a).2 ≤ 4 ∧ ((ink a).1 = (ink s).1 → a = s) ∧ ((ink a).1 = (ink z).1 → a = z)) :
    WellFormed (write h w s z ink) := by
  have hh : 0 < h := by omega
  unfold WellFormed
  rw [height, width hh]
  refine ⟨hh, by omega, ?_, ?_, hs.1, hs.2, hz.1, hz.2, hne, ?_⟩
  · simp [write]
  · simp only [write, List.forall_mem_map, List.mem_range]
    exact fun r hr c hc => (spec (r, c) hr hc).1
  intro x y he
  rw [read hh, read hh] at he
  have hy := spec (coords y) (by simpa [coords, height] using y.1.isLt)
    (by simpa [coords, width hh] using y.2.isLt)
  exact ⟨fun e => hy.2.1 (he.symm.trans (congrArg (fun p => (ink p).1) e)),
    fun e => hy.2.2 (he.symm.trans (congrArg (fun p => (ink p).1) e))⟩

end Board

/-- Parity of the coordinate constant on a straight run with arrow `d`.
Adjacent parallel lines have opposite parities, and all tiles have even dimensions. -/
def line (p : ℕ × ℕ) (d : ℕ) : ℕ := (if d ≤ 2 then p.2 else p.1) % 2

/-- Straight labels: role 0 before a seed, 1 after it. The other six residues
are available for the remaining types of region. -/
def stripe (t : ℕ) (p : ℕ × ℕ) (d : ℕ) : ℕ := 8 * (5 * line p d + d) + t

/-- An instance uses the stripe labels correctly, away from both endpoints. -/
def Striped (i : OrientalHouseInstance) : Prop :=
  ∀ x : Cell i, (entry i x).1 % 8 ≤ 1 →
    coords x ≠ i.1 ∧ coords x ≠ i.2.1 ∧ 1 ≤ (entry i x).2 ∧ (entry i x).2 ≤ 4 ∧
    (entry i x).1 = stripe ((entry i x).1 % 8) (coords x) (entry i x).2

namespace Striped

variable {i : OrientalHouseInstance} {x y z : Cell i} {d : ℕ} (h : Striped i)

include h

/-- The stripe code certifies the axis and the clue of an entire region. -/
theorem straight (hx : (entry i x).1 % 8 ≤ 1) : Straight i (entry i x).1 (entry i x).2 := by
  obtain ⟨-, -, lo, hi, spec⟩ := h x hx
  have same (y : Cell i) (hy : (entry i y).1 = (entry i x).1) :
      Marked y (entry i x).2 ∧ line (coords y) (entry i x).2 = line (coords x) (entry i x).2 := by
    obtain ⟨s, z, a, b, e⟩ := h y (by rwa [hy])
    unfold stripe at spec e
    have hd : (entry i y).2 = (entry i x).2 := by omega
    rw [hd] at e
    exact ⟨⟨s, z, hd, by omega⟩, by omega⟩
  refine ⟨fun {y} hy => (same y hy).1, ?_⟩
  intro y z e hy hz m
  have eyz := (same y hy).2.trans (same z hz).2.symm
  unfold MovesInDirection at m
  unfold line coords at eyz
  unfold back
  split_ifs at * <;> omega

private theorem agree (hx : (entry i x).1 % 8 ≤ 1)
    (ht : (entry i x).1 % 8 = (entry i y).1 % 8) (hd : (entry i x).2 = (entry i y).2)
    (hm : MovesInDirection x y (entry i x).2) : (entry i x).1 = (entry i y).1 := by
  obtain ⟨-, -, -, -, a⟩ := h x hx
  obtain ⟨-, -, -, -, b⟩ := h y (ht ▸ hx)
  have eq : line (coords x) (entry i x).2 = line (coords y) (entry i x).2 := by
    unfold MovesInDirection at hm
    unfold line coords
    split <;> omega
  unfold stripe at a b
  rw [ht, eq, hd] at a
  exact a.trans b.symm

/-- A pre-seed step passes the backward propagation check when the following
cell either has the same role and its incoming clue, or is a turn into the seed. -/
theorem before (hx : (entry i x).1 % 8 = 0) (hm : MovesInDirection z x (entry i x).2)
    (hy : ((entry i y).1 % 8 = 0 ∧ MovesInDirection x y (entry i y).2) ∨
      ¬ MovesInDirection x y (entry i x).2) : Inward (x, y) (z, x) := by
  have he : (entry i x).1 % 8 ≤ 1 := by omega
  refine ⟨rfl, h.straight he, hm, fun hn m => ?_⟩
  obtain ⟨e, m'⟩ := hy.resolve_right (not_not.mpr m)
  exact hn (h.agree he (hx.trans e.symm) (m.code m') m)

/-- A post-seed step passes the forward check when the preceding cell either
has the same role and its outgoing clue, or turns at the boundary. -/
theorem after (hx : (entry i x).1 % 8 = 1) (hm : MovesInDirection x z (entry i x).2)
    (hy : ((entry i y).1 % 8 = 1 ∧ MovesInDirection y x (entry i y).2) ∨
      ¬ MovesInDirection y x (entry i x).2) : Outward (y, x) (x, z) := by
  refine ⟨rfl, h.straight hx.le, hm, fun hn m => ?_⟩
  obtain ⟨e, m'⟩ := hy.resolve_right (not_not.mpr m)
  exact hn (h.agree e.le (e.trans hx.symm) (m'.code m) m')

end Striped

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
