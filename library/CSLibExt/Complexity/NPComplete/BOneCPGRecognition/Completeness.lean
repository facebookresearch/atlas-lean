/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Construction

/-!
# Satisfiable formulas give `B₁`-CPG graphs

`feasible_of_choice`: a truth assignment with a true literal in every clause gives a representation
of the graph of the reduction by paths with at most one bend, assembled from the drawings of the
module `Gadget`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

open CliqueBOneVPG (BendPath legPoints pathPoints)

/-! ### Facts about a single drawing -/

/- A point of the region of a cell: inside the cell, or on one of the two lines through its
ports. -/
private def Region (z : ℕ × ℕ) : Prop :=
  (16 < z.1 ∧ z.1 < 112 ∧ 16 < z.2 ∧ z.2 < 112) ∨ (z.2 = 64 ∧ z.1 ≤ 128) ∨ (z.1 = 64 ∧ z.2 ≤ 152)

private theorem region_of_leg {q r z : ℕ × ℕ} (h : legInRegion q r = true)
    (hz : z ∈ legPoints q r) : Region z := by
  simp only [legInRegion, inside, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
    Nat.ble_eq] at h
  simp only [legPoints, Set.mem_ofPred_eq] at hz
  unfold Region
  omega

/- The points of the port line of side `s`, ordered outwards. -/
private def linePoint (s j : ℕ) : ℕ × ℕ :=
  match s with
  | 0 => (64, 96 + j)
  | 1 => (64, 56 - j)
  | 2 => (96 + j, 64)
  | _ => (32 - j, 64)

/- The length of the port line of side `s`. -/
private def lineLength (s : ℕ) : ℕ := if s < 2 then 56 else 32

/- How the paths of a drawing meet the port line of side `s`. -/
private def SideSpec (d : Drawing) (s : ℕ) : Option Bool → Prop
  | some true => (linePoint s (lineLength s) = (d.path s).1 ∨
      linePoint s (lineLength s) = (d.path s).2.2) ∧
      ∀ a < 77, a ≠ s → linePoint s (lineLength s) ∉ pathPoints (d.path a)
  | some false => linePoint s 0 ∈ pathPoints (d.path s) ∧
      (∀ j, 1 ≤ j → j ≤ lineLength s → linePoint s j ∉ pathPoints (d.path s)) ∧
      ∀ a < 77, a ≠ s → ∀ j ≤ lineLength s, linePoint s j ∉ pathPoints (d.path a)
  | none => ∀ a < 77, ∀ j ≤ lineLength s, linePoint s j ∉ pathPoints (d.path a)

private theorem not_mem_of_not_meets {P : BendPath} {p q z : ℕ × ℕ}
    (h : meets P (straight p q) = false) (hz : z ∈ legPoints p q) : z ∉ pathPoints P := by
  intro hP
  rw [← Bool.not_eq_true, meets_iff] at h
  exact h ⟨z, hP, Or.inr hz⟩

private theorem mem_of_meets {P : BendPath} {p : ℕ × ℕ} (h : meets P (straight p p) = true) :
    p ∈ pathPoints P := by
  obtain ⟨z, hz, hz'⟩ := (meets_iff _ _).mp h
  have : z = p := by
    simp only [straight, pathPoints, legPoints, Set.union_self, Set.mem_ofPred_eq] at hz'
    exact Prod.ext (by omega) (by omega)
  exact this ▸ hz

private theorem linePoint_mem {s j : ℕ} (hs : s < 4) (hj : j ≤ lineLength s) :
    linePoint s j ∈ legPoints (portLine s).1 (portLine s).2.2 := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [lineLength, linePoint, portLine, legPoints, Set.mem_ofPred_eq] at hj ⊢ <;>
    simp at hj <;> omega

private theorem linePoint_mem' {s j : ℕ} (hs : s < 4) (h1 : 1 ≤ j) (hj : j ≤ lineLength s) :
    linePoint s j ∈ legPoints (portLine s).2.1 (portLine s).2.2 := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [lineLength, linePoint, portLine, legPoints, Set.mem_ofPred_eq] at hj ⊢ <;>
    simp at hj <;> omega

private theorem portLine_fst {s : ℕ} (hs : s < 4) : (portLine s).1 = linePoint s 0 := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem portLine_snd {s : ℕ} (hs : s < 4) :
    (portLine s).2.2 = linePoint s (lineLength s) := by
  have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

private theorem sideSpec_of_sideFine {d : Drawing} {s : ℕ} (hs : s < 4) {st : Option Bool}
    (h : sideFine d s st = true) : SideSpec d s st := by
  match st with
  | some true =>
    simp only [sideFine, Bool.and_eq_true, isEnd_iff, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    refine ⟨?_, fun a ha hne => ?_⟩
    · rw [← portLine_snd hs]
      exact h.1.imp Eq.symm Eq.symm
    · refine not_mem_of_not_meets ((h.2 a ha).resolve_left hne) ?_
      rw [portLine_snd hs]
      simp [legPoints]
  | some false =>
    simp only [sideFine, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h
    refine ⟨?_, fun j h1 hj => ?_, fun a ha hne j hj => ?_⟩
    · rw [← portLine_fst hs]
      exact mem_of_meets h.1.1
    · exact not_mem_of_not_meets h.1.2 (linePoint_mem' hs h1 hj)
    · exact not_mem_of_not_meets ((h.2 a ha).resolve_left hne) (linePoint_mem hs hj)
  | none =>
    simp only [sideFine, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
    exact fun a ha j hj => not_mem_of_not_meets (h a ha) (linePoint_mem hs hj)

/- The facts about a drawing `d` of the cell `c` whose sides are in the states `st`. -/
private structure DrawingSpec (c : Cell) (d : Drawing) (st : ℕ → Option Bool) : Prop where
  isPath : ∀ a < 77, IsOneBendPath (d.path a)
  fine : ∀ a < 77, ∀ b < a, fine (d.path b) (d.path a) = true
  meets_iff : ∀ a < 77, ∀ b < a, (meets (d.path b) (d.path a) = true ↔ (b, a) ∈ c.edges)
  region : ∀ a < 77, ∀ z ∈ pathPoints (d.path a), Region z
  side : ∀ s < 4, SideSpec d s (st s)

private theorem DrawingSpec.of_fine {c : Cell} {d : Drawing} {st : ℕ → Option Bool}
    (h : drawingFine c d = true ∧ layoutFine d st = true) : DrawingSpec c d st := by
  obtain ⟨h1, h2⟩ := h
  simp only [drawingFine, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Nat.blt_eq, List.contains_iff_mem] at h1
  simp only [layoutFine, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  refine ⟨fun a ha => (isPath_iff _).mp (h1.1 a ha).1, fun a ha b hb => ((h1.1 a ha).2 b hb).1,
    fun a ha b hb => ⟨fun h => ?_, fun h => (h1.2 _ h).2⟩, fun a ha z hz => ?_,
    fun s hs => sideSpec_of_sideFine hs (h2.2 s hs)⟩
  · exact ((h1.1 a ha).2 b hb).2.resolve_left (by simp [h])
  · rcases hz with hz | hz
    · exact region_of_leg (h2.1 a ha).1.1 hz
    · exact region_of_leg (h2.1 a ha).1.2 hz

/-! ### Neighbouring cells -/

/- Two drawings facing each other along a port line, the first leaving where the second is entered
or the other way round, meet only in their ports, and there in one point, an end of a path. -/
private theorem meet_of_opposite {d e : Drawing} {s t : ℕ} (hs : s < 77) (ht : t < 77)
    (hst : lineLength s = lineLength t) {b : Bool} (hd : SideSpec d s (some b))
    (he : SideSpec e t (some !b)) :
    ∃ j ≤ lineLength s,
      (linePoint s j ∈ pathPoints (d.path s) ∧ linePoint t (lineLength s - j) ∈
        pathPoints (e.path t)) ∧
      ((linePoint s j = (d.path s).1 ∨ linePoint s j = (d.path s).2.2) ∨
        (linePoint t (lineLength s - j) = (e.path t).1 ∨
          linePoint t (lineLength s - j) = (e.path t).2.2)) ∧
      ∀ a < 77, ∀ a' < 77, ∀ i ≤ lineLength s, linePoint s i ∈ pathPoints (d.path a) →
        linePoint t (lineLength s - i) ∈ pathPoints (e.path a') → a = s ∧ a' = t ∧ i = j := by
  have hend : ∀ {P : BendPath} {z : ℕ × ℕ}, z = P.1 ∨ z = P.2.2 → z ∈ pathPoints P := by
    rintro P z (rfl | rfl)
    · exact Or.inl (by simp [legPoints])
    · exact Or.inr (by simp [legPoints])
  cases b with
  | true =>
    obtain ⟨h1, h2⟩ := hd
    obtain ⟨h3, h4, h5⟩ := he
    refine ⟨lineLength s, le_rfl, ⟨hend h1, by simpa using h3⟩, Or.inl h1, ?_⟩
    intro a ha a' ha' i hi hz hz'
    have e1 : a' = t := by
      by_contra hne
      exact h5 a' ha' hne _ (by omega) hz'
    subst e1
    have e2 : i = lineLength s := by
      by_contra hne
      exact h4 _ (by omega) (by omega) hz'
    subst e2
    refine ⟨?_, rfl, rfl⟩
    by_contra hne
    exact h2 a ha hne hz
  | false =>
    obtain ⟨h3, h4, h5⟩ := hd
    obtain ⟨h1, h2⟩ := he
    refine ⟨0, Nat.zero_le _, ⟨h3, by simpa [hst] using hend h1⟩, Or.inr (by simpa [hst] using h1),
      ?_⟩
    intro a ha a' ha' i hi hz hz'
    have e1 : a = s := by
      by_contra hne
      exact h5 a ha hne _ hi hz
    subst e1
    have e2 : i = 0 := by
      by_contra hne
      exact h4 _ (by omega) hi hz
    subst e2
    refine ⟨rfl, ?_, rfl⟩
    by_contra hne
    exact h2 a' ha' hne (by simpa [hst] using hz')

private theorem add_mem_shift {v p : ℕ × ℕ} {P : BendPath} :
    p + v ∈ pathPoints (shift v P) ↔ p ∈ pathPoints P := by
  simp [mem_pathPoints_shift]

private theorem inter_eq_empty_of_forall {P Q : BendPath}
    (h : ∀ z, z ∈ pathPoints P → z ∉ pathPoints Q) :
    interiorPoints P ∩ interiorPoints Q = ∅ ∧ ¬(pathPoints P ∩ pathPoints Q).Nonempty :=
  ⟨inter_interiorPoints_of_fine (fine_of_unique (p := P.1) (Or.inl rfl)
    fun z h1 h2 => absurd h2 (h z h1)), fun ⟨z, h1, h2⟩ => h z h1 h2⟩

/- Two linked cells: the paths of their drawings, moved to their places, meet only in the ports. -/
private theorem cross_of_opposite {d e : Drawing} {s t : ℕ} (hs : s < 77) (ht : t < 77)
    (hst : lineLength s = lineLength t) {b : Bool} (hd : SideSpec d s (some b))
    (he : SideSpec e t (some !b)) {v w : ℕ × ℕ}
    (hvw : ∀ j ≤ lineLength s, linePoint s j + v = linePoint t (lineLength s - j) + w)
    {a a' : ℕ} (ha : a < 77) (ha' : a' < 77)
    (hz : ∀ z ∈ pathPoints (shift v (d.path a)), z ∈ pathPoints (shift w (e.path a')) →
      ∃ j ≤ lineLength s, z = linePoint s j + v) :
    interiorPoints (shift v (d.path a)) ∩ interiorPoints (shift w (e.path a')) = ∅ ∧
      ((pathPoints (shift v (d.path a)) ∩ pathPoints (shift w (e.path a'))).Nonempty ↔
        a = s ∧ a' = t) := by
  obtain ⟨j, hj, ⟨h1, h2⟩, h3, h4⟩ := meet_of_opposite hs ht hst hd he
  have key : ∀ z ∈ pathPoints (shift v (d.path a)), z ∈ pathPoints (shift w (e.path a')) →
      a = s ∧ a' = t ∧ z = linePoint s j + v := by
    intro z hz1 hz2
    obtain ⟨i, hi, rfl⟩ := hz z hz1 hz2
    rw [add_mem_shift] at hz1
    rw [hvw i hi, add_mem_shift] at hz2
    obtain ⟨r1, r2, rfl⟩ := h4 a ha a' ha' i hi hz1 hz2
    exact ⟨r1, r2, rfl⟩
  constructor
  · by_cases hne : a = s ∧ a' = t
    · obtain ⟨rfl, rfl⟩ := hne
      refine inter_interiorPoints_of_fine (fine_of_unique (p := linePoint a j + v) ?_
        fun z hz1 hz2 => (key z hz1 hz2).2.2)
      rcases h3 with (h | h) | h | h
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (by rw [h]; rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [hvw j hj, h]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [hvw j hj, h]; rfl)))
    · exact (inter_eq_empty_of_forall fun z hz1 hz2 =>
        hne ⟨(key z hz1 hz2).1, (key z hz1 hz2).2.1⟩).1
  · constructor
    · rintro ⟨z, hz1, hz2⟩
      exact ⟨(key z hz1 hz2).1, (key z hz1 hz2).2.1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨linePoint a j + v, add_mem_shift.mpr h1, by rw [hvw j hj]; exact add_mem_shift.mpr h2⟩

/- Two neighbouring cells that are not linked do not meet. -/
private theorem cross_of_closed {d e : Drawing} {s : ℕ} (hd : SideSpec d s none) {v w : ℕ × ℕ}
    {a a' : ℕ} (ha : a < 77)
    (hz : ∀ z ∈ pathPoints (shift v (d.path a)), z ∈ pathPoints (shift w (e.path a')) →
      ∃ j ≤ lineLength s, z = linePoint s j + v) :
    interiorPoints (shift v (d.path a)) ∩ interiorPoints (shift w (e.path a')) = ∅ ∧
      ¬(pathPoints (shift v (d.path a)) ∩ pathPoints (shift w (e.path a'))).Nonempty := by
  refine inter_eq_empty_of_forall fun z hz1 hz2 => ?_
  obtain ⟨i, hi, rfl⟩ := hz z hz1 hz2
  exact hd a ha i hi (add_mem_shift.mp hz1)

/-! ### The drawing of the whole graph -/

/- The phase of the tile in row `Y` of a clause column with chosen literal `c`. -/
private def phaseOf (c Y : ℕ) : Phase :=
  if Y < c + 1 then .below else if Y = c + 1 then .here else .above

/- The drawing of the cell in column `X` and row `Y`. -/
private def cellDrawing (m n : ℕ) (bit : ℕ → ℕ → Bool) (v : ℕ → Bool) (ch : ℕ → ℕ) (X Y : ℕ) :
    Drawing :=
  if X < m then
    if Y = 0 then bottomDrawing else if Y = 2 * n + 1 then topDrawing
    else tileDrawing (bit X (Y - 1)) (phaseOf (ch X) Y) (litTrue v (Y - 1))
  else if Y = 0 ∨ Y = 2 * n + 1 then blankDrawing
  else if Y % 2 = 1 then lowerDrawing (litTrue v (Y - 1)) else upperDrawing (litTrue v (Y - 1))

/- The states of the sides of the drawing of the cell in column `X` and row `Y`. -/
private def cellSides (m n : ℕ) (v : ℕ → Bool) (ch : ℕ → ℕ) (X Y : ℕ) : ℕ → Option Bool :=
  if X < m then
    if Y = 0 then bottomSides else if Y = 2 * n + 1 then topSides
    else tileSides (phaseOf (ch X) Y) (litTrue v (Y - 1))
  else if Y = 0 ∨ Y = 2 * n + 1 then fun _ => none
  else if Y % 2 = 1 then lowerSides (litTrue v (Y - 1)) else upperSides (litTrue v (Y - 1))

variable {m n : ℕ} {bit : ℕ → ℕ → Bool} {v : ℕ → Bool} {ch : ℕ → ℕ}

private theorem drawingSpec_cell (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true)
    (X Y : ℕ) : DrawingSpec (cellAt m n bit X Y) (cellDrawing m n bit v ch X Y)
      (cellSides m n v ch X Y) := by
  unfold cellAt cellDrawing cellSides
  split_ifs with h1 h2 h3 h4 h5
  · exact .of_fine bottomDrawing_fine
  · exact .of_fine topDrawing_fine
  · unfold phaseOf
    split_ifs with h4 h5
    · exact .of_fine (tileDrawing_below_fine _ _)
    · have : Y - 1 = ch X := by omega
      rw [this, (hch X h1).1, (hch X h1).2]
      exact .of_fine tileDrawing_here_fine
    · exact .of_fine (tileDrawing_above_fine _ _)
  · exact .of_fine blankDrawing_fine
  · exact .of_fine (lowerDrawing_fine _)
  · exact .of_fine (upperDrawing_fine _)

private theorem phaseOf_ne_below (c Y : ℕ) : (phaseOf c Y != .below) = decide (c + 1 ≤ Y) := by
  rcases lt_trichotomy Y (c + 1) with h | h | h
  · rw [phaseOf, ite_eq_left h, decide_eq_false (by omega)]
    rfl
  · rw [phaseOf, ite_eq_right (by omega), ite_eq_left h, decide_eq_true (by omega)]
    rfl
  · rw [phaseOf, ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_true (by omega)]
    rfl

private theorem phaseOf_ne_above (c Y : ℕ) : (phaseOf c Y != .above) = decide (Y ≤ c + 1) := by
  rcases lt_trichotomy Y (c + 1) with h | h | h
  · rw [phaseOf, ite_eq_left h, decide_eq_true (by omega)]
    rfl
  · rw [phaseOf, ite_eq_right (by omega), ite_eq_left h, decide_eq_true (by omega)]
    rfl
  · rw [phaseOf, ite_eq_right (by omega), ite_eq_right (by omega), decide_eq_false (by omega)]
    rfl

private theorem sides_east {X Y : ℕ} (hX : X + 1 ≤ m) (hY : Y < 2 * n + 2) :
    if EastLink m n X Y then
      ∃ b : Bool, cellSides m n v ch X Y 2 = some b ∧ cellSides m n v ch (X + 1) Y 3 = some !b
    else cellSides m n v ch X Y 2 = none := by
  split_ifs with h
  · obtain ⟨-, h1, h2⟩ := h
    refine ⟨!litTrue v (Y - 1), ?_, ?_⟩
    · rw [cellSides, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    · rw [Bool.not_not]
      by_cases h3 : X + 1 < m
      · rw [cellSides, ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl
      · rw [cellSides, ite_eq_right h3, ite_eq_right (by omega)]
        split_ifs <;> rfl
  · have h1 : Y = 0 ∨ Y = 2 * n + 1 := by
      unfold EastLink at h
      omega
    unfold cellSides
    split_ifs <;> first | rfl | omega

private theorem sides_north {X Y : ℕ} (hX : X ≤ m) (hch : ∀ X < m, ch X < 2 * n)
    (hY : Y + 1 < 2 * n + 2) :
    if NorthLink m n X Y then
      ∃ b : Bool, cellSides m n v ch X Y 0 = some b ∧ cellSides m n v ch X (Y + 1) 1 = some !b
    else cellSides m n v ch X Y 0 = none := by
  split_ifs with h
  · rcases h with ⟨h1, h2⟩ | ⟨rfl, h1, h2⟩
    · have hc := hch X h1
      refine ⟨decide (ch X + 1 ≤ Y), ?_, ?_⟩
      · by_cases h0 : Y = 0
        · rw [cellSides, ite_eq_left h1, ite_eq_left h0, decide_eq_false (by omega)]
          rfl
        · rw [cellSides, ite_eq_left h1, ite_eq_right h0, ite_eq_right (by omega),
            ← phaseOf_ne_below]
          rfl
      · by_cases h3 : Y = 2 * n
        · rw [cellSides, ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega),
            decide_eq_true (by omega)]
          rfl
        · rw [cellSides, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega),
            show (!decide (ch X + 1 ≤ Y)) = decide (Y + 1 ≤ ch X + 1) by
              rw [← decide_not]
              exact decide_eq_decide.mpr (by omega), ← phaseOf_ne_above]
          rfl
    · refine ⟨!litTrue v (Y - 1), ?_, ?_⟩
      · rw [cellSides, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h1]
        rfl
      · rw [cellSides, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have h3 : (Y - 1) % 2 = 0 := by omega
        have h4 : (Y - 1) / 2 = Y / 2 := by omega
        simp [upperSides, litTrue, h1, h3, h4]
  · have h1 : ¬X < m ∧ (Y % 2 = 1 → 2 * n ≤ Y) := by
      unfold NorthLink at h
      omega
    rw [cellSides, ite_eq_right h1.1]
    split_ifs <;> first | rfl | omega

/- The path of the vertex `a` of the cell in column `X` and row `Y`. -/
private def cellPath (m n : ℕ) (bit : ℕ → ℕ → Bool) (v : ℕ → Bool) (ch : ℕ → ℕ) (X Y a : ℕ) :
    BendPath :=
  shift (96 * X, 96 * Y) ((cellDrawing m n bit v ch X Y).path a)

/- The paths of two vertices have no common interior point, and they touch exactly when the vertices
are linked. -/
private def PairFine (m n : ℕ) (bit : ℕ → ℕ → Bool) (v : ℕ → Bool) (ch : ℕ → ℕ)
    (X Y a X' Y' a' : ℕ) : Prop :=
  interiorPoints (cellPath m n bit v ch X Y a) ∩
      interiorPoints (cellPath m n bit v ch X' Y' a') = ∅ ∧
    ((pathPoints (cellPath m n bit v ch X Y a) ∩
        pathPoints (cellPath m n bit v ch X' Y' a')).Nonempty ↔
      Linked m n bit X Y a X' Y' a' ∨ Linked m n bit X' Y' a' X Y a)

private theorem PairFine.symm {X Y a X' Y' a' : ℕ} (h : PairFine m n bit v ch X Y a X' Y' a') :
    PairFine m n bit v ch X' Y' a' X Y a :=
  ⟨by rw [Set.inter_comm]; exact h.1, by rw [Set.inter_comm, h.2, or_comm]⟩

private theorem region_cellPath
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) {X Y a : ℕ} (ha : a < 77)
    {z : ℕ × ℕ} (hz : z ∈ pathPoints (cellPath m n bit v ch X Y a)) :
    96 * X ≤ z.1 ∧ 96 * Y ≤ z.2 ∧ Region (z.1 - 96 * X, z.2 - 96 * Y) := by
  rw [cellPath, mem_pathPoints_shift] at hz
  exact ⟨hz.1, hz.2.1, (drawingSpec_cell hch X Y).region a ha _ hz.2.2⟩

private theorem pairFine_same
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) {X Y a a' : ℕ} (ha : a < 77)
    (haa : a' < a) : PairFine m n bit v ch X Y a' X Y a := by
  have hd := drawingSpec_cell (n := n) hch X Y
  constructor
  · refine inter_interiorPoints_of_fine ?_
    rw [cellPath, cellPath, fine_shift]
    exact hd.fine a ha a' haa
  · rw [← meets_iff, cellPath, cellPath, meets_shift, hd.meets_iff a ha a' haa]
    constructor
    · exact fun h => Or.inl (Or.inl ⟨rfl, rfl, h⟩)
    · rintro ((⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      · exact h
      · omega
      · omega
      · have := Cell.edges_lt _ _ h
        dsimp only at this
        omega
      · omega
      · omega

private theorem pairFine_east
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) {X Y a a' : ℕ}
    (hX : X + 1 ≤ m) (hY : Y < 2 * n + 2) (ha : a < 77) (ha' : a' < 77) :
    PairFine m n bit v ch X Y a (X + 1) Y a' := by
  have hd := drawingSpec_cell (n := n) hch X Y
  have he := drawingSpec_cell (n := n) hch (X + 1) Y
  have hz : ∀ z ∈ pathPoints (cellPath m n bit v ch X Y a),
      z ∈ pathPoints (cellPath m n bit v ch (X + 1) Y a') →
        ∃ j ≤ lineLength 2, z = linePoint 2 j + (96 * X, 96 * Y) := by
    intro z hz1 hz2
    obtain ⟨r1, r2, r3⟩ := region_cellPath hch ha hz1
    obtain ⟨s1, s2, s3⟩ := region_cellPath hch ha' hz2
    unfold Region at r3 s3
    dsimp only at r3 s3
    have h1 : z.2 = 64 + 96 * Y ∧ 96 + 96 * X ≤ z.1 ∧ z.1 ≤ 128 + 96 * X := by omega
    refine ⟨z.1 - (96 + 96 * X), by simp [lineLength]; omega, Prod.ext ?_ ?_⟩ <;>
      simp only [linePoint, Prod.fst_add, Prod.snd_add] <;> omega
  have hs := sides_east (v := v) (ch := ch) hX hY
  have hlink : (Linked m n bit X Y a (X + 1) Y a' ∨ Linked m n bit (X + 1) Y a' X Y a) ↔
      a = 2 ∧ a' = 3 ∧ EastLink m n X Y := by
    unfold Linked
    constructor
    · rintro ((⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      all_goals first | exact h | omega
    · exact fun h => Or.inl (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
  unfold PairFine
  rw [hlink]
  split_ifs at hs with h
  · obtain ⟨b, h1, h2⟩ := hs
    have := cross_of_opposite (s := 2) (t := 3) (by omega) (by omega) rfl
      (h1 ▸ hd.side 2 (by omega)) (h2 ▸ he.side 3 (by omega)) (v := (96 * X, 96 * Y))
      (w := (96 * (X + 1), 96 * Y)) (fun j hj => by
        simp only [lineLength] at hj ⊢
        refine Prod.ext ?_ ?_ <;> simp [linePoint] at hj ⊢
        omega) ha ha' hz
    exact ⟨this.1, this.2.trans (by simp [h])⟩
  · have := cross_of_closed (hs ▸ hd.side 2 (by omega)) ha hz
    exact ⟨this.1, iff_of_false this.2 (by simp [h])⟩

private theorem pairFine_north
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) (hch' : ∀ X < m, ch X < 2 * n)
    {X Y a a' : ℕ} (hX : X ≤ m) (hY : Y + 1 < 2 * n + 2) (ha : a < 77) (ha' : a' < 77) :
    PairFine m n bit v ch X Y a X (Y + 1) a' := by
  have hd := drawingSpec_cell (n := n) hch X Y
  have he := drawingSpec_cell (n := n) hch X (Y + 1)
  have hz : ∀ z ∈ pathPoints (cellPath m n bit v ch X Y a),
      z ∈ pathPoints (cellPath m n bit v ch X (Y + 1) a') →
        ∃ j ≤ lineLength 0, z = linePoint 0 j + (96 * X, 96 * Y) := by
    intro z hz1 hz2
    obtain ⟨r1, r2, r3⟩ := region_cellPath hch ha hz1
    obtain ⟨s1, s2, s3⟩ := region_cellPath hch ha' hz2
    unfold Region at r3 s3
    dsimp only at r3 s3
    have h1 : z.1 = 64 + 96 * X ∧ 96 + 96 * Y ≤ z.2 ∧ z.2 ≤ 152 + 96 * Y := by omega
    refine ⟨z.2 - (96 + 96 * Y), by simp [lineLength]; omega, Prod.ext ?_ ?_⟩ <;>
      simp only [linePoint, Prod.fst_add, Prod.snd_add] <;> omega
  have hs := sides_north (v := v) hX hch' hY
  have hlink : (Linked m n bit X Y a X (Y + 1) a' ∨ Linked m n bit X (Y + 1) a' X Y a) ↔
      a = 0 ∧ a' = 1 ∧ NorthLink m n X Y := by
    unfold Linked
    constructor
    · rintro ((⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩) | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
      all_goals first | exact h | omega
    · exact fun h => Or.inl (Or.inr (Or.inr ⟨rfl, rfl, h⟩))
  unfold PairFine
  rw [hlink]
  split_ifs at hs with h
  · obtain ⟨b, h1, h2⟩ := hs
    have := cross_of_opposite (s := 0) (t := 1) (by omega) (by omega) rfl
      (h1 ▸ hd.side 0 (by omega)) (h2 ▸ he.side 1 (by omega)) (v := (96 * X, 96 * Y))
      (w := (96 * X, 96 * (Y + 1))) (fun j hj => by
        simp only [lineLength] at hj ⊢
        refine Prod.ext ?_ ?_ <;> simp [linePoint] at hj ⊢
        omega) ha ha' hz
    exact ⟨this.1, this.2.trans (by simp [h])⟩
  · have := cross_of_closed (hs ▸ hd.side 0 (by omega)) ha hz
    exact ⟨this.1, iff_of_false this.2 (by simp [h])⟩

private theorem pairFine_far
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) {X Y a X' Y' a' : ℕ}
    (ha : a < 77) (ha' : a' < 77)
    (hne : ¬(X = X' ∧ (Y = Y' ∨ Y' = Y + 1 ∨ Y = Y' + 1)) ∧
      ¬(Y = Y' ∧ (X' = X + 1 ∨ X = X' + 1))) :
    PairFine m n bit v ch X Y a X' Y' a' := by
  have := inter_eq_empty_of_forall (P := cellPath m n bit v ch X Y a)
    (Q := cellPath m n bit v ch X' Y' a') (fun z hz1 hz2 => by
      obtain ⟨r1, r2, r3⟩ := region_cellPath hch ha hz1
      obtain ⟨s1, s2, s3⟩ := region_cellPath hch ha' hz2
      unfold Region at r3 s3
      dsimp only at r3 s3
      omega)
  refine ⟨this.1, iff_of_false this.2 ?_⟩
  unfold Linked
  rintro ((⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
  all_goals omega

private theorem pairFine
    (hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true) (hch' : ∀ X < m, ch X < 2 * n)
    {X Y a X' Y' a' : ℕ} (hX : X ≤ m) (hX' : X' ≤ m) (hY : Y < 2 * n + 2) (hY' : Y' < 2 * n + 2)
    (ha : a < 77) (ha' : a' < 77) (hne : ¬(X = X' ∧ Y = Y' ∧ a = a')) :
    PairFine m n bit v ch X Y a X' Y' a' := by
  by_cases h1 : X = X' ∧ Y = Y'
  · obtain ⟨rfl, rfl⟩ := h1
    rcases lt_or_gt_of_ne (show a ≠ a' from fun h => hne ⟨rfl, rfl, h⟩) with h | h
    · exact pairFine_same hch ha' h
    · exact (pairFine_same hch ha h).symm
  by_cases h2 : X' = X + 1 ∧ Y = Y'
  · obtain ⟨rfl, rfl⟩ := h2
    exact pairFine_east hch hX' hY ha ha'
  by_cases h3 : X = X' + 1 ∧ Y = Y'
  · obtain ⟨rfl, rfl⟩ := h3
    exact (pairFine_east hch hX hY ha' ha).symm
  by_cases h4 : X = X' ∧ Y' = Y + 1
  · obtain ⟨rfl, rfl⟩ := h4
    exact pairFine_north hch hch' hX hY' ha ha'
  by_cases h5 : X = X' ∧ Y = Y' + 1
  · obtain ⟨rfl, rfl⟩ := h5
    exact (pairFine_north hch hch' hX hY ha' ha).symm
  · exact pairFine_far hch ha ha' (by omega)

/- A truth assignment with a true literal in every clause gives a drawing of the graph by paths
with at most one bend. -/
public theorem feasible_of_choice (v : ℕ → Bool) (ch : ℕ → ℕ)
    (h : ∀ i < m, ch i < 2 * n ∧ bit i (ch i) = true ∧ litTrue v (ch i) = true) :
    BOneCPGRecognitionFeasible (cellInstance m n bit) := by
  have hch : ∀ X < m, bit X (ch X) = true ∧ litTrue v (ch X) = true := fun X hX => (h X hX).2
  have hch' : ∀ X < m, ch X < 2 * n := fun X hX => (h X hX).1
  have hdec : ∀ x : Fin (vertexCount m n), ∃ X ≤ m, ∃ Y < 2 * n + 2, ∃ a < 77, vtx n X Y a = x :=
    fun x => exists_vtx x.isLt
  choose cX hX cY hY ca ha hx using hdec
  have hpair : ∀ x y : Fin (vertexCount m n), x ≠ y →
      PairFine m n bit v ch (cX x) (cY x) (ca x) (cX y) (cY y) (ca y) := by
    intro x y hxy
    refine pairFine hch hch' (hX x) (hX y) (hY x) (hY y) (ha x) (ha y) fun ⟨h1, h2, h3⟩ => hxy ?_
    refine Fin.ext ?_
    rw [← hx x, ← hx y, h1, h2, h3]
  refine ⟨fun x => cellPath m n bit v ch (cX x) (cY x) (ca x), fun x => ?_,
    fun x y hxy => (hpair x y hxy).1, fun x y hxy => ?_⟩
  · exact isOneBendPath_shift _ ((drawingSpec_cell hch _ _).isPath _ (ha x))
  · rw [(hpair x y hxy).2, ← mem_edgeList_iff (hX x) (hY x) (ha x) (hY y) (ha y),
      ← mem_edgeList_iff (hX y) (hY y) (ha y) (hY x) (ha x), hx x, hx y]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, hxy,
      not_false_eq_true, true_and]
    rfl

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
