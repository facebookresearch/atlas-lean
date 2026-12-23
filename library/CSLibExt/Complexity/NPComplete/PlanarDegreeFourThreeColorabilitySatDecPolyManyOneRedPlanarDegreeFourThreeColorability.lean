/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorabilityDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CSLibExt.Computability.Complexity.Karp.ColorCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to planar graph 3-colorability with maximum degree four

`satDec_polyManyOneRed_planarDegreeFourThreeColorability` composes the reduction from SAT to
3-colorability with a grid construction. Each row and its corresponding column carry a single
color. Split crossover gadgets pass the colors through a grid cell, and an extra edge imposes
inequality wherever the source graph has an edge. Integer coordinates certify a straight-line
drawing. Bounded loops emit the canonical bit encoding in polynomial time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability

open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- Every pair of distinct colors excludes a unique third color. -/
private theorem third_unique :
    ∀ a b u v : Fin 3, a ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b → u = v := by decide

/-- A coloring constraint on an edge list with vertices of type `V`. -/
private def Proper {V : Type} (es : List (V × V)) (c : V → Fin 3) : Prop :=
  ∀ e ∈ es, c e.1 ≠ c e.2

/-- Paterson's crossover with terminals west, north, east and south in that order. -/
private def crossEdges : List (Fin 13 × Fin 13) :=
  [(0, 4), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (2, 6), (2, 9), (2, 12),
   (3, 10), (3, 11), (3, 12), (4, 5), (5, 7), (5, 8), (5, 9), (6, 9), (7, 8),
   (7, 10), (7, 11), (8, 9), (8, 11), (9, 11), (11, 12)]

/-- If the first port takes the center's color, the next port has to take it too. -/
private theorem corner_step :
    ∀ a b m p q k : Fin 3, a ≠ b → a ≠ m → b ≠ m → q ≠ a →
      k ≠ a → k ≠ p → k ≠ q → p = m → q = m := by decide

/-- Two colors avoiding a common color agree when they agree on whether they take
a specified second color. -/
private theorem eq_of_avoids_of_iff :
    ∀ p q a m : Fin 3, a ≠ m → p ≠ a → q ≠ a → (p = m ↔ q = m) → p = q := by decide

/-- A proper coloring of the crossover agrees at opposite terminals. -/
private theorem cross_sound {c : Fin 13 → Fin 3} (h : Proper crossEdges c) :
    c 0 = c 2 ∧ c 1 = c 3 := by
  have h57 := h (5, 7) (by decide)
  have h58 := h (5, 8) (by decide)
  have h78 := h (7, 8) (by decide)
  have h9 : c 9 = c 7 :=
    third_unique (c 5) (c 8) (c 9) (c 7) h58
      (h (5, 9) (by decide)).symm (h (8, 9) (by decide)).symm h57.symm h78
  have h11 : c 11 = c 5 :=
    third_unique (c 7) (c 8) (c 11) (c 5) h78
      (h (7, 11) (by decide)).symm (h (8, 11) (by decide)).symm h57 h58
  have h07 := h (0, 7) (by decide)
  have h15 := h (1, 5) (by decide)
  have h27 : c 2 ≠ c 7 := h9 ▸ h (2, 9) (by decide)
  have h35 : c 3 ≠ c 5 := h11 ▸ h (3, 11) (by decide)
  have h01 : c 0 = c 8 → c 1 = c 8 :=
    corner_step _ _ _ _ _ (c 4) h57 h58 h78 h15
      (h (4, 5) (by decide)) (h (0, 4) (by decide)).symm (h (1, 4) (by decide)).symm
  have h12 : c 1 = c 8 → c 2 = c 8 :=
    corner_step _ _ _ _ _ (c 6) h57.symm h78 h58 h27
      (h9 ▸ h (6, 9) (by decide)) (h (1, 6) (by decide)).symm (h (2, 6) (by decide)).symm
  have h23 : c 2 = c 8 → c 3 = c 8 :=
    corner_step _ _ _ _ _ (c 12) h57 h58 h78 h35
      (h11 ▸ (h (11, 12) (by decide)).symm)
      (h (2, 12) (by decide)).symm (h (3, 12) (by decide)).symm
  have h30 : c 3 = c 8 → c 0 = c 8 :=
    corner_step _ _ _ _ _ (c 10) h57.symm h78 h58 h07
      ((h (7, 10) (by decide)).symm) (h (3, 10) (by decide)).symm (h (0, 10) (by decide)).symm
  exact ⟨eq_of_avoids_of_iff _ _ _ _ h78 h07 h27 ⟨h12 ∘ h01, h30 ∘ h23⟩,
    eq_of_avoids_of_iff _ _ _ _ h58 h15 h35 ⟨h23 ∘ h12, h01 ∘ h30⟩⟩

/-- Extend arbitrary colors on the horizontal and vertical wires across the crossover. -/
private def crossColor (a b : Fin 3) : Fin 13 → Fin 3 :=
  if a = b then
    ![a, a, a, a, a + 2, a + 1, a + 1, a + 2, a, a + 2, a + 1, a + 1, a + 2]
  else
    let c := -(a + b)
    ![a, b, a, b, c, a, c, b, c, b, c, a, c]

/-- The chosen extension colors every edge and takes the requested terminal colors. -/
private theorem cross_complete : ∀ a b : Fin 3,
    (∀ e : Fin 13 × Fin 13, e ∈ crossEdges → crossColor a b e.1 ≠ crossColor a b e.2) ∧
      crossColor a b 0 = a ∧ crossColor a b 1 = b ∧
      crossColor a b 2 = a ∧ crossColor a b 3 = b := by decide +kernel

/-- The three terminals, the path of four vertices, and the hub of the splitter. -/
private def splitEdges : List (Fin 8 × Fin 8) :=
  [(0, 3), (0, 4), (1, 3), (1, 6), (2, 5), (2, 6),
   (3, 4), (4, 5), (5, 6), (3, 7), (4, 7), (5, 7), (6, 7)]

/-- All three terminals of the splitter have the hub's color. -/
private theorem split_sound {c : Fin 8 → Fin 3} (h : Proper splitEdges c) :
    c 0 = c 7 ∧ c 1 = c 7 ∧ c 2 = c 7 := by
  have h34 := h (3, 4) (by decide)
  have h37 := h (3, 7) (by decide)
  have h47 := h (4, 7) (by decide)
  have h57 := h (5, 7) (by decide)
  have h67 := h (6, 7) (by decide)
  have h53 : c 5 = c 3 :=
    third_unique _ _ _ _ h47 (h (4, 5) (by decide)).symm h57 h34 h37
  have h64 : c 6 = c 4 :=
    third_unique _ _ _ _ h57 (h (5, 6) (by decide)).symm h67
      (h (4, 5) (by decide)) h47
  exact ⟨third_unique _ _ _ _ h34 (h (0, 3) (by decide)) (h (0, 4) (by decide))
      h37.symm h47.symm,
    third_unique _ _ _ _ (h64.symm ▸ h34) (h (1, 3) (by decide)) (h (1, 6) (by decide))
      h37.symm h67.symm,
    third_unique _ _ _ _ (h (5, 6) (by decide)) (h (2, 5) (by decide))
      (h (2, 6) (by decide)) h57.symm h67.symm⟩

/-- One extension of a color on the three terminals of the splitter. -/
private def splitColor (c : Fin 3) : Fin 8 → Fin 3 :=
  ![c, c, c, c + 1, c + 2, c + 1, c + 2, c]

/-- The extension of a terminal color respects the splitter's edges. -/
private theorem split_complete : ∀ c : Fin 3,
    (∀ e : Fin 8 × Fin 8, e ∈ splitEdges →
      splitColor c e.1 ≠ splitColor c e.2) ∧
      ∀ i : Fin 8, i.val < 3 → splitColor c i = c := by decide +kernel

/-! ### Tiles -/

private abbrev Pin := Fin 106
private abbrev Edge := Pin × Pin
private abbrev side : ℕ := 60000

private def expanded : List (Fin 13) := [0, 1, 2, 3, 5, 7, 9, 11]

private def pin (v : Fin 13) (k : Fin 8) : Pin :=
  ⟨8 * v.val + k.val, by omega⟩

/-- For each directed incidence, the terminal of its vertex's splitter.
The incidences sharing a terminal are consecutive in the drawing. -/
private def socket (v w : Fin 13) : Fin 8 :=
  match v.val, w.val with
  | 0, 4 => 1
  | 0, 7 => 1
  | 0, 10 => 2
  | 1, 4 => 2
  | 1, 5 => 1
  | 1, 6 => 1
  | 2, 6 => 2
  | 2, 9 => 1
  | 2, 12 => 1
  | 3, 10 => 2
  | 3, 11 => 1
  | 3, 12 => 1
  | 5, 1 => 1
  | 5, 4 => 2
  | 5, 9 => 1
  | 7, 0 => 2
  | 7, 5 => 1
  | 7, 8 => 1
  | 9, 5 => 1
  | 9, 6 => 1
  | 9, 8 => 2
  | 11, 7 => 2
  | 11, 8 => 1
  | 11, 9 => 1
  | _, _ => 0

private theorem socket_valid :
    ∀ e : Fin 13 × Fin 13, e ∈ crossEdges →
      (socket e.1 e.2).val < 3 ∧ (socket e.2 e.1).val < 3 ∧
      (e.1 ∉ expanded → socket e.1 e.2 = 0) ∧
      (e.2 ∉ expanded → socket e.2 e.1 = 0) := by decide +kernel

private def mappedCross : List Edge :=
  crossEdges.map fun (v, w) => (pin v (socket v w), pin w (socket w v))

private def crossTile : List Edge :=
  mappedCross ++ expanded.flatMap (fun v => splitEdges.map (Prod.map (pin v) (pin v)))

private def west : Pin := pin 0 0
private def north : Pin := pin 1 0
private def east : Pin := pin 2 0
private def south : Pin := pin 3 0

private def compareEdge : Edge := (pin 0 2, pin 3 2)
private def compareTile : List Edge := crossTile ++ [compareEdge]

/-- The diagonal tile uses a diamond to pass a color from south to east. -/
private def turnTile : List Edge :=
  [(east, 104), (east, 105), (south, 104), (south, 105), (104, 105)]

private def pattern (A : ℕ → ℕ → Bool) (i j : ℕ) : List Edge :=
  if i = j then turnTile else if i < j then
    if A i j then compareTile else crossTile
  else []

private theorem pin_inv (v : Fin 13) (k : Fin 8) :
    (pin v k).val / 8 = v.val ∧ (pin v k).val % 8 = k.val := by
  change (8 * v.val + k.val) / 8 = v.val ∧ (8 * v.val + k.val) % 8 = k.val
  omega

private theorem expanded_agrees {c : Pin → Fin 3} (h : Proper crossTile c)
    {v : Fin 13} (hv : v ∈ expanded) (k : Fin 8) (hk : k.val < 3) :
    c (pin v k) = c (pin v 0) := by
  have h₁ := split_sound (c := fun j => c (pin v j)) (fun e he =>
    h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨e, he, rfl⟩⟩)))
  have ha : k = 0 ∨ k = 1 ∨ k = 2 := by
    simp only [← Fin.val_inj]
    change k.val = 0 ∨ k.val = 1 ∨ k.val = 2
    omega
  rcases ha with rfl | rfl | rfl
  · rfl
  · exact h₁.2.1.trans h₁.1.symm
  · exact h₁.2.2.trans h₁.1.symm

private theorem socket_agrees {c : Pin → Fin 3} (h : Proper crossTile c)
    {v w : Fin 13} (hk : (socket v w).val < 3)
    (h0 : v ∉ expanded → socket v w = 0) :
    c (pin v (socket v w)) = c (pin v 0) := by
  by_cases hv : v ∈ expanded
  · exact expanded_agrees h hv _ hk
  · rw [h0 hv]

private theorem crossTile_sound {c : Pin → Fin 3} (h : Proper crossTile c) :
    c west = c east ∧ c north = c south := by
  apply cross_sound (c := fun v => c (pin v 0))
  intro e he
  obtain ⟨ha, hb, ha', hb'⟩ := socket_valid e he
  simpa only [socket_agrees h ha ha', socket_agrees h hb hb'] using
    h _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))

private theorem compareTile_sound {c : Pin → Fin 3} (h : Proper compareTile c) :
    c west ≠ c south := by
  have hc : Proper crossTile c := fun e he => h e (List.mem_append_left _ he)
  have he := h compareEdge (List.mem_append_right _ (by simp))
  change c (pin 0 2) ≠ c (pin 3 2) at he
  rwa [expanded_agrees hc (v := 0) (by decide) 2 (by decide),
    expanded_agrees hc (v := 3) (by decide) 2 (by decide)] at he

private theorem turnTile_sound {c : Pin → Fin 3} (h : Proper turnTile c) :
    c east = c south :=
  third_unique _ _ _ _ (h (104, 105) (by decide))
    (h (east, 104) (by decide)) (h (east, 105) (by decide))
    (h (south, 104) (by decide)) (h (south, 105) (by decide))

private def tileColor (a b : Fin 3) (p : Pin) : Fin 3 :=
  let v := Fin.ofNat 13 (p.val / 8)
  let k := Fin.ofNat 8 (p.val % 8)
  if v ∈ expanded then splitColor (crossColor a b v) k else crossColor a b v

private theorem tileColor_pin (a b : Fin 3) (v : Fin 13) (k : Fin 8) :
    tileColor a b (pin v k) =
      if v ∈ expanded then splitColor (crossColor a b v) k else crossColor a b v := by
  unfold tileColor
  rw [(pin_inv v k).1, (pin_inv v k).2, Fin.ofNat_val_eq_self, Fin.ofNat_val_eq_self]

private theorem tileColor_port (a b : Fin 3) (v : Fin 13) (k : Fin 8) (hk : k.val < 3) :
    tileColor a b (pin v k) = crossColor a b v := by
  rw [tileColor_pin]
  split
  · exact (split_complete _).2 k hk
  · rfl

private theorem crossTile_complete (a b : Fin 3) : Proper crossTile (tileColor a b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · obtain ⟨⟨v, w⟩, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨hv, hw, -, -⟩ := socket_valid _ hm
    change tileColor a b (pin v (socket v w)) ≠ tileColor a b (pin w (socket w v))
    rw [tileColor_port _ _ _ _ hv, tileColor_port _ _ _ _ hw]
    exact (cross_complete a b).1 _ hm
  · obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨j, k⟩, hk, rfl⟩ := List.mem_map.mp h
    change tileColor a b (pin v j) ≠ tileColor a b (pin v k)
    rw [tileColor_pin, tileColor_pin, ite_eq_left hv, ite_eq_left hv]
    exact (split_complete _).1 _ hk

private theorem compareTile_complete {a b : Fin 3} (hab : a ≠ b) :
    Proper compareTile (tileColor a b) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact crossTile_complete _ _ _ he
  · rw [List.mem_singleton] at he
    subst e
    change tileColor a b (pin 0 2) ≠ tileColor a b (pin 3 2)
    rw [tileColor_port _ _ _ _ (by decide), tileColor_port _ _ _ _ (by decide)]
    rwa [(cross_complete a b).2.1, (cross_complete a b).2.2.2.2]

private def turnColor (a : Fin 3) (p : Pin) : Fin 3 :=
  if p = 104 then a + 1 else if p = 105 then a + 2 else a

private theorem turn_complete (a : Fin 3) (e : Edge) (he : e ∈ turnTile) :
    turnColor a e.1 ≠ turnColor a e.2 := by
  have h : ∀ c : Fin 3, turnTile.all (fun d => decide (turnColor c d.1 ≠ turnColor c d.2)) :=
    by decide
  exact of_decide_eq_true (List.all_eq_true.mp (h a) e he)

/-- Integer coordinates within a tile. Slots that never occur on edges are
assigned distinct coordinates outside the tile. -/
private def coordList : List (ℕ × ℕ) :=
  [(0, 30000), (1700, 31700), (1700, 28300), (901, 30731),
   (731, 29473), (1071, 29133), (1615, 30017), (1071, 29813),
   (30000, 60000), (31700, 58300), (28300, 58300), (30731, 59099),
   (29473, 59269), (29133, 58929), (30017, 58385), (29813, 58929),
   (60000, 30000), (58300, 28300), (58300, 31700), (59099, 29269),
   (59269, 30527), (58929, 30867), (58385, 29983), (58929, 30187),
   (30000, 0), (31700, 1700), (28300, 1700), (30731, 901),
   (29473, 731), (29133, 1071), (30017, 1615), (29813, 1071),
   (20000, 40000), (61033, 61033), (61034, 61034), (61035, 61035),
   (61036, 61036), (61037, 61037), (61038, 61038), (61039, 61039),
   (29350, 38429), (31571, 40651), (28300, 40000), (30363, 39574),
   (29094, 39144), (28885, 39458), (29922, 40234), (29539, 39588),
   (40000, 40000), (61049, 61049), (61050, 61050), (61051, 61051),
   (61052, 61052), (61053, 61053), (61054, 61054), (61055, 61055),
   (20651, 28429), (21571, 30651), (18300, 30000), (20975, 29574),
   (19836, 29144), (19366, 29458), (19987, 30234), (20020, 29588),
   (30000, 30000), (61065, 61065), (61066, 61066), (61067, 61067),
   (61068, 61068), (61069, 61069), (61070, 61070), (61071, 61071),
   (40651, 28429), (39349, 31571), (38300, 30000), (39908, 30016),
   (39703, 29199), (39233, 29513), (38921, 30675), (39443, 29827),
   (20000, 20000), (61081, 61081), (61082, 61082), (61083, 61083),
   (61084, 61084), (61085, 61085), (61086, 61086), (61087, 61087),
   (31202, 18798), (30651, 21571), (28798, 21202), (30817, 20249),
   (30279, 19854), (29799, 20335), (29807, 21259), (30169, 20408),
   (40000, 20000), (61097, 61097), (61098, 61098), (61099, 61099),
   (61100, 61100), (61101, 61101), (61102, 61102), (61103, 61103),
   (42000, 18000), (48000, 12000)]

private theorem coordList_length : coordList.length = 106 := rfl

private def coords (p : Pin) : ℕ × ℕ :=
  coordList[p.val]'(by rw [coordList_length]; exact p.isLt)

private def place (i j : ℕ) (p : Pin) : ℕ × ℕ :=
  (side * j + (coords p).1, side * i + (coords p).2)

private def interior (p : Pin) : Prop :=
  0 < (coords p).1 ∧ (coords p).1 < side ∧ 0 < (coords p).2 ∧ (coords p).2 < side

private instance instDecidableInterior (p : Pin) : Decidable (interior p) := by
  unfold interior
  infer_instance

private theorem boundary : coords west = (0, 30000) ∧ coords north = (30000, side) ∧
    coords east = (side, 30000) ∧ coords south = (30000, 0) := by decide

private def inTile (p : Pin) : Prop :=
  p = west ∨ p = north ∨ p = east ∨ p = south ∨ interior p

private instance instDecidableInTile (p : Pin) : Decidable (inTile p) := by
  unfold inTile
  infer_instance

private theorem interior_iff {p : Pin} (hp : inTile p) :
    interior p ↔ p ≠ west ∧ p ≠ north ∧ p ≠ east ∧ p ≠ south := by
  constructor
  · intro h
    unfold interior at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [boundary] at h
  · rcases hp with rfl | rfl | rfl | rfl | hp <;> simp [*]

private def incident (es : List Edge) (p : Pin) : List Pin :=
  es.filterMap fun (a, b) => if p = a then some b else if p = b then some a else none

private theorem incident_mem {es : List Edge} {p q : Pin} (hn : p ≠ q) :
    (p, q) ∈ es ∨ (q, p) ∈ es → q ∈ incident es p := by
  rintro (h | h)
  · exact List.mem_filterMap.mpr ⟨(p, q), h, by simp⟩
  · exact List.mem_filterMap.mpr ⟨(q, p), h, by simp [hn]⟩

private theorem coords_injective : ∀ a b : Pin, coords a = coords b → a = b := by
  have h : coordList.Nodup := by decide +kernel
  intro a b e
  let i : Fin coordList.length := ⟨a.val, by rw [coordList_length]; exact a.isLt⟩
  let j : Fin coordList.length := ⟨b.val, by rw [coordList_length]; exact b.isLt⟩
  have he : coordList.get i = coordList.get j := e
  exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp h he))

private def checkPairs {α : Type} (ok : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (ok a) && checkPairs ok l

private theorem checkPairs_spec {α : Type} (R : α → α → Prop) [DecidableRel R] (l : List α) :
    checkPairs (fun a b => decide (R a b)) l = true ↔ l.Pairwise R := by
  induction l with
  | nil => simp [checkPairs]
  | cons a l ih => simp [checkPairs, List.all_eq_true, ih]

private def distinctDirections (e f : Edge) : Prop := e.1 ≠ f.2 ∨ e.2 ≠ f.1

private instance instDecidableDistinctDirections : DecidableRel distinctDirections := by
  intro a b
  unfold distinctDirections
  infer_instance

private def validEdge (e : Edge) : Prop :=
  e.1 ≠ e.2 ∧ inTile e.1 ∧ inTile e.2 ∧ (interior e.1 ∨ interior e.2)

private instance instDecidableValidEdge : DecidablePred validEdge := by
  intro e
  unfold validEdge
  infer_instance

private def checkTile (es : List Edge) : Bool :=
  decide es.Nodup && checkPairs (fun a b => decide (distinctDirections a b)) es &&
    es.all (fun e => decide (validEdge e)) &&
    (List.ofFn (fun p : Pin => p)).all
      (fun p => decide ((incident es p).length ≤ if interior p then 4 else 2))

private theorem checkTile_spec {es : List Edge} (h : checkTile es = true) :
    es.Nodup ∧ es.Pairwise (fun (a, b) (c, d) => a ≠ d ∨ b ≠ c) ∧
      (∀ e ∈ es, e.1 ≠ e.2 ∧ inTile e.1 ∧ inTile e.2 ∧ (interior e.1 ∨ interior e.2)) ∧
      ∀ p : Pin, (incident es p).length ≤ if interior p then 4 else 2 := by
  simp only [checkTile, Bool.and_eq_true, decide_eq_true_eq,
    checkPairs_spec, List.all_eq_true, List.mem_ofFn, and_assoc] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun p => h.2.2.2 p ⟨p, rfl⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 450000 in
-- The kernel checks all incidences for every pin of the three finite tile types.
private theorem tile_table :
    ∀ es ∈ [turnTile, crossTile, compareTile],
      es.Nodup ∧ es.Pairwise (fun (a, b) (c, d) => a ≠ d ∨ b ≠ c) ∧
      (∀ e ∈ es, e.1 ≠ e.2 ∧ inTile e.1 ∧ inTile e.2 ∧
        (interior e.1 ∨ interior e.2)) ∧
      ∀ p : Pin, (incident es p).length ≤ if interior p then 4 else 2 := by
  intro es he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact checkTile_spec (by decide +kernel)
  · exact checkTile_spec (by decide +kernel)
  · exact checkTile_spec (by decide +kernel)

private theorem pattern_table (A : ℕ → ℕ → Bool) (i j : ℕ) :
    (pattern A i j).Nodup ∧
      (pattern A i j).Pairwise (fun (a, b) (c, d) => a ≠ d ∨ b ≠ c) ∧
      (∀ e ∈ pattern A i j, e.1 ≠ e.2 ∧ inTile e.1 ∧ inTile e.2 ∧
        (interior e.1 ∨ interior e.2)) ∧
      ∀ p : Pin, (incident (pattern A i j) p).length ≤ if interior p then 4 else 2 := by
  unfold pattern
  split
  · exact tile_table _ (by simp)
  · split
    · split
      · exact tile_table _ (by simp)
      · exact tile_table _ (by simp)
    · simp [incident]

/-! ### The grid -/

private def cell (A : ℕ → ℕ → Bool) (i j : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pattern A i j).map (Prod.map (place i j) (place i j))

private def grid (A : ℕ → ℕ → Bool) (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((List.range n).product (List.range n)).flatMap fun (i, j) => cell A i j

private theorem mem_grid {A : ℕ → ℕ → Bool} {n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ grid A n ↔ ∃ i < n, ∃ j < n, e ∈ cell A i j := by
  simp [grid, List.product, List.mem_flatMap, List.mem_map]

private theorem proper_grid {A : ℕ → ℕ → Bool} {n : ℕ} {c : (ℕ × ℕ) → Fin 3} :
    Proper (grid A n) c ↔
      ∀ i < n, ∀ j < n, Proper (pattern A i j) (c ∘ place i j) := by
  constructor
  · intro h i hi j hj e he
    exact h _ (mem_grid.mpr ⟨i, hi, j, hj, List.mem_map.mpr ⟨e, he, rfl⟩⟩)
  · intro h e he
    obtain ⟨i, hi, j, hj, he⟩ := mem_grid.mp he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    exact h i hi j hj d hd

private theorem horizontal (i j : ℕ) : place i j east = place i (j + 1) west := by
  simp [place, boundary.2.2.1, boundary.1, Nat.mul_succ]

private theorem vertical (i j : ℕ) : place i j north = place (i + 1) j south := by
  simp [place, boundary.2.1, boundary.2.2.2, Nat.mul_succ]

private theorem copy_colors {A : ℕ → ℕ → Bool} {n : ℕ} {c : (ℕ × ℕ) → Fin 3}
    (h : Proper (grid A n) c) :
    ∀ i j, i < j → j < n →
      c (place i j west) = c (place i i south) ∧
      c (place i j south) = c (place j j south) := by
  have hp := proper_grid.mp h
  have cross (i j : ℕ) (hij : i < j) (hj : j < n) :
      Proper crossTile (c ∘ place i j) := by
    have h' := hp i (hij.trans hj) j hj
    simp only [pattern, hij.ne, hij, ↓reduceIte] at h'
    split at h'
    · exact fun e he => h' _ (List.mem_append_left _ he)
    · exact h'
  have turn (i : ℕ) (hi : i < n) :
      c (place i i east) = c (place i i south) :=
    turnTile_sound (by simpa only [pattern, ↓reduceIte] using hp i hi i hi)
  intro i j hij hj
  constructor
  · induction j with
    | zero => omega
    | succ j ih =>
      rw [← horizontal]
      by_cases e : i = j
      · subst j
        exact turn i (by omega)
      · have hij' : i < j := by omega
        exact (crossTile_sound (cross i j hij' (by omega))).1.symm.trans (ih hij' (by omega))
  · have aux (d : ℕ) : ∀ r, r + d = j → c (place r j south) = c (place j j south) := by
      induction d with
      | zero => intro r hr; simpa using congrArg (fun a => c (place a j south)) hr
      | succ d ih =>
        intro r hr
        have hlt : r < j := by omega
        have he := (crossTile_sound (cross r j hlt hj)).2
        simp only [Function.comp_apply, vertical] at he
        rw [← he]
        exact ih (r + 1) (by omega)
    exact aux (j - i) i (by omega)

private def aligned (p : ℕ × ℕ) : Prop := p.1 % side = 0 ∨ p.2 % side = 0

private instance instDecidableAligned (p : ℕ × ℕ) : Decidable (aligned p) := by
  unfold aligned
  infer_instance

private def home (p : ℕ × ℕ) : ℕ × ℕ := (p.2 / side, p.1 / side)

private def adjacentCell (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % side = 0 then ((home p).1, (home p).2 - 1) else ((home p).1 - 1, (home p).2)

private theorem interior_home {p : Pin} (hp : interior p) (i j : ℕ) :
    home (place i j p) = (i, j) ∧ ¬ aligned (place i j p) := by
  obtain ⟨ha, hb, hc, hd⟩ := hp
  unfold side at hb hd
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · change (60000 * i + (coords p).2) / 60000 = i
    omega
  · change (60000 * j + (coords p).1) / 60000 = j
    omega
  · change ¬ ((60000 * j + (coords p).1) % 60000 = 0 ∨
      (60000 * i + (coords p).2) % 60000 = 0)
    omega

private theorem west_home (i j : ℕ) :
    home (place i j west) = (i, j) ∧ (place i j west).1 % side = 0 := by
  simp only [home, place, boundary, side]
  exact ⟨Prod.ext (by omega) (by omega), by omega⟩

private theorem south_home (i j : ℕ) :
    home (place i j south) = (i, j) ∧
      (place i j south).1 % side ≠ 0 ∧ (place i j south).2 % side = 0 := by
  simp only [home, place, boundary, side]
  exact ⟨Prod.ext (by omega) (by omega), by omega, by omega⟩

private theorem cellOf {i j : ℕ} {p : Pin} (hp : inTile p) :
    home (place i j p) = (i, j) ∨
      aligned (place i j p) ∧ adjacentCell (place i j p) = (i, j) := by
  rcases hp with rfl | rfl | rfl | rfl | hp
  · exact Or.inl (west_home i j).1
  · rw [vertical]
    obtain ⟨h, hx, hy⟩ := south_home (i + 1) j
    exact Or.inr ⟨Or.inr hy, by simp [adjacentCell, hx, h]⟩
  · rw [horizontal]
    obtain ⟨h, hx⟩ := west_home i (j + 1)
    exact Or.inr ⟨Or.inl hx, by simp [adjacentCell, hx, h]⟩
  · exact Or.inl (south_home i j).1
  · exact Or.inl (interior_home hp i j).1

private theorem place_injective (i j : ℕ) : Function.Injective (place i j) := by
  intro p q h
  apply coords_injective
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  exact Prod.ext (Nat.add_left_cancel hx) (Nat.add_left_cancel hy)

open scoped Classical in
private noncomputable def readPin (i j : ℕ) (p : ℕ × ℕ) : Pin :=
  Function.invFun (place i j) p

private theorem readPin_place (i j : ℕ) (p : Pin) :
    readPin i j (place i j p) = p :=
  Function.leftInverse_invFun (place_injective i j) p

open scoped Classical in
private noncomputable def paint (c : ℕ → Fin 3) (p : ℕ × ℕ) : Fin 3 :=
  if p.1 % side = 0 then c (home p).1
  else if p.2 % side = 0 then c (home p).2
  else
    let (i, j) := home p
    let k := readPin i j p
    if i = j then turnColor (c i) k else tileColor (c i) (c j) k

private theorem paint_west (c : ℕ → Fin 3) (i j : ℕ) :
    paint c (place i j west) = c i := by
  simp [paint, (west_home i j).1, (west_home i j).2]

private theorem paint_south (c : ℕ → Fin 3) (i j : ℕ) :
    paint c (place i j south) = c j := by
  simp [paint, (south_home i j).1, (south_home i j).2.1, (south_home i j).2.2]

private theorem paint_interior (c : ℕ → Fin 3) {p : Pin} (hp : interior p) (i j : ℕ) :
    paint c (place i j p) =
      if i = j then turnColor (c i) p else tileColor (c i) (c j) p := by
  obtain ⟨hh, hw⟩ := interior_home hp i j
  obtain ⟨hx, hy⟩ := not_or.mp hw
  simp [paint, hx, hy, hh, readPin_place]

private theorem paint_turn (c : ℕ → Fin 3) (i : ℕ) {p : Pin}
    (hp : p = east ∨ p = south ∨ interior p) :
    paint c (place i i p) = turnColor (c i) p := by
  rcases hp with rfl | rfl | hp
  · rw [horizontal, paint_west]
    rfl
  · rw [paint_south]
    rfl
  · simp [paint_interior c hp]

private theorem paint_cross (c : ℕ → Fin 3) {i j : ℕ} (h : i ≠ j)
    {p : Pin} (hp : inTile p) :
    paint c (place i j p) = tileColor (c i) (c j) p := by
  rcases hp with rfl | rfl | rfl | rfl | hp
  · rw [paint_west, west, tileColor_port _ _ _ _ (by decide)]
    exact (cross_complete (c i) (c j)).2.1.symm
  · rw [vertical, paint_south, north, tileColor_port _ _ _ _ (by decide)]
    exact (cross_complete (c i) (c j)).2.2.1.symm
  · rw [horizontal, paint_west, east, tileColor_port _ _ _ _ (by decide)]
    exact (cross_complete (c i) (c j)).2.2.2.1.symm
  · rw [paint_south, south, tileColor_port _ _ _ _ (by decide)]
    exact (cross_complete (c i) (c j)).2.2.2.2.symm
  · simp [paint_interior c hp, h]

private theorem turn_vertices (e : Edge) (he : e ∈ turnTile) :
    (e.1 = east ∨ e.1 = south ∨ interior e.1) ∧
      (e.2 = east ∨ e.2 = south ∨ interior e.2) := by
  simp only [turnTile, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem colorable_grid (A : ℕ → ℕ → Bool) (n : ℕ) :
    (∃ c, Proper (grid A n) c) ↔
      ∃ c : ℕ → Fin 3, ∀ i < n, ∀ j < n, i < j → A i j → c i ≠ c j := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c (place i i south), fun i hi j hj hij ha => ?_⟩
    obtain ⟨h₁, h₂⟩ := copy_colors hc i j hij hj
    have hp := proper_grid.mp hc i hi j hj
    change c (place i i south) ≠ c (place j j south)
    rw [← h₁, ← h₂]
    exact compareTile_sound (by simpa [pattern, hij, hij.ne, ha] using hp)
  · rintro ⟨c, hc⟩
    refine ⟨paint c, proper_grid.mpr fun i hi j hj e he => ?_⟩
    by_cases heq : i = j
    · subst j
      have he' : e ∈ turnTile := by simpa [pattern] using he
      obtain ⟨hp, hq⟩ := turn_vertices e he'
      change paint c (place i i e.1) ≠ paint c (place i i e.2)
      rw [paint_turn c i hp, paint_turn c i hq]
      exact turn_complete _ _ he'
    · obtain ⟨-, hp, hq, -⟩ := (pattern_table A i j).2.2.1 e he
      change paint c (place i j e.1) ≠ paint c (place i j e.2)
      rw [paint_cross c heq hp, paint_cross c heq hq]
      unfold pattern at he
      split at he
      · contradiction
      · split at he
        · rename_i hij
          split at he
          · rename_i ha
            exact compareTile_complete (hc i hi j hj hij ha) e he
          · exact crossTile_complete _ _ e he
        · simp at he

/-! ### Straight-line drawing -/

open SimpleGraph (Segment)

private def realPoint (p : ℕ × ℕ) : ℝ × ℝ := (p.1, p.2)

private def project (v : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  (v.1 : ℝ) * p.1 + (v.2 : ℝ) * p.2

private def projectInt (v : ℤ × ℤ) (p : ℕ × ℕ) : ℤ :=
  v.1 * (p.1 : ℤ) + v.2 * (p.2 : ℤ)

private def normal (p q : ℕ × ℕ) : ℤ × ℤ :=
  ((p.2 : ℤ) - q.2, (q.1 : ℤ) - p.1)

private def drawn (i j : ℕ) (p : Pin) : ℝ × ℝ := realPoint (place i j p)

private theorem project_drawn (i j : ℕ) (v : ℤ × ℤ) (p : Pin) :
    project v (drawn i j p) =
      (projectInt v (coords p) : ℝ) + project v (realPoint (side * j, side * i)) := by
  simp [project, projectInt, drawn, realPoint, place]
  ring

private theorem project_between {v : ℤ × ℤ} {a b p : ℝ × ℝ} (h : p ∈ Segment a b)
    {l u : ℝ} (hl₁ : l ≤ project v a) (hl₂ : l ≤ project v b)
    (hu₁ : project v a ≤ u) (hu₂ : project v b ≤ u) :
    l ≤ project v p ∧ project v p ≤ u := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  have eq : project v p = (1 - t) * project v a + t * project v b := by
    simp only [project, hx, hy]
    ring
  constructor
  · nlinarith only [eq, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hl₁),
      mul_nonneg ht (sub_nonneg.mpr hl₂)]
  · nlinarith only [eq, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu₁),
      mul_nonneg ht (sub_nonneg.mpr hu₂)]

private theorem project_upper_endpoint {v : ℤ × ℤ} {a b p : ℝ × ℝ} {u : ℝ}
    (hp : p ∈ Segment a b) (ha : project v a ≤ u) (hb : project v b ≤ u)
    (hs : project v a < u ∨ project v b < u) (hu : u ≤ project v p) :
    p ∈ ({a, b} : Set (ℝ × ℝ)) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  have eq : project v p = (1 - t) * project v a + t * project v b := by
    simp only [project, hx, hy]
    ring
  have ht01 : t = 0 ∨ t = 1 := by
    by_contra! h
    have h0 : 0 < t := lt_of_le_of_ne ht h.1.symm
    have h1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht' h.2)
    rcases hs with hs | hs
    · nlinarith only [eq, hu, mul_pos h1 (sub_pos.mpr hs),
        mul_nonneg ht (sub_nonneg.mpr hb)]
    · nlinarith only [eq, hu, mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha),
        mul_pos h0 (sub_pos.mpr hs)]
  rcases ht01 with rfl | rfl
  · exact Or.inl (Prod.ext (by linarith) (by linarith))
  · exact Or.inr (Prod.ext (by linarith) (by linarith))

private theorem reverse_segment {a b p : ℝ × ℝ} :
    p ∈ Segment a b → p ∈ Segment b a := by
  rintro ⟨t, ht, ht', hx, hy⟩
  refine ⟨1 - t, sub_nonneg.mpr ht', by linarith, ?_, ?_⟩
  · rw [hx]
    ring
  · rw [hy]
    ring

private def separated (v : ℤ × ℤ) (a b c d : Pin) : Prop :=
  max (projectInt v (coords a)) (projectInt v (coords b)) <
    min (projectInt v (coords c)) (projectInt v (coords d))

private instance instDecidableSeparated (v : ℤ × ℤ) (a b c d : Pin) :
    Decidable (separated v a b c d) := by unfold separated; infer_instance

private def directions (a b c d : Pin) : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), normal (coords a) (coords b), normal (coords c) (coords d)]

private def separatedEither (a b c d : Pin) : Prop :=
  ∃ v ∈ directions a b c d, separated v a b c d ∨ separated v c d a b

private instance instDecidableSeparatedEither (a b c d : Pin) :
    Decidable (separatedEither a b c d) := by unfold separatedEither; infer_instance

private def slanted (a b c : Pin) : Prop :=
  let v := normal (coords a) (coords b)
  projectInt v (coords a) ≠ projectInt v (coords c)

private instance instDecidableSlanted (a b c : Pin) : Decidable (slanted a b c) := by
  unfold slanted
  infer_instance

private def locallySafe (e e' : Edge) : Prop :=
  (e.1 = e'.1 ∧ slanted e.1 e.2 e'.2) ∨
  (e.1 = e'.2 ∧ slanted e.1 e.2 e'.1) ∨
  (e.2 = e'.1 ∧ slanted e.2 e.1 e'.2) ∨
  (e.2 = e'.2 ∧ slanted e.2 e.1 e'.1) ∨
  separatedEither e.1 e.2 e'.1 e'.2

private instance instDecidableLocallySafe (e e' : Edge) :
    Decidable (locallySafe e e') := by unfold locallySafe; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 450000 in
-- The intersection certificate considers every unordered pair of tile edges.
private theorem local_certificate :
    turnTile.Pairwise locallySafe ∧ compareTile.Pairwise locallySafe := by
  constructor <;> apply (checkPairs_spec locallySafe _).mp <;> decide +kernel

private theorem separates_drawn (i j : ℕ) {v : ℤ × ℤ} {a b c d : Pin}
    (h : separated v a b c d) {p : ℝ × ℝ}
    (h₁ : p ∈ Segment (drawn i j a) (drawn i j b))
    (h₂ : p ∈ Segment (drawn i j c) (drawn i j d)) : False := by
  let low := min (project v (drawn i j c)) (project v (drawn i j d))
  let high := max (project v (drawn i j a)) (project v (drawn i j b))
  have hp₁ := (project_between (v := v) h₁ (min_le_left ..) (min_le_right ..)
    (le_max_left ..) (le_max_right ..)).2
  have hp₂ := (project_between (v := v) h₂ (min_le_left ..) (min_le_right ..)
    (le_max_left ..) (le_max_right ..)).1
  have hlt : high < low := by
    simp only [separated, max_lt_iff, lt_min_iff] at h
    simp only [high, low, max_lt_iff, lt_min_iff, project_drawn, add_lt_add_iff_right]
    exact_mod_cast h
  exact hlt.not_ge (hp₂.trans hp₁)

private theorem slanted_meet (i j : ℕ) {a b c : Pin} (h : slanted a b c) {p : ℝ × ℝ}
    (h₁ : p ∈ Segment (drawn i j a) (drawn i j b))
    (h₂ : p ∈ Segment (drawn i j a) (drawn i j c)) : p = drawn i j a := by
  let v := normal (coords a) (coords b)
  have hab : project v (drawn i j a) = project v (drawn i j b) := by
    simp [v, project_drawn, projectInt, normal]
    ring
  have hac : project v (drawn i j a) ≠ project v (drawn i j c) := by
    rw [project_drawn, project_drawn, ne_eq, add_left_inj]
    exact_mod_cast (show projectInt v (coords a) ≠ projectInt v (coords c) from h)
  have hp := project_between h₁ le_rfl hab.le le_rfl hab.ge
  obtain ⟨t, -, -, hx, hy⟩ := h₂
  have eq : project v p - project v (drawn i j a) =
      t * (project v (drawn i j c) - project v (drawn i j a)) := by
    simp only [project, hx, hy]
    ring
  rw [le_antisymm hp.2 hp.1, sub_self, eq_comm, mul_eq_zero] at eq
  have ht := eq.resolve_right (sub_ne_zero.mpr hac.symm)
  exact Prod.ext (by simp [hx, ht]) (by simp [hy, ht])

private def meet (a b c d : ℝ × ℝ) : Prop :=
  Segment a b ∩ Segment c d ⊆ ({a, b} : Set (ℝ × ℝ)) ∩ {c, d}

private theorem local_meet (i j : ℕ) {e e' : Edge} (h : locallySafe e e') :
    meet (drawn i j e.1) (drawn i j e.2) (drawn i j e'.1) (drawn i j e'.2) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨c, d⟩ := e'
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := hp
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨v, -, h | h⟩
  · rw [slanted_meet i j h hp₁ hp₂]
    exact ⟨Or.inl rfl, Or.inl rfl⟩
  · rw [slanted_meet i j h hp₁ (reverse_segment hp₂)]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · rw [slanted_meet i j h (reverse_segment hp₁) hp₂]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [slanted_meet i j h (reverse_segment hp₁) (reverse_segment hp₂)]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  · exact (separates_drawn i j h hp₁ hp₂).elim
  · exact (separates_drawn i j h hp₂ hp₁).elim

private theorem pattern_meet {A : ℕ → ℕ → Bool} {i j : ℕ} {e e' : Edge}
    (h : e ∈ pattern A i j) (h' : e' ∈ pattern A i j) (hne : e ≠ e') :
    meet (drawn i j e.1) (drawn i j e.2) (drawn i j e'.1) (drawn i j e'.2) := by
  let R (x y : Edge) : Prop :=
    meet (drawn i j x.1) (drawn i j x.2) (drawn i j y.1) (drawn i j y.2)
  let instSymmMeet : Std.Symm R := ⟨fun a b h => fun p hp => ⟨(h ⟨hp.2, hp.1⟩).2,
    (h ⟨hp.2, hp.1⟩).1⟩⟩
  have hc : compareTile.Pairwise R := local_certificate.2.imp (local_meet i j)
  have ht : turnTile.Pairwise R := local_certificate.1.imp (local_meet i j)
  have hp : (pattern A i j).Pairwise R := by
    unfold pattern
    split
    · exact ht
    · split
      · split
        · exact hc
        · exact hc.sublist (List.sublist_append_left _ _)
      · exact .nil
  exact hp.forall h h' hne

private theorem tile_bounds {p : Pin} (hp : inTile p) :
    (coords p).1 ≤ side ∧ (coords p).2 ≤ side := by
  rcases hp with rfl | rfl | rfl | rfl | hp
  · simp [boundary, side]
  · simp [boundary, side]
  · simp [boundary, side]
  · simp [boundary, side]
  · exact ⟨hp.2.1.le, hp.2.2.2.le⟩

private def axis (x : Bool) : ℤ × ℤ := if x then (1, 0) else (0, 1)

private theorem axis_bounds (x : Bool) (i j : ℕ) {p : Pin} (h : inTile p) :
    let b : ℝ := if x then side * j else side * i
    (b ≤ project (axis x) (drawn i j p) ∧ project (axis x) (drawn i j p) ≤ b + side) ∧
      (interior p → b < project (axis x) (drawn i j p) ∧
        project (axis x) (drawn i j p) < b + side) := by
  obtain ⟨hx, hy⟩ := tile_bounds h
  cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, axis, project, drawn, realPoint,
    place, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add, Nat.cast_add,
    Nat.cast_mul]
  · have hy' : ((coords p).2 : ℝ) ≤ side := by exact_mod_cast hy
    refine ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) (coords p).2,
      Nat.cast_nonneg (α := ℝ) (coords p).1], by linarith⟩, fun hp => ?_⟩
    have h0 : (0 : ℝ) < (coords p).2 := by exact_mod_cast hp.2.2.1
    have h1 : ((coords p).2 : ℝ) < side := by exact_mod_cast hp.2.2.2
    constructor <;> linarith
  · have hx' : ((coords p).1 : ℝ) ≤ side := by exact_mod_cast hx
    refine ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) (coords p).2,
      Nat.cast_nonneg (α := ℝ) (coords p).1], by linarith⟩, fun hp => ?_⟩
    have h0 : (0 : ℝ) < (coords p).1 := by exact_mod_cast hp.1
    have h1 : ((coords p).1 : ℝ) < side := by exact_mod_cast hp.2.1
    constructor <;> linarith

private theorem meet_of_gap {a b c d : ℝ × ℝ} {v : ℤ × ℤ} {u l : ℝ} (hgap : u ≤ l)
    (ha : project v a ≤ u) (hb : project v b ≤ u)
    (hc : l ≤ project v c) (hd : l ≤ project v d)
    (hu : project v a < u ∨ project v b < u) (hl : l < project v c ∨ l < project v d) :
    meet a b c d := by
  let w : ℤ × ℤ := (-v.1, -v.2)
  have hw (p : ℝ × ℝ) : project w p = -project v p := by simp [project, w, add_comm]
  intro p hp
  have hp' := (project_between hp.1 (min_le_left ..) (min_le_right ..) ha hb).2
  have hq' := (project_between hp.2 hc hd (le_max_left ..) (le_max_right ..)).1
  refine ⟨project_upper_endpoint hp.1 ha hb hu (hgap.trans hq'), ?_⟩
  apply project_upper_endpoint (v := w) (u := -l) hp.2
  · simpa [hw]
  · simpa [hw]
  · simpa only [hw, neg_lt_neg_iff] using hl
  · rw [hw]
    exact neg_le_neg (hp'.trans hgap)

private theorem separated_cells {A : ℕ → ℕ → Bool} {i j k l : ℕ} {e f : Edge}
    (he : e ∈ pattern A i j) (hf : f ∈ pattern A k l)
    (x : Bool) (h : (if x then j else i) < (if x then l else k)) :
    meet (drawn i j e.1) (drawn i j e.2) (drawn k l f.1) (drawn k l f.2) := by
  obtain ⟨-, hp, hq, hmid⟩ := (pattern_table A i j).2.2.1 e he
  obtain ⟨-, hr, hs, hmid'⟩ := (pattern_table A k l).2.2.1 f hf
  have a := axis_bounds x i j hp
  have b := axis_bounds x i j hq
  have c := axis_bounds x k l hr
  have d := axis_bounds x k l hs
  refine meet_of_gap ?_ a.1.2 b.1.2 c.1.1 d.1.1 ?_ ?_
  · cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
      exact_mod_cast (show side * _ + side ≤ side * _ by unfold side; omega)
  · exact hmid.elim (fun hm => Or.inl (a.2 hm).2) (fun hm => Or.inr (b.2 hm).2)
  · exact hmid'.elim (fun hm => Or.inl (c.2 hm).1) (fun hm => Or.inr (d.2 hm).1)

private theorem meet_swap {a b c d : ℝ × ℝ} (h : meet c d a b) : meet a b c d :=
  fun _ hp => ⟨(h ⟨hp.2, hp.1⟩).2, (h ⟨hp.2, hp.1⟩).1⟩

private theorem grid_meet {A : ℕ → ℕ → Bool} {n : ℕ} {e f : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ grid A n) (hf : f ∈ grid A n) (hne : e ≠ f) :
    meet (realPoint e.1) (realPoint e.2) (realPoint f.1) (realPoint f.2) := by
  obtain ⟨i, -, j, -, he⟩ := mem_grid.mp he
  obtain ⟨k, -, l, -, hf⟩ := mem_grid.mp hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact separated_cells ha hb false hik
  · rcases lt_trichotomy j l with hjl | rfl | hlj
    · exact separated_cells ha hb true hjl
    · exact pattern_meet ha hb (fun h => hne (congrArg _ h))
    · exact meet_swap (separated_cells hb ha true hlj)
  · exact meet_swap (separated_cells hb ha false hki)

/-! ### Edge lists and degrees -/

private theorem unaligned_cell {A : ℕ → ℕ → Bool} {i j : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ cell A i j) {p : ℕ × ℕ} (hp : p = e.1 ∨ p = e.2) (h : ¬ aligned p) :
    home p = (i, j) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  obtain ⟨-, ha, hb, -⟩ := (pattern_table A i j).2.2.1 d hd
  rcases hp with rfl | rfl
  · exact (cellOf ha).resolve_right (fun hs => h hs.1)
  · exact (cellOf hb).resolve_right (fun hs => h hs.1)

private theorem fresh_cell {A : ℕ → ℕ → Bool} {i j k l : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ cell A i j) (hf : e ∈ cell A k l ∨ e.swap ∈ cell A k l) :
    (i, j) = (k, l) := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  obtain ⟨-, -, -, hc⟩ := (pattern_table A i j).2.2.1 d hd
  have key {p : ℕ × ℕ} (hp : p = place i j d.1 ∨ p = place i j d.2)
      (hn : ¬ aligned p) : home p = (k, l) := by
    rcases hf with hf | hf
    · exact unaligned_cell hf hp hn
    · exact unaligned_cell hf hp.symm hn
  rcases hc with h | h
  · obtain ⟨hh, hn⟩ := interior_home h i j
    exact hh.symm.trans (key (Or.inl rfl) hn)
  · obtain ⟨hh, hn⟩ := interior_home h i j
    exact hh.symm.trans (key (Or.inr rfl) hn)

private theorem grid_nodup (A : ℕ → ℕ → Bool) (n : ℕ) : (grid A n).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a _ => ?_, (List.nodup_range.product List.nodup_range).pairwise_of_forall_ne ?_⟩
  · exact (pattern_table A a.1 a.2).1.map
      (Prod.map_injective.mpr ⟨place_injective .., place_injective ..⟩)
  · intro a _ b _ h e he hf
    exact h (fresh_cell he (Or.inl hf))

private theorem distinct_edges {A : ℕ → ℕ → Bool} {n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ grid A n) : e.1 ≠ e.2 ∧ e.swap ∉ grid A n := by
  obtain ⟨i, -, j, -, hc⟩ := mem_grid.mp he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  have hn : d.1 ≠ d.2 := ((pattern_table A i j).2.2.1 d hd).1
  refine ⟨fun h => hn (place_injective i j h), fun hr => ?_⟩
  obtain ⟨k, -, l, -, hf⟩ := mem_grid.mp hr
  have hij := fresh_cell hc (Or.inr hf)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
  obtain ⟨f, hmem, hmap⟩ := List.mem_map.mp hf
  have hswap : f = d.swap := Prod.map_injective.mpr
    ⟨place_injective i j, place_injective i j⟩ hmap
  subst f
  let R (e f : Edge) := e.1 ≠ f.2 ∨ e.2 ≠ f.1
  let instSymmR : Std.Symm R := ⟨fun _ _ => (Or.imp Ne.symm Ne.symm) ∘ Or.symm⟩
  have hp : (pattern A i j).Pairwise R := (pattern_table A i j).2.1
  have hne : d ≠ d.swap := fun h => hn (congrArg Prod.fst h)
  exact (hp.forall hd hmem hne).elim (fun h => h rfl) (fun h => h rfl)

open scoped Classical in
private noncomputable def cellNeighbors (A : ℕ → ℕ → Bool) (z : ℕ × ℕ) (p : ℕ × ℕ) :=
  let v := readPin z.1 z.2 p
  if place z.1 z.2 v = p then (incident (pattern A z.1 z.2) v).map (place z.1 z.2)
  else []

private theorem cellNeighbors_length (A : ℕ → ℕ → Bool) (z : ℕ × ℕ) (p : ℕ × ℕ) :
    (cellNeighbors A z p).length ≤ if aligned p then 2 else 4 := by
  classical
  unfold cellNeighbors
  dsimp only
  split
  · rename_i h
    rw [List.length_map]
    have hb := (pattern_table A z.1 z.2).2.2.2 (readPin z.1 z.2 p)
    by_cases ha : aligned p
    · have hno : ¬ interior (readPin z.1 z.2 p) := fun hi =>
        (interior_home hi z.1 z.2).2 (h.symm ▸ ha)
      simpa only [ha, hno, ite_true, ite_false] using hb
    · rw [ite_eq_right ha]
      exact hb.trans (by split <;> decide)
  · simp

open scoped Classical in
private noncomputable def neighbors (A : ℕ → ℕ → Bool) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  cellNeighbors A (home p) p ++ if aligned p then cellNeighbors A (adjacentCell p) p else []

private theorem neighbors_length (A : ℕ → ℕ → Bool) (p : ℕ × ℕ) :
    (neighbors A p).length ≤ 4 := by
  classical
  have h := cellNeighbors_length A (home p) p
  have h' := cellNeighbors_length A (adjacentCell p) p
  by_cases ha : aligned p <;> simp [neighbors, ha] at h h' ⊢ <;> omega

private theorem mem_neighbors {A : ℕ → ℕ → Bool} {n : ℕ} {p q : ℕ × ℕ} :
    (p, q) ∈ grid A n ∨ (q, p) ∈ grid A n → q ∈ neighbors A p := by
  classical
  have key {i j : ℕ} {a b : Pin} (hd : (a, b) ∈ pattern A i j ∨ (b, a) ∈ pattern A i j)
      (hc : inTile a) (hn : a ≠ b) : place i j b ∈ neighbors A (place i j a) := by
    have hm : place i j b ∈ cellNeighbors A (i, j) (place i j a) := by
      simp only [cellNeighbors, readPin_place, ↓reduceIte]
      exact List.mem_map.mpr ⟨b, incident_mem hn hd, rfl⟩
    rcases cellOf hc with hx | ⟨hya, hy⟩
    · exact List.mem_append_left _ (hx ▸ hm)
    · exact List.mem_append_right _ (by simpa only [hya, ite_true, hy] using hm)
  rintro (hp | hp) <;> obtain ⟨i, -, j, -, hp⟩ := mem_grid.mp hp <;>
    obtain ⟨⟨a, b⟩, hd, he⟩ := List.mem_map.mp hp <;>
    simp only [Prod.map_apply, Prod.mk.injEq] at he
  · obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hn, hc, -, -⟩ := (pattern_table A i j).2.2.1 (a, b) hd
    exact key (Or.inl hd) hc hn
  · obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hn, -, hc, -⟩ := (pattern_table A i j).2.2.1 (a, b) hd
    exact key (Or.inr hd) hc hn.symm

/-! ### Canonical encoding of the graph -/

open BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph colorable_iff_exists_colProper)

private def label (p : ℕ × ℕ) : List Bool :=
  delimit (List.replicate p.1 false) ++ (List.replicate p.2 false ++ [true])

private def pointNumber (p : ℕ × ℕ) : ℕ := TM2Recursive.bitsVal (label p)

private theorem encode_point (p : ℕ × ℕ) : bitEncode (pointNumber p) = label p :=
  Cslib.Complexity.Karp.EmitSS.encodeNat_bitsVal _ (by simp [label])

private theorem pointNumber_injective : Function.Injective pointNumber := by
  intro p q h
  have e : label p = label q := by simpa only [encode_point] using congrArg bitEncode h
  have hx := congrArg (fun a => (firstFrame a).length) e
  have hy := congrArg List.length e
  simp only [label, firstFrame_delimit, List.length_replicate] at hx
  simp only [label, List.length_append, length_delimit, List.length_replicate,
    List.length_singleton] at hy
  exact Prod.ext hx (by omega)

private def exponent (n : ℕ) : ℕ := 3 * side * n + 2

private theorem pointNumber_lt {n : ℕ} {p : ℕ × ℕ} (hx : p.1 ≤ side * n)
    (hy : p.2 ≤ side * n) : pointNumber p < 2 ^ exponent n := by
  rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, encode_point]
  simp only [label, List.length_append, length_delimit, List.length_replicate,
    List.length_singleton, exponent]
  simp only [side] at *
  omega

private def target (A : ℕ → ℕ → Bool) (n : ℕ) : PlanarDegreeFourThreeColorabilityInstance :=
  (2 ^ exponent n, (grid A n).map (Prod.map pointNumber pointNumber))

private theorem range_grid {A : ℕ → ℕ → Bool} {n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (h : e ∈ grid A n) : pointNumber e.1 < (target A n).1 ∧ pointNumber e.2 < (target A n).1 := by
  obtain ⟨i, hi, j, hj, h⟩ := mem_grid.mp h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  obtain ⟨-, hu, hv, -⟩ := (pattern_table A i j).2.2.1 d hd
  have bound {p : Pin} (hp : inTile p) : pointNumber (place i j p) < (target A n).1 := by
    obtain ⟨hx, hy⟩ := tile_bounds hp
    apply pointNumber_lt <;> simp only [place, side] at * <;> omega
  exact ⟨bound hu, bound hv⟩

private theorem target_range {A : ℕ → ℕ → Bool} {n : ℕ} :
    ∀ e ∈ (target A n).2, e.1 < (target A n).1 ∧ e.2 < (target A n).1 ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  exact ⟨(range_grid hd).1, (range_grid hd).2,
    fun h => (distinct_edges hd).1 (pointNumber_injective h)⟩

private theorem target_coloring (A : ℕ → ℕ → Bool) (n : ℕ) :
    (Graph (target A n)).Colorable 3 ↔ ∃ c, Proper (grid A n) c := by
  classical
  change (edgeGraph (target A n).1 (target A n).2).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper target_range]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ pointNumber, fun e he => hc _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ Function.invFun pointNumber, fun e he => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    change c (Function.invFun pointNumber (pointNumber d.1)) ≠
      c (Function.invFun pointNumber (pointNumber d.2))
    rw [Function.leftInverse_invFun pointNumber_injective d.1,
      Function.leftInverse_invFun pointNumber_injective d.2]
    exact hc d hd

open scoped Classical in
private noncomputable def drawVertex (k : ℕ) : ℝ × ℝ :=
  if k ∈ Set.range pointNumber then realPoint (Function.invFun pointNumber k) else (k, -1)

private theorem draw_number (p : ℕ × ℕ) : drawVertex (pointNumber p) = realPoint p := by
  rw [drawVertex, ite_eq_left (Set.mem_range_self _),
    Function.leftInverse_invFun pointNumber_injective]

private theorem draw_injective : Function.Injective drawVertex := by
  intro a b h
  by_cases ha : a ∈ Set.range pointNumber
  · obtain ⟨p, rfl⟩ := ha
    rw [draw_number] at h
    by_cases hb : b ∈ Set.range pointNumber
    · obtain ⟨q, rfl⟩ := hb
      rw [draw_number] at h
      have hpq : p = q := by
        have hx : (p.1 : ℝ) = q.1 := congrArg Prod.fst h
        have hy : (p.2 : ℝ) = q.2 := congrArg Prod.snd h
        exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
      rw [hpq]
    · rw [drawVertex, ite_eq_right hb] at h
      have he : (realPoint p).2 = -1 := congrArg Prod.snd h
      have hp : 0 ≤ (realPoint p).2 := Nat.cast_nonneg _
      linarith
  · by_cases hb : b ∈ Set.range pointNumber
    · obtain ⟨p, rfl⟩ := hb
      rw [draw_number, drawVertex, ite_eq_right ha] at h
      have he : -1 = (realPoint p).2 := congrArg Prod.snd h
      have hp : 0 ≤ (realPoint p).2 := Nat.cast_nonneg _
      linarith
    · rw [drawVertex, ite_eq_right ha, drawVertex, ite_eq_right hb] at h
      exact_mod_cast (show (a : ℝ) = b from congrArg Prod.fst h)

private theorem adj_points {A : ℕ → ℕ → Bool} {n : ℕ} {a b : Fin (target A n).1}
    (h : (Graph (target A n)).Adj a b) :
    ∃ p q, pointNumber p = a.val ∧ pointNumber q = b.val ∧
      ((p, q) ∈ grid A n ∨ (q, p) ∈ grid A n) := by
  change a ≠ b ∧ ((a.val, b.val) ∈ (target A n).2 ∨ (b.val, a.val) ∈ (target A n).2) at h
  rcases h.2 with h | h <;> obtain ⟨⟨p, q⟩, hm, he⟩ := List.mem_map.mp h
  · exact ⟨p, q, congrArg Prod.fst he, congrArg Prod.snd he, Or.inl hm⟩
  · exact ⟨q, p, congrArg Prod.snd he, congrArg Prod.fst he, Or.inr hm⟩

private theorem meet_reverse_left {a b c d : ℝ × ℝ} (h : meet b a c d) : meet a b c d := by
  intro p hp
  have hm := h ⟨reverse_segment hp.1, hp.2⟩
  exact ⟨by simpa only [Set.pair_comm a b] using hm.1, hm.2⟩

private theorem target_planar (A : ℕ → ℕ → Bool) (n : ℕ) :
    (Graph (target A n)).IsPlanar := by
  right
  let f (a : Fin (target A n).1) := drawVertex a.val
  have hinj : Function.Injective f := fun _ _ h => Fin.ext (draw_injective h)
  refine ⟨f, hinj, fun _ _ h e => h.ne (hinj e), ?_⟩
  intro a b c d hab hcd hne
  obtain ⟨p, q, hp, hq, h₁⟩ := adj_points hab
  obtain ⟨r, s, hr, hs, h₂⟩ := adj_points hcd
  have hpairs : ({p, q} : Set (ℕ × ℕ)) ≠ {r, s} := by
    intro he
    have hmem (x : ℕ × ℕ) : (x = p ∨ x = q) ↔ x = r ∨ x = s :=
      Set.ext_iff.mp he x
    have hf : a = c ∨ a = d := by
      rcases (hmem p).mp (Or.inl rfl) with h | h
      · exact Or.inl (Fin.ext (hp.symm.trans (h ▸ hr)))
      · exact Or.inr (Fin.ext (hp.symm.trans (h ▸ hs)))
    have hg : b = c ∨ b = d := by
      rcases (hmem q).mp (Or.inr rfl) with h | h
      · exact Or.inl (Fin.ext (hq.symm.trans (h ▸ hr)))
      · exact Or.inr (Fin.ext (hq.symm.trans (h ▸ hs)))
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
    · exact hab.ne rfl
    · exact hne rfl
    · exact hne (Set.pair_comm _ _)
    · exact hab.ne rfl
  change meet (drawVertex a.val) (drawVertex b.val) (drawVertex c.val) (drawVertex d.val)
  rw [← hp, ← hq, ← hr, ← hs, draw_number, draw_number, draw_number, draw_number]
  have key {P Q R S : ℕ × ℕ} (h : (P, Q) ∈ grid A n) (h' : (R, S) ∈ grid A n)
      (hn : ({P, Q} : Set (ℕ × ℕ)) ≠ {R, S}) :
      meet (realPoint P) (realPoint Q) (realPoint R) (realPoint S) :=
    grid_meet h h' (fun e => hn (by cases e; rfl))
  rcases h₁ with h | h <;> rcases h₂ with h' | h'
  · exact key h h' hpairs
  · exact meet_swap (meet_reverse_left (meet_swap (key h h' (by rwa [Set.pair_comm s r]))))
  · exact meet_reverse_left (key h h' (by rwa [Set.pair_comm q p]))
  · exact meet_reverse_left
      (meet_swap (meet_reverse_left (meet_swap (key h h'
        (by rwa [Set.pair_comm q p, Set.pair_comm s r])))))

private theorem target_degree (A : ℕ → ℕ → Bool) (n : ℕ) (a : Fin (target A n).1) :
    ((Graph (target A n)).neighborSet a).ncard ≤ 4 := by
  classical
  let read (v : Fin (target A n).1) := Function.invFun pointNumber v.val
  let candidates := (neighbors A (read a)).toFinset
  have inv (b : Fin (target A n).1) (p : ℕ × ℕ) (h : pointNumber p = b.val) : read b = p := by
    change Function.invFun pointNumber b.val = p
    rw [← h, Function.leftInverse_invFun pointNumber_injective p]
  have hmap {b : Fin (target A n).1} (hb : b ∈ (Graph (target A n)).neighborSet a) :
      read b ∈ candidates ∧ pointNumber (read b) = b.val := by
    obtain ⟨p, q, hp, hq, h⟩ := adj_points hb
    rw [inv b q hq]
    refine ⟨List.mem_toFinset.mpr ?_, hq⟩
    rw [inv a p hp]
    exact mem_neighbors h
  have hcard : ((Graph (target A n)).neighborSet a).ncard ≤ (↑candidates : Set (ℕ × ℕ)).ncard := by
    apply Set.ncard_le_ncard_of_injOn read
    · exact fun _ h => (hmap h).1
    · intro b hb c hc h
      exact Fin.ext ((hmap hb).2.symm.trans ((congrArg pointNumber h).trans (hmap hc).2))
  rw [Set.ncard_coe_finset] at hcard
  exact hcard.trans ((List.toFinset_card_le _).trans (neighbors_length ..))

private theorem target_wellFormed (A : ℕ → ℕ → Bool) (n : ℕ) : WellFormed (target A n) := by
  have inj : Function.Injective (Prod.map pointNumber pointNumber) :=
    Prod.map_injective.mpr ⟨pointNumber_injective, pointNumber_injective⟩
  refine ⟨⟨(grid_nodup A n).map inj, ?_⟩, target_planar A n, target_degree A n⟩
  intro e he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
  obtain ⟨h₁, h₂, h₃⟩ := target_range _ he
  refine ⟨h₁, h₂, h₃, fun hf => ?_⟩
  obtain ⟨f, hmem, hmap⟩ := List.mem_map.mp hf
  exact (distinct_edges hd).2 ((inj hmap : f = d.swap) ▸ hmem)

/-! ### Scanning the input edge list -/

open ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)
open Cslib.Complexity.Karp (encodeE)

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) := polyDecode polyEncode

private theorem polyLe {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => decide ((f x).length ≤ (g x).length)) :=
  (polyPair hg hf).comp polyLengthLe

private theorem length_compare {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => decide ((f x).length = (g x).length) := by
  have h := IsPolyTime.combine Bool.and (polyLe hf hg) (polyLe hg hf)
  convert h using 1
  funext x
  simp [le_antisymm_iff]

/-- Convert each unary field to a framed word of the same length. -/
private def frameUnary : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

private theorem frameUnary_prefix (n : ℕ) (s : Bits) :
    frameUnary (List.replicate n true ++ false :: s) =
      delimit (List.replicate n false) ++ frameUnary s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.replicate_succ, frameUnary, scan, delimit] using ih

/-- Emit the framed copy of each pair of fields. The first bit of state selects
the second field, and the second bit marks a payload bit. -/
private def groupStep : Bool × Bool → Bool → (Bool × Bool) × Bits
  | (last, true), b => ((last, false), [true, b])
  | (last, false), true => ((last, true), [true, true])
  | (last, false), false => ((!last, false), if last then [true, false, false] else [true, false])

private def groupFields (last : Bool) : Bits → Bits :=
  scan groupStep (fun _ => []) (last, false)

private def doubleBits (x : Bits) := x.flatMap fun b => [true, b]

private theorem delimit_double (x : Bits) : doubleBits x ++ [false] = delimit x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [doubleBits, delimit, List.flatMap_cons, ← ih]

private theorem group_field (last : Bool) (x s : Bits) :
    groupFields last (delimit x ++ s) =
      doubleBits (delimit x) ++ ((if last then [false] else []) ++ groupFields (!last) s) := by
  induction x with
  | nil => cases last <;> rfl
  | cons b x ih =>
    simpa [groupFields, groupStep, delimit, scan, doubleBits] using
      congrArg (fun w => true :: true :: true :: b :: w) ih

private theorem framed_append (u v s : Bits) :
    groupFields false (delimit u ++ delimit v ++ s) =
      delimit (delimit u ++ delimit v) ++ groupFields false s := by
  rw [List.append_assoc, group_field false, Bool.not_false, group_field true]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, List.nil_append]
  rw [← delimit_double (delimit u ++ delimit v)]
  simp [doubleBits, List.flatMap_append, List.append_assoc]

private def query (i j : ℕ) : Bits :=
  delimit (List.replicate i false) ++ delimit (List.replicate j false)

private def records (s : Bits) : Bits := groupFields false (afterFrame (frameUnary s))

private theorem records_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    records (encodeE n es) = (es.map fun (i, j) => delimit (query i j)).flatten := by
  rw [records, Cslib.Complexity.Karp.encodeE_eq, frameUnary_prefix, afterFrame_delimit]
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i, j⟩ := e
    rw [show Cslib.Complexity.Karp.edgeBits ((i, j) :: es) =
      List.replicate i true ++ false :: (List.replicate j true ++ false ::
        Cslib.Complexity.Karp.edgeBits es) by simp [Cslib.Complexity.Karp.edgeBits]]
    rw [frameUnary_prefix, frameUnary_prefix, ← List.append_assoc, framed_append, ih]
    rfl

private def fieldLengths (word : Bits) : ℕ × ℕ :=
  ((firstFrame word).length, (firstFrame (afterFrame word)).length)

private def sameFields (a b : Bits) : Bool := decide (fieldLengths a = fieldLengths b)

private def sees (s : Bits) (i j : ℕ) : Bool := anyF sameFields (query i j) (records s)

private theorem sees_encodeE (n i j : ℕ) (es : List (ℕ × ℕ)) :
    sees (encodeE n es) i j ↔ (i, j) ∈ es := by
  have hf (x : Bits) : firstFrame (delimit x) = x := by
    simpa using firstFrame_delimit x []
  have hq (a b : ℕ) : fieldLengths (query a b) = (a, b) := by
    simp [fieldLengths, query, hf]
  rw [sees, records_encodeE, anyF]
  let qs := es.map fun e => query e.1 e.2
  change (match undelimitBlocks _ with
    | some bs => bs.any (sameFields (query i j))
    | none => false) = true ↔ _
  have he : (es.map (fun (a, b) => delimit (query a b))).flatten =
      (qs.map delimit).flatten := by simp [qs, Function.comp_def]
  rw [he, undelimitBlocks_flatten_delimit, List.any_eq_true]
  simp only [qs, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, hs⟩
    have eq : (i, j) = (u, v) := by simpa [sameFields, hq] using hs
    rwa [eq]
  · intro h
    exact ⟨_, ⟨i, j, h, rfl⟩, by simp [sameFields]⟩

private def adjacency (s : Bits) (i j : ℕ) : Bool := sees s i j || sees s j i

private theorem polyWords {f : Bits → Bits} (hf : IsPolyTime f) (k r : ℕ) :
    IsPolyTime fun s => List.replicate (k * (f s).length + r) false := by
  convert hf.comp (polySize (Polynomial.C k * Polynomial.X + Polynomial.C r)) using 2 with s
  simp

private theorem polySees {f u v : Bits → Bits} (hf : IsPolyTime f) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime (fun s => sees (f s) (u s).length (v s).length) := by
  have hr : IsPolyTime records :=
    ((polyScan _ _ ()).comp polyAfterFrame).comp (polyScan groupStep (fun _ => []) (false, false))
  have hq : IsPolyTime fun s => query (u s).length (v s).length :=
    by simpa [query, Function.comp_def] using
         polyPack (polyWords hu 1 0) ((polyWords hv 1 0).comp polyDelimit)
  apply polyAnyF (P := sameFields) _ hq (hf.comp hr)
  simpa only [sameFields, fieldLengths, Prod.mk.injEq, Bool.decide_and, Function.comp_def] using
    IsPolyTime.combine Bool.and
      (length_compare (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (length_compare (polyFirstFrame.comp (polyAfterFrame.comp polyFirstFrame))
        (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame)))

/-! ### Bounded output loops -/

/-- The unread schedule releases space as each bit is removed. The extra word
stores a polynomial reserve for all emissions still to be made. -/
private def buffer (q : Polynomial ℕ) (x w out : Bits) : Bits :=
  let m := (delimit x ++ w).length
  delimit x ++ (delimit w ++ (delimit (List.replicate (m * q.eval m) false) ++ out))

private def nextBuffer (q : Polynomial ℕ) (f : Bits → Bits → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let w := (firstFrame (afterFrame s)).tail
  buffer q x w (f x w ++ afterFrame (afterFrame (afterFrame s)))

private def tick (q : Polynomial ℕ) (f : Bits → Bits → Bits) (s : Bits) : Bits :=
  if (firstFrame (afterFrame s)).isEmpty then s
  else if (nextBuffer q f s).length ≤ s.length then nextBuffer q f s else s

private theorem polyBuffer (q : Polynomial ℕ) {x w y : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w) (hy : IsPolyTime y) :
    IsPolyTime fun s => buffer q (x s) (w s) (y s) := by
  have hp := (polyPack hx hw).comp (polySize (Polynomial.X * q))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at hp
  exact polyPack hx (polyPack hw (polyPack hp hy))

private theorem polyTick (q : Polynomial ℕ) {f : Bits → Bits → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) :
    IsPolyTime (tick q f) := by
  have hx := polyFirstFrame
  have hw := (polyAfterFrame.comp polyFirstFrame).comp polyTail
  have he := (polyPack hx hw).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at he
  have hnext : IsPolyTime (nextBuffer q f) :=
    polyBuffer q hx hw (polyAppend he (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))
  change IsPolyTime fun s => tick q f s
  simpa only [tick, Function.comp_def, decide_eq_true_eq, id_eq] using
    polyIte ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty) polyIdentity
      (polyIte (polyLe hnext polyIdentity) hnext polyIdentity)

/-- The emission is specified by traversing the proper suffixes shortest first. -/
private def writeSuffixes (f : Bits → Bits → Bits) (x : Bits) : Bits → Bits
  | [] => []
  | _ :: w => writeSuffixes f x w ++ f x w

private theorem tick_cons {f : Bits → Bits → Bits} {q : Polynomial ℕ}
    (hb : ∀ s, (f (firstFrame s) (afterFrame s)).length ≤ q.eval s.length)
    (x w out : Bits) (b : Bool) :
    tick q f (buffer q x (b :: w) out) = buffer q x w (f x w ++ out) := by
  have h := hb (delimit x ++ w)
  simp only [firstFrame_delimit, afterFrame_delimit] at h
  let m := (delimit x ++ w).length
  have hm : (delimit x ++ b :: w).length = m + 1 := by simp [m, Nat.add_assoc]
  have hspace : m * q.eval m + (f x w).length ≤ (m + 1) * q.eval (m + 1) := by
    have h₁ : m * q.eval m + (f x w).length ≤ (m + 1) * q.eval m := by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left h _
    exact h₁.trans (Nat.mul_le_mul_left _ (TM2Composition.eval_mono q (Nat.le_succ _)))
  have hlen : (buffer q x w (f x w ++ out)).length ≤ (buffer q x (b :: w) out).length := by
    unfold buffer
    dsimp only
    rw [hm]
    simp only [List.length_append, length_delimit, List.length_replicate, List.length_cons]
    have em : 2 * x.length + 1 + w.length = m := by simp [m]
    rw [em]
    omega
  have hn : nextBuffer q f (buffer q x (b :: w) out) = buffer q x w (f x w ++ out) := by
    simp [nextBuffer, buffer]
  have hne : (firstFrame (afterFrame (buffer q x (b :: w) out))).isEmpty = false := by
    simp [buffer]
  simp only [tick, hne, Bool.false_eq_true, ite_false, hn, ite_eq_left hlen]

private theorem buffer_run {f : Bits → Bits → Bits} {q : Polynomial ℕ}
    (hb : ∀ s, (f (firstFrame s) (afterFrame s)).length ≤ q.eval s.length)
    (x w out : Bits) (k : ℕ) (hk : w.length ≤ k) :
    (tick q f)^[k] (buffer q x w out) = buffer q x [] (writeSuffixes f x w ++ out) := by
  induction w generalizing out k with
  | nil =>
    simp only [writeSuffixes, List.nil_append]
    exact Function.iterate_fixed (by simp [tick, buffer]) _
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply, tick_cons hb, ih _ _ (by simpa using hk)]
      simp [writeSuffixes, List.append_assoc]

private theorem polyWrite {f : Bits → Bits → Bits} {x w : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w)
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s)) :
    IsPolyTime (fun s => writeSuffixes f (x s) (w s)) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have iter := IsPolyTime.iterate (polyTick q hf) 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tick
    split_ifs <;> omega)
  have h := (polyBuffer q hx hw (polyConst [])).comp
    (iter.comp (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)))
  convert h using 1
  funext s
  simp only [Function.comp_apply]
  rw [buffer_run hq _ _ _ _ (by simp [buffer, length_bitEncode_bits]; omega)]
  simp [buffer]

private theorem suffixes_range (f : Bits → ℕ → Bits) (x w : Bits) :
    writeSuffixes (fun x w => f x w.length) x w = (List.range w.length).flatMap (f x) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [writeSuffixes, ih, List.range_succ]

/-! ### Polynomial-time emission -/

private def emit (e : (ℕ × ℕ) × (ℕ × ℕ)) : Bits :=
  delimit (delimit (label e.1) ++ label e.2)

private theorem polyEmitEdge {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (e : Edge) :
    IsPolyTime fun s => emit (place (u s).length (v s).length e.1,
      place (u s).length (v s).length e.2) := by
  have labelPoly (p : Pin) :
      IsPolyTime fun s => label (place (u s).length (v s).length p) :=
    polyPack (polyWords hv side _) (polyAppend (polyWords hu side _) (polyConst [true]))
  exact (polyPack (labelPoly e.1) (labelPoly e.2)).comp polyDelimit

private theorem polyEmitTile {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (es : List Edge) :
    IsPolyTime fun s => (es.map (Prod.map (place (u s).length (v s).length)
      (place (u s).length (v s).length))).flatMap emit := by
  induction es with
  | nil => exact polyConst []
  | cons a es ih => exact polyAppend (polyEmitEdge hu hv a) ih

private theorem polyEmitCell {f u v : Bits → Bits} (hf : IsPolyTime f)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => (cell (adjacency (f s)) (u s).length (v s).length).flatMap emit := by
  have hlt : IsPolyTime fun s => decide ((u s).length < (v s).length) := by
    simpa only [← decide_not, not_le] using polyNotB (polyLe hv hu)
  have heq := length_compare hu hv
  have hadj := IsPolyTime.combine Bool.or (polySees hf hu hv) (polySees hf hv hu)
  have h := polyIte heq (polyEmitTile hu hv turnTile)
    (polyIte hlt (polyIte hadj (polyEmitTile hu hv compareTile) (polyEmitTile hu hv crossTile))
      (polyConst []))
  convert h using 1
  funext s
  simp only [cell, pattern, adjacency, decide_eq_true_eq]
  split_ifs <;> simp only [*, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.flatMap_nil]

private theorem polyGrid :
    IsPolyTime (fun s : Bits => (grid (adjacency s) s.length).flatMap emit) := by
  let body (s : Bits) (i j : ℕ) := (cell (adjacency s) i j).flatMap emit
  let g (c w : Bits) := body (afterFrame c) (firstFrame c).length w.length
  let row (s w : Bits) := writeSuffixes g (delimit w ++ s) s
  have hg : IsPolyTime (fun z => g (firstFrame z) (afterFrame z)) :=
    polyEmitCell (polyFirstFrame.comp polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)
      polyAfterFrame
  have hrow : IsPolyTime (fun z => row (firstFrame z) (afterFrame z)) :=
    polyWrite (polyPack polyAfterFrame polyFirstFrame) polyFirstFrame hg
  have h := polyWrite polyIdentity polyIdentity hrow
  have row_eq (s w : Bits) : row s w = (List.range s.length).flatMap (body s w.length) := by
    simpa only [row, g, firstFrame_delimit, afterFrame_delimit] using
      (suffixes_range (fun c j => body (afterFrame c) (firstFrame c).length j)
        (delimit w ++ s) s)
  convert h using 1
  funext s
  simp only [id_eq]
  have h' : writeSuffixes row s s =
      (List.range s.length).flatMap
        (fun i => (List.range s.length).flatMap (body s i)) := by
    have er : row = fun x w => (List.range x.length).flatMap (body x w.length) :=
      funext fun x => funext (row_eq x)
    rw [er]
    exact suffixes_range (fun x i => (List.range x.length).flatMap (body x i)) s s
  rw [h']
  simp only [grid, List.product, List.flatMap_assoc, List.flatMap_map, body]

private def convert (s : Bits) : Bits := bitEncode (target (adjacency s) s.length)

private theorem polyConvert : IsPolyTime convert := by
  apply polyPack (f := fun s : Bits => bitEncode (2 ^ exponent s.length : ℕ))
  · simp only [BinaryNatEncoding.bitEncode_nat, Cslib.Complexity.Karp.Emit3.encodeNat_two_pow]
    exact polyAppend (polyWords polyIdentity (3 * side) 2) (polyConst [true])
  · convert polyGrid using 1
    funext s
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    simp only [target, List.flatMap_map]
    apply congrArg (fun f => (grid (adjacency s) s.length).flatMap f)
    funext e
    change delimit (delimit (bitEncode (pointNumber e.1)) ++ bitEncode (pointNumber e.2)) = _
    rw [encode_point, encode_point]
    rfl

private theorem convert_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    planarDegreeFourThreeColorabilityDec (convert (encodeE n es)) =
      Cslib.Complexity.Karp.col3Dec (encodeE n es) := by
  classical
  have hn : n ≤ (encodeE n es).length := by simp [Cslib.Complexity.Karp.encodeE_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [convert, planarDegreeFourThreeColorabilityDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq, and_iff_right (target_wellFormed ..)]
  change (Graph _).Colorable 3 ↔ _
  rw [target_coloring, colorable_grid, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hb]
  rw [and_iff_right (show ∀ e ∈ es, e.1 < n ∧ e.2 < n from
    fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun (a, b) hm => ?_⟩
    obtain ⟨ha, hb, hnab⟩ := hb (a, b) hm
    rcases lt_or_gt_of_ne hnab with hab | hab
    · exact h a (ha.trans_le hn) b (hb.trans_le hn) hab
        (by simp [adjacency, (sees_encodeE n a b es).mpr hm])
    · exact (h b (hb.trans_le hn) a (ha.trans_le hn) hab
        (by simp [adjacency, (sees_encodeE n a b es).mpr hm])).symm
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i _ j _ _ h => ?_⟩
    have he : (i, j) ∈ es ∨ (j, i) ∈ es := by
      simpa only [adjacency, Bool.or_eq_true, sees_encodeE] using h
    exact he.elim (hc (i, j)) (fun h => (hc (j, i) h).symm)

/-- **SAT reduces to PLANAR GRAPH 3-COLORABILITY (maximum degree 4).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Garey, Johnson and
Stockmeyer (1976). -/
public theorem satDec_polyManyOneRed_planarDegreeFourThreeColorability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec planarDegreeFourThreeColorabilityDec := by
  refine ⟨convert ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact (convert_correct hb).symm

end MetaMathlibExt.Complexity.NPComplete.PlanarDegreeFourThreeColorability
