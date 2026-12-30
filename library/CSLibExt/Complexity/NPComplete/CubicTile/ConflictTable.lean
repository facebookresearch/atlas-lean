/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Satisfiable

/-!
# Independent choices in a logic cell

The 311 sites before subdivision fall into 105 consecutive pairs, fourteen groups
of three clause cliques, and three singleton pins. Within each group of three
cliques the lengths are 3, 2 and 2. All same-part edges are present regardless of
the input flags or the position in the grid.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

open Finset

/-- For a site below 311, the index of its tap pair or clause clique. The indices are
0 through 104 for pairs, 105 through 146 for gate clauses and 147 through 149
for the west, east and presence pins. -/
def part (v : ℕ) : ℕ :=
  if v < 210 then v / 2
  else if v < 308 then 105 + 3 * ((v - 210) / 7) + ((v - 210) % 7 - 1) / 2
  else 147 + (v - 308)

/-- Every original site has a part index below 150. -/
theorem part_lt {x : ℕ} (hx : x < 311) : part x < 150 := by
  unfold part
  split_ifs <;> omega

private theorem short_gap {x y : ℕ} (hxy : x < y) (h : part x = part y) :
    y = x + 1 ∨ y = x + 2 := by
  unfold part at h
  split_ifs at h <;> omega

private theorem consecutive_check :
    (List.range 311).all (fun x => [x + 1, x + 2].all (fun y =>
      part x != part y || Book.conflicts.contains (x, y))) = true := by
  decide +kernel

/-- Two distinct original vertices of a common part, taken in increasing order,
are listed among the possible conflicts. -/
theorem same_part_mem {x y : ℕ} (hxy : x < y) (hy : y < 311) (h : part x = part y) :
    (x, y) ∈ Book.conflicts := by
  have hall := List.all_eq_true.mp consecutive_check x (List.mem_range.mpr (hxy.trans hy))
  have hm : y ∈ [x + 1, x + 2] := by simpa using short_gap hxy h
  simpa [h] using List.all_eq_true.mp hall y hm

variable {enabled : ℕ × ℕ → Prop} {s : Finset ℕ}

/-- If each conflict internal to a part is enabled, an independent set in the
original cell selects at most one member of each part. -/
theorem Book.Original.injOn_part (hs : Book.Original enabled s)
    (ha : ∀ x y, x < y → y < 311 → part x = part y → enabled (x, y)) :
    Set.InjOn part (s : Set ℕ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · have hb := mem_range.mp (hs.1 hy)
    exact (hs.2 _ (same_part_mem h hb he) (ha _ _ h hb he) hx hy).elim
  · exact h
  · have hb := mem_range.mp (hs.1 hx)
    exact (hs.2 _ (same_part_mem h hb he.symm) (ha _ _ h hb he.symm) hy hx).elim

/-- An independent set in the original cell contains at most 150 sites when all
same-part conflicts are enabled. This applies `Finset.card_le_card_of_injOn` to
the map sending each site to its part. -/
theorem Book.Original.card_le (hs : Book.Original enabled s)
    (ha : ∀ x y, x < y → y < 311 → part x = part y → enabled (x, y)) :
    s.card ≤ 150 := by
  have hm : Set.MapsTo part (s : Set ℕ) (range 150 : Finset ℕ) :=
    fun _ hx => mem_range.mpr (part_lt (mem_range.mp (hs.1 hx)))
  exact (card_le_card_of_injOn part hm (hs.injOn_part ha)).trans (card_range 150).le

/-- When all same-part conflicts are enabled and an independent set contains 150
sites, it hits every part. This is `Finset.surjOn_of_injOn_of_card_le` for the
map from selected sites to part indices. -/
theorem Book.Original.hits (hs : Book.Original enabled s)
    (ha : ∀ x y, x < y → y < 311 → part x = part y → enabled (x, y))
    (hc : s.card = 150) {i : ℕ} (hi : i < 150) :
    ∃ x ∈ s, part x = i := by
  have hm : Set.MapsTo part (s : Set ℕ) (range 150 : Finset ℕ) :=
    fun _ hx => mem_range.mpr (part_lt (mem_range.mp (hs.1 hx)))
  exact surjOn_of_injOn_of_card_le part hm (hs.injOn_part ha) (by simp [hc]) (mem_range.mpr hi)

/-- If every same-part conflict is enabled and 150 sites are selected independently, each
tap has exactly one of its two consecutive sites selected. -/
theorem Book.Original.tap (hs : Book.Original enabled s)
    (ha : ∀ x y, x < y → y < 311 → part x = part y → enabled (x, y))
    (hc : s.card = 150) {i : ℕ} (hi : i < 105) :
    Displays s (2 * i) (decide (2 * i + 1 ∈ s)) := by
  obtain ⟨x, hx, he⟩ := hs.hits ha hc (i := i) (by omega)
  have hsel : 2 * i ∈ s ∨ 2 * i + 1 ∈ s := by
    have hx' : x = 2 * i ∨ x = 2 * i + 1 := by
      unfold part at he
      split_ifs at he <;> omega
    exact hx'.elim (fun h => .inl (h ▸ hx)) (fun h => .inr (h ▸ hx))
  have hnot (h₀ : 2 * i ∈ s) (h₁ : 2 * i + 1 ∈ s) : False := by
    have heq : part (2 * i) = part (2 * i + 1) := by unfold part; split_ifs <;> omega
    have := hs.injOn_part ha h₀ h₁ heq
    omega
  simp only [Displays, decide_eq_false_iff_not, decide_eq_true_eq]
  tauto


/-- Wire assigned to a zero-based tap index below 105. The four port taps
are 9, 20, 88 and 101, on wires 0, 1, 13 and 16 respectively. -/
def wire (i : ℕ) : Fin 17 :=
  if i < 10 then 0 else if i < 21 then 1 else if i < 28 then 2 else
  if i < 33 then 3 else if i < 38 then 4 else if i < 49 then 5 else
  if i < 56 then 6 else if i < 61 then 7 else if i < 66 then 8 else
  if i < 71 then 9 else if i < 78 then 10 else if i < 83 then 11 else
  if i < 88 then 12 else if i < 92 then 13 else if i < 95 then 14 else
  if i < 100 then 15 else 16

/-- Initial tap index of each of the seventeen wires. -/
def firstTap (w : Fin 17) : ℕ :=
  [0, 10, 21, 28, 33, 38, 49, 56, 61, 66, 71, 78, 83, 88, 92, 95, 100].getD w 0

private def lastTap (w : Fin 17) : ℕ :=
  [9, 20, 27, 32, 37, 48, 55, 60, 65, 70, 77, 82, 87, 91, 94, 99, 104].getD w 0

private theorem wire_range {i : ℕ} (hi : i < 105) :
    firstTap (wire i) ≤ i ∧ i ≤ lastTap (wire i) ∧ lastTap (wire i) < 105 := by
  have ht : (List.range 105).all (fun j => firstTap (wire j) ≤ j &&
      j ≤ lastTap (wire j) && lastTap (wire j) < 105) = true := by decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp ht i (List.mem_range.mpr hi)

private theorem cycle_link (w : Fin 17) {i : ℕ} (hl : firstTap w ≤ i) (hr : i < lastTap w) :
    (2 * i + 1, 2 * (i + 1)) ∈ Book.conflicts := by
  have ht : (List.finRange 17).all (fun v => (List.range (lastTap v)).all fun j =>
      j < firstTap v || Book.conflicts.contains (2 * j + 1, 2 * (j + 1))) = true := by
    decide +kernel
  have hw := List.all_eq_true.mp ht w (List.mem_finRange w)
  simpa [not_lt.mpr hl] using List.all_eq_true.mp hw i (List.mem_range.mpr hr)

private theorem cycle_close (w : Fin 17) :
    (2 * firstTap w, 2 * lastTap w + 1) ∈ Book.conflicts := by
  have ht : (List.finRange 17).all (fun v =>
      Book.conflicts.contains (2 * firstTap v, 2 * lastTap v + 1)) = true := by decide +kernel
  simpa using List.all_eq_true.mp ht w (List.mem_finRange w)

/-- Every conflict between tap sites connects opposite parities on a common wire. -/
theorem tap_conflict {e : ℕ × ℕ} (he : e ∈ Book.conflicts) (ht : e.2 < 210) :
    wire (e.1 / 2) = wire (e.2 / 2) ∧ e.1 % 2 ≠ e.2 % 2 := by
  have h : Book.conflicts.all (fun p => 210 ≤ p.2 ||
      (wire (p.1 / 2) == wire (p.2 / 2) && p.1 % 2 != p.2 % 2)) = true := by decide +kernel
  simpa [not_le.mpr ht] using List.all_eq_true.mp h e he

/-- Read the value of a wire from the odd site of its first tap. -/
def readWire (s : Finset ℕ) (w : Fin 17) : Bool := decide (2 * firstTap w + 1 ∈ s)

/-- In an independent selection of 150 original sites, each tap below 105 displays its
wire's first value if all pairs within a part and all cycle links are active. -/
theorem Book.Original.wire_value (hs : Book.Original enabled s)
    (ha : ∀ x y, x < y → y < 311 → part x = part y → enabled (x, y))
    (ht : ∀ e ∈ Book.conflicts, e.2 < 210 → enabled e)
    (hc : s.card = 150) {i : ℕ} (hi : i < 105) :
    Displays s (2 * i) (readWire s (wire i)) := by
  let w := wire i
  obtain ⟨hl, hr, hb⟩ := wire_range hi
  change firstTap w ≤ i at hl
  change i ≤ lastTap w at hr
  change lastTap w < 105 at hb
  have step (a b : ℕ) (h₁ : firstTap w ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ lastTap w)
      (h : 2 * a + 1 ∈ s) : 2 * b + 1 ∈ s := by
    induction b, h₂ using Nat.le_induction with
    | base => exact h
    | succ j hj ih =>
      have he := cycle_link w (h₁.trans hj) h₃
      have hx := hs.2 _ he (ht _ he (by dsimp; omega)) (ih (by omega))
      have hd := hs.tap ha hc (i := j + 1) (by omega)
      exact hd.2.mpr (Bool.eq_true_of_not_eq_false fun hn => hx (hd.1.mpr hn))
  have heq : 2 * i + 1 ∈ s ↔ 2 * firstTap w + 1 ∈ s := by
    refine ⟨fun h => ?_, step _ _ le_rfl hl hr⟩
    have he := cycle_close w
    have hlast := step _ _ hl hr le_rfl h
    have hd := hs.tap ha hc (i := firstTap w) (by omega)
    apply hd.2.mpr
    apply Bool.eq_true_of_not_eq_false
    exact fun hn => hs.2 _ he (ht _ he (by dsimp; omega)) (hd.1.mpr hn) hlast
  have hp := hs.tap ha hc hi
  rw [show decide (2 * i + 1 ∈ s) = readWire s w by simp [readWire, heq]] at hp
  exact hp

/-- Tap index for each clause and pin vertex from 210 through 310. -/
def tapIndex (v : ℕ) : ℕ :=
  let taps : List ℕ :=
    [8, 10, 27, 7, 21, 11, 26, 6, 22, 32, 5, 28, 23, 31, 12, 25, 37, 13, 36, 24, 33, 30, 34,
     47, 29, 48, 35, 46, 14, 45, 55, 15, 54, 44, 49, 16, 53, 60, 17, 59, 52, 56, 43, 50, 65,
     42, 61, 51, 64, 57, 63, 69, 58, 68, 62, 70, 4, 38, 75, 3, 76, 39, 74, 2, 77, 81, 1, 82,
     71, 80, 40, 73, 86, 41, 85, 72, 87, 79, 83, 90, 78, 91, 84, 89, 19, 94, 98, 18, 99, 92,
     97, 67, 95, 103, 66, 104, 96, 102, 0, 100, 93]
  taps.getD (v - 210) 0

/-- Truth of the literal on a clique vertex evaluated at its tap bit. A disabled
boundary pin is always true. The sign of the penultimate NAND's first input
depends on the negative flag, and the final NAND's first input is complemented. -/
def literal (left right : Bool) (p : Bool × Bool) (v : ℕ) (a : Bool) : Prop :=
  if v = 308 then left = true → a = false
  else if v = 309 then right = true → a = true
  else if v = 310 then a = (p.1 || p.2)
  else
    let x := if v = 294 ∨ v = 297 then a ^^ p.2
      else if v = 301 ∨ v = 304 then !a else a
    x = decide (3 ≤ (v - 210) % 7)

private def threeClauses (f : ℕ → Prop) (i : ℕ) : Prop :=
  (f i ∨ f (i + 1) ∨ f (i + 2)) ∧ (f (i + 3) ∨ f (i + 4)) ∧ (f (i + 5) ∨ f (i + 6))

private theorem clause_groups (f : ℕ → Prop) :
    (∀ k, 105 ≤ k → k < 150 → ∃ v < 311, part v = k ∧ f v) ↔
    (∀ j < 14, threeClauses f (210 + 7 * j)) ∧ f 308 ∧ f 309 ∧ f 310 := by
  constructor
  · intro h
    have pin (v : ℕ) (hl : 308 ≤ v) (hh : v < 311) : f v := by
      obtain ⟨w, _, hw, hf⟩ := h (147 + (v - 308)) (by omega) (by omega)
      have he : w = v := by unfold part at hw; split_ifs at hw <;> omega
      exact he ▸ hf
    refine ⟨fun j hj => ?_, pin 308 (by decide) (by decide), pin 309 (by decide) (by decide),
      pin 310 (by decide) (by decide)⟩
    unfold threeClauses
    obtain ⟨x, _, hx, fx⟩ := h (105 + 3 * j) (by omega) (by omega)
    obtain ⟨y, _, hy, fy⟩ := h (106 + 3 * j) (by omega) (by omega)
    obtain ⟨z, _, hz, fz⟩ := h (107 + 3 * j) (by omega) (by omega)
    have he : x = 210 + 7 * j ∨ x = 210 + 7 * j + 1 ∨ x = 210 + 7 * j + 2 := by
      unfold part at hx
      split_ifs at hx <;> omega
    have he' : y = 210 + 7 * j + 3 ∨ y = 210 + 7 * j + 4 := by
      unfold part at hy
      split_ifs at hy <;> omega
    have he'' : z = 210 + 7 * j + 5 ∨ z = 210 + 7 * j + 6 := by
      unfold part at hz
      split_ifs at hz <;> omega
    grind
  · rintro ⟨h, hw, he, hd⟩ k hk hl
    by_cases hpin : 147 ≤ k
    · refine ⟨308 + (k - 147), by omega, by unfold part; split_ifs <;> omega, ?_⟩
      have hx : k = 147 ∨ k = 148 ∨ k = 149 := by omega
      rcases hx with rfl | rfl | rfl <;> assumption
    let j := (k - 105) / 3
    obtain ⟨ha, hb, hc⟩ := h j (by unfold j; omega)
    have hcases : k = 105 + 3 * j ∨ k = 106 + 3 * j ∨ k = 107 + 3 * j := by
      unfold j
      omega
    rcases hcases with ha' | hb' | hc'
    · rcases ha with hf | hf | hf <;>
        exact ⟨_, by omega, by unfold part; split_ifs <;> omega, hf⟩
    · rcases hb with hf | hf <;> exact ⟨_, by omega, by unfold part; split_ifs <;> omega, hf⟩
    · rcases hc with hf | hf <;> exact ⟨_, by omega, by unfold part; split_ifs <;> omega, hf⟩

private theorem literal_iff (left right : Bool) (p : Bool × Bool) (b : Fin 17 → Bool) :
    (∀ k, 105 ≤ k → k < 150 →
      ∃ v < 311, part v = k ∧ literal left right p v (b (wire (tapIndex v)))) ↔
    Pinned (left = true) (right = true) p b := by
  rw [clause_groups (fun v => literal left right p v (b (wire (tapIndex v))))]
  simp only [Pinned, Gates, XorGates, nand_iff, Nat.forall_lt_succ_right, Nat.not_lt_zero,
    IsEmpty.forall_iff, implies_true, true_and, and_assoc]
  rw [and_rotate (a := b 14 = (p.1 || p.2))]
  simp only [threeClauses, and_assoc]
  rfl

/-- Activation of a possible conflict in a cell. Edges inside a wire cycle or
clause clique are unconditional. A tap-to-clause edge excludes the tap value
falsifying the literal. A disabled pin excludes neither value. -/
def live (left right : Bool) (p : Bool × Bool) (e : ℕ × ℕ) : Prop :=
  e.2 < 210 ∨ 210 ≤ e.1 ∨
  (e.1 / 2 = tapIndex e.2 ∧ ¬literal left right p e.2 (decide (e.1 % 2 = 1)))

private theorem live_part (left right : Bool) (p : Bool × Bool)
    (x y : ℕ) (h : part x = part y) :
    live left right p (x, y) := by
  by_cases hx : x < 210
  · left
    change y < 210
    unfold part at h
    split_ifs at h <;> omega
  · exact .inr (.inl (not_lt.mp hx))

private theorem tapIndex_lt {v : ℕ} (hl : 210 ≤ v) (hh : v < 311) : tapIndex v < 105 := by
  have ht : (List.range 311).all (fun x => x < 210 || tapIndex x < 105) = true := by
    decide +kernel
  simpa [not_lt.mpr hl] using List.all_eq_true.mp ht v (List.mem_range.mpr hh)

private theorem clique_conflict {e : ℕ × ℕ} (he : e ∈ Book.conflicts) (hx : 210 ≤ e.1) :
    part e.1 = part e.2 := by
  have ht : Book.conflicts.all (fun p => p.1 < 210 || part p.1 == part p.2) = true := by
    decide +kernel
  simpa [not_lt.mpr hx] using List.all_eq_true.mp ht e he

instance (left right : Bool) (p : Bool × Bool) (v : ℕ) (a : Bool) :
    Decidable (literal left right p v a) := by
  unfold literal
  split_ifs <;> infer_instance

private theorem literal_of_both {v : ℕ} {a : Bool} (left right : Bool) (p : Bool × Bool)
    (h₁ : literal true true (false, false) v a) (h₂ : literal true true (true, true) v a) :
    literal left right p v a := by
  unfold literal at *
  split_ifs at * <;> simp_all

private theorem literal_conflict {v : ℕ} (hl : 210 ≤ v) (hh : v < 311)
    (left right : Bool) (p : Bool × Bool) (a : Bool) (h : ¬literal left right p v a) :
    (2 * tapIndex v + a.toNat, v) ∈ Book.conflicts := by
  have ht : (List.range 311).all (fun x => x < 210 || [false, true].all fun b =>
      Book.conflicts.contains (2 * tapIndex x + b.toNat, x) ||
        (decide (literal true true (false, false) x b) &&
         decide (literal true true (true, true) x b))) = true := by
    decide +kernel
  have hx := List.all_eq_true.mp ht v (List.mem_range.mpr hh)
  rw [Bool.or_eq_true, decide_eq_true_eq, or_iff_right (not_lt.mpr hl)] at hx
  have ha := List.all_eq_true.mp hx a (by cases a <;> simp)
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, decide_eq_true_eq] at ha
  rcases ha with hm | ⟨h₁, h₂⟩
  · exact hm
  exact (h (literal_of_both left right p h₁ h₂)).elim

private theorem of_tap {s : Finset ℕ} {a : Bool} {i : ℕ} (hd : Displays s (2 * i) a) :
    2 * i + a.toNat ∈ s := by
  cases a
  · exact hd.1.mpr rfl
  · exact hd.2.mpr rfl

/-- Every independent selection of 150 original sites under the active conflicts
recovers the pinned signals, with the four ports displaying their values. -/
theorem Book.Original.read_pins {left right : Bool} {p : Bool × Bool} {s : Finset ℕ}
    (hs : Book.Original (live left right p) s) (hc : s.card = 150) :
    Pinned (left = true) (right = true) p (readWire s) ∧ Ports s (readWire s) := by
  have ha := fun x y (_ : x < y) (_ : y < 311) => live_part left right p x y
  have ht (i : ℕ) (hi : i < 105) := hs.wire_value ha (fun _ _ h => Or.inl h) hc hi
  refine ⟨(literal_iff ..).mp ?_, ht 9 (by decide), ht 20 (by decide),
    ht 88 (by decide), ht 101 (by decide)⟩
  intro k hk hk'
  obtain ⟨v, hv, he⟩ := hs.hits ha hc hk'
  have hhi := mem_range.mp (hs.1 hv)
  have hlo : 210 ≤ v := by unfold part at he; split_ifs at he <;> omega
  refine ⟨v, hhi, he, ?_⟩
  by_contra h
  let a := readWire s (wire (tapIndex v))
  have he' := literal_conflict hlo hhi left right p a h
  have heq : decide ((2 * tapIndex v + a.toNat) % 2 = 1) = a := by
    cases a <;> simp
  have hv' : live left right p (2 * tapIndex v + a.toNat, v) := by
    right; right
    refine ⟨?_, ?_⟩
    · change (2 * tapIndex v + a.toNat) / 2 = tapIndex v
      cases a <;> simp; omega
    · simpa only [heq] using h
  exact hs.2 _ he' hv' (of_tap (ht _ (tapIndex_lt hlo hhi))) hv

instance (left right : Bool) (p : Bool × Bool) (e : ℕ × ℕ) :
    Decidable (live left right p e) := by
  unfold live
  infer_instance

private def Agrees (left right : Bool) (p : Bool × Bool) (b : Fin 17 → Bool) (v : ℕ) : Prop :=
  if v < 210 then b (wire (v / 2)) = decide (v % 2 = 1)
  else literal left right p v (b (wire (tapIndex v)))

private theorem choose_part {left right : Bool} {p : Bool × Bool} {b : Fin 17 → Bool}
    (hb : Pinned (left = true) (right = true) p b) (k : ℕ) :
    ∃ v, k < 150 → v < 311 ∧ part v = k ∧ Agrees left right p b v := by
  by_cases hk : k < 105
  · refine ⟨2 * k + (b (wire k)).toNat, fun _ => ?_⟩
    cases ha : b (wire k)
    · simp [part, Agrees, show 2 * k < 210 by omega, ha]
      omega
    · simp [part, Agrees, show 2 * k + 1 < 210 by omega,
        show (2 * k + 1) / 2 = k by omega, ha]
      omega
  by_cases hl : k < 150
  · obtain ⟨v, hv, hp, ht⟩ := (literal_iff ..).mpr hb k (not_lt.mp hk) hl
    have hx : ¬v < 210 := by unfold part at hp; split_ifs at hp <;> omega
    exact ⟨v, fun _ => ⟨hv, hp, by simpa only [Agrees, ite_eq_right hx] using ht⟩⟩
  · exact ⟨0, fun h => (hl h).elim⟩

private theorem agreed_original {left right : Bool} {p : Bool × Bool} {b : Fin 17 → Bool}
    {f : ℕ → ℕ} (hs : ∀ v ∈ s, v < 311 ∧ Agrees left right p b v ∧ f (part v) = v) :
    Book.Original (live left right p) s := by
  refine ⟨fun v hv => mem_range.mpr (hs v hv).1, ?_⟩
  rintro ⟨x, y⟩ he ha hx hy
  have hxy : x < y := (Book.bounds he).1
  obtain ⟨_, h₁, ex⟩ := hs x hx
  obtain ⟨_, h₂, ey⟩ := hs y hy
  by_cases hty : y < 210
  · obtain ⟨hw, hn⟩ := tap_conflict he hty
    simp only [Agrees, ite_eq_left (hxy.trans hty), ite_eq_left hty] at h₁ h₂
    change wire (x / 2) = wire (y / 2) at hw
    change x % 2 ≠ y % 2 at hn
    rw [hw, h₂] at h₁
    have heq : y % 2 = 1 ↔ x % 2 = 1 := by
      simpa only [decide_eq_true_eq, eq_iff_iff] using congrArg (fun t : Bool => t = true) h₁
    omega
  by_cases htx : 210 ≤ x
  · exact hxy.ne (ex.symm.trans ((congrArg f (clique_conflict he htx)).trans ey))
  rcases ha with h | h | ⟨hi, hn⟩
  · exact hty h
  · exact htx h
  simp only [Agrees, ite_eq_right hty] at h₂
  simp only [Agrees, ite_eq_left (not_le.mp htx)] at h₁
  change x / 2 = tapIndex y at hi
  rw [← hi, h₁] at h₂
  exact hn h₂

private theorem agrees_display {left right : Bool} {p : Bool × Bool} {b : Fin 17 → Bool}
    {i : ℕ} {a : Bool} (hi : i < 105) (ht : Displays s (2 * i) a)
    (hs : ∀ v ∈ s, Agrees left right p b v) :
    Displays s (2 * i) (b (wire i)) := by
  have ht' := hs _ (of_tap ht)
  suffices h : b (wire i) = a by rwa [h]
  cases a
  · simpa [Agrees, show 2 * i < 210 by omega] using ht'
  · simpa [Agrees, show 2 * i + 1 < 210 by omega, show (2 * i + 1) / 2 = i by omega] using ht'

private theorem write_pins {left right : Bool} {p : Bool × Bool} {b : Fin 17 → Bool}
    (hb : Pinned (left = true) (right = true) p b) :
    ∃ s, Book.Original (live left right p) s ∧ s.card = 150 ∧ Ports s b := by
  choose f hf using choose_part hb
  let s := (range 150).image f
  have hs (v) (hv : v ∈ s) : v < 311 ∧ Agrees left right p b v ∧ f (part v) = v := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    obtain ⟨h₁, he, h₂⟩ := hf k (mem_range.mp hk)
    exact ⟨h₁, h₂, congrArg f he⟩
  have hc : s.card = 150 := by
    refine (card_image_of_injOn ?_).trans (card_range _)
    intro i hi j hj he
    exact (hf i (mem_range.mp hi)).2.1.symm.trans
      ((congrArg part he).trans (hf j (mem_range.mp hj)).2.1)
  have ho := agreed_original hs
  have hd (i : ℕ) (hi : i < 105) : Displays s (2 * i) (b (wire i)) := by
    have ht := ho.tap (fun x y _ _ => live_part left right p x y) hc hi
    exact agrees_display hi ht (fun v hv => (hs v hv).2.1)
  exact ⟨s, ho, hc, hd 9 (by decide), hd 20 (by decide), hd 88 (by decide), hd 101 (by decide)⟩

/-- Active conflicts in a cell. The mask fixes the presence pin in every cell.
The west and east pins apply at the first and last columns, respectively. -/
def active {m n : ℕ} (bits : List Bool) (x : Coord m n) : ℕ × ℕ → Prop :=
  live (decide (x.2.val = 0)) (decide (x.2.val + 1 = n)) (flags n bits x.1.val x.2.val)

/-- Each cell admits at most 150 independent original sites. A pinned assignment
gives a selection of size 150, and any such selection gives a pinned assignment
with the same port values. -/
theorem localPacking (m n : ℕ) (bits : List Bool) :
    LocalPacking (m := m) (n := n) bits (active bits) where
  bound x _ hs := hs.card_le (fun i j _ _ => live_part _ _ _ i j)
  write x b hb := by
    unfold active
    apply write_pins
    simpa only [CellPins, decide_eq_true_eq] using hb
  read x s hs hc := by
    refine ⟨readWire s, ?_⟩
    simpa only [CellPins, decide_eq_true_eq] using hs.read_pins hc

end MetaMathlibExt.Complexity.NPComplete.CubicTile
