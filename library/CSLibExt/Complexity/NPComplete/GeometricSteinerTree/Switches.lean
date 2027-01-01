/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTree.Grid

/-! # Exact covers of the switch board -/

@[expose] public section
namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
open Label Hole Choice

variable {x : Input} {i j : ℕ}

private structure Config where
  src : ℕ → Prop
  hor : ℕ → ℕ → Bool
  turn : ℕ → ℕ → Choice

private def Config.legal (a : Config) (x : Input) : Prop :=
  ∀ i < rows x, ∀ j < cols x, allowed x i j (a.turn i j)

private def Config.on (a : Config) (x : Input) : Hole → Prop
  | source g => g < x.2.length ∧ a.src g
  | seam i j b => i < rows x ∧ j ≤ cols x ∧ b = a.hor i j
  | wheel i j k => i < rows x ∧ j < cols x ∧ k = a.turn i j

private def uniqueAt (p : Hole → Prop) (c : Label) := ∃! h, p h ∧ c ∈ ports h

private theorem hub_mem {h : Hole} : hub i j ∈ ports h ↔ ∃ k, h = wheel i j k := by
  cases h with
  | source g => simp [ports]
  | seam u v b => cases b <;> simp [ports]
  | wheel u v k => cases k <;> simp [ports] <;> grind

private theorem bridge_mem {h : Hole} : bridge i j ∈ ports h ↔ ∃ b, h = seam i j b := by
  cases h with
  | source g => simp [ports]
  | seam u v b => cases b <;> simp [ports] <;> grind
  | wheel u v k => cases k <;> simp [ports]

private theorem anchor_mem {h : Hole} : anchor i j ∈ ports h ↔ bridge i j ∈ ports h := by
  cases h with
  | source g => simp [ports]
  | seam u v b => cases b <;> simp [ports]
  | wheel u v k => cases k <;> simp [ports]

private theorem config_iff : (grid x).Solved ↔
    ∃ a : Config, a.legal x ∧ ∀ c, listed x c → uniqueAt (a.on x) c := by
  classical
  constructor
  · rintro ⟨s, hs, hu⟩
    have validS (h : Hole) (hh : h ∈ s) := mem_holes.mp (hs hh)
    have edge (i j : ℕ) (hi : i < rows x) (hj : j ≤ cols x) : ∃ b, seam i j b ∈ s := by
      obtain ⟨h, ⟨hh, hc⟩, _⟩ := hu (bridge i j) (mem_labels.mpr ⟨hi, hj⟩)
      obtain ⟨b, rfl⟩ := bridge_mem.mp hc
      exact ⟨b, hh⟩
    have tile (i j : ℕ) (hi : i < rows x) (hj : j < cols x) : ∃ k, wheel i j k ∈ s := by
      obtain ⟨h, ⟨hh, hc⟩, _⟩ := hu (hub i j) (mem_labels.mpr ⟨hi, hj⟩)
      obtain ⟨k, rfl⟩ := hub_mem.mp hc
      exact ⟨k, hh⟩
    choose! e he using edge
    choose! t ht using tile
    let a : Config := ⟨fun g => source g ∈ s, e, t⟩
    have hmem (h : Hole) : a.on x h ↔ h ∈ s := by
      cases h with
      | source g => exact and_iff_right_of_imp (validS _)
      | seam i j b =>
        constructor
        · rintro ⟨hi, hj, rfl⟩; exact he i j hi hj
        intro h
        obtain ⟨hi, hj⟩ := validS _ h
        have hh := (hu (bridge i j) (mem_labels.mpr ⟨hi, hj⟩)).unique
          ⟨h, bridge_mem.mpr ⟨_, rfl⟩⟩ ⟨he i j hi hj, bridge_mem.mpr ⟨_, rfl⟩⟩
        exact ⟨hi, hj, (seam.inj hh).2.2⟩
      | wheel i j k =>
        constructor
        · rintro ⟨hi, hj, rfl⟩; exact ht i j hi hj
        intro h
        obtain ⟨hi, hj, _⟩ := validS _ h
        have hh := (hu (hub i j) (mem_labels.mpr ⟨hi, hj⟩)).unique
          ⟨h, hub_mem.mpr ⟨_, rfl⟩⟩ ⟨ht i j hi hj, hub_mem.mpr ⟨_, rfl⟩⟩
        exact ⟨hi, hj, (wheel.inj hh).2.2⟩
    refine ⟨a, fun i hi j hj => (validS _ (ht i j hi hj)).2.2, ?_⟩
    intro c hc
    simp only [uniqueAt, hmem]
    exact hu c (mem_labels.mpr hc)
  · rintro ⟨a, ha, hu⟩
    let s := (grid x).holes.filter (a.on x)
    have hmem (h : Hole) : h ∈ s ↔ a.on x h := by
      simp only [s, Finset.mem_filter, mem_holes]
      apply and_iff_right_of_imp
      cases h with
      | source g => exact And.left
      | seam i j b => exact fun hh => ⟨hh.1, hh.2.1⟩
      | wheel i j k =>
        rintro ⟨hi, hj, rfl⟩
        exact ⟨hi, hj, ha i hi j hj⟩
    refine ⟨s, Finset.filter_subset .., ?_⟩
    intro c hc
    simp only [hmem]
    exact hu c (mem_labels.mp hc)

private def west : Choice → Bool
  | sw | nw | we => true
  | _ => false

private def east : Choice → Bool
  | se | ne | we => true
  | _ => false

private def south : Choice → Bool
  | sw | se => true
  | _ => false

private def north : Choice → Bool
  | nw | ne => true
  | _ => false

private theorem right_mem {h : Hole} : right i j ∈ ports h ↔
    h = seam i j true ∨ ∃ k, h = wheel i j k ∧ west k = true := by
  cases h with
  | source g => simp [ports]
  | seam u v b => cases b <;> simp [ports]; grind
  | wheel u v k => cases k <;> simp [ports, west] <;> grind

private theorem left_mem {h : Hole} : left i j ∈ ports h ↔
    h = seam i j false ∨ ∃ v k, j = v+1 ∧ h = wheel i v k ∧ east k = true := by
  cases h with
  | source g => simp [ports]
  | seam u v b => cases b <;> simp [ports]; grind
  | wheel u v k => cases k <;> simp [ports, east] <;> grind

private theorem wire_mem {h : Hole} : wire i j ∈ ports h ↔
    (i = 0 ∧ h = source (j / 3)) ∨ (∃ k, h = wheel i j k ∧ south k = true) ∨
      ∃ v k, i = v+1 ∧ h = wheel v j k ∧ north k = true := by
  cases h with
  | source g => simp [ports]; omega
  | seam u v b => cases b <;> simp [ports]
  | wheel u v k => cases k <;> simp [ports, north, south] <;> grind

private theorem unique2 {p : Hole → Prop} {u v : Hole} {s t : Prop} (hne : u ≠ v)
    (he : ∀ h, p h ↔ (h = u ∧ s) ∨ (h = v ∧ t)) : (∃! h, p h) ↔ (s ↔ ¬t) := by
  constructor
  · intro hh
    constructor
    · intro hs ht
      exact hne (hh.unique ((he u).mpr (.inl ⟨rfl, hs⟩)) ((he v).mpr (.inr ⟨rfl, ht⟩)))
    · intro ht
      obtain ⟨w, hw, _⟩ := hh
      exact ((he w).mp hw).elim And.right (fun h => (ht h.2).elim)
  · intro h
    by_cases hs : s
    · exact ⟨u, (he u).mpr (.inl ⟨rfl, hs⟩), fun w hw =>
        ((he w).mp hw).elim And.left (fun hv => (h.mp hs hv.2).elim)⟩
    · have ht := not_not.mp (mt h.mpr hs)
      exact ⟨v, (he v).mpr (.inr ⟨rfl, ht⟩), fun w hw =>
        ((he w).mp hw).elim (fun hu => (hs hu.2).elim) And.left⟩

private theorem unique1 {p : Hole → Prop} {u : Hole} {s : Prop}
    (he : ∀ h, p h ↔ h = u ∧ s) : (∃! h, p h) ↔ s := by
  simp only [ExistsUnique, he]
  grind

private theorem single_seam (a : Config) (hi : i < rows x) (hj : j ≤ cols x) :
    uniqueAt (a.on x) (bridge i j) := by
  refine (unique1 (u := seam i j (a.hor i j)) (s := True) ?_).mpr trivial
  intro h
  rw [bridge_mem]
  constructor
  · rintro ⟨hh, b, rfl⟩
    exact ⟨congrArg _ hh.2.2, trivial⟩
  · rintro ⟨rfl, _⟩
    exact ⟨⟨hi, hj, rfl⟩, _, rfl⟩

private theorem single_hub (a : Config) (hi : i < rows x) (hj : j < cols x) :
    uniqueAt (a.on x) (hub i j) := by
  refine (unique1 (u := wheel i j (a.turn i j)) (s := True) ?_).mpr trivial
  intro h
  rw [hub_mem]
  constructor
  · rintro ⟨hh, b, rfl⟩
    exact ⟨congrArg _ hh.2.2, trivial⟩
  · rintro ⟨rfl, _⟩
    exact ⟨⟨hi, hj, rfl⟩, _, rfl⟩

private theorem right_iff (a : Config) (hi : i < rows x) (hj : j ≤ cols x) :
    uniqueAt (a.on x) (right i j) ↔
      (a.hor i j = true ↔ ¬(j < cols x ∧ west (a.turn i j) = true)) := by
  apply unique2 (u := seam i j true) (v := wheel i j (a.turn i j)) (by simp)
  intro h
  rw [right_mem]
  constructor
  · rintro ⟨hh, rfl | ⟨k, rfl, hw⟩⟩
    · exact Or.inl ⟨rfl, hh.2.2.symm⟩
    · obtain ⟨_, hj', rfl⟩ := hh
      exact Or.inr ⟨rfl, hj', hw⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, hj', hw⟩)
    · exact ⟨⟨hi, hj, he.symm⟩, Or.inl rfl⟩
    · exact ⟨⟨hi, hj', rfl⟩, Or.inr ⟨_, rfl, hw⟩⟩

private theorem left0_iff (a : Config) (hi : i < rows x) :
    uniqueAt (a.on x) (left i 0) ↔ a.hor i 0 = false := by
  apply unique1 (u := seam i 0 false)
  intro h
  rw [left_mem]
  simp only [Nat.zero_ne_add_one, false_and, exists_const, or_false]
  constructor
  · rintro ⟨hh, rfl⟩; exact ⟨rfl, hh.2.2.symm⟩
  · rintro ⟨rfl, he⟩; exact ⟨⟨hi, Nat.zero_le _, he.symm⟩, rfl⟩

private theorem left_iff (a : Config) (hi : i < rows x) (hj : j < cols x) :
    uniqueAt (a.on x) (left i (j+1)) ↔ a.hor i (j+1) = east (a.turn i j) := by
  have hbool (p q : Bool) : p = q ↔ (p = false ↔ ¬ q = true) := by cases p <;> cases q <;> decide
  rw [hbool]
  apply unique2 (u := seam i (j+1) false) (v := wheel i j (a.turn i j)) (by simp)
  intro h
  rw [left_mem]
  constructor
  · rintro ⟨hh, rfl | ⟨v, k, hv, rfl, hw⟩⟩
    · exact Or.inl ⟨rfl, hh.2.2.symm⟩
    · obtain rfl := Nat.succ.inj hv
      obtain ⟨_, _, rfl⟩ := hh
      exact Or.inr ⟨rfl, hw⟩
  · rintro (⟨rfl, he⟩ | ⟨rfl, hw⟩)
    · exact ⟨⟨hi, hj, he.symm⟩, Or.inl rfl⟩
    · exact ⟨⟨hi, hj, rfl⟩, Or.inr ⟨_, _, rfl, rfl, hw⟩⟩

open Classical in
private noncomputable def Config.ver (a : Config) : ℕ → ℕ → Bool
  | 0, j => decide (a.src (j/3))
  | i+1, j => north (a.turn i j)

private theorem wire_iff (a : Config) (hi : i < rows x) (hj : j < cols x) :
    uniqueAt (a.on x) (wire i j) ↔ (a.ver i j = true ↔ ¬ south (a.turn i j) = true) := by
  classical
  cases i with
  | zero =>
    simp only [Config.ver, decide_eq_true_eq]
    apply unique2 (u := source (j / 3)) (v := wheel 0 j (a.turn 0 j)) (by simp)
    intro h
    rw [wire_mem]
    constructor
    · rintro ⟨hh, ⟨_, rfl⟩ | ⟨k, rfl, hw⟩ | ⟨v, k, hv, rfl, _⟩⟩
      · exact Or.inl ⟨rfl, hh.2⟩
      · obtain ⟨_, _, rfl⟩ := hh
        exact Or.inr ⟨rfl, hw⟩
      · omega
    · rintro (⟨rfl, he⟩ | ⟨rfl, hw⟩)
      · exact ⟨⟨index_lt hj, he⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hi, hj, rfl⟩, Or.inr (Or.inl ⟨_, rfl, hw⟩)⟩
  | succ i =>
    rw [Config.ver]
    apply unique2 (u := wheel i j (a.turn i j)) (v := wheel (i+1) j (a.turn (i+1) j)) (by simp)
    intro h
    rw [wire_mem]
    constructor
    · rintro ⟨hh, ⟨he, _⟩ | ⟨k, rfl, hw⟩ | ⟨v, k, hv, rfl, hw⟩⟩
      · omega
      · obtain ⟨_, _, rfl⟩ := hh
        exact Or.inr ⟨rfl, hw⟩
      · obtain rfl := Nat.succ.inj hv
        obtain ⟨_, _, rfl⟩ := hh
        exact Or.inl ⟨rfl, hw⟩
    · rintro (⟨rfl, he⟩ | ⟨rfl, hw⟩)
      · exact ⟨⟨by omega, hj, rfl⟩, Or.inr (Or.inr ⟨_, _, rfl, rfl, he⟩)⟩
      · exact ⟨⟨hi, hj, rfl⟩, Or.inr (Or.inl ⟨_, rfl, hw⟩)⟩

private def bit (a : Bool) : ℕ := if a then 1 else 0

private theorem tile_of_choice {k : Choice} {w s : Bool}
    (hk : allowed x i j k) (hw : w = true ↔ ¬west k = true)
    (hs : s = true ↔ ¬south k = true) :
    Tile (dest x j = i) (bit w) (bit s) (bit (east k)) (bit (north k)) := by
  cases k <;> simp [allowed, west, south] at hk hw hs <;>
    simp [hw, hs, Tile, bit, east, north] <;> grind

private theorem config_routed (hm : 0 < rows x) (a : Config) (ha : a.legal x)
    (hu : ∀ c, listed x c → uniqueAt (a.on x) c) : Routed x := by
  classical
  refine ⟨a.src, fun i j => bit (a.hor i j), fun i j => bit (a.ver i j), ?_, ?_, ?_⟩
  · intro j hj
    constructor
    · simp [Config.ver, bit]
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hai := ha i (by omega) j hj
    dsimp only
    rw [hi, Config.ver]
    cases he : a.turn i j <;> simp [he, allowed] at hai <;> first | rfl | omega
  · intro i hi
    have h0 := (left0_iff a hi).mp (hu _ ⟨hi, Nat.zero_le _⟩)
    have hf := (right_iff a hi le_rfl).mp (hu _ ⟨hi, le_rfl⟩)
    simp [bit, h0, hf]
  · intro i hi j hj
    have hw := (right_iff a hi hj.le).mp (hu _ ⟨hi, hj.le⟩)
    have hs := (wire_iff a hi hj).mp (hu _ ⟨hi, hj⟩)
    dsimp only
    rw [(left_iff a hi hj).mp (hu _ ⟨hi, hj⟩), Config.ver]
    exact tile_of_choice (ha i hi j hj) (by simpa only [hj, true_and] using hw) hs

private theorem choice_of_tile {w s e n : ℕ} (h : Tile (dest x j = i) w s e n)
    (ht : i + 1 = rows x → n = 0) (hi : i < rows x) :
    ∃ k, allowed x i j k ∧ (w = 1 ↔ ¬west k = true) ∧ (s = 1 ↔ ¬south k = true) ∧
      (decide (e = 1)) = east k ∧ (decide (n = 1)) = north k := by
  obtain ⟨hw, hs, he, hn, hturn, hpass⟩ := h
  have hn' : n = 1 → i+1 < rows x := by
    intro h
    by_contra h'
    have := ht (by omega)
    omega
  by_cases hd : dest x j = i
  · obtain ⟨rfl, rfl⟩ := hturn hd
    by_cases hz : s = 0
    · by_cases h0 : w = 0
      · exact ⟨sw, by simp [allowed, hz, h0, west, south, east, north]⟩
      · exact ⟨se, by simp [allowed, hz, show w = 1 by omega, west, south, east, north]⟩
    · exact ⟨we, by simp [allowed, hd, show s = 1 by omega, show w = 0 by omega,
        west, south, east, north]⟩
  obtain ⟨hnv, heh⟩ := hpass hd
  subst n e
  rcases (show w = 0 ∨ w = 1 by omega) with rfl | rfl <;>
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
  · exact ⟨sw, by simp [allowed, west, south, east, north]⟩
  · exact ⟨nw, by simp [allowed, hn' rfl, hd, west, south, east, north]⟩
  · exact ⟨se, by simp [allowed, west, south, east, north]⟩
  · exact ⟨ne, by simp [allowed, hn' rfl, hd, west, south, east, north]⟩

private theorem config_of_routed (hr : Routed x) : (grid x).Solved := by
  classical
  obtain ⟨sel, h, v, hv, hh, ht⟩ := hr
  have get (i j : ℕ) (hi : i < rows x) (hj : j < cols x) :=
    choice_of_tile (ht i hi j hj) (fun he => he.symm ▸ (hv j hj).2) hi
  choose! t hk hw hs he hn using get
  let a : Config := ⟨sel, fun i j => decide (h i j = 1), t⟩
  have vert (i j : ℕ) (hi : i < rows x) (hj : j < cols x) :
      a.ver i j = decide (v i j = 1) := by
    cases i with
    | zero => simp [Config.ver, a, (hv j hj).1]
    | succ i => exact (hn i j (by omega) hj).symm
  apply config_iff.mpr
  refine ⟨a, fun i hi j hj => hk i j hi hj, ?_⟩
  intro c hc
  cases c with
  | root => contradiction
  | anchor i j =>
    simpa only [uniqueAt, anchor_mem] using single_seam a hc.1 hc.2
  | bridge i j => exact single_seam a hc.1 hc.2
  | hub i j => exact single_hub a hc.1 hc.2
  | left i j =>
    obtain ⟨hi, hj⟩ := hc
    cases j with
    | zero => rw [left0_iff a hi]; simp [a, (hh i hi).1]
    | succ j => exact (left_iff a hi hj).mpr (he i j hi hj)
  | right i j =>
    obtain ⟨hi, hj⟩ := hc
    rw [right_iff a hi hj]
    rcases hj.eq_or_lt with rfl | hj
    · simp [a, (hh i hi).2]
    · simpa only [a, decide_eq_true_eq, hj, true_and] using hw i j hi hj
  | wire i j =>
    obtain ⟨hi, hj⟩ := hc
    rw [wire_iff a hi hj, vert i j hi hj, decide_eq_true_eq]
    exact hs i j hi hj

/-- If `0 < rows x`, then `grid x` is solved iff `x` can be routed. -/
theorem grid_solved_iff (hm : 0 < rows x) : (grid x).Solved ↔ Routed x := by
  refine ⟨fun h => ?_, config_of_routed⟩
  obtain ⟨a, ha, hu⟩ := config_iff.mp h
  exact config_routed hm a ha hu

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal.Routing
