/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfileJumps
import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfileRecurrence
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93

/-!
# Wilf classes of ascent sequences avoiding four patterns of length three

This module counts the distinct counting sequences of the ascent sequences that avoid one of the
715 quadruples of patterns of length three. The list `classes` holds, for each of 38 classes, a
member, the first nine values and a linear recurrence that every member satisfies; the list `others`
holds a member of each of the 36 other classes, which have at most two members.
-/

namespace MetaMathlibExt

namespace ascent_wilf_classes_quadruples

open List AscentProfile
open MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted (IsAscentSeq wordAscents)
open weakAscent_wilf_class93 (contains_triple)

/-! ### Two quadruples with the same avoiders -/

private theorem wordAscents_le_getLast : ∀ (l : List ℕ) (x : ℕ), (x :: l).Pairwise (· ≤ ·) →
    wordAscents (x :: l) + x ≤ (x :: l).getLast (by simp)
  | [], x, _ => by simp [wordAscents]
  | y :: l, x, h => by
    have h1 := wordAscents_le_getLast l y (pairwise_cons.mp h).2
    have h2 := (pairwise_cons.mp h).1 y (by simp)
    rw [getLast_cons (by simp), wordAscents]
    split_ifs <;> omega

-- In an ascent sequence that avoids `102`, all smaller values occur before a letter.
private theorem mem_of_lt {w : List ℕ} (hw : IsAscentSeq w)
    (h : ∀ a b c, [a, b, c] <+ w → b < a → ¬ a < c) (n : ℕ) : ∀ (u : List ℕ) (a : ℕ) (v : List ℕ),
      u.length = n → w = u ++ a :: v → ∀ b < a, b ∈ u := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u a v hu hw' b hb
    have hmem (c : ℕ) (hc : c ∈ u) (hbc : b < c) : b ∈ u := by
      obtain ⟨s, t, rfl⟩ := append_of_mem hc
      exact mem_append_left _ (ih s.length (by simp at hu; omega) s c (t ++ a :: v) rfl
        (by simp [hw']) b hbc)
    by_cases hex : ∃ c ∈ u, a ≤ c
    · obtain ⟨c, hc, hac⟩ := hex
      exact hmem c hc (by omega)
    · push Not at hex
      have hbound := hw.2 u.length (by simp [hw'])
      have ha0 : u = [] → a = 0 := by
        rintro rfl
        have := hw.1 (by simp [hw'])
        simpa [hw'] using this
      simp only [hw', getElem_append_right (le_refl _), Nat.sub_self, getElem_cons_zero,
        take_left'] at hbound
      cases u with
      | nil => have := ha0 rfl; omega
      | cons x l =>
        have hsort : (x :: l).Pairwise (· ≤ ·) := by
          refine pairwise_iff_forall_sublist.mpr fun {c d} hcd => ?_
          by_contra! hlt
          have hs : [c, d, a] <+ w := by
            rw [hw']; exact hcd.append (singleton_sublist.mpr (by simp))
          exact h c d a hs hlt (hex c (hcd.subset (by simp)))
        have hlast := wordAscents_le_getLast l x hsort
        have hin := getLast_mem (l := x :: l) (by simp)
        have := hex _ hin
        rcases Nat.lt_or_ge b ((x :: l).getLast (by simp)) with hlt | hge
        · exact hmem _ hin hlt
        · obtain rfl : b = (x :: l).getLast (by simp) := by omega
          exact hin

private theorem ascentAvoiders_102_eq (n : ℕ) :
    ascentAvoiders {[0, 0, 0], [1, 0, 0], [1, 0, 2], [1, 1, 0]} n =
      ascentAvoiders {[0, 0, 0], [1, 0, 2], [1, 1, 0], [2, 1, 0]} n := by
  have key {w : List ℕ} (hw : IsAscentSeq w) (h102 : ¬ ContainsPattern w [1, 0, 2]) {a b c : ℕ}
      (hs : [a, b, c] <+ w) (hba : b < a) : [b, b, c] <+ w := by
    obtain ⟨r, r', rfl, ha, hs'⟩ := cons_sublist_iff.mp hs
    obtain ⟨u, v, rfl⟩ := append_of_mem ha
    have hb := mem_of_lt hw (fun x y z hxyz h1 h2 => h102 (contains_triple _ _ _ _ |>.mpr
      ⟨x, y, z, hxyz, by omega⟩)) _ u a (v ++ r') rfl (by simp) b hba
    exact (singleton_sublist.mpr (mem_append_left _ hb)).append hs'
  ext w
  constructor
  · rintro ⟨hl, hw, h⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨hl, hw, ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨h1, h3, h4, fun h5 => ?_⟩
    obtain ⟨a, b, c, hs, ho⟩ := (contains_triple _ _ _ _).mp h5
    exact h4 ((contains_triple _ _ _ _).mpr ⟨b, b, c, key hw h3 hs (by omega), by omega⟩)
  · rintro ⟨hl, hw, h⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨hl, hw, ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨h1, fun h5 => ?_, h2, h3⟩
    obtain ⟨a, b, c, hs, ho⟩ := (contains_triple _ _ _ _).mp h5
    exact h1 ((contains_triple _ _ _ _).mpr ⟨b, b, c, key hw h2 hs (by omega), by omega⟩)

/-! ### The classes -/

-- The set of patterns with the listed decimal codes, such as `[0, 21, 120, 210]` for the patterns
-- `000`, `021`, `120` and `210`.
private def quad (l : List ℕ) : Finset (List ℕ) :=
  (l.map fun k => [k / 100, k / 10 % 10, k % 10]).toFinset

private def flags (l : List ℕ) : Flags := flagsOf (quad l)

-- One quadruple of each class whose members are compared by a recurrence, with the numbers of
-- avoiding sequences of the lengths `9, 8, …, 1` and the recurrence. For example, the lists
-- `[0, 0, 1, 0]` and `[0, 0, 0, 2]` stand for `f (n + 4) + f (n + 2) = 2 * f (n + 3)`.
private def classes : List (List ℕ × Entry) := [
  ([1, 10, 21, 100], ⟨[9, 8, 7, 6, 5, 4, 3, 2, 1], [0, 0, 1, 0], [0, 0, 0, 2]⟩),
  ([10, 21, 100, 101], ⟨[256, 128, 64, 32, 16, 8, 4, 2, 1], [0, 0, 2, 0], [0, 0, 0, 3]⟩),
  ([11, 21, 100, 101], ⟨[37, 29, 22, 16, 11, 7, 4, 2, 1], [0, 0, 0, 3, 0], [0, 0, 1, 0, 3]⟩),
  ([0, 1, 10, 21], ⟨[2, 2, 2, 2, 2, 2, 2, 2, 1], [0, 0], [0, 1]⟩),
  ([1, 21, 100, 101], ⟨[16, 14, 12, 10, 8, 6, 4, 2, 1], [0, 0, 1, 0], [0, 0, 0, 2]⟩),
  ([1, 11, 21, 100], ⟨[3, 3, 3, 3, 3, 3, 3, 2, 1], [0, 0, 0], [0, 0, 1]⟩),
  ([0, 10, 21, 100], ⟨[55, 34, 21, 13, 8, 5, 3, 2, 1], [0, 0, 0], [0, 1, 1]⟩),
  ([0, 1, 12, 21], ⟨[0, 0, 0, 0, 0, 1, 2, 2, 1], [0, 0, 0, 0], [0, 0, 0, 0]⟩),
  ([0, 12, 21, 100], ⟨[0, 0, 0, 0, 0, 3, 3, 2, 1], [0, 0, 0, 0], [0, 0, 0, 0]⟩),
  ([21, 101, 102, 201], ⟨[503, 248, 121, 58, 27, 12, 5, 2, 1], [0, 0, 5, 0], [0, 2, 0, 4]⟩),
  ([0, 12, 21, 101], ⟨[0, 0, 0, 0, 0, 2, 3, 2, 1], [0, 0, 0, 0], [0, 0, 0, 0]⟩),
  ([21, 100, 101, 201], ⟨[704, 320, 144, 64, 28, 12, 5, 2, 1], [0, 0, 0, 8, 0], [0, 0, 4, 0, 5]⟩),
  ([0, 1, 21, 100], ⟨[4, 4, 4, 4, 4, 4, 3, 2, 1], [0, 0, 0, 0], [0, 0, 0, 1]⟩),
  ([0, 11, 12, 21], ⟨[0, 0, 0, 0, 0, 0, 2, 2, 1], [0, 0, 0], [0, 0, 0]⟩),
  ([21, 100, 101, 102], ⟨[383, 191, 95, 47, 23, 11, 5, 2, 1], [0, 0, 2, 0], [0, 0, 0, 3]⟩),
  ([0, 21, 100, 101],
    ⟨[164, 92, 51, 28, 15, 8, 4, 2, 1], [0, 0, 0, 1, 2, 0, 0], [0, 0, 0, 0, 0, 1, 2]⟩),
  ([1, 21, 100, 110], ⟨[10, 9, 8, 7, 6, 5, 4, 2, 1], [0, 0, 1, 0], [0, 0, 0, 2]⟩),
  ([100, 101, 110, 201],
    ⟨[816, 351, 151, 65, 28, 12, 5, 2, 1], [0, 0, 1, 0, 5, 0], [0, 0, 0, 3, 0, 4]⟩),
  ([1, 100, 101, 102], ⟨[88, 54, 33, 20, 12, 7, 4, 2, 1], [0, 0, 1, 0, 0], [0, 0, 0, 0, 2]⟩),
  ([0, 1, 100, 210], ⟨[15, 13, 11, 9, 7, 5, 3, 2, 1], [0, 0, 0, 1, 0], [0, 0, 0, 0, 2]⟩),
  ([0, 21, 101, 102], ⟨[76, 47, 29, 18, 11, 7, 4, 2, 1], [0, 0, 0, 0, 0], [0, 0, 0, 1, 1]⟩),
  ([21, 101, 102, 110], ⟨[284, 149, 79, 42, 22, 11, 5, 2, 1], [2, 0, 9, 0], [0, 7, 0, 5]⟩),
  ([21, 101, 201, 210], ⟨[1597, 610, 233, 89, 34, 13, 5, 2, 1], [0, 0, 0, 4, 0], [0, 0, 1, 0, 4]⟩),
  ([0, 1, 10, 12], ⟨[0, 0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0], [0, 0, 0]⟩),
  ([1, 12, 100, 110], ⟨[2, 2, 2, 2, 2, 2, 3, 2, 1], [0, 0, 0, 0], [0, 0, 0, 1]⟩),
  ([1, 101, 102, 210], ⟨[93, 64, 42, 26, 15, 8, 4, 2, 1], [0, 1, 0, 6, 0], [0, 0, 4, 0, 4]⟩),
  ([0, 21, 100, 102], ⟨[76, 47, 29, 18, 11, 8, 4, 2, 1], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1]⟩),
  ([0, 100, 102, 120], ⟨[84, 52, 32, 20, 12, 8, 4, 2, 1], [0, 0, 0, 0, 0], [0, 0, 0, 1, 1]⟩),
  ([0, 21, 100, 120], ⟨[114, 67, 39, 23, 13, 8, 4, 2, 1], [0, 0, 1, 2, 0, 0], [0, 0, 0, 0, 1, 2]⟩),
  ([0, 100, 101, 120], ⟨[208, 108, 56, 29, 15, 8, 4, 2, 1], [0, 0, 0, 0], [1, 1, 1, 1]⟩),
  ([0, 21, 100, 201], ⟨[275, 143, 73, 37, 18, 9, 4, 2, 1], [0, 0, 0, 5, 0, 0], [1, 3, 0, 0, 0, 3]⟩),
  ([0, 1, 10, 11], ⟨[1, 1, 1, 1, 1, 1, 1, 2, 1], [0, 0, 0], [0, 0, 1]⟩),
  ([1, 11, 12, 100], ⟨[1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 0, 0, 0], [0, 0, 0, 1]⟩),
  ([21, 102, 110, 201], ⟨[305, 164, 89, 48, 25, 12, 5, 2, 1], [0, 2, 0, 9, 0], [0, 0, 7, 0, 5]⟩),
  ([21, 100, 102, 201], ⟨[404, 206, 105, 53, 26, 12, 5, 2, 1], [0, 2, 0, 9, 0], [0, 0, 7, 0, 5]⟩),
  ([0, 100, 101, 210],
    ⟨[510, 227, 101, 45, 20, 9, 4, 2, 1], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 2]⟩),
  ([101, 102, 201, 210],
    ⟨[1025, 449, 193, 81, 33, 13, 5, 2, 1], [0, 4, 0, 13, 0], [0, 0, 12, 0, 6]⟩),
  ([21, 100, 201, 210], ⟨[1376, 560, 224, 88, 34, 13, 5, 2, 1], [0, 0, 12, 0], [0, 8, 0, 6]⟩)]

-- One quadruple of each other class.
private def others : List (List ℕ) := [
  [0, 12, 101, 110], [0, 1, 21, 120], [0, 21, 102, 120], [0, 21, 102, 110], [0, 102, 110, 201],
  [0, 100, 102, 110], [0, 21, 110, 120], [0, 102, 201, 210], [0, 101, 110, 120], [0, 100, 102, 210],
  [21, 100, 102, 110], [0, 100, 102, 201], [100, 102, 110, 201], [100, 102, 110, 210],
  [102, 110, 201, 210], [21, 100, 110, 120], [21, 102, 201, 210], [100, 101, 110, 120],
  [100, 102, 201, 210], [0, 110, 120, 201], [0, 100, 110, 120], [0, 110, 120, 210],
  [0, 100, 120, 201], [0, 100, 120, 210], [0, 120, 201, 210], [100, 101, 102, 201],
  [101, 120, 201, 210], [0, 100, 101, 201], [0, 100, 110, 201], [0, 110, 201, 210],
  [0, 100, 201, 210], [100, 110, 120, 201], [100, 110, 120, 210], [0, 100, 110, 210],
  [100, 120, 201, 210], [100, 110, 201, 210]]

private def reps : List (List ℕ) := classes.map Prod.fst ++ others

private def check (T : List Entry) (F : Flags) : Bool :=
  if fills F then checkFill T F else checkFin T F

private theorem sat_of_check {T : List Entry} {F : Flags} (h : check T F = true) :
    ∃ e ∈ T, Sat e fun n => paths F n start := by
  unfold check at h
  split_ifs at h with hF
  · exact sat_of_checkFill hF h
  · exact sat_of_checkFin h

set_option maxRecDepth 100000 in
private theorem classes_check : ∀ c ∈ classes, check [c.2] (flags c.1) = true ∧
    c.2.p.length = c.2.q.length ∧ c.2.q.length ≤ 9 := by
  decide +kernel

private theorem sat_class {c : List ℕ × Entry} (hc : c ∈ classes) :
    Sat c.2 fun n => paths (flags c.1) n start := by
  obtain ⟨e, he, h⟩ := sat_of_check (classes_check c hc).1
  obtain rfl : e = c.2 := by simpa using he
  exact h

private theorem reps_mem : ∀ l ∈ reps, quad l ⊆ lengthThreePatterns ∧ (quad l).card = 4 := by
  decide +kernel

private def values (F : Flags) : List ℕ := (range 9).map fun n => paths F n start

set_option maxRecDepth 100000 in
private theorem keys_nodup : ((classes.map fun c => c.2.key.reverse) ++
    others.map fun l => values (flags l)).Nodup := by
  decide +kernel

private theorem values_nodup : (reps.map fun l => values (flags l)).Nodup := by
  have h : (classes.map Prod.fst).map (fun l => values (flags l)) =
      classes.map fun c => c.2.key.reverse := by
    rw [map_map]
    refine map_congr_left fun c hc => ?_
    rw [← (sat_class hc).1, ← map_reverse, reverse_reverse]
    rfl
  rw [reps, map_append, h]
  exact keys_nodup

/-! ### Every quadruple is in one of the classes -/

-- The quadruples that no recurrence of the list covers.
private def exceptional : List (List ℕ) :=
  [0, 102, 110, 210] :: [21, 120, 201, 210] :: [110, 120, 201, 210] :: others

set_option maxRecDepth 100000 in
private theorem check_of_four : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool,
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat +
      b8.toNat + b9.toNat + b10.toNat + b11.toNat + b12.toNat = 4 →
    (check (classes.map Prod.snd) ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ ||
      exceptional.any fun l =>
        flags l == ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩) = true := by
  rintro (_ | _) (_ | _) <;> decide +kernel

private theorem check_flagsOf {P : Finset (List ℕ)} (hP : P ∈ lengthThreePatterns.powersetCard 4) :
    check (classes.map Prod.snd) (flagsOf P) = true ∨ ∃ l ∈ exceptional, flags l = flagsOf P := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
  have h : P = lengthThreePatterns.filter (· ∈ P) := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
  rw [h, Finset.card_filter] at hcard
  have hb (p : List ℕ) : (if p ∈ P then 1 else 0) = (decide (p ∈ P)).toNat := by
    by_cases hp : p ∈ P <;> simp [hp]
  simp only [hb] at hcard
  rw [lengthThreePatterns] at hcard
  repeat rw [Finset.sum_insert (by decide)] at hcard
  rw [Finset.sum_singleton] at hcard
  have h := check_of_four _ _ _ _ _ _ _ _ _ _ _ _ _ (show (flagsOf P).p000.toNat +
    (flagsOf P).p001.toNat + (flagsOf P).p010.toNat + (flagsOf P).p011.toNat +
    (flagsOf P).p012.toNat + (flagsOf P).p021.toNat + (flagsOf P).p100.toNat +
    (flagsOf P).p101.toNat + (flagsOf P).p102.toNat + (flagsOf P).p110.toNat +
    (flagsOf P).p120.toNat + (flagsOf P).p201.toNat + (flagsOf P).p210.toNat = 4 by
      simp only [flagsOf]; omega)
  rw [Bool.or_eq_true, any_eq_true] at h
  exact h.imp id fun ⟨l, hl, h⟩ => ⟨l, hl, beq_iff_eq.mp h⟩

private theorem exists_rep {P : Finset (List ℕ)} (hP : P ∈ lengthThreePatterns.powersetCard 4) :
    ∃ l ∈ reps, (fun n => paths (flagsOf P) n start) = fun n => paths (flags l) n start := by
  have hclass {c : List ℕ × Entry} (hc : c ∈ classes)
      (h : Sat c.2 fun n => paths (flagsOf P) n start) :
      ∃ l ∈ reps, (fun n => paths (flagsOf P) n start) = fun n => paths (flags l) n start :=
    ⟨c.1, mem_append_left _ (mem_map_of_mem hc), h.eq (classes_check c hc).2 (sat_class hc)⟩
  rcases check_flagsOf hP with h | ⟨l, hl, h⟩
  · obtain ⟨e, he, h⟩ := sat_of_check h
    obtain ⟨c, hc, rfl⟩ := mem_map.mp he
    exact hclass hc h
  · rw [← h] at hclass ⊢
    simp only [exceptional, mem_cons] at hl
    rcases hl with rfl | rfl | rfl | hl
    · -- the quadruples `000, 102, 110, 210` and `000, 100, 102, 110`
      refine ⟨[0, 100, 102, 110], by decide, funext fun n => ?_⟩
      have h1 : quad [0, 102, 110, 210] ⊆ lengthThreePatterns := by decide
      have h2 : quad [0, 100, 102, 110] ⊆ lengthThreePatterns := by decide
      rw [flags, flags, ← ncard_ascentAvoiders h1, ← ncard_ascentAvoiders h2]
      exact congrArg Set.ncard (ascentAvoiders_102_eq (n + 1)).symm
    · -- the quadruple `021, 120, 201, 210`
      refine hclass (c := ([21, 101, 201, 210],
        ⟨[1597, 610, 233, 89, 34, 13, 5, 2, 1], [0, 0, 0, 4, 0], [0, 0, 1, 0, 4]⟩)) (by decide)
        ⟨by decide +kernel, fun n => ?_⟩
      have h1 := paths_jump_rec (n + 2)
      have h2 := paths_jump_rec (n + 3)
      rw [show flags [21, 120, 201, 210] = jump true false false by decide]
      simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2
      simp only [comb, cons_append, nil_append, Nat.zero_add, Nat.reduceAdd]
      omega
    · -- the quadruples `110, 120, 201, 210` and `100, 120, 201, 210`
      exact ⟨[100, 120, 201, 210], by decide, funext fun n => (paths_jump_eq n).symm⟩
    · exact ⟨l, mem_append_right _ hl, rfl⟩

/-! ### Counting the classes -/

-- The numbers of avoiding sequences of the lengths `0, 1, 2, …`.
private def counts (F : Flags) : ℕ → ℕ
  | 0 => 1
  | n + 1 => paths F n start

private theorem ncard_eq_counts {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns) :
    (fun n => (ascentAvoiders P n).ncard) = counts (flagsOf P) := by
  funext n
  cases n with
  | succ n => exact ncard_ascentAvoiders hP n
  | zero =>
    have h : ascentAvoiders P 0 = {[]} := by
      ext w
      refine ⟨fun h => length_eq_zero_iff.mp h.1, ?_⟩
      rintro rfl
      refine ⟨rfl, ⟨fun h => by simp at h, fun i h => by simp at h⟩, ?_⟩
      rintro p hp ⟨s, hs, hl, -⟩
      obtain rfl := sublist_nil.mp hs
      have h3 : ∀ p ∈ lengthThreePatterns, p.length = 3 := by decide
      simp [h3 p (hP hp)] at hl
    rw [h, Set.ncard_singleton]
    rfl

end ascent_wilf_classes_quadruples

open ascent_wilf_classes_quadruples AscentProfile in
/-- **Number of Wilf classes of ascent sequences avoiding four length-3 patterns.** For a set $P$
of patterns, let $A_n(P)$ be the set of ascent sequences of length $n$ avoiding every pattern in
$P$. As $P$ ranges over the $4$-element subsets of the thirteen patterns of length three, the
counting sequences $n \mapsto |A_n(P)|$ take exactly $74$ distinct values. Equivalently, there are
$74$ A-Wilf-equivalence classes of such quadruples, where $P$ and $Q$ are A-Wilf equivalent when
$|A_n(P)| = |A_n(Q)|$ for every $n \ge 0$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 1 (`integers-2025-A80-thm-1`). -/
public theorem ascent_wilf_classes_quadruples :
    ((fun P : Finset (List ℕ) => fun n : ℕ => (ascentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 74 := by
  have hset : (fun P : Finset (List ℕ) => fun n : ℕ => (ascentAvoiders P n).ncard) ''
      ↑(lengthThreePatterns.powersetCard 4) =
      (fun l => counts (flags l)) '' (reps.toFinset : Set (List ℕ)) := by
    ext f
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨l, hl, h⟩ := exists_rep hP
      refine ⟨l, by simpa using hl, ?_⟩
      dsimp only
      rw [ncard_eq_counts (Finset.mem_powersetCard.mp hP).1]
      funext n
      cases n with
      | zero => rfl
      | succ n => exact (congrFun h n).symm
    · rintro ⟨l, hl, rfl⟩
      have h := reps_mem l (by simpa using hl)
      exact ⟨quad l, Finset.mem_powersetCard.mpr h, ncard_eq_counts h.1⟩
  have hinj : Set.InjOn (fun l => counts (flags l)) (reps.toFinset : Set (List ℕ)) := by
    intro l hl l' hl' h
    refine List.inj_on_of_nodup_map values_nodup (by simpa using hl) (by simpa using hl') ?_
    exact List.map_congr_left fun n _ => congrFun h (n + 1)
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup values_nodup.of_map]
  rfl

end MetaMathlibExt
