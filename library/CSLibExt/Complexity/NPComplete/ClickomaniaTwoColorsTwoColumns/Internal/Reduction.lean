/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.BuildPoly
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Complete
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Sound
public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsDefs
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From 3-PARTITION to the board

`SumOrd a T m`: some order of the items `a` has the prefix sums `T, 2T, …, mT`. With an offset
added to every item it is 3-PARTITION, and multiplying the items and the target by a positive
factor changes nothing. For items and a target that are multiples of a large number, the board is
solvable exactly when `SumOrd` holds (`board_feasible_iff`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

theorem length_gadgetLeft (t Φ m : ℕ) : (gadgetLeft t Φ m).length = 8 * Φ + 3 * m + 15 + 4 * t := by
  simp only [gadgetLeft, List.length_append, List.length_singleton, List.length_replicate,
    alt_length]
  omega

theorem length_gadgetRight (t' Φ m : ℕ) :
    (gadgetRight t' Φ m).length = 8 * Φ + 3 * m + 15 + 4 * t' := by
  simp only [gadgetRight, List.length_append, List.length_singleton, List.length_replicate,
    alt_length]
  omega

theorem sum_range_succ_ite (k : ℕ) (g : ℕ → ℕ) :
    ((List.range (k + 1)).map fun j => if j + 1 < k + 1 then g j else 0).sum =
      ((List.range k).map g).sum := by
  rw [List.range_succ, List.map_append, List.sum_append]
  have e : ((List.range k).map fun j => if j + 1 < k + 1 then g j else 0) = (List.range k).map g :=
    List.map_congr_left fun j hj => by
      rw [ite_eq_left (by have := List.mem_range.1 hj; omega)]
  rw [e]
  simp

theorem sum_range_shift (k : ℕ) (f : ℕ → ℕ) :
    ((List.range (k + 1)).map f).sum = f 0 + ((List.range k).map fun j => f (j + 1)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

-- The sums of the targets over the gadgets, for the two columns.
theorem sum_targets (T m : ℕ) (hm : 1 ≤ m) :
    ((List.range m).map fun j => 4 * ((j + 1) * T)).sum =
      4 * T + ((List.range m).map fun j => 4 * (if j + 1 < m then (j + 2) * T else 0)).sum := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 : ((List.range (k + 1)).map fun j => 4 * (if j + 1 < k + 1 then (j + 2) * T else 0)).sum =
      4 * ((List.range k).map fun j => (j + 2) * T).sum := by
    rw [← sum_range_succ_ite k (fun j => (j + 2) * T), ← List.sum_map_mul_left]
  have h2 : ((List.range (k + 1)).map fun j => 4 * ((j + 1) * T)).sum =
      4 * T + 4 * ((List.range k).map fun j => (j + 2) * T).sum := by
    rw [sum_range_shift, ← List.sum_map_mul_left]
    simp only [zero_add, one_mul]
  rw [h1, h2]

theorem length_stacks (a : List ℕ) :
    (a.flatMap fun x => List.replicate (4 * x) 1 ++ [0]).length = 4 * a.sum + a.length := by
  rw [List.length_flatMap]
  induction a with
  | nil => simp
  | cons x a ih =>
    simp only [List.map_cons, List.sum_cons, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at ih ⊢
    omega

theorem length_columns {a : List ℕ} {T m : ℕ} (hm : 1 ≤ m) :
    (leftCol a T m).length = (rightCol a T m).length := by
  have hl : ((List.range m).flatMap fun j => gadgetLeft ((j + 1) * T) (margin a.sum m) m).length =
      ((List.range m).map fun j => 8 * margin a.sum m + 3 * m + 15 + 4 * ((j + 1) * T)).sum := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun j _ => length_gadgetLeft _ _ _
  have hr : ((List.range m).flatMap fun j =>
      gadgetRight (if j + 1 < m then (j + 2) * T else 0) (margin a.sum m) m).length =
      ((List.range m).map fun j => 8 * margin a.sum m + 3 * m + 15 +
        4 * (if j + 1 < m then (j + 2) * T else 0)).sum := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun j _ => length_gadgetRight _ _ _
  have hs := length_stacks a
  simp only [leftCol, rightCol, List.length_append, alt_length, List.length_replicate,
    List.length_singleton]
  rw [hl, hr, hs]
  have e1 := sum_targets T m hm
  simp only [List.sum_map_add] at e1 ⊢
  omega

theorem mem_alt {x y h v : ℕ} (hv : v ∈ alt x y h) : v = x ∨ v = y := by
  simp only [alt, List.mem_map] at hv
  obtain ⟨r, -, rfl⟩ := hv
  split_ifs <;> simp

/- All entries are `0` or `1`. -/
def Bin (l : List ℕ) : Prop := ∀ v ∈ l, v = 0 ∨ v = 1

theorem bin_append {l l' : List ℕ} (h : Bin l) (h' : Bin l') : Bin (l ++ l') := fun v hv => by
  rcases List.mem_append.1 hv with hv | hv
  · exact h v hv
  · exact h' v hv

theorem bin_replicate (k c : ℕ) (hc : c = 0 ∨ c = 1) : Bin (List.replicate k c) := fun v hv => by
  rw [List.eq_of_mem_replicate hv]; exact hc

theorem bin_alt (h : ℕ) : Bin (alt 0 1 h) ∧ Bin (alt 1 0 h) :=
  ⟨fun v hv => by rcases mem_alt hv with rfl | rfl <;> simp,
   fun v hv => by rcases mem_alt hv with rfl | rfl <;> simp⟩

theorem bin_cons {c : ℕ} {l : List ℕ} (hc : c = 0 ∨ c = 1) (h : Bin l) : Bin (c :: l) :=
  fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hc
    · exact h v hv

theorem bin_flatMap {β : Type} {l : List β} {f : β → List ℕ} (h : ∀ x ∈ l, Bin (f x)) :
    Bin (l.flatMap f) := fun v hv => by
  obtain ⟨x, hx, hv⟩ := List.mem_flatMap.1 hv
  exact h x hx v hv

theorem bin_nil : Bin [] := fun _ h => absurd h (List.not_mem_nil)

theorem colors_left (a : List ℕ) (T m : ℕ) : Bin (leftCol a T m) := by
  unfold leftCol gadgetLeft
  refine bin_append (bin_append (bin_append (bin_alt _).1 (bin_alt _).1)
    (bin_replicate _ _ (.inl rfl))) (bin_flatMap fun j _ => ?_)
  exact bin_append (bin_append (bin_append (bin_append (bin_append (bin_replicate _ _ (.inr rfl))
    (bin_replicate _ _ (.inl rfl))) (bin_alt _).2) (bin_replicate _ _ (.inl rfl)))
    (bin_cons (.inr rfl) bin_nil)) (bin_replicate _ _ (.inl rfl))

theorem colors_right (a : List ℕ) (T m : ℕ) : Bin (rightCol a T m) := by
  unfold rightCol gadgetRight
  refine bin_append (bin_append (bin_append (bin_append (bin_append (bin_alt _).2
    (bin_replicate _ _ (.inl rfl))) (bin_cons (.inl rfl) bin_nil))
    (bin_flatMap fun x _ => bin_append (bin_replicate _ _ (.inr rfl))
      (bin_cons (.inl rfl) bin_nil)))
    (bin_replicate _ _ (.inl rfl))) (bin_flatMap fun j _ => ?_)
  exact bin_append (bin_append (bin_append (bin_append (bin_append (bin_replicate _ _ (.inr rfl))
    (bin_replicate _ _ (.inl rfl))) (bin_alt _).2) (bin_replicate _ _ (.inl rfl)))
    (bin_cons (.inr rfl) bin_nil)) (bin_replicate _ _ (.inl rfl))

theorem leftCol_ne_nil (a : List ℕ) (T m : ℕ) : leftCol a T m ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [leftCol, List.length_append, List.length_replicate, List.length_nil] at this
  omega

/- **For `1 ≤ m`, the board is a well-formed instance with two columns and two colors.** -/
theorem board_wellFormed {a : List ℕ} {T m : ℕ} (hm : 1 ≤ m) : WellFormed (board a T m) := by
  have hlen := length_columns (a := a) (T := T) hm
  refine ⟨⟨by simp [board], fun col hc => ?_⟩, by simp [board], 0, 1, fun col hc v hv => ?_⟩
  · simp only [board, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨leftCol_ne_nil a T m, rfl⟩
    · refine ⟨fun h => leftCol_ne_nil a T m (List.eq_nil_of_length_eq_zero ?_), ?_⟩
      · rw [hlen, h]; rfl
      · simp [board, hlen]
  · simp only [board, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact colors_left a T m v hv
    · exact colors_right a T m v hv

/- **3-PARTITION is `SumOrd` of the shifted items.** With every item at most `c`, `B ≤ c`, the
offset `K > 2c` and `3m` items: the triples exist exactly when some order of the shifted items has
the prefix sums `T, 2T, …, mT` with `T = B + 3K`. -/
theorem threePartition_iff_sumOrd {l : List ℕ} {B c K m : ℕ} (hl : ∀ v ∈ l, v ≤ c) (hB : B ≤ c)
    (hK : 2 * c < K) (hn : l.length = 3 * m) :
    ThreePartition.ThreePartitionFeasible (l, B) ↔ SumOrd (l.map (· + K)) (B + 3 * K) m := by
  have hm : l.length / 3 = m := by omega
  have hget : ∀ i < l.length, (l.map (· + K)).getD i 0 = l.getD i 0 + K := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hcard : ∀ (g : ℕ → ℕ) (t : ℕ), ((List.range l.length).filter fun i => g i == t).length =
      ((Finset.range l.length).filter fun i => g i = t).card := fun g t => rfl
  -- Blocks before `j`, regrouped by block.
  have hfib : ∀ (g : ℕ → ℕ) (f : ℕ → ℕ) (j : ℕ),
      ∑ i ∈ (Finset.range l.length).filter (fun i => g i < j), f i =
        ∑ t ∈ Finset.range j, ∑ i ∈ (Finset.range l.length).filter (fun i => g i = t), f i :=
    fun g f j => by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range j) (g := g) (fun i hi => by
        simp only [Finset.mem_filter] at hi; exact Finset.mem_range.2 hi.2)]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
      have := Finset.mem_range.1 ht
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ this, h⟩
  -- The shifted sum over a block.
  have hshift : ∀ (g : ℕ → ℕ) (t : ℕ),
      ∑ i ∈ (Finset.range l.length).filter (fun i => g i = t), (l.map (· + K)).getD i 0 =
        ∑ i ∈ (Finset.range l.length).filter (fun i => g i = t), l.getD i 0 +
          K * ((Finset.range l.length).filter (fun i => g i = t)).card := fun g t => by
    rw [Finset.sum_congr rfl fun i hi => hget i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1),
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  constructor
  · rintro ⟨assign, -, hlt, h3⟩
    refine ⟨fun i => assign.getD i 0, fun i hi => hm ▸ hlt i (by simpa using hi), fun j hj => ?_⟩
    rw [List.length_map, hfib, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    have ht' : t < l.length / 3 := by rw [hm]; have := Finset.mem_range.1 ht; omega
    obtain ⟨hc3, hsB⟩ := h3 t ht'
    rw [hshift, ← hcard, hc3]
    simp only at hsB
    rw [← Finset.sum_filter] at hsB
    rw [hsB]
    omega
  · rintro ⟨g, hg, hsum⟩
    simp only [List.length_map] at hg hsum
    refine ⟨(List.range l.length).map g, by simp, fun j hj => ?_, fun t ht => ?_⟩
    · simp only at hj ⊢
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range, hm]
      exact hg j hj
    · simp only at ht ⊢
      rw [hm] at ht
      have hgd : ∀ i ∈ Finset.range l.length, ((List.range l.length).map g).getD i 0 = g i :=
        fun i hi => by
          rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
      have e1 := hsum (t + 1) (by omega)
      have e2 := hsum t (by omega)
      rw [hfib, Finset.sum_range_succ, ← hfib] at e1
      rw [e2, hshift] at e1
      set G := (Finset.range l.length).filter (fun i => g i = t) with hG
      set x := ∑ i ∈ G, l.getD i 0
      have hx : x ≤ c * G.card := by
        have := Finset.sum_le_card_nsmul G (fun i => l.getD i 0) c fun i hi => by
          have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          rw [List.getD_eq_getElem _ _ hi']
          exact hl _ (List.getElem_mem hi')
        rw [smul_eq_mul, Nat.mul_comm] at this
        exact this
      have hblock : x + K * G.card = B + 3 * K := by
        have : (t + 1) * (B + 3 * K) = t * (B + 3 * K) + (B + 3 * K) := by ring
        omega
      have h3 : G.card = 3 := by
        rcases Nat.lt_or_ge G.card 3 with h | h
        · have : G.card ≤ 2 := by omega
          have : K * G.card ≤ K * 2 := Nat.mul_le_mul_left _ this
          have : c * G.card ≤ c * 2 := Nat.mul_le_mul_left _ (by omega)
          omega
        · rcases Nat.lt_or_ge G.card 4 with h' | h'
          · omega
          · have : 4 * K ≤ G.card * K := Nat.mul_le_mul_right _ h'
            rw [Nat.mul_comm G.card] at this
            omega
      have hfil : (Finset.range l.length).filter
          (fun i => ((List.range l.length).map g).getD i 0 = t) = G :=
        Finset.filter_congr fun i hi => by rw [hgd i hi]
      refine ⟨by rw [hcard (fun i => ((List.range l.length).map g).getD i 0) t, hfil]; exact h3, ?_⟩
      rw [← Finset.sum_filter, hfil]
      rw [h3] at hblock
      omega

/- Multiplying the items and the target by a positive factor changes nothing. -/
theorem sumOrd_mul {a : List ℕ} {T m M : ℕ} (hM : 0 < M) :
    SumOrd (a.map (M * ·)) (M * T) m ↔ SumOrd a T m := by
  unfold SumOrd
  rw [List.length_map]
  have hget : ∀ i, (a.map (M * ·)).getD i 0 = M * a.getD i 0 := fun i => by
    rcases Nat.lt_or_ge i a.length with h | h
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h, Nat.mul_zero]
  refine exists_congr fun g => and_congr_right fun _ => forall₂_congr fun j _ => ?_
  rw [Finset.sum_congr rfl fun i _ => hget i, ← Finset.mul_sum,
    show j * (M * T) = M * (j * T) by ring]
  exact Nat.mul_right_inj hM.ne'

theorem sum_range_getD (l : List ℕ) :
    (Finset.range l.length).sum (fun j => l.getD j 0) = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    omega

/- A feasible 3-PARTITION instance has total `m B`. -/
theorem sum_of_threePartition {l : List ℕ} {B : ℕ}
    (h : ThreePartition.ThreePartitionFeasible (l, B)) : l.sum = l.length / 3 * B := by
  obtain ⟨assign, -, hlt, h3⟩ := h
  have e : ∑ t ∈ Finset.range (l.length / 3), ∑ j ∈ Finset.range l.length,
      (if assign.getD j 0 = t then l.getD j 0 else 0) =
      ∑ t ∈ Finset.range (l.length / 3), B :=
    Finset.sum_congr rfl fun t ht => (h3 t (Finset.mem_range.1 ht)).2
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, smul_eq_mul] at e
  rw [← sum_range_getD l, ← e]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_ite_eq]
  have := hlt j (Finset.mem_range.1 hj)
  simp only [Finset.mem_range] at this ⊢
  rw [ite_eq_left this]

/- **The board is solvable exactly for yes-instances**, under the conditions on the items, the
target and `m` that are listed at `sound`. -/
theorem board_feasible_iff {a : List ℕ} {T m M : ℕ} (hm : 1 ≤ m) (hT : 1 ≤ T) (ha : ∀ x ∈ a, 1 ≤ x)
    (hS : a.sum = m * T) (hMT : M ∣ T) (hMa : ∀ x ∈ a, M ∣ x) (hM : m * (m + 6) + 1 < 4 * M)
    (hbig : m + 5 ≤ 4 * a.sum) : ClickomaniaFeasible (board a T m) ↔ SumOrd a T m :=
  ⟨sound hm hT hS hbig ha hMT hMa hM, complete hm hS ha⟩

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
