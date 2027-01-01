/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to ARRAY PARTITION

The reduction starts with CLIQUE. It represents vertices by row pairs and ordered pairs of
vertices by column pairs. Uncut row pairs represent vertices omitted from the clique. Uncut
column pairs must have both endpoints in the remaining vertices, and distinct endpoints must be
adjacent. Padding balances the two selection quotas.

A sentinel row and column force cuts everywhere except within the designated pairs. Two aligned
entries forbid leaving an incompatible row pair and column pair both uncut. The array is emitted
with bounded polynomial-time loops.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ArrayPartition

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev Relation := ℕ → ℕ → Bool

private def weight (R : Relation) (r c : ℕ) : ℕ :=
  if r = 0 ∨ c = 0 then
    if (r + c) % 3 = 0 then 2 else 1
  else if r % 3 = c % 3 ∧ r % 3 ≠ 0 ∧ R (r / 3) (c / 3) = false then 2 else 0

private def grid (m : ℕ) (R : Relation) : List (List ℕ) :=
  (List.range (3 * m + 1)).map fun r => (List.range (3 * m + 1)).map (weight R r)

private theorem entry_grid {m r c : ℕ} (R : Relation) (hr : r < 3 * m + 1)
    (hc : c < 3 * m + 1) : entry (grid m R) r c = weight R r c := by
  simp [entry, grid, List.getD_eq_getElem?_getD, hr, hc]

private theorem grid_valid (m p : ℕ) (R : Relation) (hp : 0 < p) :
    WellFormed (grid m R, p, 2) := by
  refine ⟨?_, hp⟩
  simp [grid, List.mem_map]

private theorem dividers_increasing {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p) : d.getD i 0 < d.getD j 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | h
    · exact hd.2.2.2 i (by omega)
    · exact (ih h (by omega)).trans (hd.2.2.2 j (by omega))

private theorem getD_mem {d : List ℕ} {i : ℕ} (hi : i < d.length) : d.getD i 0 ∈ d := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem cover {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d) {a : ℕ} (ha : a < n) :
    ∃ i < p, d.getD i 0 ≤ a ∧ a < d.getD (i + 1) 0 := by
  let P (i : ℕ) := a < d.getD i 0
  have hend : P p := by simpa only [P, hd.2.2.1] using ha
  have h : ∃ i, P i := ⟨p, hend⟩
  have hpos : 0 < Nat.find h := by
    have hs := Nat.find_spec h
    by_contra! he
    have hz : Nat.find h = 0 := by omega
    change a < d.getD (Nat.find h) 0 at hs
    rw [hz, hd.2.1] at hs
    omega
  have hp : Nat.find h ≤ p := Nat.find_min' h hend
  refine ⟨Nat.find h - 1, by omega, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rw [show Nat.find h - 1 + 1 = Nat.find h by omega]
  exact Nat.find_spec h

private theorem gap {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d) {i t : ℕ}
    (hi : i < p) (hl : d.getD i 0 < t) (hu : t < d.getD (i + 1) 0) : t ∉ d := by
  intro hm
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j ≤ p := by have := hd.1; omega
  have he' : d.getD j 0 = t := (List.getD_eq_getElem _ _ hj).trans he
  rcases lt_trichotomy j i with h | rfl | h
  · have := dividers_increasing hd h (by omega)
    omega
  · omega
  · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h' | h'
    · rw [← h'] at he'
      omega
    · have := dividers_increasing hd h' hj'
      omega

private theorem sum_pair_le (f : ℕ → ℕ) {a b x : ℕ} (ha : a ≤ x) (hb : x + 1 < b) :
    f x + f (x + 1) ≤ ∑ t ∈ Finset.Ico a b, f t := by
  have hs : ({x, x + 1} : Finset ℕ) ⊆ Finset.Ico a b := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  simpa using Finset.sum_le_sum_of_subset hs (f := f)

private theorem interval_end {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d)
    {i : ℕ} (hi : i < p) : d.getD (i + 1) 0 ≤ n := by
  rcases eq_or_lt_of_le (show i + 1 ≤ p by omega) with he | he
  · rw [he, hd.2.2.1]
  · exact le_of_lt ((dividers_increasing hd he le_rfl).trans_eq hd.2.2.1)

private theorem force_rows {m p : ℕ} {R : Relation} {h v : List ℕ}
    (hh : IsDividers (3 * m + 1) p h) (hv : IsDividers (3 * m + 1) p v)
    (hb : ∀ i < p, ∀ j < p, blockSum (grid m R) h v i j ≤ 2)
    {t : ℕ} (ht : 0 < t) (htn : t < 3 * m + 1) (hr : t % 3 ≠ 2) : t ∈ h := by
  by_contra hmiss
  obtain ⟨i, hi, hil, hih⟩ := cover hh (show t - 1 < 3 * m + 1 by omega)
  obtain ⟨j, hj, hjl, hjh⟩ := cover hv (show 0 < 3 * m + 1 by omega)
  have ht' : t < h.getD (i + 1) 0 := by
    by_contra! hn
    have he : h.getD (i + 1) 0 = t := by omega
    exact hmiss (he ▸ getD_mem (by have := hh.1; omega))
  have hcol (r : ℕ) :
      entry (grid m R) r 0 ≤
        ∑ c ∈ Finset.Ico (v.getD j 0) (v.getD (j + 1) 0), entry (grid m R) r c :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hjl, hjh⟩)
  have hs := (sum_pair_le (fun r => entry (grid m R) r 0) hil
    (show t - 1 + 1 < h.getD (i + 1) 0 by omega)).trans
      ((Finset.sum_le_sum fun r _ => hcol r).trans (hb i hi j hj))
  rw [show t - 1 + 1 = t by omega, entry_grid R (by omega) (by omega),
    entry_grid R htn (by omega)] at hs
  simp only [weight, or_true, ite_true, Nat.add_zero] at hs
  split_ifs at hs <;> omega

private theorem weight_swap (R : Relation) (r c : ℕ) :
    weight (fun i j => R j i) c r = weight R r c := by
  by_cases h : r = 0 ∨ c = 0
  · simp [weight, h, or_comm, Nat.add_comm]
  · simp only [weight, h, or_comm, ↓reduceIte] at *
    by_cases he : r % 3 = c % 3
    · simp [he]
    · simp [he, Ne.symm he]

private theorem block_swap {m p : ℕ} (R : Relation) {h v : List ℕ}
    (hh : IsDividers (3 * m + 1) p h) (hv : IsDividers (3 * m + 1) p v)
    {i j : ℕ} (hi : i < p) (hj : j < p) :
    blockSum (grid m (fun a b => R b a)) v h j i = blockSum (grid m R) h v i j := by
  unfold blockSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro c hc
  have hr' := (Finset.mem_Ico.mp hr).2.trans_le (interval_end hh hi)
  have hc' := (Finset.mem_Ico.mp hc).2.trans_le (interval_end hv hj)
  rw [entry_grid _ hc' hr', entry_grid _ hr' hc', weight_swap]

private def omitted (m : ℕ) (d : List ℕ) : Finset ℕ :=
  (Finset.range m).filter fun i => 3 * i + 2 ∉ d

private theorem omitted_mem {m i : ℕ} {d : List ℕ} :
    i ∈ omitted m d ↔ i < m ∧ 3 * i + 2 ∉ d := by
  simp [omitted]

private theorem missing_eq {m : ℕ} {d : List ℕ} (h0 : 0 ∈ d) (hN : 3 * m + 1 ∈ d)
    (hf : ∀ t, 0 < t → t < 3 * m + 1 → t % 3 ≠ 2 → t ∈ d) :
    Finset.range (3 * m + 2) \ d.toFinset = (omitted m d).image (fun i => 3 * i + 2) := by
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset, Finset.mem_image, omitted_mem]
  constructor
  · rintro ⟨ht, hd⟩
    have h0' : 0 < t := by by_contra! h; exact hd (by rwa [show t = 0 by omega])
    have hN' : t < 3 * m + 1 := by
      by_contra! h
      exact hd (by rwa [show t = 3 * m + 1 by omega])
    have hm : t % 3 = 2 := by by_contra h; exact hd (hf t h0' hN' h)
    refine ⟨t / 3, ⟨by omega, ?_⟩, by omega⟩
    rwa [show 3 * (t / 3) + 2 = t by omega]
  · rintro ⟨i, ⟨hi, hd⟩, rfl⟩
    exact ⟨by omega, hd⟩

private theorem omitted_card {m p : ℕ} {d : List ℕ} (hd : IsDividers (3 * m + 1) p d)
    (hf : ∀ t, 0 < t → t < 3 * m + 1 → t % 3 ≠ 2 → t ∈ d) :
    (omitted m d).card + p = 3 * m + 1 := by
  have h0 := hd.2.1 ▸ getD_mem (d := d) (i := 0) (by have := hd.1; omega)
  have hN := hd.2.2.1 ▸ getD_mem (d := d) (i := p) (by have := hd.1; omega)
  have hsub : d.toFinset ⊆ Finset.range (3 * m + 2) := by
    intro x hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    replace he : d.getD j 0 = x := (List.getD_eq_getElem _ _ hj).trans he
    have h : j ≤ p := by have := hd.1; omega
    apply Finset.mem_range.mpr
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [hd.2.2.1] at he
      omega
    · have := dividers_increasing hd hlt le_rfl
      rw [hd.2.2.1] at this
      omega
  have hnodup : d.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [← List.getD_eq_getElem _ _ hi, ← List.getD_eq_getElem _ _ hj]
    exact (dividers_increasing hd hij (by have := hd.1; omega)).ne
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [missing_eq h0 hN hf, Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),
    List.toFinset_card_of_nodup hnodup, hd.1, Finset.card_range] at hc
  omega

private theorem block_shape {m p i : ℕ} {d : List ℕ} (hd : IsDividers (3 * m + 1) p d)
    (hf : ∀ t, 0 < t → t < 3 * m + 1 → t % 3 ≠ 2 → t ∈ d) (hi : i < p) :
    d.getD (i + 1) 0 = d.getD i 0 + 1 ∨
      ∃ a ∈ omitted m d, d.getD i 0 = 3 * a + 1 ∧ d.getD (i + 1) 0 = 3 * a + 3 := by
  let l := d.getD i 0
  let u := d.getD (i + 1) 0
  have hlu : l < u := hd.2.2.2 i hi
  have hu : u ≤ 3 * m + 1 := interval_end hd hi
  change u = l + 1 ∨ ∃ a ∈ omitted m d, l = 3 * a + 1 ∧ u = 3 * a + 3
  by_cases h' : u = l + 1
  · exact Or.inl h'
  · have hg (t : ℕ) (hl : l < t) (ht : t < u) : t % 3 = 2 := by
      by_contra hn
      exact gap hd hi hl ht (hf t (by omega) (by omega) hn)
    have hmod := hg (l + 1) (by omega) (by omega)
    have he : u = l + 2 := by
      by_contra! hn
      have := hg (l + 2) (by omega) (by omega)
      omega
    refine Or.inr ⟨l / 3, omitted_mem.mpr ⟨by omega, ?_⟩, by omega, by omega⟩
    rw [show 3 * (l / 3) + 2 = l + 1 by omega]
    exact gap hd hi (by omega) (by omega)

private theorem omitted_block {m p a : ℕ} {d : List ℕ} (hd : IsDividers (3 * m + 1) p d)
    (hf : ∀ t, 0 < t → t < 3 * m + 1 → t % 3 ≠ 2 → t ∈ d) (ha : a ∈ omitted m d) :
    ∃ i < p, d.getD i 0 = 3 * a + 1 ∧ d.getD (i + 1) 0 = 3 * a + 3 := by
  obtain ⟨ham, han⟩ := omitted_mem.mp ha
  obtain ⟨i, hi, hl, hu⟩ := cover hd (show 3 * a + 1 < 3 * m + 1 by omega)
  have hlt : 3 * a + 2 < d.getD (i + 1) 0 := by
    by_contra! hn
    have he : d.getD (i + 1) 0 = 3 * a + 2 := by omega
    exact han (he ▸ getD_mem (by have := hd.1; omega))
  rcases block_shape hd hf hi with h | ⟨j, _, h1, h2⟩
  · omega
  · refine ⟨i, hi, ?_, ?_⟩ <;> omega

private theorem dividers_of_set {q m : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range m)
    (hc : s.card = q) (hq : q ≤ m) :
    ∃ d, IsDividers (3 * m + 1) (3 * m + 1 - q) d ∧ omitted m d = s ∧
      ∀ t, 0 < t → t < 3 * m + 1 → t % 3 ≠ 2 → t ∈ d := by
  let rem := s.image (fun i => 3 * i + 2)
  let keep := Finset.range (3 * m + 2) \ rem
  let d := keep.sort
  have hrem (t : ℕ) : t ∈ rem ↔ ∃ i ∈ s, 3 * i + 2 = t := Finset.mem_image
  have hkeep (t : ℕ) : t ∈ d ↔ t < 3 * m + 2 ∧ t ∉ rem := by
    simp [d, keep]
  have hsub : rem ⊆ Finset.range (3 * m + 2) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := (hrem t).mp ht
    have := Finset.mem_range.mp (hs hi)
    exact Finset.mem_range.mpr (by omega)
  have hlen : d.length = (3 * m + 1 - q) + 1 := by
    rw [Finset.length_sort, Finset.card_sdiff_of_subset hsub, Finset.card_range,
      Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega), hc]
    omega
  have hinc {i j : ℕ} (hi : i < d.length) (hj : j < d.length) (hij : i < j) :
      d.getD i 0 < d.getD j 0 := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    have h := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort keep)
    exact List.pairwise_iff_getElem.mp h i j hi hj hij
  have hzero : 0 ∈ d := (hkeep 0).mpr ⟨by omega, by rw [hrem]; rintro ⟨i, _, h⟩; omega⟩
  have hlast : 3 * m + 1 ∈ d :=
    (hkeep _).mpr ⟨by omega, by rw [hrem]; rintro ⟨i, _, h⟩; omega⟩
  refine ⟨d, ⟨hlen, ?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hzero
    replace he : d.getD i 0 = 0 := (List.getD_eq_getElem _ _ hi).trans he
    by_cases hz : i = 0
    · simpa [hz] using he
    · have := hinc (i := 0) (by omega) hi (by omega)
      omega
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hlast
    replace he : d.getD i 0 = 3 * m + 1 := (List.getD_eq_getElem _ _ hi).trans he
    by_cases hz : i = 3 * m + 1 - q
    · simpa [hz] using he
    · have hh : 3 * m + 1 - q < d.length := by omega
      have := hinc hi hh (by omega)
      have := ((hkeep _).mp (getD_mem hh)).1
      omega
  · intro i hi
    exact hinc (by omega) (by omega) (by omega)
  · ext i
    rw [omitted_mem, hkeep]
    constructor
    · rintro ⟨hi, h⟩
      have hr : 3 * i + 2 ∈ rem := by by_contra hn; exact h ⟨by omega, hn⟩
      obtain ⟨j, hj, he⟩ := (hrem _).mp hr
      rwa [show i = j by omega]
    · intro hi
      refine ⟨Finset.mem_range.mp (hs hi), fun h => h.2 ?_⟩
      exact (hrem _).mpr ⟨i, hi, rfl⟩
  · intro t _ ht hmod
    exact (hkeep t).mpr ⟨by omega, by rw [hrem]; rintro ⟨i, _, h⟩; omega⟩

private theorem sum_two (x : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ Finset.Ico x (x + 2), f r) = f x + f (x + 1) := by
  have he : Finset.Ico x (x + 2) = {x, x + 1} := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  simp [he]

private theorem sum_one (x : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ Finset.Ico x (x + 1), f r) = f x := by
  simp

private theorem weight_le (R : Relation) (r c : ℕ) : weight R r c ≤ 2 := by
  unfold weight
  split_ifs <;> decide

private theorem two_one (R : Relation) (a c : ℕ) :
    weight R (3 * a + 1) c + weight R (3 * a + 2) c ≤ 2 := by
  by_cases hc : c = 0
  · simp [weight, hc]
  · simp only [weight, show 3 * a + 1 ≠ 0 by omega, show 3 * a + 2 ≠ 0 by omega, hc,
      or_self, ↓reduceIte, show (3 * a + 1) % 3 = 1 by omega,
      show (3 * a + 2) % 3 = 2 by omega]
    split_ifs <;> omega

private theorem pair_divide (a : ℕ) :
    (3 * a + 1) / 3 = a ∧ (3 * a + 2) / 3 = a := by omega

private theorem feasible_grid {q m : ℕ} {R : Relation} (hq : q ≤ m) :
    ArrayPartitionFeasible (grid m R, 3 * m + 1 - q, 2) ↔
      ∃ s ⊆ Finset.range m, ∃ t ⊆ Finset.range m, s.card = q ∧ t.card = q ∧
        ∀ a ∈ s, ∀ b ∈ t, R a b = true := by
  have hlen : (grid m R).length = 3 * m + 1 := by simp [grid]
  simp only [ArrayPartitionFeasible, hlen]
  constructor
  · rintro ⟨h, v, hh, hv, hb⟩
    have hf t := force_rows hh hv hb (t := t)
    have vf t := force_rows hv hh (R := fun a b => R b a)
      (fun j hj i hi => (block_swap R hh hv hi hj).le.trans (hb i hi j hj)) (t := t)
    refine ⟨omitted m h, Finset.filter_subset _ _, omitted m v, Finset.filter_subset _ _,
      ?_, ?_, ?_⟩
    · have := omitted_card hh hf
      omega
    · have := omitted_card hv vf
      omega
    · intro a ha b hb'
      obtain ⟨i, hi, h1, h2⟩ := omitted_block hh hf ha
      obtain ⟨j, hj, v1, v2⟩ := omitted_block hv vf hb'
      have ham := (omitted_mem.mp ha).1
      have hbm := (omitted_mem.mp hb').1
      have hs := hb i hi j hj
      change blockSum (grid m R) h v i j ≤ 2 at hs
      rw [blockSum, h1, h2, v1, v2, sum_two, sum_two, sum_two] at hs
      simp only [entry_grid R (show 3 * a + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 + 1 < 3 * m + 1 by omega)] at hs
      cases he : R a b
      · have h1' : weight R (3 * a + 1) (3 * b + 1) = 2 := by
          simp [weight, (pair_divide a).1, (pair_divide b).1, he]
        have h2' : weight R (3 * a + 1 + 1) (3 * b + 1 + 1) = 2 := by
          simp [weight, (pair_divide a).2, (pair_divide b).2, he,
            show 3 * a + 1 + 1 = 3 * a + 2 by omega,
            show 3 * b + 1 + 1 = 3 * b + 2 by omega]
        omega
      · rfl
  · rintro ⟨s, hs, t, ht, hcs, hct, hR⟩
    obtain ⟨h, hh, hs', hf⟩ := dividers_of_set hs hcs hq
    obtain ⟨v, hv, ht', vf⟩ := dividers_of_set ht hct hq
    refine ⟨h, v, hh, hv, ?_⟩
    intro i hi j hj
    have hr := (hh.2.2.2 i hi).trans_le (interval_end hh hi)
    have hc := (hv.2.2.2 j hj).trans_le (interval_end hv hj)
    rcases block_shape hh hf hi with h₁ | ⟨a, ha, h₁, h₂⟩ <;>
      rcases block_shape hv vf hj with v₁ | ⟨b, hb, v₁, v₂⟩
    · rw [blockSum, h₁, v₁, sum_one, sum_one, entry_grid R hr hc]
      exact weight_le _ _ _
    · rw [blockSum, h₁, v₁, v₂, sum_one, sum_two]
      have hb' := (omitted_mem.mp hb).1
      rw [entry_grid R hr (by omega), entry_grid R hr (by omega),
        ← weight_swap R, ← weight_swap R]
      exact two_one (fun i j => R j i) b _
    · rw [blockSum, h₁, h₂, v₁, sum_two, sum_one, sum_one]
      have ha' := (omitted_mem.mp ha).1
      rw [entry_grid R (by omega) hc, entry_grid R (by omega) hc]
      exact two_one R a _
    · rw [blockSum, h₁, h₂, v₁, v₂, sum_two, sum_two, sum_two]
      have ha' := (omitted_mem.mp ha).1
      have hb' := (omitted_mem.mp hb).1
      simp only [entry_grid R (show 3 * a + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 < 3 * m + 1 by omega),
        entry_grid R (show 3 * a + 1 + 1 < 3 * m + 1 by omega)
          (show 3 * b + 1 + 1 < 3 * m + 1 by omega)]
      have he := hR a (hs' ▸ ha) b (ht' ▸ hb)
      simp [weight, (pair_divide a).1, (pair_divide b).1, (pair_divide a).2,
        (pair_divide b).2, he, show 3 * a + 1 + 1 = 3 * a + 2 by omega,
        show 3 * b + 1 + 1 = 3 * b + 2 by omega]

private def quota (n k : ℕ) : ℕ := n + k * k + 1

private def extra (n k : ℕ) : ℕ := n * n + k + 1

private def eligible (n : ℕ) (edge : Relation) (b : ℕ) : Bool :=
  decide (b % n ≤ b / n) || edge (b / n) (b % n)

private def compatible (n k : ℕ) (edge : Relation) (a b : ℕ) : Bool :=
  (decide (a < quota n k + k) && decide (b < n * n + n + 1)) &&
    (decide (n * n ≤ b) || (eligible n edge b &&
      (decide (n ≤ a) || (decide (a ≠ b / n) && decide (a ≠ b % n)))))

private def pairIndex (n u v : ℕ) : ℕ := n * u + v

private theorem pairIndex_read {n u v : ℕ} (hv : v < n) :
    pairIndex n u v / n = u ∧ pairIndex n u v % n = v :=
  (Nat.div_mod_unique (by omega : 0 < n)).mpr ⟨by simp [pairIndex, Nat.add_comm], hv⟩

private theorem pairIndex_lt {n u v : ℕ} (hu : u < n) (hv : v < n) :
    pairIndex n u v < n * n := by
  have h := Nat.mul_le_mul_left n (show u + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold pairIndex
  omega

private theorem read_lt {n b : ℕ} (hb : b < n * n) : b / n < n ∧ b % n < n := by
  have hn : 0 < n := by by_contra! h; simp [show n = 0 by omega] at hb
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr hb, Nat.mod_lt _ hn⟩

private def pairIndices (n : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (s ×ˢ s).image (fun (u, v) => pairIndex n u v)

private theorem pairIndices_card {n : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range n) :
    (pairIndices n s).card = s.card * s.card := by
  rw [pairIndices, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨u, v⟩ hu ⟨u', v'⟩ hu' h
  have hv := pairIndex_read (u := u) (Finset.mem_range.mp (hs (Finset.mem_product.mp hu).2))
  have hv' := pairIndex_read (u := u') (Finset.mem_range.mp (hs (Finset.mem_product.mp hu').2))
  change pairIndex n u v = pairIndex n u' v' at h
  rw [h] at hv
  exact Prod.ext (hv.1.symm.trans hv'.1) (hv.2.symm.trans hv'.2)

private theorem mem_pairIndices {n b : ℕ} {s : Finset ℕ} :
    b ∈ pairIndices n s ↔ ∃ u ∈ s, ∃ v ∈ s, pairIndex n u v = b := by
  simp [pairIndices, Finset.mem_image, Prod.exists, Finset.mem_product, and_assoc,
    exists_and_left]

open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
  (isPolyTime_cliqueToDensest)

private theorem eligible_pair {n u v : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) (hv : v < n) (huv : u < v) :
    eligible n (fun u v => decide ((u, v) ∈ edgesOfBits n bits)) (pairIndex n u v) =
      adjBits n bits u v := by
  obtain ⟨hdiv, hmod⟩ := pairIndex_read (u := u) hv
  have hnd : (((pairs n).zip bits).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hb.ge]
    exact pairs_nodup n
  simp only [eligible, hdiv, hmod, not_le.mpr huv, decide_false, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e, b⟩, he, h⟩
    cases b
    · simp at h
    · have heq : e = (u, v) := by simpa using h
      subst e
      simp [adjBits, min_eq_left huv.le, max_eq_right huv.le, KGVerify.lookup_of_mem hnd he]
  · intro h
    have hlookup : ((pairs n).zip bits).lookup (u, v) = some true := by
      have hh := h
      simp only [adjBits, min_eq_left huv.le, max_eq_right huv.le] at hh
      cases hl : ((pairs n).zip bits).lookup (u, v) <;> simp_all
    obtain ⟨xs, ys, he, _⟩ := List.lookup_eq_some_iff.mp hlookup
    exact ⟨((u, v), true), by rw [he]; simp, rfl⟩

private def instanceOf (n k : ℕ) (es : List (ℕ × ℕ)) : ArrayPartitionInstance :=
  (grid (quota n k + extra n k) (compatible n k (fun u v => decide ((u, v) ∈ es))),
    1 + 2 * quota n k + 3 * extra n k, 2)

private theorem compatible_of_clique {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) {cl : Finset (Fin n)}
    (hcl : (toGraph n bits).IsNClique k cl) :
    ArrayPartitionFeasible (instanceOf n k (edgesOfBits n bits)) := by
  let z := quota n k
  let m := z + extra n k
  let C := cl.map Fin.valEmbedding
  have hC : C ⊆ Finset.range n := by
    intro u hu
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_range.mpr x.isLt
  have hcard : C.card = k := by simp [C, hcl.card_eq]
  let s := (Finset.range n \ C) ∪ Finset.Ico n (z + k)
  let t := pairIndices n C ∪ Finset.Ico (n * n) (n * n + n + 1)
  have hsize : 1 + 2 * z + 3 * extra n k = 3 * m + 1 - z := by dsimp [m]; omega
  change ArrayPartitionFeasible (grid m _, 1 + 2 * z + 3 * extra n k, 2)
  rw [hsize, feasible_grid (show z ≤ m by dsimp [m]; omega)]
  have hs (a) (ha : a ∈ s) : a < z + k := by
    rcases Finset.mem_union.mp ha with h | h
    · have := Finset.mem_range.mp (Finset.mem_sdiff.mp h).1
      dsimp [z, quota]
      omega
    · exact (Finset.mem_Ico.mp h).2
  have hp (b) (hh : b ∈ pairIndices n C) : b < n * n := by
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_pairIndices.mp hh
    exact pairIndex_lt (Finset.mem_range.mp (hC hu)) (Finset.mem_range.mp (hC hv))
  have ht (b) (ht : b ∈ t) : b < n * n + n + 1 := by
    rcases Finset.mem_union.mp ht with h | h
    · have := hp b h
      omega
    · exact (Finset.mem_Ico.mp h).2
  refine ⟨s, fun a ha => Finset.mem_range.mpr ?_, t, fun b hb' => Finset.mem_range.mpr ?_,
    ?_, ?_, ?_⟩
  · have := hs a ha
    dsimp [m, extra]
    omega
  · have := ht b hb'
    dsimp [m, z, extra, quota]
    omega
  · have hd : Disjoint (Finset.range n \ C) (Finset.Ico n (z + k)) :=
      Finset.disjoint_left.mpr fun a ha ha' =>
        (Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1).not_ge (Finset.mem_Ico.mp ha').1
    change ((Finset.range n \ C) ∪ Finset.Ico n (z + k)).card = z
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hC, hcard,
      Finset.card_range, Nat.card_Ico]
    have hk := Finset.card_le_card hC
    rw [hcard, Finset.card_range] at hk
    dsimp [z, quota]
    omega
  · have hd : Disjoint (pairIndices n C) (Finset.Ico (n * n) (n * n + n + 1)) :=
      Finset.disjoint_left.mpr fun b hb' hb'' => (hp b hb').not_ge (Finset.mem_Ico.mp hb'').1
    change (pairIndices n C ∪ Finset.Ico (n * n) (n * n + n + 1)).card = z
    rw [Finset.card_union_of_disjoint hd, pairIndices_card hC, hcard, Nat.card_Ico]
    dsimp [z, quota]
    omega
  · intro a ha b hb'
    have hal := hs a ha
    have hbl := ht b hb'
    change ((decide (a < z + k) && decide (b < n * n + n + 1)) &&
      (decide (n * n ≤ b) || (eligible n _ b &&
        (decide (n ≤ a) || (decide (a ≠ b / n) && decide (a ≠ b % n)))))) = true
    simp only [hal, hbl, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq, Bool.and_eq_true]
    rcases Finset.mem_union.mp hb' with h | h
    · right
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_pairIndices.mp h
      have hv' := Finset.mem_range.mp (hC hv)
      obtain ⟨hdiv, hmod⟩ := pairIndex_read (u := u) hv'
      refine ⟨?_, ?_⟩
      · by_cases huv : u < v
        · rw [eligible_pair hb hv' huv]
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv'', rfl⟩ := Finset.mem_map.mp hv
          exact (hcl.isClique hu' hv'' (fun e => huv.ne (congrArg Fin.val e))).2
        · simp [eligible, hdiv, hmod, le_of_not_gt huv]
      · rw [hdiv, hmod]
        rcases Finset.mem_union.mp ha with ha' | ha'
        · have hn := (Finset.mem_sdiff.mp ha').2
          exact Or.inr ⟨fun e => hn (e.symm ▸ hu), fun e => hn (e.symm ▸ hv)⟩
        · exact Or.inl (Finset.mem_Ico.mp ha').1
    · exact Or.inl (Finset.mem_Ico.mp h).1

private theorem clique_of_compatible {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length)
    (hf : ArrayPartitionFeasible (instanceOf n k (edgesOfBits n bits))) :
    ∃ cl, (toGraph n bits).IsNClique k cl := by
  let z := quota n k
  let m := z + extra n k
  have hsize : 1 + 2 * z + 3 * extra n k = 3 * m + 1 - z := by dsimp [m]; omega
  change ArrayPartitionFeasible (grid m _, 1 + 2 * z + 3 * extra n k, 2) at hf
  rw [hsize, feasible_grid (show z ≤ m by dsimp [m]; omega)] at hf
  obtain ⟨s, _, t, _, hs, ht, hc⟩ := hf
  have hz : 0 < z := by dsimp [z, quota]; omega
  obtain ⟨ar, har⟩ := Finset.card_pos.mp (hs.symm ▸ hz)
  obtain ⟨bc, hbc⟩ := Finset.card_pos.mp (ht.symm ▸ hz)
  have hrule (a) (ha : a ∈ s) (b) (hb' : b ∈ t) :
      a < z + k ∧ b < n * n + n + 1 ∧ (b < n * n →
        eligible n (fun u v => decide ((u, v) ∈ edgesOfBits n bits)) b = true ∧
          (a < n → a ≠ b / n ∧ a ≠ b % n)) := by
    have h := hc a ha b hb'
    simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, fun hb'' => ?_⟩
    have h' := h.2.resolve_left (not_le_of_gt hb'')
    exact ⟨h'.1, fun ha' => h'.2.resolve_left (not_le_of_gt ha')⟩
  let C := Finset.range n \ s
  let T := t ∩ Finset.range (n * n)
  have hC : C ⊆ Finset.range n := Finset.sdiff_subset
  have hA : s \ Finset.range n ⊆ Finset.Ico n (z + k) := by
    intro a ha
    obtain ⟨ha', hn⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_Ico.mpr ⟨by simpa using hn, (hrule a ha' bc hbc).1⟩
  have hB : t \ Finset.range (n * n) ⊆ Finset.Ico (n * n) (n * n + n + 1) := by
    intro b hb'
    obtain ⟨hb', hn⟩ := Finset.mem_sdiff.mp hb'
    exact Finset.mem_Ico.mpr ⟨by simpa using hn, (hrule ar har b hb').2.1⟩
  have ha := Finset.card_le_card hA
  have hb' := Finset.card_le_card hB
  rw [Nat.card_Ico] at ha hb'
  have h1 := Finset.card_sdiff_add_card_inter s (Finset.range n)
  have h2 := Finset.card_sdiff_add_card_inter (Finset.range n) s
  rw [Finset.inter_comm (Finset.range n) s, Finset.card_range] at h2
  have h3 := Finset.card_sdiff_add_card_inter t (Finset.range (n * n))
  change (t \ Finset.range (n * n)).card + T.card = t.card at h3
  change C.card + (s ∩ Finset.range n).card = n at h2
  have hcle : C.card ≤ k := by dsimp [z, quota] at ha hs; omega
  have htle : k * k ≤ T.card := by dsimp [z, quota] at ht; omega
  have hsub : T ⊆ pairIndices n C := by
    intro b hb''
    obtain ⟨hbt, hbr⟩ := Finset.mem_inter.mp hb''
    have hlt := Finset.mem_range.mp hbr
    obtain ⟨hu, hv⟩ := read_lt hlt
    refine mem_pairIndices.mpr ⟨b / n, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hu, ?_⟩,
      b % n, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, ?_⟩, ?_⟩
    · intro ha'
      exact ((hrule _ ha' b hbt).2.2 hlt).2 hu |>.1 rfl
    · intro ha'
      exact ((hrule _ ha' b hbt).2.2 hlt).2 hv |>.2 rfl
    · exact Nat.div_add_mod b n
  have htle' := Finset.card_le_card hsub
  rw [pairIndices_card hC] at htle'
  have hce : C.card = k := by
    by_contra hne
    have hlt : C.card < k := lt_of_le_of_ne hcle hne
    have hlt' : C.card * C.card < k * k := Nat.mul_lt_mul_of_lt_of_le hlt hcle (by omega)
    omega
  have hfull : T = pairIndices n C :=
    Finset.eq_of_subset_of_card_le hsub (by rwa [pairIndices_card hC, hce])
  have hbound (a) (ha : a ∈ C) : a < n := Finset.mem_range.mp (hC ha)
  refine ⟨C.attachFin hbound, ?_⟩
  rw [SimpleGraph.isNClique_iff]
  refine ⟨?_, by simpa using hce⟩
  have hadj {u v} (hu : u ∈ C) (hv : v ∈ C) (h : u < v) : adjBits n bits u v = true := by
    have hm : pairIndex n u v ∈ T :=
      hfull.symm ▸ mem_pairIndices.mpr ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_inter.mp hm
    rw [← eligible_pair hb (hbound v hv) h]
    exact ((hrule ar har _ hm₁).2.2 (Finset.mem_range.mp hm₂)).1
  intro a ha b hb'' hab
  refine ⟨hab, ?_⟩
  have ha' := (Finset.mem_attachFin hbound).mp ha
  have hb''' := (Finset.mem_attachFin hbound).mp hb''
  rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => hab (Fin.ext e)) with h | h
  · exact hadj ha' hb''' h
  · rw [adjBits_comm]
    exact hadj hb''' ha' h

private theorem instance_correct (n k : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) = arrayPartitionDec (bitEncode (instanceOf n k
      (edgesOfBits n bits))) := by
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [arrayPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hw : WellFormed (instanceOf n k (edgesOfBits n bits)) := grid_valid _ _ _ (by omega)
  rw [and_iff_right hw]
  exact ⟨fun ⟨_, hc⟩ => compatible_of_clique hb hc, clique_of_compatible hb⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private def argument (x : Bits) (i : ℕ) : Bits :=
  delimit (List.replicate i false) ++ x

-- Each pass releases enough padding for one output chunk. The length check bounds the step
-- on malformed states as well, which is required by the polynomial-time iteration theorem.
private theorem polyEnumerate {body fuel : Bits → Bits} (hb : IsPolyTime body)
    (hf : IsPolyTime fuel) :
    IsPolyTime (fun x => (List.range (fuel x).length).flatMap fun i => body (argument x i)) := by
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hb
  let padding (y : Bits) := List.replicate ((Polynomial.X * p).eval y.length) false
  let state (y acc : Bits) := delimit (padding y) ++ (delimit y ++ acc)
  let getArg (s : Bits) := firstFrame (afterFrame s)
  let lower (s : Bits) := delimit (firstFrame (getArg s)).tail ++ afterFrame (getArg s)
  let move (s : Bits) := state (lower s) (body (lower s) ++ afterFrame (afterFrame s))
  let step (s : Bits) :=
    if (firstFrame (getArg s)).isEmpty || !(decide ((move s).length ≤ s.length)) then s else move s
  have hg : IsPolyTime getArg := polyAfterFrame.comp polyFirstFrame
  have hl : IsPolyTime lower :=
    polyPack ((hg.comp polyFirstFrame).comp polyTail) (hg.comp polyAfterFrame)
  have hm : IsPolyTime move := polyPack (hl.comp (polySize (Polynomial.X * p))) <|
    polyPack hl (polyAppend (hl.comp hb) (polyAfterFrame.comp polyAfterFrame))
  have ht : IsPolyTime step := polyIte
    (IsPolyTime.combine (· || ·) ((hg.comp polyFirstFrame).comp polyIsEmpty)
      (polyNotB ((polyPair polyId hm).comp polyLengthLe))) polyId hm
  have hiter := ht.iterate 0 (fun s => by
    simp only [length_bitEncode_bits, Nat.add_zero, step]
    by_cases h : (move s).length ≤ s.length
    · split <;> omega
    · simp [h])
  have hstep (x acc : Bits) (i : ℕ) :
      step (state (argument x (i + 1)) acc) =
        state (argument x i) (body (argument x i) ++ acc) := by
    have he : move (state (argument x (i + 1)) acc) =
        state (argument x i) (body (argument x i) ++ acc) := by
      simp [move, state, lower, getArg, argument, List.replicate_succ]
    have hlen : (argument x (i + 1)).length = (argument x i).length + 2 := by
      simp [argument]
      omega
    have hmono := TM2Composition.eval_mono p (show (argument x i).length ≤
      (argument x (i + 1)).length by omega)
    have h := Nat.mul_le_mul_left (argument x (i + 1)).length hmono
    simp only [hlen, Nat.add_mul] at h
    have hh := hp (argument x i)
    have hle : (move (state (argument x (i + 1)) acc)).length ≤
        (state (argument x (i + 1)) acc).length := by
      rw [he]
      simp only [state, padding, List.length_append, length_delimit, List.length_replicate,
        Polynomial.eval_mul, Polynomial.eval_X, hlen, Nat.add_mul]
      omega
    dsimp only [step]
    rw [ite_eq_right ?_, he]
    simp only [hle, decide_true, Bool.not_true, Bool.or_false]
    simp [getArg, state, argument, List.replicate_succ]
  have hdone (x acc : Bits) : step (state (argument x 0) acc) = state (argument x 0) acc := by
    simp [step, state, getArg, argument]
  have hrun (x : Bits) (i : ℕ) :
      ∀ l ≥ i, ∀ acc, step^[l] (state (argument x i) acc) =
        state (argument x 0) (((List.range i).flatMap fun j => body (argument x j)) ++ acc) := by
    induction i with
    | zero => intro l _ acc; simpa using Function.iterate_fixed (hdone x acc) l
    | succ i ih =>
      intro l hl acc
      cases l with
      | zero => omega
      | succ l =>
        rw [Function.iterate_succ_apply, hstep, ih l (by omega)]
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
  let init (x : Bits) := state (argument x (fuel x).length) []
  have harg : IsPolyTime (fun x => argument x (fuel x).length) := by
    have hmark := hf.comp (polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ())
    have hs (y : Bits) :
        scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () y =
          List.replicate y.length false := by
      induction y with
      | nil => rfl
      | cons b y ih => simp [scan, List.replicate_succ, ih]
    apply polyPack (by simpa only [Function.comp_def, hs] using hmark) polyId
  have hi : IsPolyTime init :=
    polyPack (harg.comp (polySize (Polynomial.X * p))) (polyPack harg (polyConst []))
  convert (hi.comp hiter).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  have hfuel : (fuel x).length ≤ (bitEncode (init x)).length + 1 := by
    simp [init, state, argument, length_bitEncode_bits]
    omega
  change _ = afterFrame (afterFrame (step^[(bitEncode (init x)).length + 1]
    (state (argument x (fuel x).length) [])))
  rw [hrun x _ _ hfuel]
  simp [state]

private abbrev Small (a : Bits → ℕ) :=
  IsPolyTime (fun x => List.replicate (a x) false)

private theorem small_length {f : Bits → Bits} (hf : IsPolyTime f) :
    Small fun x => (f x).length := by
  have h (xs : Bits) : xs.map (fun _ => false) = List.replicate xs.length false := by
    induction xs <;> simp_all [List.replicate_succ]
  have hscan (xs : Bits) :
      scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) () xs = xs.map (fun _ => false) := by
    induction xs <;> simp_all [scan]
  simpa only [Function.comp_def, hscan, h] using
    hf.comp (polyScan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ())

private theorem small_const (m : ℕ) : Small fun _ => m := polyConst _

private theorem small_add {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    Small fun x => a x + b x := by
  simpa only [Small, List.replicate_append_replicate] using polyAppend ha hb

private theorem small_mul {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    Small fun x => a x * b x := by
  have h (n m : ℕ) :
      (List.range n).flatMap (fun _ => List.replicate m false) =
        List.replicate (n * m) false := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
  simpa only [List.length_replicate, Function.comp_def, argument, afterFrame_delimit, h] using
    polyEnumerate (polyAfterFrame.comp hb) ha

private theorem small_le {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    IsPolyTime (fun x => decide (a x ≤ b x)) := by
  simpa only [Function.comp_def, List.length_replicate] using (polyPair hb ha).comp polyLengthLe

private theorem small_lt {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    IsPolyTime (fun x => decide (a x < b x)) := by
  simpa only [← decide_not, not_le] using polyNotB (small_le hb ha)

private theorem small_eq {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    IsPolyTime (fun x => decide (a x = b x)) := by
  have he (x : Bits) : (decide (a x ≤ b x) && decide (b x ≤ a x)) = decide (a x = b x) := by
    apply Bool.eq_iff_iff.mpr
    simp [le_antisymm_iff]
  simpa only [he] using
    IsPolyTime.combine (· && ·) (small_le ha hb) (small_le hb ha)

private theorem small_sub {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    Small fun x => a x - b x := by
  have h (n m : ℕ) :
      (List.range n).flatMap (fun i => if m ≤ i then [false] else []) =
        List.replicate (n - m) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append]
      simp only [ih, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      split
      · rename_i hmn
        rw [← List.replicate_one (a := false), ← List.replicate_add]
        congr 1
        omega
      · rw [List.append_nil]
        congr 1
        omega
  have hp := polyIte (small_le (polyAfterFrame.comp hb) (small_length polyFirstFrame))
    (polyConst [false]) (polyConst [])
  simpa only [List.length_replicate, Function.comp_def, argument, firstFrame_delimit,
    afterFrame_delimit, decide_eq_true_eq, h] using polyEnumerate hp ha

private theorem small_div {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    Small fun x => a x / b x := by
  have h (n m : ℕ) (hm : m ≤ n) :
      (List.range n).flatMap (fun i => if i < m then [false] else []) =
        List.replicate m false := by
    have hfilter : (List.range n).filter (fun i => decide (i < m)) = List.range m := by
      induction n with
      | zero => simp [show m = 0 by omega]
      | succ n ih =>
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact List.filter_eq_self.mpr fun i hi => by simpa using List.mem_range.mp hi
        · simp [List.range_succ, List.filter_append, show ¬ n < m by omega, ih (by omega)]
    have hmap (xs : List ℕ) :
        xs.flatMap (fun i => if i < m then [false] else []) =
          List.replicate (xs.filter (fun i => decide (i < m))).length false := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        by_cases hx : x < m <;> simp [hx, ih, List.replicate_succ]
    simp [hmap, hfilter]
  let i (x : Bits) := (firstFrame x).length
  let d (x : Bits) := b (afterFrame x)
  have hd : Small d := polyAfterFrame.comp hb
  have hi : Small i := small_length polyFirstFrame
  have ht := IsPolyTime.combine (· && ·) (small_lt (small_const 0) hd)
    (small_le (small_mul (small_add hi (small_const 1)) hd) (polyAfterFrame.comp ha))
  have hp := polyIte ht (polyConst [false]) (polyConst [])
  convert polyEnumerate hp ha using 2 with x
  simp only [List.length_replicate, argument, i, d, firstFrame_delimit, afterFrame_delimit,
    Bool.and_eq_true, decide_eq_true_eq]
  have he (j : ℕ) : (0 < b x ∧ (j + 1) * b x ≤ a x) ↔ j < a x / b x := by
    by_cases hz : b x = 0
    · simp [hz]
    · rw [and_iff_right (Nat.pos_of_ne_zero hz), ← Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)]
      omega
  simp only [he]
  exact (h _ _ (Nat.div_le_self _ _)).symm

private theorem small_mod {a b : Bits → ℕ} (ha : Small a) (hb : Small b) :
    Small fun x => a x % b x := by
  have he (x : Bits) : a x - b x * (a x / b x) = a x % b x := by
    have h := Nat.div_add_mod (a x) (b x)
    omega
  simpa only [he] using small_sub ha (small_mul hb (small_div ha hb))

private theorem small_binary {a : Bits → ℕ} (ha : Small a) :
    IsPolyTime (fun x => bitEncode (a x)) := by
  have hscan (ys : Bits) :
      scan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false, false]) () ys =
        List.replicate ys.length true ++ [false, false] := by
    induction ys <;> simp_all [scan, List.replicate_succ]
  have hf : IsPolyTime (fun x => encodeKG (a x) 0 []) := by
    simpa only [Function.comp_def, hscan, List.length_replicate, encodeKG,
      List.replicate_zero, List.nil_append] using
      ha.comp (polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => [false, false]) ())
  have h := (hf.comp isPolyTime_cliqueToDensest).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))
  convert h using 2 with x
  simp only [Function.comp_def, cliqueToDensest, decodeKG_encodeKG, show pairs 0 = [] by rfl,
    List.length_nil, ↓reduceIte]
  change _ = firstFrame (afterFrame (afterFrame (delimit _ ++ (delimit _ ++ (delimit _ ++ _)))))
  simp

private def matchingPair (q e : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame q) = Computability.decodeNat (firstFrame e)) &&
    decide (Computability.decodeNat (afterFrame q) = Computability.decodeNat (afterFrame e))

private def edgeQuery (es : Bits) (u v : ℕ) : Bool := anyF matchingPair (bitEncode (u, v)) es

private theorem edgeQuery_encoded (es : List (ℕ × ℕ)) (u v : ℕ) :
    edgeQuery (bitEncode es) u v = decide ((u, v) ∈ es) := by
  unfold edgeQuery
  rw [anyF_decode (bitDecode_bitEncode es) (Q := fun e => decide ((u, v) = e)) ?_]
  · apply Bool.eq_iff_iff.mpr
    simp
  · intro b e hd
    obtain ⟨hl, hr⟩ := decode_pair_fields hd
    change some (Computability.decodeNat (firstFrame b)) = some e.1 at hl
    change some (Computability.decodeNat (afterFrame b)) = some e.2 at hr
    change matchingPair (delimit (bitEncode u) ++ bitEncode v) b = _
    rw [matchingPair, firstFrame_delimit, afterFrame_delimit]
    simp [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
      Option.some.inj hl, Option.some.inj hr, Prod.ext_iff]

private theorem polyEdgeQuery {es : Bits → Bits} {u v : Bits → ℕ}
    (hes : IsPolyTime es) (hu : Small u) (hv : Small v) :
    IsPolyTime (fun x => edgeQuery (es x) (u x) (v x)) :=
  polyAnyF (IsPolyTime.combine (· && ·)
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack (small_binary hu) (small_binary hv)) hes

private theorem polyCompatible {es : Bits → Bits} {n k a b : Bits → ℕ}
    (he : IsPolyTime es) (hn : Small n) (hk : Small k) (ha : Small a) (hb : Small b) :
    IsPolyTime (fun x => compatible (n x) (k x) (edgeQuery (es x)) (a x) (b x)) := by
  have hq := small_add (small_add hn (small_mul hk hk)) (small_const 1)
  have hn2 := small_mul hn hn
  have hu := small_div hb hn
  have hv := small_mod hb hn
  exact IsPolyTime.combine (· && ·) (IsPolyTime.combine (· && ·)
      (small_lt ha (small_add hq hk)) (small_lt hb (small_add (small_add hn2 hn) (small_const 1))))
    (IsPolyTime.combine (· || ·) (small_le hn2 hb)
      (IsPolyTime.combine (· && ·)
        (IsPolyTime.combine (· || ·) (small_le hv hu) (polyEdgeQuery he hu hv))
        (IsPolyTime.combine (· || ·) (small_le hn ha)
          (IsPolyTime.combine (· && ·)
            (by simpa only [ne_eq, decide_not] using polyNotB (small_eq ha hu))
            (by simpa only [ne_eq, decide_not] using polyNotB (small_eq ha hv))))))

private theorem polyCell {es : Bits → Bits} {n k r c : Bits → ℕ}
    (he : IsPolyTime es) (hn : Small n) (hk : Small k) (hr : Small r) (hc : Small c) :
    IsPolyTime (fun x => delimit (bitEncode (weight
      (compatible (n x) (k x) (edgeQuery (es x))) (r x) (c x)))) := by
  have hzero := small_const 0
  have hthree := small_const 3
  have hsent := IsPolyTime.combine (· || ·) (small_eq hr hzero) (small_eq hc hzero)
  have hmark := small_eq (small_mod (small_add hr hc) hthree) hzero
  have hmodr := small_mod hr hthree
  have hmodc := small_mod hc hthree
  have hbad := polyNotB (polyCompatible he hn hk (small_div hr hthree) (small_div hc hthree))
  have hsame := IsPolyTime.combine (· && ·) (small_eq hmodr hmodc)
    (polyNotB (small_eq hmodr hzero))
  have hdata := IsPolyTime.combine (· && ·) hsame hbad
  have h₀ := polyConst (delimit (bitEncode (0 : ℕ)))
  have h₁ := polyConst (delimit (bitEncode (1 : ℕ)))
  have h₂ := polyConst (delimit (bitEncode (2 : ℕ)))
  convert polyIte hsent (polyIte hmark h₂ h₁) (polyIte hdata h₂ h₀) using 2 with x
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, and_assoc]
  unfold weight
  split <;> split <;> simp_all

private def unaryPrefix : Bits → Bits :=
  scan (fun active b => (active && b, if active && b then [false] else [])) (fun _ => []) true

private def skipUnary : Bits → Bits :=
  scan (fun active b => (active && b, if active then [] else [b])) (fun _ => []) true

private theorem unaryPrefix_read (n : ℕ) (tail : Bits) :
    unaryPrefix (List.replicate n true ++ false :: tail) = List.replicate n false := by
  have h (xs : Bits) : scan (fun active b => (active && b, if active && b then [false] else []))
      (fun _ => []) false xs = [] := by
    induction xs <;> simp_all [scan]
  induction n <;> simp_all [unaryPrefix, scan, List.replicate_succ]

private theorem skipUnary_read (n : ℕ) (tail : Bits) :
    skipUnary (List.replicate n true ++ false :: tail) = tail := by
  have h (xs : Bits) : scan (fun active b => (active && b, if active then [] else [b]))
      (fun _ => []) false xs = xs := by
    induction xs <;> simp_all [scan]
  induction n <;> simp_all [skipUnary, scan, List.replicate_succ]

private def nRead (x : Bits) := (unaryPrefix (skipUnary x)).length

private def kRead (x : Bits) := (unaryPrefix x).length

private def edgeRead (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))

private def convert (x : Bits) : Bits :=
  let n := nRead x
  let k := kRead x
  bitEncode (grid (quota n k + extra n k) (compatible n k (edgeQuery (edgeRead x))),
    1 + 2 * quota n k + 3 * extra n k, (2 : ℕ))

private theorem polyConvert : IsPolyTime convert := by
  have hp : IsPolyTime unaryPrefix := polyScan _ _ _
  have hs : IsPolyTime skipUnary := polyScan _ _ _
  have hn : Small nRead := small_length (hs.comp hp)
  have hk : Small kRead := small_length hp
  have he : IsPolyTime edgeRead :=
    isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame)
  have hq : Small (fun x => quota (nRead x) (kRead x)) :=
    small_add (small_add hn (small_mul hk hk)) (small_const 1)
  have hx : Small (fun x => extra (nRead x) (kRead x)) :=
    small_add (small_add (small_mul hn hn) hk) (small_const 1)
  have hd := small_add (small_mul (small_const 3) (small_add hq hx)) (small_const 1)
  have hcount : Small (fun x =>
      1 + 2 * quota (nRead x) (kRead x) + 3 * extra (nRead x) (kRead x)) :=
    small_add (small_add (small_const 1) (small_mul (small_const 2) hq))
      (small_mul (small_const 3) hx)
  let cell (x : Bits) :=
    let y := afterFrame x
    let z := afterFrame y
    delimit (bitEncode (weight (compatible (nRead z) (kRead z) (edgeQuery (edgeRead z)))
      (firstFrame y).length (firstFrame x).length))
  have hcell : IsPolyTime cell :=
    polyCell (polyAfterFrame.comp (polyAfterFrame.comp he))
      (polyAfterFrame.comp (polyAfterFrame.comp hn))
      (polyAfterFrame.comp (polyAfterFrame.comp hk))
      (small_length (polyAfterFrame.comp polyFirstFrame)) (small_length polyFirstFrame)
  let row (x : Bits) := (List.range (3 * (quota (nRead (afterFrame x)) (kRead (afterFrame x)) +
    extra (nRead (afterFrame x)) (kRead (afterFrame x))) + 1)).flatMap fun c => cell (argument x c)
  have hrow : IsPolyTime row := by
    simpa only [row, Function.comp_def, List.length_replicate] using
      polyEnumerate hcell (polyAfterFrame.comp hd)
  have hgrid := polyEnumerate (hrow.comp polyDelimit) hd
  convert polyPack hgrid (polyPack (small_binary hcount) (polyConst (bitEncode (2 : ℕ))))
    using 2 with x
  change delimit (bitEncode (grid _ _)) ++ _ = delimit (_) ++ _
  simp only [grid, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    List.flatMap_map, Function.comp_def, List.length_replicate,
    row, cell, argument, afterFrame_delimit, firstFrame_delimit]
  rfl

private theorem convert_read (n k : ℕ) (bits : Bits) (hb : bits.length = (pairs n).length) :
    convert (encodeKG k n bits) = bitEncode (instanceOf n k (edgesOfBits n bits)) := by
  have hn : nRead (encodeKG k n bits) = n := by
    simp [nRead, encodeKG, skipUnary_read, unaryPrefix_read]
  have hk : kRead (encodeKG k n bits) = k := by simp [kRead, encodeKG, unaryPrefix_read]
  have he : edgeRead (encodeKG k n bits) = bitEncode (edgesOfBits n bits) := by
    simp only [edgeRead, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    change firstFrame (afterFrame (delimit _ ++ (delimit _ ++ _))) = _
    simp
  have hedge : edgeQuery (bitEncode (edgesOfBits n bits)) =
      fun u v => decide ((u, v) ∈ edgesOfBits n bits) :=
    funext fun u => funext fun v => edgeQuery_encoded _ u v
  simp only [convert, instanceOf, hn, hk, he, hedge]

/-- **SAT reduces to ARRAY PARTITION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Grigni and Manne (1996), Theorem 2; Crescenzi and Kann,
MINIMUM ARRAY PARTITION. -/
public theorem satDec_polyManyOneRed_arrayPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec arrayPartitionDec := by
  refine ⟨convert ∘ reduceClique, isPolyTime_reduceClique.comp polyConvert, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  cases Cslib.CookLevin.decodeCNF x with
  | none =>
    change cliqueDec (encodeKG 1 0 []) = arrayPartitionDec (convert (encodeKG 1 0 []))
    rw [convert_read 0 1 [] rfl]
    exact instance_correct 0 1 [] rfl
  | some φ =>
    have hb : (cliqueBits φ).length = (pairs (occs φ).length).length := by simp [cliqueBits]
    change cliqueDec (toClique φ) = arrayPartitionDec (convert (toClique φ))
    rw [toClique, convert_read _ _ _ hb]
    exact instance_correct _ _ _ hb

end MetaMathlibExt.Complexity.NPComplete.ArrayPartition
