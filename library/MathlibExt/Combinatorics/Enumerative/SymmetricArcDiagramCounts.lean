/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Int.ModEq
import MathlibExt.Combinatorics.Enumerative.BellStirlingSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Counts of arc diagrams with crossings and base triples

`card_bellDiagrams` shows that the arc diagrams of Bell type on `n ≥ 1` nodes are counted by the
Bell number `B_{n-1}`. `arcDiagram_counts` collects this and the other counting results for the arc
diagrams of `MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams`, after Gil and Lopez. It
adds that `n` and the number of isolated nodes of a symmetric diagram with crossings have the same
parity, and the first values of the totals.

## References

- J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
  107-126, arXiv:2203.10589v2.
-/

@[expose] public section

namespace MetaMathlibExt.ArcDiagram

open Finset

/-! ### Arc diagrams of Bell type and Bell numbers -/

section Bell

variable {N : ℕ}

-- A partition is given by the map from each node to the least node of its block. These are the maps
-- for partitions with no two adjacent nodes in a block.
private def reps (N : ℕ) : Finset (Fin N → Fin N) :=
  univ.filter fun m => (∀ i, m i ≤ i) ∧ (∀ i, m (m i) = m i) ∧
    ∀ i j : Fin N, (j : ℕ) = i + 1 → m j ≠ m i

private theorem mem_reps {m : Fin N → Fin N} : m ∈ reps N ↔ (∀ i, m i ≤ i) ∧
    (∀ i, m (m i) = m i) ∧ ∀ i j : Fin N, (j : ℕ) = i + 1 → m j ≠ m i := by
  simp [reps]

private theorem card_bellDiagrams_eq_card_reps (N : ℕ) :
    (bellDiagrams N).card = (reps N).card := by
  symm
  refine card_nbij (fun m i j => decide (m i = m j)) ?_ ?_ ?_
  · intro m hm
    obtain ⟨-, -, h⟩ := mem_reps.mp hm
    simp only [bellDiagrams, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, decide_eq_true_eq,
      decide_eq_false_iff_not, implies_true, decide_eq_decide]
    exact ⟨fun i j => eq_comm, fun i j l => Eq.trans, fun i j hij => (h i j hij).symm⟩
  · intro m hm m' hm' h
    obtain ⟨h1, h2, -⟩ := mem_reps.mp hm
    obtain ⟨h1', h2', -⟩ := mem_reps.mp hm'
    have hk (i j) : m i = m j ↔ m' i = m' j := decide_eq_decide.mp (congrFun₂ h i j)
    funext i
    refine le_antisymm ?_ ?_
    · rw [(hk i (m' i)).mpr (h2' i).symm]; exact h1 _
    · rw [(hk i (m i)).mp (h2 i).symm]; exact h1' _
  · intro r hr
    simp only [bellDiagrams, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
    obtain ⟨hrefl, hsymm, htrans, hadj⟩ := hr
    have hex (i : Fin N) : ∃ j, r i j = true ∧ ∀ l, r i l = true → j ≤ l := by
      obtain ⟨j, hj, hmin⟩ := (univ.filter fun j => r i j = true).exists_min_image id
        ⟨i, by simp [hrefl]⟩
      exact ⟨j, by simpa using hj, fun l hl => hmin l (by simpa using hl)⟩
    choose m hm hmin using hex
    have hiff (i j) : m i = m j ↔ r i j = true := by
      constructor
      · intro h
        exact htrans _ _ _ (hm i) (by rw [h, hsymm]; exact hm j)
      · intro h
        exact le_antisymm (hmin i _ (htrans _ _ _ h (hm j)))
          (hmin j _ (htrans _ _ _ (by rw [hsymm]; exact h) (hm i)))
    refine ⟨m, mem_reps.mpr ⟨fun i => hmin i i (hrefl i), fun i => ?_, fun i j hij h => ?_⟩, ?_⟩
    · exact (hiff _ _).mpr (by rw [hsymm]; exact hm i)
    · have := (hiff i j).mp h.symm
      rw [hadj i j hij] at this
      exact absurd this (by simp)
    · funext i j
      simp [hiff]

-- The least nodes of the blocks, one for each block.
private def fixed (m : Fin N → Fin N) : Finset (Fin N) := univ.filter fun i => m i = i

-- Add a last node, whose block has the least node `x`.
private def extend (m : Fin N → Fin N) (x : Fin (N + 1)) : Fin (N + 1) → Fin (N + 1) :=
  Fin.snoc (α := fun _ => Fin (N + 1)) (fun i => (m i).castSucc) x

@[simp] private theorem extend_castSucc (m : Fin N → Fin N) (x : Fin (N + 1)) (i : Fin N) :
    extend m x i.castSucc = (m i).castSucc := by simp [extend]

@[simp] private theorem extend_last (m : Fin N → Fin N) (x : Fin (N + 1)) :
    extend m x (Fin.last N) = x := by simp [extend]

-- The last node can be a block of its own, or go into any block except that of the node before it.
private def options (m : Fin (N + 1) → Fin (N + 1)) : Finset (Fin (N + 2)) :=
  insert (Fin.last (N + 1)) (((fixed m).erase (m (Fin.last N))).map Fin.castSuccEmb)

private theorem card_fixed_extend (m : Fin N → Fin N) (x : Fin (N + 1)) :
    (fixed (extend m x)).card = (fixed m).card + if x = Fin.last N then 1 else 0 := by
  simp only [fixed, card_filter]
  rw [Fin.sum_univ_castSucc]
  simp

private theorem sum_reps_succ (G : (Fin (N + 2) → Fin (N + 2)) → ℕ) :
    ∑ m ∈ reps (N + 2), G m = ∑ m ∈ reps (N + 1), ∑ x ∈ options m, G (extend m x) := by
  rw [sum_sigma']
  symm
  refine sum_nbij (fun p => extend p.1 p.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨m, x⟩ h
    obtain ⟨hm, hx⟩ := mem_sigma.mp h
    obtain ⟨h1, h2, h3⟩ := mem_reps.mp hm
    have hx' : x = Fin.last (N + 1) ∨ ∃ y, (y ≠ m (Fin.last N) ∧ m y = y) ∧ y.castSucc = x := by
      simpa only [options, fixed, mem_insert, mem_map, mem_erase, mem_filter, mem_univ, true_and,
        Fin.coe_castSuccEmb] using hx
    refine mem_reps.mpr ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.lastCases (Fin.le_last _) (fun i => ?_) i
      simpa using h1 i
    · refine Fin.lastCases ?_ (fun i => by simpa using h2 i) i
      rcases hx' with rfl | ⟨y, ⟨-, hy⟩, rfl⟩ <;> simp [*]
    · revert hij
      refine Fin.lastCases (fun hij => ?_) (fun i => ?_) i
      · exact absurd j.isLt (by simp at hij; omega)
      · refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j
        · have hi : i = Fin.last N := Fin.ext (by simpa using hij.symm)
          subst hi
          rcases hx' with rfl | ⟨y, ⟨hy, -⟩, rfl⟩
          · simpa using (Fin.castSucc_lt_last _).ne'
          · simpa using hy
        · simpa using h3 i j (by simpa using hij)
  · rintro ⟨m, x⟩ - ⟨m', x'⟩ - h
    have hx := congrFun h (Fin.last (N + 1))
    have hm : m = m' := funext fun i => by simpa using congrFun h i.castSucc
    simp only [extend_last] at hx
    subst hm hx
    rfl
  · intro m' hm'
    obtain ⟨h1, h2, h3⟩ := mem_reps.mp hm'
    have hex (i : Fin (N + 1)) : ∃ y, Fin.castSucc y = m' i.castSucc :=
      Fin.exists_castSucc_eq.mpr ((h1 _).trans_lt (Fin.castSucc_lt_last i)).ne
    choose m hm using hex
    have he : extend m (m' (Fin.last _)) = m' := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hm]
    refine ⟨⟨m, m' (Fin.last _)⟩, mem_sigma.mpr ⟨mem_reps.mpr ⟨fun i => ?_, fun i => ?_,
      fun i j hij h => ?_⟩, ?_⟩, he⟩
    · simpa [← hm] using h1 i.castSucc
    · exact Fin.castSucc_injective _ (by rw [hm, hm, h2])
    · exact h3 i.castSucc j.castSucc (by simpa using hij)
        (by rw [← hm, ← hm]; exact congrArg Fin.castSucc h)
    · simp only [options, fixed, mem_insert, mem_map, mem_erase, mem_filter, mem_univ, true_and,
        Fin.coe_castSuccEmb]
      refine or_iff_not_imp_left.mpr fun hl => ?_
      obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.mpr hl
      refine ⟨y, ⟨?_, Fin.castSucc_injective _ (by rw [hm, hy, h2])⟩, hy⟩
      rintro rfl
      exact h3 (Fin.last N).castSucc (Fin.last _) (by simp) (by rw [← hy, hm])

private theorem sum_options (m : Fin (N + 1) → Fin (N + 1)) (hm : m ∈ reps (N + 1)) (g : ℕ → ℕ) :
    ∑ x ∈ options m, g (fixed (extend m x)).card =
      g ((fixed m).card + 1) + ((fixed m).card - 1) * g (fixed m).card := by
  obtain ⟨-, h2, -⟩ := mem_reps.mp hm
  rw [options, sum_insert (by simp)]
  simp only [card_fixed_extend, ite_true, sum_map, Fin.coe_castSuccEmb, (Fin.castSucc_lt_last _).ne,
    ite_false, add_zero, sum_const, smul_eq_mul]
  rw [card_erase_of_mem (by simp [fixed, h2])]

-- There are `S(n, k)` partitions of `n + 1` nodes into `k + 1` blocks with no two adjacent nodes in
-- a block, where `S(n, k)` is a Stirling number of the second kind.
private theorem sum_reps (n : ℕ) (g : ℕ → ℕ) : ∑ m ∈ reps (n + 1), g (fixed m).card =
    ∑ k ∈ range (n + 1), n.stirlingSecond k * g (k + 1) := by
  induction n generalizing g with
  | zero =>
    rw [show reps (0 + 1) = {id} by decide]
    simp [fixed]
  | succ n ih =>
    rw [sum_reps_succ fun m => g (fixed m).card, sum_congr rfl fun m hm => sum_options m hm g,
      ih fun t => g (t + 1) + (t - 1) * g t, sum_range_succ' _ (n + 1)]
    have h1 : ∑ k ∈ range (n + 1), (n + 1).stirlingSecond (k + 1) * g (k + 1 + 1) =
        ∑ k ∈ range (n + 1), n.stirlingSecond k * g (k + 1 + 1) +
          ∑ k ∈ range (n + 1), (k + 1) * n.stirlingSecond (k + 1) * g (k + 1 + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [Nat.stirlingSecond_succ_succ]; ring
    have h2 : ∑ k ∈ range (n + 1), n.stirlingSecond k * (k * g (k + 1)) =
        ∑ k ∈ range (n + 1), (k + 1) * n.stirlingSecond (k + 1) * g (k + 1 + 1) := by
      rw [sum_range_succ', sum_range_succ _ n,
        Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [zero_mul, mul_zero, add_zero]
      exact sum_congr rfl fun k _ => by ring
    rw [h1, ← h2, ← sum_add_distrib, Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => by rw [Nat.add_sub_cancel, mul_add]

/-- **Arc diagrams of Bell type are counted by Bell numbers.** For every natural number `n ≥ 1`, the
number of set partitions of `n` nodes in a row with no two adjacent nodes in a block,
`(bellDiagrams n).card`, is the Bell number `B_{n-1}`, the number of all set partitions of `n - 1`
nodes.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 5. -/
theorem card_bellDiagrams (n : ℕ) (hn : 1 ≤ n) : (bellDiagrams n).card = (n - 1).bell := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [card_bellDiagrams_eq_card_reps, card_eq_sum_ones, sum_reps m fun _ => 1,
    Nat.add_sub_cancel, bell_eq_sum_stirlingSecond]
  simp

end Bell

/-! ### Values -/

-- An involution moves an even number of nodes.
private theorem isolatedNodes_modEq {n : ℕ} {σ : Fin n → Fin n} (h : ∀ i, σ (σ i) = i) :
    n ≡ isolatedNodes σ [MOD 2] := by
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := σ) (funext fun i => by simp [h])
  rw [Fintype.card_fin, Fintype.card_subtype] at this
  exact this

-- `crossingCount n k` for `n ≥ 1`, computed from the recurrence.
private def crossingTable : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, k => if k = 1 then 1 else 0
  | 2, k => if k = 2 then 1 else 0
  | n + 3, k => (k + 1) * crossingTable (n + 2) (k + 1) + crossingTable (n + 2) (k - 1) -
      crossingTable (n + 1) k

private theorem crossingCount_eq_table : ∀ (n : ℕ) (k : ℤ),
    (crossingCount (n + 1) k : ℤ) = crossingTable (n + 1) k
  | 0, k => by
    by_cases hk : k < 0 ∨ (1 : ℤ) < k
    · rw [crossingCount_eq_zero (by simpa using hk), crossingTable, ite_eq_right (by omega)]; rfl
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals decide
  | 1, k => by
    by_cases hk : k < 0 ∨ (2 : ℤ) < k
    · rw [crossingCount_eq_zero (by simpa using hk), crossingTable, ite_eq_right (by omega)]; rfl
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals decide
  | n + 2, k => by
    rw [crossingCount_recurrence (n + 2 + 1) (by omega), crossingTable]
    simp only [Nat.add_sub_cancel, show n + 2 + 1 - 2 = n + 1 by omega]
    rw [crossingCount_eq_table (n + 1), crossingCount_eq_table (n + 1), crossingCount_eq_table n]

-- `symmetricCrossingCount (2 * n) k` for `n ≥ 1`, computed from the recurrence.
private def evenTable : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, k => if k = 2 then 1 else 0
  | 2, k => if k = 0 ∨ k = 2 ∨ k = 4 then 1 else 0
  | n + 3, k => (k + 2) * evenTable (n + 2) (k + 2) + evenTable (n + 2) k +
      evenTable (n + 2) (k - 2) - evenTable (n + 1) k

private theorem symmetricCrossingCount_eq_table : ∀ (n : ℕ) (k : ℤ),
    (symmetricCrossingCount (2 * (n + 1)) k : ℤ) = evenTable (n + 1) k
  | 0, k => by
    by_cases hk : k < 0 ∨ (2 : ℤ) < k
    · rw [symmetricCrossingCount_eq_zero (by simpa using hk), evenTable, ite_eq_right (by omega)]
      rfl
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals decide
  | 1, k => by
    by_cases hk : k < 0 ∨ (4 : ℤ) < k
    · rw [symmetricCrossingCount_eq_zero (by simpa using hk), evenTable, ite_eq_right (by omega)]
      rfl
    · obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      all_goals decide
  | n + 2, k => by
    rw [symmetricCrossingCount_even (n + 2 + 1) (by omega), evenTable,
      show 2 * (n + 2 + 1) - 2 = 2 * (n + 1 + 1) by omega,
      show 2 * (n + 2 + 1) - 4 = 2 * (n + 1) by omega,
      symmetricCrossingCount_eq_table (n + 1), symmetricCrossingCount_eq_table (n + 1),
      symmetricCrossingCount_eq_table (n + 1), symmetricCrossingCount_eq_table n]

-- `symmetricBellCount n k` for `n ≥ 1`, computed from the recurrence.
private def bellTable : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, k => if k = 0 then 1 else 0
  | 2, k => if k = 1 then 1 else 0
  | n + 3, k => k * bellTable (n + 1) k + bellTable (n + 1) (k - 1) + bellTable (n + 1) (k - 2)

private theorem symmetricBellCount_eq_table : ∀ (n : ℕ) (k : ℤ),
    (symmetricBellCount (n + 1) k : ℤ) = bellTable (n + 1) k
  | 0, k => by
    by_cases hk : k < 0 ∨ (1 : ℤ) ≤ k
    · rw [symmetricBellCount_eq_zero le_rfl (by simpa using hk), bellTable,
        ite_eq_right (by omega)]
      rfl
    · obtain rfl : k = 0 := by omega
      decide
  | 1, k => by
    by_cases hk : k < 0 ∨ (2 : ℤ) ≤ k
    · rw [symmetricBellCount_eq_zero (by omega) (by simpa using hk), bellTable,
        ite_eq_right (by omega)]
      rfl
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      all_goals decide
  | n + 2, k => by
    rw [symmetricBellCount_recurrence (n + 2 + 1) (by omega), bellTable,
      show n + 2 + 1 - 2 = n + 1 by omega, symmetricBellCount_eq_table n,
      symmetricBellCount_eq_table n, symmetricBellCount_eq_table n]

private theorem crossingTotal_eq (n t : ℕ)
    (h : ∑ k ∈ range (n + 2), crossingTable (n + 1) k = t) : crossingTotal (n + 1) = t := by
  rw [← Nat.cast_inj (R := ℤ), ← h, crossingTotal_eq_sum]
  push_cast
  exact sum_congr rfl fun k _ => crossingCount_eq_table n k

private theorem symmetricCrossingTotal_eq (n t : ℕ)
    (h : ∑ k ∈ range (2 * (n + 1) + 1), evenTable (n + 1) k = t) :
    symmetricCrossingTotal (2 * (n + 1)) = t := by
  rw [← Nat.cast_inj (R := ℤ), ← h, symmetricCrossingTotal_eq_sum]
  push_cast
  exact sum_congr rfl fun k _ => symmetricCrossingCount_eq_table n k

private theorem symmetricBellTotal_eq (n t : ℕ)
    (h : ∑ k ∈ range (n + 1), bellTable (n + 1) k = t) : symmetricBellTotal (n + 1) = t := by
  rw [← Nat.cast_inj (R := ℤ), ← h, symmetricBellTotal_eq_sum _ (by omega)]
  push_cast
  exact sum_congr rfl fun k _ => symmetricBellCount_eq_table n k

private theorem crossingTotal_values :
    (List.range 7).map (fun n => crossingTotal (n + 1)) = [1, 1, 2, 5, 13, 37, 112] := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
  rw [crossingTotal_eq 0 1 (by decide), crossingTotal_eq 1 1 (by decide),
    crossingTotal_eq 2 2 (by decide), crossingTotal_eq 3 5 (by decide),
    crossingTotal_eq 4 13 (by decide), crossingTotal_eq 5 37 (by decide),
    crossingTotal_eq 6 112 (by decide)]

private theorem symmetricCrossingTotal_values :
    (List.range 8).map (fun n => symmetricCrossingTotal (n + 1)) = [1, 1, 2, 3, 5, 11, 16, 43] := by
  have h1 : symmetricCrossingTotal 1 = 1 := by decide
  have h2 : symmetricCrossingTotal 2 = 1 := symmetricCrossingTotal_eq 0 1 (by decide)
  have h4 : symmetricCrossingTotal 4 = 3 := symmetricCrossingTotal_eq 1 3 (by decide)
  have h6 : symmetricCrossingTotal 6 = 11 := symmetricCrossingTotal_eq 2 11 (by decide)
  have h8 : symmetricCrossingTotal 8 = 43 := symmetricCrossingTotal_eq 3 43 (by decide)
  have h3 := symmetricCrossingTotal_odd 1 le_rfl
  have h5 := symmetricCrossingTotal_odd 2 (by omega)
  have h7 := symmetricCrossingTotal_odd 3 (by omega)
  norm_num [h1, h2, h4, h6] at h3
  norm_num [h3, h4] at h5
  norm_num [h5, h6] at h7
  simp [List.range, List.range.loop, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem symmetricBellTotal_values :
    (List.range 9).map (fun n => symmetricBellTotal (n + 1)) =
      [1, 1, 2, 3, 7, 12, 31, 59, 164] := by
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil]
  rw [symmetricBellTotal_eq 0 1 (by decide), symmetricBellTotal_eq 1 1 (by decide),
    symmetricBellTotal_eq 2 2 (by decide), symmetricBellTotal_eq 3 3 (by decide),
    symmetricBellTotal_eq 4 7 (by decide), symmetricBellTotal_eq 5 12 (by decide),
    symmetricBellTotal_eq 6 31 (by decide), symmetricBellTotal_eq 7 59 (by decide),
    symmetricBellTotal_eq 8 164 (by decide)]

/-- **Counts of arc diagrams with crossings and base triples.** An arc diagram on `n` nodes has no
arc between adjacent nodes.

*Diagrams with crossings* have at most one arc at each node: they are the involutions of the nodes
that map no node to the next one. `P(n,k)` is the number of those with `k` isolated nodes and
`P_n` the number of all. `Q(n,k)` and `Q_n` are the corresponding numbers of diagrams that are
symmetric under reversing the order of the nodes. *Diagrams of Bell type* are the set partitions of
the nodes with no two adjacent nodes in a block. `A(n,k)` is the number of those with `k + 1`
blocks that are symmetric under reversal, and `A_n` the number of all symmetric ones. Here `n` is a
natural number and `k` any integer.

* For `n ≥ 1` there are `B_{n-1}` diagrams of Bell type on `n` nodes, where `B` is the Bell number.
* `P_n = ∑_{k=0}^n P(n,k)`, `Q_n = ∑_{k=0}^n Q(n,k)`, and `A_n = ∑_{k=0}^{n-1} A(n,k)` for `n ≥ 1`.
* If `Q(n,k) ≠ 0`, then `n` and `k` have the same parity. If `k < 0` or `k > n`, then
  `P(n,k) = Q(n,k) = 0`.
* For `n ≥ 3` and all `k`, `P(n,k) = (k+1) P(n-1,k+1) + P(n-1,k-1) - P(n-2,k)`.
* For `n ≥ 1`, `Q_{2n+1} = Q_{2n} + Q_{2n-1}`.
* For `n ≥ 3` and all `k`,
  `Q(2n,k) = (k+2) Q(2n-2,k+2) + Q(2n-2,k) + Q(2n-2,k-2) - Q(2n-4,k)`.
* For `n ≥ 3` and all `k`, `A(n,k) = k A(n-2,k) + A(n-2,k-1) + A(n-2,k-2)`.
* For `n ≥ 2`, `A(n,1) = 1`, `A(n,n-1) = 1` and `A(n,n-2) = ⌊(n-1)/2⌋`.
* From `n = 1` on, `P_n` begins `1, 1, 2, 5, 13, 37, 112`, `Q_n` begins
  `1, 1, 2, 3, 5, 11, 16, 43`, and `A_n` begins `1, 1, 2, 3, 7, 12, 31, 59, 164`.

Source: J. B. Gil and L. E. Lopez, Enumeration of symmetric arc diagrams, Involve 16 (2023),
107-126, arXiv:2203.10589v2, Section 3 (Theorem 3.2, equation (3.3) and Theorem 3.4) and Section 5
(Theorem 5.1). -/
theorem arcDiagram_counts :
    (∀ n : ℕ, 1 ≤ n → (bellDiagrams n).card = (n - 1).bell) ∧
    (∀ n : ℕ, crossingTotal n = ∑ k ∈ range (n + 1), crossingCount n k) ∧
    (∀ n : ℕ, symmetricCrossingTotal n = ∑ k ∈ range (n + 1), symmetricCrossingCount n k) ∧
    (∀ n : ℕ, 1 ≤ n → symmetricBellTotal n = ∑ k ∈ range n, symmetricBellCount n k) ∧
    (∀ (n : ℕ) (k : ℤ), symmetricCrossingCount n k ≠ 0 → (n : ℤ) ≡ k [ZMOD 2]) ∧
    (∀ (n : ℕ) (k : ℤ), k < 0 ∨ (n : ℤ) < k →
      crossingCount n k = 0 ∧ symmetricCrossingCount n k = 0) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℤ, (crossingCount n k : ℤ) =
      (k + 1) * crossingCount (n - 1) (k + 1) + crossingCount (n - 1) (k - 1) -
        crossingCount (n - 2) k) ∧
    (∀ n : ℕ, 1 ≤ n → symmetricCrossingTotal (2 * n + 1) =
      symmetricCrossingTotal (2 * n) + symmetricCrossingTotal (2 * n - 1)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℤ, (symmetricCrossingCount (2 * n) k : ℤ) =
      (k + 2) * symmetricCrossingCount (2 * n - 2) (k + 2) +
        symmetricCrossingCount (2 * n - 2) k + symmetricCrossingCount (2 * n - 2) (k - 2) -
          symmetricCrossingCount (2 * n - 4) k) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℤ, (symmetricBellCount n k : ℤ) =
      k * symmetricBellCount (n - 2) k + symmetricBellCount (n - 2) (k - 1) +
        symmetricBellCount (n - 2) (k - 2)) ∧
    (∀ n : ℕ, 2 ≤ n → symmetricBellCount n 1 = 1 ∧ symmetricBellCount n (n - 1) = 1 ∧
      symmetricBellCount n (n - 2) = (n - 1) / 2) ∧
    (List.range 7).map (fun n => crossingTotal (n + 1)) = [1, 1, 2, 5, 13, 37, 112] ∧
    (List.range 8).map (fun n => symmetricCrossingTotal (n + 1)) = [1, 1, 2, 3, 5, 11, 16, 43] ∧
    (List.range 9).map (fun n => symmetricBellTotal (n + 1)) =
      [1, 1, 2, 3, 7, 12, 31, 59, 164] := by
  refine ⟨card_bellDiagrams, crossingTotal_eq_sum, symmetricCrossingTotal_eq_sum,
    symmetricBellTotal_eq_sum, fun n k hk => ?_,
    fun n k hk => ⟨crossingCount_eq_zero hk, symmetricCrossingCount_eq_zero hk⟩,
    crossingCount_recurrence, symmetricCrossingTotal_odd, symmetricCrossingCount_even,
    symmetricBellCount_recurrence, fun n hn => ⟨symmetricBellCount_one n hn,
      symmetricBellCount_sub_one n (by omega), symmetricBellCount_sub_two n hn⟩,
    crossingTotal_values, symmetricCrossingTotal_values, symmetricBellTotal_values⟩
  obtain ⟨σ, hσ⟩ := card_ne_zero.mp hk
  simp only [symmetricCrossingDiagrams, crossingDiagrams, mem_filter, mem_univ, true_and] at hσ
  rw [← hσ.2]
  exact Int.natCast_modEq_iff.mpr (isolatedNodes_modEq hσ.1.1.1)

end MetaMathlibExt.ArcDiagram
