/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Assembly
public import CSLibExt.Complexity.NPComplete.Norinori.Patterns
public import CSLibExt.Computability.Complexity.DenseSAT
import Mathlib.Data.Finset.Range

/-!
# Reducing dense CNF satisfiability to Norinori

The construction uses one column per variable and repeated blocks of rows, one row per
clause in a block. A blank entry is a crossing and a literal is a switch. There is a cap
at each end of a row. `forward` fills the tiles from an assignment; `backward` extracts an
assignment from any filling.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Reduction

open Assembly Board Tile Cslib.Complexity.DenseSAT

abbrev Matrix := ArrayOf (Option Bool)

def Satisfied (n : ℕ) (S : Matrix) :=
  ∃ a : ℕ → Bool, ∀ i < n, ∃ j < n, S i j = some (a j)

def layer (n : ℕ) (S : Matrix) (i j : ℕ) : Rooms :=
  if j = 0 ∨ n < j then cap else tile (S (i % n) (j - 1))

def make (n : ℕ) (S : Matrix) := board ((n + 2) * n) (n + 2) (layer n S)

variable {n : ℕ} {S : Matrix}

theorem layout (hn : 0 < n) (S : Matrix) : Layout ((n + 2) * n) (n + 2) (layer n S) := by
  refine ⟨Nat.mul_pos (by omega) hn, by omega, fun i j => ?_⟩
  unfold layer
  split
  · exact cap_valid
  · exact tile_valid _

private def setPorts (n : ℕ) (S : Matrix) (a : ℕ → Bool) (stop : ℕ → ℕ) (i j : ℕ) :=
  if j = 0 ∨ n < j then ends
  else ports (S (i % n) (j - 1)) (a (j - 1)) (decide (j - 1 < stop i))

private theorem forward (hn : 0 < n) (hs : Satisfied n S) : NorinoriFeasible (make n S) := by
  obtain ⟨a, ha⟩ := hs
  have hits (i : ℕ) : ∃ j < n, S (i % n) j = some (a j) := ha _ (Nat.mod_lt _ hn)
  -- The ports point towards the chosen true literal on each row. At this literal
  -- neither horizontal port is black, so it breaks the horizontal signal.
  choose stop hf hit using hits
  apply assemble (layout hn S) (P := setPorts n S a stop)
  · constructor
    · intro i j _ _
      by_cases h : j = 0 ∨ n < j
      · simp [setPorts, h, ends]
      · simp [setPorts, h, ports]
    · intro i j _ hj
      have b := hf i
      simp only [setPorts]
      split <;> split
      · omega
      · have e : j = 0 := by omega
        subst j
        by_cases he : stop i = 0
        · have h := hit i
          rw [he] at h
          simp [ports, h]
        · simp [ports, Nat.pos_of_ne_zero he]
      · have e : j = n := by omega
        subst j
        have h : ¬(n - 1 < stop i) := by omega
        simp [ports, h]
      · simp only [ports, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, bne_iff_ne, Nat.add_sub_cancel]
        rintro ⟨hlt, _⟩ ⟨hle, ne⟩
        have hj' : j = stop i := by omega
        exact ne (hj'.symm ▸ hit i)
  · intro i j
    simp only [layer, setPorts]
    split
    · exact cap_fill
    · exact tile_fill _ _ _

private def signals (B : Cell → Prop) (i j : ℕ) := Occupied (restrict B i (j + 1))

private theorem gate {B : Cell → Prop} (hn : 0 < n) (h : Solution (make n S) B)
    {i j : ℕ} (hi : i < (n + 2) * n) (hj : j < n) :
    Gates (signals B i j) (S (i % n) j) := by
  have localH := local_of (layout hn S) h hi (by omega : j + 1 < n + 2)
  rw [layer, ite_eq_right (by omega), Nat.add_sub_cancel] at localH
  exact tile_sound _ localH

-- Unless a literal allows a break, occupancy propagates from the left cap to the
-- forbidden position next to the right cap.
private theorem break_at {B : Cell → Prop} (hn : 0 < n) (h : Solution (make n S) B)
    {i : ℕ} (hi : i < (n + 2) * n) :
    ∃ j < n, (S (i % n) j = some true ∧ signals B i j 430) ∨
      (S (i % n) j = some false ∧ signals B i j 10) := by
  by_contra! no
  have run (j : ℕ) (hj : j ≤ n) : Occupied (restrict B i j) 230 := by
    induction j with
    | zero =>
      have left := local_of (layout hn S) h hi (by omega : 0 < n + 2)
      rw [layer, ite_eq_left (.inl rfl)] at left
      exact (cap_sound left).2
    | succ j ih =>
      have hx := (gate hn h hi (by omega : j < n)).2
      rcases hx with hw | he | ⟨e, b⟩ | ⟨e, b⟩
      · exact (horizontal (layout hn S) h hi (by omega : j + 1 < n + 2)
          (ih (by omega)) hw).elim
      · exact he
      · exact ((no j hj).1 e b).elim
      · exact ((no j hj).2 e b).elim
  have right := local_of (layout hn S) h hi (by omega : n + 1 < n + 2)
  rw [layer, ite_eq_left (.inr (Nat.lt_succ_self n))] at right
  exact horizontal (layout hn S) h hi (by omega : n + 1 < n + 2) (run n le_rfl) (cap_sound right).1

private theorem south_mono {B : Cell → Prop} (hn : 0 < n) (h : Solution (make n S) B)
    {i k j : ℕ} (hj : j < n) (hk : k < (n + 2) * n) (hle : i ≤ k) :
    signals B i j 430 → signals B k j 430 := by
  induction k, hle using Nat.le_induction with
  | base => exact id
  | succ k _ ih =>
    intro b
    exact (gate hn h hk hj).1.resolve_left (vertical (layout hn S) h hk
      (by omega : j + 1 < n + 2) (ih (by omega) b))

private theorem stable (A : ℕ → Finset ℕ) (bound : ∀ k, (A k).card ≤ n)
    (grow : ∀ k ≤ n, A k ⊆ A (k + 1)) : ∃ k ≤ n, A k = A (k + 1) := by
  by_contra! h
  have lower (k : ℕ) (hk : k ≤ n + 1) : k ≤ (A k).card := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hkn : k ≤ n := by omega
      have less : A k ⊂ A (k + 1) := ⟨grow k hkn, fun inv =>
        h k hkn (Finset.Subset.antisymm (grow k hkn) inv)⟩
      have lt := Finset.card_lt_card less
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
  exact (Nat.not_succ_le_self n) ((lower (n + 1) le_rfl).trans (bound _))

-- A south signal can switch on but cannot switch off. Repetition gives two successive
-- blocks ending with the same set of south signals. Throughout the second block every
-- break then gives a literal satisfied by the single assignment read from that set.
private theorem backward (hn : 0 < n) (h : NorinoriFeasible (make n S)) : Satisfied n S := by
  classical
  obtain ⟨B, hB⟩ := feasible_iff.mp h
  let last (k : ℕ) := (k + 1) * n - 1
  let A (k : ℕ) := (Finset.range n).filter fun j => signals B (last k) j 430
  have mem (k j) : j ∈ A k ↔ j < n ∧ signals B (last k) j 430 := by simp [A]
  have bound (k : ℕ) (hk : k ≤ n) : last (k + 1) < (n + 2) * n := by
    have le := Nat.mul_le_mul_right n (by omega : k + 1 + 1 ≤ n + 2)
    have := Nat.mul_pos (by omega : 0 < k + 1 + 1) hn
    unfold last
    omega
  obtain ⟨k, hk, eq⟩ := stable (n := n) A
    (fun k => (Finset.card_filter_le _ _).trans (by simp)) (by
      intro k hk j hj
      obtain ⟨hjn, ha⟩ := (mem _ _).mp hj
      refine (mem _ _).mpr ⟨hjn, south_mono hn hB hjn (bound k hk) ?_ ha⟩
      simp only [last, Nat.add_mul, Nat.one_mul]
      omega)
  refine ⟨fun j => decide (j ∈ A k), fun i hi => ?_⟩
  let r := (k + 1) * n + i
  have h₀ : 0 < (k + 1) * n := Nat.mul_pos (by omega) hn
  have below : last k < r := by unfold last r; omega
  have above : r ≤ last (k + 1) := by
    unfold last r
    rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
    omega
  have hr := lt_of_le_of_lt above (bound k hk)
  have modEq : r % n = i := by simp [r, Nat.add_mod, Nat.mod_eq_of_lt hi]
  obtain ⟨j, hj, yes⟩ := break_at hn hB hr
  rw [modEq] at yes
  refine ⟨j, hj, ?_⟩
  rcases yes with ⟨e, hb⟩ | ⟨e, ht⟩
  · have hj' : j ∈ A (k + 1) := (mem _ _).mpr ⟨hj, south_mono hn hB hj (bound k hk) above hb⟩
    simpa [eq, hj'] using e
  · have hj' : j ∉ A k := by
      intro hjk
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [hs] at below hr ht
      exact vertical (layout hn S) hB hr (by omega : j + 1 < n + 2)
        (south_mono hn hB hj (by omega : s < (n + 2) * n) (by omega : last k ≤ s)
          ((mem _ _).mp hjk).2) ht
    simpa [hj'] using e

theorem correct (hn : 0 < n) :
    WellFormed (make n S) ∧ (NorinoriFeasible (make n S) ↔ Satisfied n S) :=
  ⟨wellFormed (layout hn S), backward hn, forward hn⟩

end MetaMathlibExt.Complexity.NPComplete.Norinori.Reduction
