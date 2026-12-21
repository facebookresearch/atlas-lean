/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacks
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# The pattern-avoidance conjecture for binary search trees

The theorem `Cslib.Algorithms.Lean.BinarySearchTree.AccessModel.pattern_avoidance_linear_cost`
gives a linear-cost offline plan for a permutation avoiding a fixed pattern. The proof
uses the excluded-permutation matrix bound to control the rectangle merges in an arborally
satisfied completion. Ordering keys by their next visit gives a BST at each time, and
rotations along right spines implement the changes between these trees.

## References

* Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn and Thatchaphol Saranurak,
  *Pattern-Avoiding Access in Binary Search Trees*, FOCS 2015, arXiv:1507.06953.
* Benjamin Aram Berendsohn, László Kozma and Michal Opler, *Optimization with Pattern-Avoiding
  Input*, STOC 2024, arXiv:2310.04236.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

private abbrev GridPoint := ℕ × ℕ

private def gridContains {k : ℕ} (σ : Equiv.Perm (Fin k)) (P : Finset GridPoint) : Prop :=
  ∃ x y : Fin k → ℕ, StrictMono x ∧ StrictMono y ∧ ∀ i, (x i, y (σ i)) ∈ P

private def axesMap (f g : ℕ → ℕ) (p : GridPoint) : GridPoint := (f p.1, g p.2)

private theorem gridContains_of_image {k : ℕ} {σ : Equiv.Perm (Fin k)} {P : Finset GridPoint}
    {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : gridContains σ (P.image (axesMap f g))) : gridContains σ P := by
  classical
  obtain ⟨x, y, hx, hy, hmem⟩ := h
  choose p hp heq using fun i => Finset.mem_image.mp (hmem i)
  have h₁ (i) : f (p i).1 = x i := congrArg Prod.fst (heq i)
  have h₂ (i) : g (p (σ.symm i)).2 = y i := by
    simpa [axesMap] using congrArg Prod.snd (heq (σ.symm i))
  refine ⟨fun i => (p i).1, fun i => (p (σ.symm i)).2, ?_, ?_, ?_⟩
  · intro i j hij
    exact lt_of_not_ge fun hab => (hx hij).not_ge (by simpa only [h₁] using hf hab)
  · intro i j hij
    exact lt_of_not_ge fun hab => (hy hij).not_ge (by simpa only [h₂] using hg hab)
  · intro i
    simpa using hp i

private theorem gridContains_of_swap {k : ℕ} {σ : Equiv.Perm (Fin k)} {P : Finset GridPoint}
    (h : gridContains σ.symm (P.image Prod.swap)) : gridContains σ P := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  refine ⟨y, x, hy, hx, fun i => ?_⟩
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (h (σ i))
  have hswap := congrArg Prod.swap heq
  simp only [Prod.swap_swap, Equiv.symm_apply_apply, Prod.swap_prod_mk] at hswap
  exact hswap ▸ hp

private theorem exists_increasing_selection {S : Finset ℕ} {k : ℕ} (h : k ≤ S.card) :
    ∃ f : Fin k → ℕ, StrictMono f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
  exact ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono,
    fun i => hTS (T.orderEmbOfFin_mem hT i)⟩

private def blockIndex (b : ℕ) : GridPoint → GridPoint := axesMap (· / b) (· / b)

private def block (b : ℕ) (P : Finset GridPoint) (q : GridPoint) : Finset GridPoint :=
  P.filter fun p => blockIndex b p = q

private def xResidues (b : ℕ) (P : Finset GridPoint) (q : GridPoint) : Finset ℕ :=
  (block b P q).image fun p => p.1 % b

private def yResidues (b : ℕ) (P : Finset GridPoint) (q : GridPoint) : Finset ℕ :=
  (block b P q).image fun p => p.2 % b

private theorem card_block_le (b : ℕ) (P : Finset GridPoint) (q : GridPoint) :
    (block b P q).card ≤ (xResidues b P q).card * (yResidues b P q).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (axesMap (· % b) (· % b))
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro p hp r hr hpr
    have hb := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hr).2.symm
    apply Prod.ext
    · have h₁ : p.1 / b = r.1 / b := congrArg Prod.fst hb
      have h₂ : p.1 % b = r.1 % b := congrArg Prod.fst hpr
      rw [← Nat.mod_add_div p.1 b, ← Nat.mod_add_div r.1 b, h₁, h₂]
    · have h₁ : p.2 / b = r.2 / b := congrArg Prod.snd hb
      have h₂ : p.2 % b = r.2 % b := congrArg Prod.snd hpr
      rw [← Nat.mod_add_div p.2 b, ← Nat.mod_add_div r.2 b, h₁, h₂]

private theorem xResidues_subset {b : ℕ} (hb : 0 < b) (P : Finset GridPoint) (q : GridPoint) :
    xResidues b P q ⊆ Finset.range b := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_range.mpr (Nat.mod_lt _ hb)

private theorem yResidues_subset {b : ℕ} (hb : 0 < b) (P : Finset GridPoint) (q : GridPoint) :
    yResidues b P q ⊆ Finset.range b := by
  intro y hy
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_range.mpr (Nat.mod_lt _ hb)

-- Blocks in one column with the same sufficiently large set of first coordinates
-- supply a copy of any prescribed permutation when there are at least k such blocks.
private theorem wide_block_fiber_bound {k b : ℕ} {σ : Equiv.Perm (Fin k)}
    {P Q : Finset GridPoint} (havoid : ¬ gridContains σ P)
    (hwide : ∀ q ∈ Q, k ≤ (xResidues b P q).card) (a : ℕ) (S : Finset ℕ) :
    (Q.filter fun q => (q.1, xResidues b P q) = (a, S)).card ≤ k - 1 := by
  classical
  let R := Q.filter fun q => (q.1, xResidues b P q) = (a, S)
  change R.card ≤ k - 1
  by_cases hk : k = 0
  · subst k
    exact (havoid ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩).elim
  by_contra h
  have hR : k ≤ R.card := by omega
  have hsig {q : GridPoint} (hq : q ∈ R) :
      q.1 = a ∧ xResidues b P q = S := by
    have hh := (Finset.mem_filter.mp hq).2
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have hcard : (R.image Prod.snd).card = R.card :=
    Finset.card_image_of_injOn (fun p hp q hq he => Prod.ext
      ((hsig hp).1.trans (hsig hq).1.symm) he)
  obtain ⟨y, hy, hyR⟩ :=
    exists_increasing_selection (S := R.image Prod.snd) (k := k) (by simpa [hcard] using hR)
  have hy' (i : Fin k) : (a, y i) ∈ R := by
    obtain ⟨q, hq, hqy⟩ := Finset.mem_image.mp (hyR i)
    rwa [← (hsig hq).1, ← hqy]
  have hS : k ≤ S.card := by
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have hw := hwide _ (Finset.mem_filter.mp (hy' i)).1
    rwa [(hsig (hy' i)).2] at hw
  obtain ⟨x, hx, hxS⟩ := exists_increasing_selection hS
  have hp (i : Fin k) : ∃ p ∈ block b P (a, y (σ i)), p.1 % b = x i := by
    apply Finset.mem_image.mp
    change x i ∈ xResidues b P (a, y (σ i))
    rw [(hsig (hy' (σ i))).2]
    exact hxS i
  choose p hp hxres using hp
  have hpx (i : Fin k) : (p i).1 = x i + b * a := by
    have hh : (p i).1 / b = a := congrArg Prod.fst (Finset.mem_filter.mp (hp i)).2
    simpa only [hh, hxres] using (Nat.mod_add_div (p i).1 b).symm
  have hpy (i : Fin k) : (p (σ.symm i)).2 / b = y i := by
    simpa [blockIndex, axesMap] using congrArg Prod.snd (Finset.mem_filter.mp (hp (σ.symm i))).2
  apply havoid
  refine ⟨fun i => (p i).1, fun i => (p (σ.symm i)).2, ?_, ?_, ?_⟩
  · intro i j hij
    simpa only [hpx, Nat.add_lt_add_iff_right] using hx hij
  · intro i j hij
    exact lt_of_not_ge fun hle => (hy hij).not_ge
      (by simpa only [hpy] using Nat.div_le_div_right (c := b) hle)
  · intro i
    simpa using (Finset.mem_filter.mp (hp i)).1

private theorem wide_block_bound {k b m : ℕ} {σ : Equiv.Perm (Fin k)}
    {P Q : Finset GridPoint} (hb : 0 < b) (havoid : ¬ gridContains σ P)
    (hQ : ∀ q ∈ Q, q.1 < m) (hwide : ∀ q ∈ Q, k ≤ (xResidues b P q).card) :
    Q.card ≤ (k - 1) * 2 ^ b * m := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (f := fun q : GridPoint => (q.1, xResidues b P q))
    (t := (Finset.range m) ×ˢ (Finset.range b).powerset)
    (fun q hq => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hQ q hq),
      Finset.mem_powerset.mpr (xResidues_subset hb P q)⟩)
    (k - 1) fun ⟨a, S⟩ _ => wide_block_fiber_bound havoid hwide a S
  simpa [Finset.card_powerset, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

private theorem xResidues_swap (b : ℕ) (P : Finset GridPoint) (q : GridPoint) :
    xResidues b (P.image Prod.swap) q.swap = yResidues b P q := by
  ext x
  simp only [xResidues, yResidues, Finset.mem_image, block, Finset.mem_filter]
  constructor
  · rintro ⟨r, ⟨⟨p, hp, rfl⟩, he⟩, hx⟩
    exact ⟨p, ⟨hp, Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)⟩, hx⟩
  · rintro ⟨p, ⟨hp, he⟩, hx⟩
    refine ⟨p.swap, ⟨⟨p, hp, rfl⟩, ?_⟩, hx⟩
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)

private theorem tall_block_bound {k b m : ℕ} {σ : Equiv.Perm (Fin k)}
    {P Q : Finset GridPoint} (hb : 0 < b) (havoid : ¬ gridContains σ P)
    (hQ : ∀ q ∈ Q, q.2 < m) (htall : ∀ q ∈ Q, k ≤ (yResidues b P q).card) :
    Q.card ≤ (k - 1) * 2 ^ b * m := by
  rw [← Finset.card_image_of_injective Q (Prod.swap_injective)]
  apply wide_block_bound (σ := σ.symm) hb (fun h => havoid (gridContains_of_swap h))
  · rintro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact hQ r hr
  · rintro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    rw [xResidues_swap]
    exact htall r hr

private theorem grid_block_bound {k b m : ℕ} {σ : Equiv.Perm (Fin k)} {P : Finset GridPoint}
    (hb : 0 < b) (havoid : ¬ gridContains σ P)
    (hP : ∀ p ∈ P, p.1 < b * m ∧ p.2 < b * m) :
    P.card ≤ (k - 1) ^ 2 * (P.image (blockIndex b)).card +
      (2 * b ^ 2 * (k - 1) * 2 ^ b) * m := by
  classical
  let Q := P.image (blockIndex b)
  let W := Q.filter fun q => k ≤ (xResidues b P q).card
  let T := Q.filter fun q => ¬ k ≤ (xResidues b P q).card ∧ k ≤ (yResidues b P q).card
  let L := Q.filter fun q => ¬ k ≤ (xResidues b P q).card ∧ ¬ k ≤ (yResidues b P q).card
  have hQ (q : GridPoint) (hq : q ∈ Q) : q.1 < m ∧ q.2 < m := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using (hP p hp).1),
      (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using (hP p hp).2)⟩
  have hW := wide_block_bound hb havoid (Q := W)
    (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have hT := tall_block_bound hb havoid (Q := T)
    (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).2)
    (fun q hq => (Finset.mem_filter.mp hq).2.2)
  have hWL : ∀ q ∈ W ∪ T, (block b P q).card ≤ b ^ 2 := by
    intro q _
    exact (card_block_le ..).trans (by
      simpa [pow_two] using Nat.mul_le_mul
        (Finset.card_le_card (xResidues_subset hb P q))
        (Finset.card_le_card (yResidues_subset hb P q)))
  have hL : ∀ q ∈ L, (block b P q).card ≤ (k - 1) ^ 2 := by
    intro q hq
    obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hq).2
    exact (card_block_le ..).trans (by
      simpa [pow_two] using Nat.mul_le_mul (by omega : (xResidues b P q).card ≤ k - 1)
        (by omega : (yResidues b P q).card ≤ k - 1))
  have hpart : W ∪ T ∪ L = Q := by
    ext q
    simp only [W, T, L, Finset.mem_union, Finset.mem_filter]
    tauto
  have hd : Disjoint (W ∪ T) L := by
    rw [Finset.disjoint_left]
    intro q h₁ h₂
    simp only [W, T, L, Finset.mem_union, Finset.mem_filter] at h₁ h₂
    tauto
  have hsum : P.card = ∑ q ∈ Q, (block b P q).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem (blockIndex b) hp)
  rw [← hpart, Finset.sum_union hd] at hsum
  have hbad : (∑ q ∈ W ∪ T, (block b P q).card) ≤ (2 * b ^ 2 * (k - 1) * 2 ^ b) * m := by
    calc
      _ ≤ (W ∪ T).card * b ^ 2 := by
        simpa using Finset.sum_le_sum hWL
      _ ≤ _ := by
        have hc := (Finset.card_union_le W T).trans (Nat.add_le_add hW hT)
        convert Nat.mul_le_mul_right (b ^ 2) hc using 1
        ring
  have hgood : (∑ q ∈ L, (block b P q).card) ≤ (k - 1) ^ 2 * Q.card := by
    calc
      _ ≤ (k - 1) ^ 2 * L.card := by
        simpa [Nat.mul_comm] using Finset.sum_le_sum hL
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset ..))
  change P.card ≤ (k - 1) ^ 2 * Q.card + _
  omega

private theorem grid_linear_bound {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ m (P : Finset GridPoint),
      (∀ p ∈ P, p.1 < m ∧ p.2 < m) → ¬ gridContains σ P → P.card ≤ C * m := by
  let b := (k - 1) ^ 2 + 2
  let E := 2 * b ^ 2 * (k - 1) * 2 ^ b
  let C := (E + b) * b
  have hb : 0 < b := by dsimp [b]; omega
  have hC : 0 < C := Nat.mul_pos (by omega) hb
  have hpow (j : ℕ) (P : Finset GridPoint)
      (hP : ∀ p ∈ P, p.1 < b ^ j ∧ p.2 < b ^ j) (havoid : ¬ gridContains σ P) :
      P.card ≤ (E + b) * b ^ j := by
    induction j generalizing P with
    | zero =>
      have hs : P ⊆ (Finset.range 1) ×ˢ (Finset.range 1) := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by simpa using (hP p hp).1),
          Finset.mem_range.mpr (by simpa using (hP p hp).2)⟩
      simp only [pow_zero, Nat.mul_one]
      have hc := Finset.card_le_card hs
      simp at hc
      omega
    | succ j ih =>
      have hsmall : ∀ q ∈ P.image (blockIndex b), q.1 < b ^ j ∧ q.2 < b ^ j := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        exact ⟨(Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using (hP p hp).1),
          (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using (hP p hp).2)⟩
      have havoid' : ¬ gridContains σ (P.image (blockIndex b)) := fun h =>
        havoid (gridContains_of_image (fun _ _ => Nat.div_le_div_right)
          (fun _ _ => Nat.div_le_div_right) h)
      have hrec := ih _ hsmall havoid'
      have hP' : ∀ p ∈ P, p.1 < b * b ^ j ∧ p.2 < b * b ^ j := by
        simpa [pow_succ, Nat.mul_comm] using hP
      calc
        _ ≤ (k - 1) ^ 2 * (P.image (blockIndex b)).card + E * b ^ j :=
          grid_block_bound hb havoid hP'
        _ ≤ (k - 1) ^ 2 * ((E + b) * b ^ j) + E * b ^ j :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hrec) _
        _ ≤ (E + b) * b ^ (j + 1) := by
          have hfactor : (E + b) * b = (k - 1) ^ 2 * (E + b) + 2 * (E + b) := by
            change (E + b) * ((k - 1) ^ 2 + 2) = _
            rw [Nat.mul_add, Nat.mul_comm (E + b) ((k - 1) ^ 2), Nat.mul_comm (E + b) 2]
          calc
            _ = ((k - 1) ^ 2 * (E + b) + E) * b ^ j := by
              simp only [Nat.add_mul, Nat.mul_assoc]
            _ ≤ ((k - 1) ^ 2 * (E + b) + 2 * (E + b)) * b ^ j :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_left (by omega) _)
            _ = _ := by rw [← hfactor, Nat.mul_assoc, ← pow_succ']
  have hlarge (m : ℕ) : m + 1 ≤ b ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have htwo : 2 ≤ b := by dsimp [b]; omega
      exact (by omega : m + 1 + 1 ≤ b ^ m * 2).trans (Nat.mul_le_mul_left _ htwo)
  refine ⟨C, hC, fun m P hP havoid => ?_⟩
  by_cases hm : m = 0
  · have hnil : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := (hP p hp).1
      omega
    simp [hnil]
  · have hpowExists : ∃ j, m ≤ b ^ j := ⟨m, (Nat.le_succ _).trans (hlarge m)⟩
    let j := Nat.find hpowExists
    have hj : m ≤ b ^ j := Nat.find_spec hpowExists
    have hmul : b ^ j ≤ b * m := by
      cases h : j with
      | zero =>
        simp only [pow_zero]
        exact Nat.succ_le_of_lt (Nat.mul_pos hb (Nat.pos_of_ne_zero hm))
      | succ j' =>
        rw [pow_succ, Nat.mul_comm (b ^ j') b]
        apply Nat.mul_le_mul_left
        exact Nat.le_of_lt (lt_of_not_ge (Nat.find_min hpowExists (by omega : j' < j)))
    exact (hpow j P (fun p hp => ⟨(hP p hp).1.trans_le hj, (hP p hp).2.trans_le hj⟩)
      havoid).trans (by simpa [C, Nat.mul_assoc] using Nat.mul_le_mul_left (E + b) hmul)

private def Between (p r q : GridPoint) : Prop :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧
    min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2

private def Satisfied (A : Finset GridPoint) (p q : GridPoint) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ ∃ r ∈ A, r ≠ p ∧ r ≠ q ∧ Between p r q

private theorem satisfied_symm {A : Finset GridPoint} {p q : GridPoint}
    (h : Satisfied A p q) : Satisfied A q p := by
  rcases h with h | h | ⟨r, hr, hp, hq, h⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr ⟨r, hr, hq, hp, by simpa [Between, min_comm, max_comm] using h⟩)

private theorem satisfied_mono {A B : Finset GridPoint} {p q : GridPoint}
    (hAB : A ⊆ B) (h : Satisfied A p q) : Satisfied B p q := by
  rcases h with h | h | ⟨r, hr, hp, hq, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨r, hAB hr, hp, hq, h⟩)

private theorem satisfied_of_between {A : Finset GridPoint} {p r q : GridPoint}
    (hr : r ∈ A) (hb : Between p r q) (h₁ : Satisfied A p r) (h₂ : Satisfied A r q) :
    Satisfied A p q := by
  by_cases hp : r = p
  · rwa [hp] at h₂
  by_cases hq : r = q
  · rwa [hq] at h₁
  exact Or.inr (Or.inr ⟨r, hr, hp, hq, hb⟩)

private structure Box where
  lo : GridPoint
  hi : GridPoint
  xle : lo.1 ≤ hi.1
  yle : lo.2 ≤ hi.2
  deriving DecidableEq

private def Box.covers (R : Box) (p : GridPoint) : Prop :=
  R.lo.1 ≤ p.1 ∧ p.1 ≤ R.hi.1 ∧ R.lo.2 ≤ p.2 ∧ p.2 ≤ R.hi.2

private def Box.overlaps (R S : Box) : Prop :=
  (R.lo.1 ≤ S.hi.1 ∧ S.lo.1 ≤ R.hi.1) ∨ (R.lo.2 ≤ S.hi.2 ∧ S.lo.2 ≤ R.hi.2)

private theorem Box.overlaps_self (R : Box) : R.overlaps R := Or.inl ⟨R.xle, R.xle⟩

private theorem Box.overlaps_symm {R S : Box} (h : R.overlaps S) : S.overlaps R :=
  h.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩)

private def Box.hull (R S : Box) : Box where
  lo := (min R.lo.1 S.lo.1, min R.lo.2 S.lo.2)
  hi := (max R.hi.1 S.hi.1, max R.hi.2 S.hi.2)
  xle := (min_le_left ..).trans (R.xle.trans (le_max_left ..))
  yle := (min_le_left ..).trans (R.yle.trans (le_max_left ..))

private theorem Box.hull_comm (R S : Box) : R.hull S = S.hull R := by
  cases R
  cases S
  simp [Box.hull, min_comm, max_comm]

private theorem Box.covers_hull_left {R S : Box} {p : GridPoint} (h : R.covers p) :
    (R.hull S).covers p := by
  dsimp [Box.covers, Box.hull] at *
  omega

private theorem Box.covers_hull_right {R S : Box} {p : GridPoint} (h : S.covers p) :
    (R.hull S).covers p := by
  rw [Box.hull_comm]
  exact Box.covers_hull_left h

private theorem Box.overlaps_hull_left (R S : Box) : (R.hull S).overlaps R := by
  unfold Box.overlaps Box.hull
  left
  have := R.xle
  dsimp
  omega

private theorem Box.overlaps_hull_right (R S : Box) : (R.hull S).overlaps S := by
  rw [Box.hull_comm]
  exact Box.overlaps_hull_left S R

private noncomputable def boxGrid (R : Box) (U V : Finset ℕ) : Finset GridPoint := by
  classical
  exact (U ×ˢ V).filter R.covers

private theorem mem_boxGrid {R : Box} {U V : Finset ℕ} {p : GridPoint} :
    p ∈ boxGrid R U V ↔ R.covers p ∧ p.1 ∈ U ∧ p.2 ∈ V := by
  unfold boxGrid
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

private theorem boxGrid_mono {R : Box} {U V U' V' : Finset ℕ}
    (hU : U ⊆ U') (hV : V ⊆ V') : boxGrid R U V ⊆ boxGrid R U' V' :=
  fun _ hp => let ⟨hr, hx, hy⟩ := mem_boxGrid.mp hp; mem_boxGrid.mpr ⟨hr, hU hx, hV hy⟩

private def clamp (l u a : ℕ) : ℕ := max l (min u a)

private theorem clamp_between {l u a b : ℕ} (h₁ : l ≤ b) (h₂ : b ≤ u) :
    min a b ≤ clamp l u a ∧ clamp l u a ≤ max a b := by
  unfold clamp
  omega

private theorem clamp_mem {l u a : ℕ} {U : Finset ℕ} (hl : l ∈ U) (hu : u ∈ U) (ha : a ∈ U) :
    clamp l u a ∈ U := by
  unfold clamp
  rcases le_total l (min u a) with h | h
  · rw [max_eq_right h]
    rcases le_total u a with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rwa [max_eq_left h]

private theorem clamp_mem_of_outside {l u a : ℕ} {U : Finset ℕ} (hl : l ∈ U) (hu : u ∈ U)
    (hlu : l ≤ u) (ha : a < l ∨ u < a) : clamp l u a ∈ U := by
  rcases ha with ha | ha
  · rwa [clamp, min_eq_right (ha.le.trans hlu), max_eq_left ha.le]
  · rwa [clamp, min_eq_left ha.le, max_eq_right hlu]

private theorem satisfied_boxGrid {A : Finset GridPoint} {R : Box} {U V : Finset ℕ}
    (hA : boxGrid R U V ⊆ A) {p q : GridPoint}
    (hp : p ∈ boxGrid R U V) (hq : q ∈ boxGrid R U V) : Satisfied A p q := by
  let r : GridPoint := (p.1, q.2)
  obtain ⟨hpR, hpU, _⟩ := mem_boxGrid.mp hp
  obtain ⟨hqR, _, hqV⟩ := mem_boxGrid.mp hq
  have hr : r ∈ boxGrid R U V := mem_boxGrid.mpr
    ⟨⟨hpR.1, hpR.2.1, hqR.2.2.1, hqR.2.2.2⟩, hpU, hqV⟩
  exact satisfied_of_between (hA hr) (by dsimp [Between, r]; omega)
    (Or.inl rfl) (Or.inr (Or.inl rfl))

-- Project a grid point onto a box. If the boxes overlap, one coordinate
-- of the projection can already be reached within the first box.
private theorem satisfied_from_grid {A B : Finset GridPoint} {R S : Box} {U V : Finset ℕ}
    (hR : boxGrid R U V ⊆ A) (hS : boxGrid S U V ⊆ B) (hBA : B ⊆ A)
    (hSu : S.lo.1 ∈ U ∧ S.hi.1 ∈ U) (hSv : S.lo.2 ∈ V ∧ S.hi.2 ∈ V)
    (hRS : R.overlaps S) {p q : GridPoint} (hp : p ∈ boxGrid R U V) (hq : S.covers q)
    (h : ∀ r ∈ B, Satisfied A r q) : Satisfied A p q := by
  let c : GridPoint := (clamp S.lo.1 S.hi.1 p.1, clamp S.lo.2 S.hi.2 p.2)
  obtain ⟨hpR, hpU, hpV⟩ := mem_boxGrid.mp hp
  have hcU := clamp_mem hSu.1 hSu.2 hpU
  have hcV := clamp_mem hSv.1 hSv.2 hpV
  have hcS : S.covers c := by
    have hx := S.xle
    have hy := S.yle
    dsimp [Box.covers, c, clamp]
    omega
  have hc := hS (mem_boxGrid.mpr ⟨hcS, hcU, hcV⟩)
  have hbetween : Between p c q :=
    let ⟨hx₁, hx₂⟩ := clamp_between (a := p.1) hq.1 hq.2.1
    let ⟨hy₁, hy₂⟩ := clamp_between (a := p.2) hq.2.2.1 hq.2.2.2
    ⟨hx₁, hx₂, hy₁, hy₂⟩
  refine satisfied_of_between (hBA hc) hbetween ?_ (h c hc)
  rcases hRS with hx | hy
  · let r : GridPoint := (c.1, p.2)
    have hrR : R.covers r := by
      dsimp [Box.covers] at hpR ⊢
      dsimp [r, c, clamp]
      omega
    exact satisfied_of_between (hR (mem_boxGrid.mpr ⟨hrR, hcU, hpV⟩))
      (by dsimp [Between, r]; omega) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  · let r : GridPoint := (p.1, c.2)
    have hrR : R.covers r := by
      dsimp [Box.covers] at hpR ⊢
      dsimp [r, c, clamp]
      omega
    exact satisfied_of_between (hR (mem_boxGrid.mpr ⟨hrR, hpU, hcV⟩))
      (by dsimp [Between, r]; omega) (Or.inl rfl) (Or.inr (Or.inl rfl))

-- In disjoint projections the corner of the first box facing the other
-- point lies between the two points.
private theorem boxGrid_corner {R S : Box} {U V : Finset ℕ} {p q : GridPoint}
    (hRu : R.lo.1 ∈ U ∧ R.hi.1 ∈ U) (hRv : R.lo.2 ∈ V ∧ R.hi.2 ∈ V)
    (hp : R.covers p) (hq : S.covers q) (hd : ¬ R.overlaps S) :
    ∃ c ∈ boxGrid R U V, Between p c q := by
  let c : GridPoint := (clamp R.lo.1 R.hi.1 q.1, clamp R.lo.2 R.hi.2 q.2)
  have hx := R.xle
  have hy := R.yle
  unfold Box.overlaps at hd
  dsimp [Box.covers] at hp hq
  have hc : R.covers c := by dsimp [Box.covers, c, clamp]; omega
  refine ⟨c, mem_boxGrid.mpr ⟨hc, ?_, ?_⟩, ?_⟩
  · exact clamp_mem_of_outside hRu.1 hRu.2 hx (by omega)
  · exact clamp_mem_of_outside hRv.1 hRv.2 hy (by omega)
  · have ⟨hx₁, hx₂⟩ := clamp_between (a := q.1) hp.1 hp.2.1
    have ⟨hy₁, hy₂⟩ := clamp_between (a := q.2) hp.2.2.1 hp.2.2.2
    simpa [Between, c, min_comm, max_comm] using And.intro hx₁ (And.intro hx₂ (And.intro hy₁ hy₂))

private structure Region where
  box : Box
  points : Finset GridPoint
  deriving DecidableEq

private def regionXs (F : Finset Region) : Finset ℕ :=
  F.biUnion fun R => {R.box.lo.1, R.box.hi.1}

private def regionYs (F : Finset Region) : Finset ℕ :=
  F.biUnion fun R => {R.box.lo.2, R.box.hi.2}

private def regionPoints (F : Finset Region) : Finset GridPoint := F.biUnion Region.points

private structure ValidRegions (P : Finset GridPoint) (F : Finset Region) : Prop where
  orig : P ⊆ regionPoints F
  hasInput : ∀ R ∈ F, ∃ p ∈ P, R.box.covers p
  bounds : ∀ R ∈ F, ∀ p ∈ R.points, R.box.covers p
  grid : ∀ R ∈ F, boxGrid R.box (regionXs F) (regionYs F) ⊆ R.points
  sat : ∀ R ∈ F, ∀ S ∈ F, R.box.overlaps S.box →
    ∀ p ∈ R.points, ∀ q ∈ S.points, Satisfied (regionPoints F) p q

private theorem mem_regionPoints {F : Finset Region} {p : GridPoint} :
    p ∈ regionPoints F ↔ ∃ R ∈ F, p ∈ R.points := Finset.mem_biUnion

private theorem points_subset_regionPoints {F : Finset Region} {R : Region} (hR : R ∈ F) :
    R.points ⊆ regionPoints F := fun _ hp => mem_regionPoints.mpr ⟨R, hR, hp⟩

private theorem regionXs_mem {F : Finset Region} {R : Region} (hR : R ∈ F) :
    R.box.lo.1 ∈ regionXs F ∧ R.box.hi.1 ∈ regionXs F :=
  ⟨Finset.mem_biUnion.mpr ⟨R, hR, by simp⟩, Finset.mem_biUnion.mpr ⟨R, hR, by simp⟩⟩

private theorem regionYs_mem {F : Finset Region} {R : Region} (hR : R ∈ F) :
    R.box.lo.2 ∈ regionYs F ∧ R.box.hi.2 ∈ regionYs F :=
  ⟨Finset.mem_biUnion.mpr ⟨R, hR, by simp⟩, Finset.mem_biUnion.mpr ⟨R, hR, by simp⟩⟩

private noncomputable def joinedRegion (F : Finset Region) (L R : Region) : Region :=
  ⟨L.box.hull R.box, L.points ∪ R.points ∪ boxGrid (L.box.hull R.box) (regionXs F) (regionYs F)⟩

private noncomputable def joinRegions (F : Finset Region) (L R : Region) : Finset Region :=
  Insert.insert (joinedRegion F L R) ((F.erase L).erase R)

private theorem old_mem_of_mem_joinRegions {F : Finset Region} {L R S : Region}
    (hS : S ∈ joinRegions F L R) (h : S ≠ joinedRegion F L R) : S ∈ F :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp ((Finset.mem_insert.mp hS).resolve_left h)).2).2

private theorem joined_grid_subset {F : Finset Region} {L R : Region} :
    boxGrid (L.box.hull R.box) (regionXs F) (regionYs F) ⊆
      regionPoints (joinRegions F L R) :=
  fun _ hp => mem_regionPoints.mpr ⟨joinedRegion F L R, Finset.mem_insert_self ..,
    Finset.mem_union_right _ hp⟩

private theorem regionPoints_join {F : Finset Region} {L R : Region}
    (hL : L ∈ F) (hR : R ∈ F) :
    regionPoints (joinRegions F L R) =
      regionPoints F ∪ boxGrid (L.box.hull R.box) (regionXs F) (regionYs F) := by
  ext p
  simp only [Finset.mem_union]
  constructor
  · intro hp
    obtain ⟨S, hS, hp⟩ := mem_regionPoints.mp hp
    by_cases he : S = joinedRegion F L R
    · subst S
      rcases Finset.mem_union.mp hp with ht | ht
      · exact Or.inl ((Finset.mem_union.mp ht).elim (fun hp => points_subset_regionPoints hL hp)
          (fun hp => points_subset_regionPoints hR hp))
      · exact Or.inr ht
    · exact Or.inl (points_subset_regionPoints (old_mem_of_mem_joinRegions hS he) hp)
  · rintro (hp | hp)
    · obtain ⟨S, hS, hp⟩ := mem_regionPoints.mp hp
      apply mem_regionPoints.mpr
      by_cases hl : S = L
      · subst S
        exact ⟨joinedRegion F L R, Finset.mem_insert_self ..,
          Finset.mem_union_left _ (Finset.mem_union_left _ hp)⟩
      · by_cases hr : S = R
        · subst S
          exact ⟨joinedRegion F L R, Finset.mem_insert_self ..,
            Finset.mem_union_left _ (Finset.mem_union_right _ hp)⟩
        · refine ⟨S, ?_, hp⟩
          change S ∈ Insert.insert (joinedRegion F L R) ((F.erase L).erase R)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hr,
            Finset.mem_erase.mpr ⟨hl, hS⟩⟩)
    · exact joined_grid_subset hp

private theorem joined_side_subsets {F : Finset Region} {L R : Region}
    (hL : L ∈ F) (hR : R ∈ F) :
    regionXs (joinRegions F L R) ⊆ regionXs F ∧
      regionYs (joinRegions F L R) ⊆ regionYs F := by
  have minmax_mem {U : Finset ℕ} {a b c d : ℕ} (ha : a ∈ U) (hb : b ∈ U)
      (hc : c ∈ U) (hd : d ∈ U) :
      ∀ x ∈ ({min a b, max c d} : Finset ℕ), x ∈ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases le_total a b with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    · obtain rfl := Finset.mem_singleton.mp hx
      rcases le_total c d with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
  constructor
  · intro x hx
    obtain ⟨S, hS, hs⟩ := Finset.mem_biUnion.mp hx
    by_cases he : S = joinedRegion F L R
    · subst S
      exact minmax_mem (regionXs_mem hL).1 (regionXs_mem hR).1
        (regionXs_mem hL).2 (regionXs_mem hR).2 x hs
    · exact Finset.mem_biUnion.mpr ⟨S, old_mem_of_mem_joinRegions hS he, hs⟩
  · intro y hy
    obtain ⟨S, hS, hs⟩ := Finset.mem_biUnion.mp hy
    by_cases he : S = joinedRegion F L R
    · subst S
      exact minmax_mem (regionYs_mem hL).1 (regionYs_mem hR).1
        (regionYs_mem hL).2 (regionYs_mem hR).2 y hs
    · exact Finset.mem_biUnion.mpr ⟨S, old_mem_of_mem_joinRegions hS he, hs⟩

private theorem valid_join {P : Finset GridPoint} {F : Finset Region} {L R : Region}
    (h : ValidRegions P F)
    (hL : L ∈ F) (hR : R ∈ F) : ValidRegions P (joinRegions F L R) := by
  have hsub : regionPoints F ⊆ regionPoints (joinRegions F L R) :=
    fun _ hp => (regionPoints_join hL hR).symm ▸ Finset.mem_union_left _ hp
  have hA {p q : GridPoint} (hs : Satisfied (regionPoints F) p q) :
      Satisfied (regionPoints (joinRegions F L R)) p q := satisfied_mono hsub hs
  have hside := joined_side_subsets hL hR
  refine ⟨h.orig.trans hsub, ?_, ?_, ?_, ?_⟩
  · intro S hS
    by_cases he : S = joinedRegion F L R
    · subst S
      obtain ⟨p, hp, hb⟩ := h.hasInput L hL
      exact ⟨p, hp, Box.covers_hull_left hb⟩
    · exact h.hasInput S (old_mem_of_mem_joinRegions hS he)
  · intro S hS p hp
    by_cases he : S = joinedRegion F L R
    · subst S
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_union.mp hp).elim (fun hp => Box.covers_hull_left (h.bounds L hL p hp))
          (fun hp => Box.covers_hull_right (h.bounds R hR p hp))
      · exact (mem_boxGrid.mp hp).1
    · exact h.bounds S (old_mem_of_mem_joinRegions hS he) p hp
  · intro S hS p hp
    have hp' := boxGrid_mono hside.1 hside.2 hp
    by_cases he : S = joinedRegion F L R
    · subst S
      exact Finset.mem_union_right _ hp'
    · exact h.grid S (old_mem_of_mem_joinRegions hS he) hp'
  · have fromGrid (S : Region) (hS : S ∈ F) (hRS : (L.box.hull R.box).overlaps S.box)
        (p q : GridPoint) (hp : p ∈ boxGrid (L.box.hull R.box) (regionXs F) (regionYs F))
        (hq : q ∈ S.points) : Satisfied (regionPoints (joinRegions F L R)) p q :=
      satisfied_from_grid joined_grid_subset (h.grid S hS)
        ((points_subset_regionPoints hS).trans hsub) (regionXs_mem hS) (regionYs_mem hS)
        hRS hp (h.bounds S hS q hq)
        (fun r hr => hA (h.sat S hS S hS (S.box.overlaps_self) r hr q hq))
    have child (B S : Region) (hB : B ∈ F) (hS : S ∈ F)
        (hBhull : ∀ {p}, B.box.covers p → (L.box.hull R.box).covers p)
        (hRS : (L.box.hull R.box).overlaps S.box)
        (p q : GridPoint) (hp : p ∈ B.points) (hq : q ∈ S.points) :
        Satisfied (regionPoints (joinRegions F L R)) p q := by
      by_cases hBS : B.box.overlaps S.box
      · exact hA (h.sat B hB S hS hBS p hp q hq)
      · obtain ⟨c, hc, hbetween⟩ := boxGrid_corner (regionXs_mem hB) (regionYs_mem hB)
          (h.bounds B hB p hp) (h.bounds S hS q hq) hBS
        have hc' := mem_boxGrid.mp hc
        have hcGrid : c ∈ boxGrid (L.box.hull R.box) (regionXs F) (regionYs F) :=
          mem_boxGrid.mpr ⟨hBhull hc'.1, hc'.2⟩
        exact satisfied_of_between (joined_grid_subset hcGrid) hbetween
          (hA (h.sat B hB B hB B.box.overlaps_self p hp c (h.grid B hB hc)))
          (fromGrid S hS hRS c q hcGrid hq)
    have joined_left (S : Region) (hS : S ∈ F) (hRS : (L.box.hull R.box).overlaps S.box)
        (p q : GridPoint) (hp : p ∈ (joinedRegion F L R).points) (hq : q ∈ S.points) :
        Satisfied (regionPoints (joinRegions F L R)) p q := by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_union.mp hp).elim
          (fun hp => child L S hL hS Box.covers_hull_left hRS p q hp hq)
          (fun hp => child R S hR hS Box.covers_hull_right hRS p q hp hq)
      · exact fromGrid S hS hRS p q hp hq
    intro B hB S hS hBS p hp q hq
    by_cases hB' : B = joinedRegion F L R
    · subst B
      by_cases hS' : S = joinedRegion F L R
      · subst S
        rcases Finset.mem_union.mp hq with hq | hq
        · exact (Finset.mem_union.mp hq).elim
            (fun hq => joined_left L hL (Box.overlaps_hull_left ..) p q hp hq)
            (fun hq => joined_left R hR (Box.overlaps_hull_right ..) p q hp hq)
        · rcases Finset.mem_union.mp hp with hp | hp
          · exact satisfied_symm ((Finset.mem_union.mp hp).elim
              (fun hp => fromGrid L hL (Box.overlaps_hull_left ..) q p hq hp)
              (fun hp => fromGrid R hR (Box.overlaps_hull_right ..) q p hq hp))
          · exact satisfied_boxGrid joined_grid_subset hp hq
      · exact joined_left S (old_mem_of_mem_joinRegions hS hS') hBS p q hp hq
    · have hBold := old_mem_of_mem_joinRegions hB hB'
      by_cases hS' : S = joinedRegion F L R
      · subst S
        exact satisfied_symm (joined_left B hBold (Box.overlaps_symm hBS) q p hq hp)
      · exact hA (h.sat B hBold S (old_mem_of_mem_joinRegions hS hS') hBS p hp q hq)

private structure Bands (F : Finset Region) (lo hi : Region → ℕ)
    (label : ℕ → ℕ) (width capacity : ℕ) : Prop where
  mono : Monotone label
  const : ∀ R ∈ F, label (lo R) = label (hi R)
  lt_width : ∀ R ∈ F, label (lo R) < width
  card_le : ∀ i, (F.filter fun R => label (lo R) = i).card ≤ capacity

private theorem Bands.label_eq {F : Finset Region} {lo hi : Region → ℕ}
    {label : ℕ → ℕ} {w B : ℕ} (h : Bands F lo hi label w B) {R : Region} (hR : R ∈ F)
    {x : ℕ} (hl : lo R ≤ x) (hu : x ≤ hi R) : label x = label (lo R) :=
  le_antisymm ((h.mono hu).trans_eq (h.const R hR).symm) (h.mono hl)

private theorem Bands.join {F : Finset Region} {L R : Region} {lo hi : Region → ℕ}
    {label : ℕ → ℕ} {w B : ℕ} (h : Bands F lo hi label w B) (hL : L ∈ F) (hR : R ∈ F)
    (hsame : label (lo L) = label (lo R))
    (hlo : lo (joinedRegion F L R) = min (lo L) (lo R))
    (hhi : hi (joinedRegion F L R) = max (hi L) (hi R)) :
    Bands (joinRegions F L R) lo hi label w B := by
  let J := joinedRegion F L R
  have hjlo : label (lo J) = label (lo L) := by
    rw [hlo]
    rcases le_total (lo L) (lo R) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, hsame]
  have hjhi : label (hi J) = label (lo L) := by
    rw [hhi]
    rcases le_total (hi L) (hi R) with hle | hle
    · rw [max_eq_right hle, ← h.const R hR, hsame]
    · rw [max_eq_left hle, ← h.const L hL]
  refine ⟨h.mono, ?_, ?_, ?_⟩
  · intro S hS
    by_cases he : S = J
    · rw [he, hjlo, hjhi]
    · exact h.const S (old_mem_of_mem_joinRegions hS he)
  · intro S hS
    by_cases he : S = J
    · rw [he, hjlo]
      exact h.lt_width L hL
    · exact h.lt_width S (old_mem_of_mem_joinRegions hS he)
  · intro i
    apply le_trans ?_ (h.card_le i)
    apply Finset.card_le_card_of_injOn (fun S : Region => if S = J then L else S)
    · intro S hS
      obtain ⟨hSF, hSi⟩ := Finset.mem_filter.mp hS
      by_cases he : S = J
      · exact Finset.mem_filter.mpr ⟨by simp [he, hL], by simpa [he, hjlo] using hSi⟩
      · simp only [he, ite_false]
        exact Finset.mem_filter.mpr ⟨old_mem_of_mem_joinRegions hSF he, hSi⟩
    · intro S hS T hT hEq
      have hnot (S : Region) (hS : S ∈ (joinRegions F L R).filter (fun S => label (lo S) = i))
          (hne : S ≠ J) : S ≠ L := by
        have hs := (Finset.mem_insert.mp (Finset.mem_filter.mp hS).1).resolve_left hne
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      by_cases hs : S = J <;> by_cases ht : T = J
      · exact hs.trans ht.symm
      · exact ((hnot T hT ht) (by simpa [hs, ht] using hEq.symm)).elim
      · exact ((hnot S hS hs) (by simpa [hs, ht] using hEq)).elim
      · simpa [hs, ht] using hEq

private theorem join_card_lt {F : Finset Region} {L R : Region}
    (hL : L ∈ F) (hR : R ∈ F) (hne : L ≠ R) : (joinRegions F L R).card < F.card := by
  have hRL : R ∈ F.erase L := Finset.mem_erase.mpr ⟨hne.symm, hR⟩
  have hcard := Finset.card_insert_le (joinedRegion F L R) ((F.erase L).erase R)
  rw [Finset.card_erase_of_mem hRL, Finset.card_erase_of_mem hL] at hcard
  have := Finset.card_pos.mpr ⟨R, hRL⟩
  rw [Finset.card_erase_of_mem hL] at this
  change (joinRegions F L R).card ≤ _ at hcard
  omega

private theorem join_grid_card {F : Finset Region} {L R : Region} {f g : ℕ → ℕ}
    {w h B : ℕ} (hx : Bands F (·.box.lo.1) (·.box.hi.1) f w B)
    (hy : Bands F (·.box.lo.2) (·.box.hi.2) g h B) (hL : L ∈ F) (hR : R ∈ F)
    (hxEq : f L.box.lo.1 = f R.box.lo.1) (hyEq : g L.box.lo.2 = g R.box.lo.2) :
    (boxGrid (L.box.hull R.box) (regionXs F) (regionYs F)).card ≤ (2 * B) ^ 2 := by
  let J := L.box.hull R.box
  let Fx := F.filter fun R => f R.box.lo.1 = f L.box.lo.1
  let Fy := F.filter fun R => g R.box.lo.2 = g L.box.lo.2
  have hjx : ∀ p, J.covers p → f p.1 = f L.box.lo.1 := by
    intro p hp
    have hj := hx.join hL hR hxEq rfl rfl
    have he : f J.lo.1 = f L.box.lo.1 := by
      change f (min L.box.lo.1 R.box.lo.1) = _
      rcases le_total L.box.lo.1 R.box.lo.1 with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle, hxEq]
    have hmem : joinedRegion F L R ∈ joinRegions F L R := Finset.mem_insert_self ..
    exact (hj.label_eq (x := p.1) hmem hp.1 hp.2.1).trans he
  have hjy : ∀ p, J.covers p → g p.2 = g L.box.lo.2 := by
    intro p hp
    have hj := hy.join hL hR hyEq rfl rfl
    have he : g J.lo.2 = g L.box.lo.2 := by
      change g (min L.box.lo.2 R.box.lo.2) = _
      rcases le_total L.box.lo.2 R.box.lo.2 with hle | hle
      · rw [min_eq_left hle]
      · rw [min_eq_right hle, hyEq]
    have hmem : joinedRegion F L R ∈ joinRegions F L R := Finset.mem_insert_self ..
    exact (hj.label_eq (x := p.2) hmem hp.2.2.1 hp.2.2.2).trans he
  have hsub : boxGrid J (regionXs F) (regionYs F) ⊆ regionXs Fx ×ˢ regionYs Fy := by
    intro p hp
    obtain ⟨hJ, hU, hV⟩ := mem_boxGrid.mp hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · obtain ⟨S, hSF, hxS⟩ := Finset.mem_biUnion.mp hU
      have he : f S.box.lo.1 = f p.1 := by
        rcases Finset.mem_insert.mp hxS with he | he
        · rw [he]
        · rw [Finset.mem_singleton.mp he, hx.const S hSF]
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, he.trans (hjx p hJ)⟩, hxS⟩
    · obtain ⟨S, hSF, hyS⟩ := Finset.mem_biUnion.mp hV
      have he : g S.box.lo.2 = g p.2 := by
        rcases Finset.mem_insert.mp hyS with he | he
        · rw [he]
        · rw [Finset.mem_singleton.mp he, hy.const S hSF]
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, he.trans (hjy p hJ)⟩, hyS⟩
  have card_sides (S : Finset Region) (lo hi : Region → ℕ) :
      (S.biUnion fun R => {lo R, hi R}).card ≤ S.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ 2 fun R _ =>
      (Finset.card_insert_le (lo R) {hi R}).trans (by simp)
  have hUx := (card_sides Fx (·.box.lo.1) (·.box.hi.1)).trans
    (Nat.mul_le_mul_right 2 (hx.card_le (f L.box.lo.1)))
  have hVy := (card_sides Fy (·.box.lo.2) (·.box.hi.2)).trans
    (Nat.mul_le_mul_right 2 (hy.card_le (g L.box.lo.2)))
  exact (Finset.card_le_card hsub).trans (by
    rw [Finset.card_product, pow_two, Nat.mul_comm 2 B]
    exact Nat.mul_le_mul hUx hVy)

-- Pair consecutive bands in the longer axis. The extremal bound on occupied
-- cells forces one of the pairs to have load at most three times the grid constant.
private theorem exists_small_pair {F : Finset Region} {u : Region → ℕ} {w C : ℕ}
    (hw : 2 ≤ w) (hc : F.card ≤ C * w) :
    ∃ i, 2 * i + 1 < w ∧ (F.filter fun R => u R / 2 = i).card ≤ 3 * C := by
  classical
  by_contra hn
  let Q := F.filter fun R => u R / 2 < w / 2
  have hf (i : ℕ) (hi : i ∈ Finset.range (w / 2)) :
      3 * C + 1 ≤ (Q.filter fun R => u R / 2 = i).card := by
    have hi' := Finset.mem_range.mp hi
    have he : (Q.filter fun R => u R / 2 = i) = F.filter (fun R => u R / 2 = i) := by
      ext R
      simp only [Q, Finset.mem_filter]
      exact ⟨fun ⟨⟨hR, _⟩, he⟩ => ⟨hR, he⟩,
        fun ⟨hR, he⟩ => ⟨⟨hR, he.symm ▸ hi'⟩, he⟩⟩
    rw [he]
    exact Nat.succ_le_of_lt (lt_of_not_ge fun h => hn ⟨i, by omega, h⟩)
  have hlow := Finset.mul_card_image_le_card_of_maps_to
    (f := fun R : Region => u R / 2) (s := Q) (t := Finset.range (w / 2))
    (fun R hR => Finset.mem_range.mpr (Finset.mem_filter.mp hR).2) (3 * C + 1) hf
  have hhigh : Q.card ≤ C * w := (Finset.card_le_card (Finset.filter_subset _ F)).trans hc
  have hm := Nat.mul_le_mul_left C (show w ≤ 3 * (w / 2) by omega)
  simp only [Finset.card_range, Nat.add_mul, Nat.one_mul] at hlow
  rw [← Nat.mul_assoc, Nat.mul_comm C 3] at hm
  exact (by omega : False)

private def contractBand (i x : ℕ) : ℕ := if x ≤ 2 * i then x else x - 1

private theorem Bands.contract {F : Finset Region} {lo hi : Region → ℕ}
    {label : ℕ → ℕ} {w B i : ℕ} (h : Bands F lo hi label w B) (hw : 2 * i + 1 < w)
    (hsmall : (F.filter fun R => label (lo R) / 2 = i).card ≤ B) :
    Bands F lo hi (contractBand i ∘ label) (w - 1) B := by
  refine ⟨?_, fun R hR => congrArg (contractBand i) (h.const R hR), ?_, ?_⟩
  · intro a b hab
    have hm := h.mono hab
    dsimp [Function.comp_def, contractBand]
    split_ifs <;> omega
  · intro R hR
    have hbound := h.lt_width R hR
    dsimp [Function.comp_def, contractBand]
    split_ifs <;> omega
  · intro j
    by_cases hj : j = 2 * i
    · apply le_trans ?_ hsmall
      apply Finset.card_le_card
      intro R hR
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
      have he := (Finset.mem_filter.mp hR).2
      dsimp [Function.comp_def, contractBand] at he
      split_ifs at he <;> omega
    · apply le_trans ?_ (h.card_le (if j < 2 * i then j else j + 1))
      apply Finset.card_le_card
      intro R hR
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, ?_⟩
      have he := (Finset.mem_filter.mp hR).2
      dsimp [Function.comp_def, contractBand] at he
      split_ifs at he ⊢ <;> omega

private theorem exists_satisfied_completion_aux {k C : ℕ} {σ : Equiv.Perm (Fin k)}
    {P : Finset GridPoint} (havoid : ¬ gridContains σ P)
    (hlinear : ∀ m (U : Finset GridPoint), (∀ p ∈ U, p.1 < m ∧ p.2 < m) →
      ¬ gridContains σ U → U.card ≤ C * m)
    (F : Finset Region) (hF : ValidRegions P F) (w h : ℕ) (f g : ℕ → ℕ)
    (hx : Bands F (·.box.lo.1) (·.box.hi.1) f w (3 * C))
    (hy : Bands F (·.box.lo.2) (·.box.hi.2) g h (3 * C)) :
    ∃ A : Finset GridPoint, regionPoints F ⊆ A ∧ (∀ p ∈ A, ∀ q ∈ A, Satisfied A p q) ∧
      A.card ≤ (regionPoints F).card + (2 * (3 * C)) ^ 2 * F.card := by
  classical
  by_cases hbase : F.card ≤ 1
  · refine ⟨regionPoints F, fun _ h => h, ?_, Nat.le_add_right _ _⟩
    intro p hp q hq
    obtain ⟨R, hR, hp⟩ := mem_regionPoints.mp hp
    obtain ⟨S, hS, hq⟩ := mem_regionPoints.mp hq
    have he := Finset.card_le_one.mp hbase R hR S hS
    subst S
    exact hF.sat R hR R hR R.box.overlaps_self p hp q hq
  let pos (R : Region) : GridPoint := (f R.box.lo.1, g R.box.lo.2)
  by_cases hd : ∀ L ∈ F, ∀ R ∈ F, pos L = pos R → L = R
  · let U := F.image pos
    have hu : U ⊆ P.image (axesMap f g) := by
      intro p hp
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hq, hqR⟩ := hF.hasInput R hR
      exact Finset.mem_image.mpr ⟨q, hq, Prod.ext (hx.label_eq hR hqR.1 hqR.2.1)
        (hy.label_eq hR hqR.2.2.1 hqR.2.2.2)⟩
    have huv : ¬ gridContains σ U := fun ⟨x, y, hxs, hys, hmem⟩ =>
      havoid (gridContains_of_image hx.mono hy.mono ⟨x, y, hxs, hys, fun i => hu (hmem i)⟩)
    have hwithin : ∀ p ∈ U, p.1 < w ∧ p.2 < h := by
      intro p hp
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hx.lt_width R hR, hy.lt_width R hR⟩
    have heq : U.card = F.card := Finset.card_image_of_injOn hd
    have hwh : 2 ≤ max w h := by
      by_contra hwh
      apply hbase
      have hc := Finset.card_le_one.mpr fun p hp q hq => Prod.ext
        (by have hp' := (hwithin p hp).1; have hq' := (hwithin q hq).1; omega)
        (by have hp' := (hwithin p hp).2; have hq' := (hwithin q hq).2; omega)
      rwa [heq] at hc
    have hcard : F.card ≤ C * max w h := heq ▸ hlinear (max w h) U
      (fun p hp => ⟨(hwithin p hp).1.trans_le (le_max_left ..),
        (hwithin p hp).2.trans_le (le_max_right ..)⟩) huv
    rcases le_total h w with hw | hw
    · rw [max_eq_left hw] at hwh hcard
      obtain ⟨i, hi, hsmall⟩ := exists_small_pair (u := fun R => f R.box.lo.1) hwh hcard
      exact exists_satisfied_completion_aux havoid hlinear F hF (w - 1) h _ g
        (hx.contract hi hsmall) hy
    · rw [max_eq_right hw] at hwh hcard
      obtain ⟨i, hi, hsmall⟩ := exists_small_pair (u := fun R => g R.box.lo.2) hwh hcard
      exact exists_satisfied_completion_aux havoid hlinear F hF w (h - 1) f _ hx
        (hy.contract hi hsmall)
  · push Not at hd
    obtain ⟨L, hL, R, hR, hEq, hne⟩ := hd
    have hxEq := congrArg Prod.fst hEq
    have hyEq := congrArg Prod.snd hEq
    have hlt := join_card_lt hL hR hne
    have hnew := join_grid_card hx hy hL hR hxEq hyEq
    obtain ⟨A, hA, hsat, hcost⟩ := exists_satisfied_completion_aux havoid hlinear
      (joinRegions F L R) (valid_join hF hL hR) w h f g
      (hx.join hL hR hxEq rfl rfl) (hy.join hL hR hyEq rfl rfl)
    refine ⟨A, ?_, hsat, hcost.trans ?_⟩
    · rw [regionPoints_join hL hR] at hA
      exact (Finset.subset_union_left).trans hA
    · rw [regionPoints_join hL hR]
      have hadd := Finset.card_union_le (regionPoints F)
        (boxGrid (L.box.hull R.box) (regionXs F) (regionYs F))
      have hmul := Nat.mul_le_mul_left ((2 * (3 * C)) ^ 2)
        (show (joinRegions F L R).card + 1 ≤ F.card by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
termination_by F.card + w + h
decreasing_by all_goals simp_wf; omega

private def pointRegion (p : GridPoint) : Region :=
  ⟨⟨p, p, le_rfl, le_rfl⟩, {p}⟩

private theorem valid_pointRegions (P : Finset GridPoint) :
    ValidRegions P (P.image pointRegion) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact mem_regionPoints.mpr ⟨pointRegion p, Finset.mem_image_of_mem _ hp, by simp [pointRegion]⟩
  · intro R hR
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨p, hp, le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro R hR q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hR
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · intro R hR q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hR
    have hq' := (mem_boxGrid.mp hq).1
    change p.1 ≤ q.1 ∧ q.1 ≤ p.1 ∧ p.2 ≤ q.2 ∧ q.2 ≤ p.2 at hq'
    exact Finset.mem_singleton.mpr (Prod.ext (by omega) (by omega))
  · intro R hR S hS h p hp q hq
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hS
    obtain rfl : p = r := Finset.mem_singleton.mp hp
    obtain rfl : q = s := Finset.mem_singleton.mp hq
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (le_antisymm h₁ h₂)
    · exact Or.inr (Or.inl (le_antisymm h₁ h₂))

private theorem pointRegions_bands {P : Finset GridPoint} {w C : ℕ} {axis : GridPoint → ℕ}
    (hinj : ∀ p ∈ P, ∀ q ∈ P, axis p = axis q → p = q)
    (hbound : ∀ p ∈ P, axis p < w) (hC : 0 < C) :
    Bands (P.image pointRegion) (fun R => axis R.box.lo) (fun R => axis R.box.hi) id w (3 * C) := by
  refine ⟨fun _ _ h => h, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hR
    rfl
  · intro R hR
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hR
    exact hbound p hp
  · intro i
    apply le_trans ?_ (show 1 ≤ 3 * C by omega)
    rw [Finset.card_le_one]
    intro R hR S hS
    obtain ⟨⟨p, hp, rfl⟩, he₁⟩ := And.intro
      (Finset.mem_image.mp (Finset.mem_filter.mp hR).1) (Finset.mem_filter.mp hR).2
    obtain ⟨⟨q, hq, rfl⟩, he₂⟩ := And.intro
      (Finset.mem_image.mp (Finset.mem_filter.mp hS).1) (Finset.mem_filter.mp hS).2
    exact congrArg pointRegion (hinj p hp q hq (he₁.trans he₂.symm))

private theorem exists_satisfied_completion {k C w h : ℕ} {σ : Equiv.Perm (Fin k)}
    {P : Finset GridPoint} (havoid : ¬ gridContains σ P) (hC : 0 < C)
    (hlinear : ∀ m (U : Finset GridPoint), (∀ p ∈ U, p.1 < m ∧ p.2 < m) →
      ¬ gridContains σ U → U.card ≤ C * m)
    (hwithin : ∀ p ∈ P, p.1 < w ∧ p.2 < h)
    (hx : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q)
    (hy : ∀ p ∈ P, ∀ q ∈ P, p.2 = q.2 → p = q) :
    ∃ A : Finset GridPoint, P ⊆ A ∧ (∀ p ∈ A, p.1 < w ∧ p.2 < h) ∧
      (∀ p ∈ A, ∀ q ∈ A, Satisfied A p q) ∧ A.card ≤ (1 + (6 * C) ^ 2) * P.card := by
  let F := P.image pointRegion
  obtain ⟨A, hA, hsat, hcost⟩ := exists_satisfied_completion_aux havoid hlinear F
    (valid_pointRegions P) w h id id
    (pointRegions_bands hx (fun p hp => (hwithin p hp).1) hC)
    (pointRegions_bands hy (fun p hp => (hwithin p hp).2) hC)
  have hP : regionPoints F = P := by
    ext p
    rw [mem_regionPoints]
    constructor
    · rintro ⟨R, hR, hp⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hR
      exact (Finset.mem_singleton.mp hp).symm ▸ hq
    · intro hp
      exact ⟨pointRegion p, Finset.mem_image_of_mem pointRegion hp, Finset.mem_singleton_self p⟩
  let A' := A.filter fun p => p.1 < w ∧ p.2 < h
  refine ⟨A', fun p hp => Finset.mem_filter.mpr ⟨hA (hP.symm ▸ hp), hwithin p hp⟩,
    fun p hp => (Finset.mem_filter.mp hp).2, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨hpA, hpq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqA, hqq⟩ := Finset.mem_filter.mp hq
    rcases hsat p hpA q hqA with hs | hs | ⟨r, hr, hrp, hrq, hb⟩
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨r, Finset.mem_filter.mpr ⟨hr, by unfold Between at hb; omega⟩,
        hrp, hrq, hb⟩)
  · apply (Finset.card_le_card (Finset.filter_subset _ A)).trans (hcost.trans ?_)
    rw [hP, Nat.add_mul, Nat.one_mul]
    have hcard : F.card ≤ P.card := Finset.card_image_le
    have hm : (2 * (3 * C)) ^ 2 = (6 * C) ^ 2 := by ring
    rw [hm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard) _

private def requestPoints {n : ℕ} (X : List (Fin n)) : Finset GridPoint :=
  Finset.univ.image fun i : Fin X.length => (i.val, (X.get i).val)

private theorem mem_requestPoints {n : ℕ} {X : List (Fin n)} {p : GridPoint} :
    p ∈ requestPoints X ↔ ∃ i : Fin X.length, p = (i.val, (X.get i).val) := by
  simp [requestPoints, Finset.mem_image, eq_comm]

private theorem card_requestPoints {n : ℕ} (X : List (Fin n)) :
    (requestPoints X).card = X.length := by
  rw [requestPoints, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j h
  exact Fin.ext (congrArg Prod.fst h)

private theorem exists_pattern_equiv {k : ℕ} {π : List ℕ} (hπ : π.Perm (List.range' 1 k)) :
    ∃ σ : Equiv.Perm (Fin k), ∀ (i : Fin k), π.getD i 0 = (σ i).val + 1 := by
  classical
  have hlen : π.length = k := hπ.length_eq.trans (by simp)
  have hnd := hπ.nodup_iff.mpr (List.nodup_range' 1)
  have hmem (i : Fin k) : 1 ≤ π.getD i 0 ∧ π.getD i 0 ≤ k := by
    have hi : i.val < π.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    have h := List.mem_range'_1.mp (hπ.mem_iff.mp (List.getElem_mem hi))
    omega
  let f (i : Fin k) : Fin k := ⟨π.getD i 0 - 1, by have := hmem i; omega⟩
  have hinj : Function.Injective f := by
    intro i j h
    have he := congrArg Fin.val h
    change π.getD i 0 - 1 = π.getD j 0 - 1 at he
    have hi := hmem i
    have hj := hmem j
    have hget : π.getD i 0 = π.getD j 0 := by omega
    have hil : i.val < π.length := by rw [hlen]; exact i.isLt
    have hjl : j.val < π.length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl] at hget
    exact Fin.ext (hnd.getElem_inj_iff.mp hget)
  refine ⟨Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩, fun i => ?_⟩
  change π.getD i 0 = π.getD i 0 - 1 + 1
  have := hmem i
  omega

private theorem sequence_contains_of_grid {k n : ℕ} {π : List ℕ} {X : List (Fin n)}
    {σ : Equiv.Perm (Fin k)} (hlen : π.length = k) (hσ : ∀ i : Fin k, π.getD i 0 = (σ i).val + 1)
    (h : gridContains σ (requestPoints X)) :
    MetaMathlibExt.ContainsPatternSeq (X.map fun x => x.val + 1) π := by
  obtain ⟨x, y, hx, hy, hm⟩ := h
  let Y := X.map fun x => x.val + 1
  let W := List.ofFn (fun i : Fin k => y (σ i) + 1)
  classical
  choose j hj using fun i => mem_requestPoints.mp (hm i)
  have hjx (i : Fin k) : (j i).val = x i := (congrArg Prod.fst (hj i)).symm
  have hjy (i : Fin k) : (X.get (j i)).val = y (σ i) := (congrArg Prod.snd (hj i)).symm
  refine ⟨W, List.mem_sublists.mpr ?_, ?_⟩
  · have hlenW : W.length = k := by simp [W]
    let f (i : Fin W.length) : Fin Y.length :=
      Fin.cast (by simp [Y]) (j (Fin.cast hlenW i))
    have hf : StrictMono f := by
      intro i i' hlt
      change (j (Fin.cast hlenW i)).val < (j (Fin.cast hlenW i')).val
      rw [hjx, hjx]
      exact hx hlt
    apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    refine ⟨OrderEmbedding.ofStrictMono f hf, fun i => ?_⟩
    have hi : i.val < k := hlenW ▸ i.isLt
    have hcast : (⟨i.val, hi⟩ : Fin k) = Fin.cast hlenW i := Fin.ext rfl
    have he := (congrArg (fun a => y (σ a)) hcast).trans (hjy (Fin.cast hlenW i)).symm
    simpa [W, Y, f, List.get_eq_getElem] using congrArg (fun a : ℕ => a + 1) he
  · refine ⟨by simp [W, hlen], ?_⟩
    intro i hi j' hj'
    have hik : i < k := hlen ▸ hi
    have hjk : j' < k := hlen ▸ hj'
    rw [hσ ⟨i, hik⟩, hσ ⟨j', hjk⟩]
    rw [List.getD_eq_getElem _ _ (by simpa [W] using hik),
      List.getD_eq_getElem _ _ (by simpa [W] using hjk)]
    simp only [W, List.getElem_ofFn, Nat.add_lt_add_iff_right]
    exact hy.lt_iff_lt

private theorem walk_first {n : ℕ} {s t : Cursor n} {ops : List Primitive} {v : List (Fin n)}
    (h : Walk ops s t v) : s.key ∈ v := by
  cases h <;> exact List.mem_cons_self ..

private theorem walk_append {n : ℕ} {s u t : Cursor n} {a b : List Primitive}
    {v w : List (Fin n)} (ha : Walk a s u v) (hb : Walk b u t w) :
    ∃ z, Walk (a ++ b) s t z ∧ v ⊆ z ∧ w ⊆ z := by
  induction ha with
  | nil => exact ⟨w, hb, fun _ h => (List.mem_singleton.mp h).symm ▸ walk_first hb, fun _ h => h⟩
  | cons hs _ ih =>
    obtain ⟨z, hz, hvz, hwz⟩ := ih hb
    exact ⟨_, .cons hs hz, fun _ h => (List.mem_cons.mp h).elim
      (fun he => List.mem_cons.mpr (Or.inl he)) (fun hm => List.mem_cons_of_mem _ (hvz hm)),
      fun _ hm => List.mem_cons_of_mem _ (hwz hm)⟩

private theorem step_reverse {n : ℕ} {s t : Cursor n} {op : Primitive} (h : Step op s t) :
    ∃ ops v, Walk ops t s v ∧ ops.length ≤ 3 := by
  cases h
  · exact ⟨_, _, .cons .parentOfLeft (.nil _), by decide⟩
  · exact ⟨_, _, .cons .parentOfRight (.nil _), by decide⟩
  · exact ⟨_, _, .cons .left (.nil _), by decide⟩
  · exact ⟨_, _, .cons .right (.nil _), by decide⟩
  · exact ⟨_, _, .cons .right (.cons .rotateRightChild (.cons .left (.nil _))), by decide⟩
  · exact ⟨_, _, .cons .left (.cons .rotateLeftChild (.cons .right (.nil _))), by decide⟩

private theorem walk_reverse {n : ℕ} {s t : Cursor n} {ops : List Primitive} {v : List (Fin n)}
    (h : Walk ops s t v) : ∃ ops' v', Walk ops' t s v' ∧ ops'.length ≤ 3 * ops.length := by
  induction h with
  | nil => exact ⟨[], _, .nil _, by simp⟩
  | cons hs _ ih =>
    obtain ⟨a, va, ha, hlenA⟩ := ih
    obtain ⟨b, vb, hb, hlenB⟩ := step_reverse hs
    obtain ⟨w, hw, _, _⟩ := walk_append ha hb
    refine ⟨a ++ b, w, hw, ?_⟩
    simp only [List.length_append, List.length_cons]
    omega

private def Heap {n : ℕ} {α : Type*} [LT α] (rank : Fin n → α) : BinaryTree (Fin n) → Prop
  | .nil => True
  | .node k l r => Heap rank l ∧ Heap rank r ∧
      All (fun x => rank k < rank x) l ∧ All (fun x => rank k < rank x) r

private theorem heap_transfer {n : ℕ} {α β : Type*} [LT α] [LT β]
    {f : Fin n → α} {g : Fin n → β} {t : BinaryTree (Fin n)} (h : Heap f t)
    (he : ∀ k ∈ t, ∀ x ∈ t, f k < f x → g k < g x) : Heap g t := by
  induction t with
  | nil => trivial
  | node k l r ihl ihr =>
    have hk := he k (mem_node.mpr (Or.inr (Or.inl rfl)))
    exact ⟨ihl h.1 (fun k hk x hx => he k (mem_node.mpr (Or.inl hk)) x (mem_node.mpr (Or.inl hx))),
      ihr h.2.1 (fun k hk x hx =>
        he k (mem_node.mpr (Or.inr (Or.inr hk))) x (mem_node.mpr (Or.inr (Or.inr hx)))),
      all_iff_forall_mem.mpr (fun x hx =>
        hk x (mem_node.mpr (Or.inl hx)) (all_iff_forall_mem.mp h.2.2.1 x hx)),
      all_iff_forall_mem.mpr (fun x hx =>
        hk x (mem_node.mpr (Or.inr (Or.inr hx))) (all_iff_forall_mem.mp h.2.2.2 x hx))⟩

private theorem root_lt_rank {n : ℕ} {α : Type*} [LT α] {rank : Fin n → α}
    {k x : Fin n} {l r : BinaryTree (Fin n)} (h : Heap rank (.node k l r))
    (hx : x ∈ BinaryTree.node k l r) (hne : x ≠ k) : rank k < rank x := by
  rcases (mem_node.mp hx) with hl | he | hr
  · exact all_iff_forall_mem.mp h.2.2.1 x hl
  · exact (hne he).elim
  · exact all_iff_forall_mem.mp h.2.2.2 x hr

private theorem mem_left_of_mem_lt {n : ℕ} {x k : Fin n} {l r : BinaryTree (Fin n)}
    (h : Ordered (.node k l r)) (hx : x ∈ BinaryTree.node k l r) (hlt : x < k) : x ∈ l := by
  rcases (mem_node.mp hx) with hl | rfl | hr
  · exact hl
  · exact (lt_irrefl _ hlt).elim
  · exact (hlt.not_gt (all_iff_forall_mem.mp h.2.2.2 x hr)).elim

private theorem mem_right_of_lt_mem {n : ℕ} {x k : Fin n} {l r : BinaryTree (Fin n)}
    (h : Ordered (.node k l r)) (hx : x ∈ BinaryTree.node k l r) (hlt : k < x) : x ∈ r := by
  rcases (mem_node.mp hx) with hl | rfl | hr
  · exact (hlt.not_gt (all_iff_forall_mem.mp h.2.2.1 x hl)).elim
  · exact (lt_irrefl _ hlt).elim
  · exact hr

private theorem heap_tree_unique {n : ℕ} {α : Type*} [LinearOrder α] (rank : Fin n → α)
    {t u : BinaryTree (Fin n)} (ht : Ordered t) (hu : Ordered u)
    (hft : Heap rank t) (hfu : Heap rank u) (hm : ∀ x, x ∈ t ↔ x ∈ u) : t = u := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | node k l r => exact (mem_nil.mp ((hm k).mpr (mem_node.mpr (Or.inr (Or.inl rfl))))).elim
  | node k l r ihl ihr =>
    cases u with
    | nil => exact (mem_nil.mp ((hm k).mp (mem_node.mpr (Or.inr (Or.inl rfl))))).elim
    | node p a b =>
      have hk : k ∈ BinaryTree.node p a b := (hm k).mp (mem_node.mpr (Or.inr (Or.inl rfl)))
      have hp : p ∈ BinaryTree.node k l r := (hm p).mpr (mem_node.mpr (Or.inr (Or.inl rfl)))
      have he : k = p := by
        by_contra hne
        exact (root_lt_rank hft hp (Ne.symm hne)).not_gt (root_lt_rank hfu hk hne)
      subst p
      congr 1
      · apply ihl ht.1 hu.1 hft.1 hfu.1
        intro x
        exact ⟨fun hx => mem_left_of_mem_lt hu ((hm x).mp (mem_node.mpr (Or.inl hx)))
          (all_iff_forall_mem.mp ht.2.2.1 x hx),
          fun hx => mem_left_of_mem_lt ht ((hm x).mpr (mem_node.mpr (Or.inl hx)))
            (all_iff_forall_mem.mp hu.2.2.1 x hx)⟩
      · apply ihr ht.2.1 hu.2.1 hft.2.1 hfu.2.1
        intro x
        exact ⟨fun hx => mem_right_of_lt_mem hu ((hm x).mp (mem_node.mpr (Or.inr (Or.inr hx))))
          (all_iff_forall_mem.mp ht.2.2.2 x hx),
          fun hx => mem_right_of_lt_mem ht ((hm x).mpr (mem_node.mpr (Or.inr (Or.inr hx))))
            (all_iff_forall_mem.mp hu.2.2.2 x hx)⟩

private theorem exists_heap_tree {n : ℕ} {α : Type*} [LinearOrder α] (rank : Fin n → α)
    (hinj : Function.Injective rank) (S : Finset (Fin n)) :
    ∃ t : BinaryTree (Fin n), Ordered t ∧ Heap rank t ∧ ∀ x, x ∈ t ↔ x ∈ S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image S rank hn
      let L := S.filter (· < k)
      let R := S.filter (k < ·)
      have hL : L ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun he => by
        have hd : k ∈ L := he.symm ▸ hk
        exact lt_irrefl k (Finset.mem_filter.mp hd).2⟩
      have hR : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset .., fun he => by
        have hd : k ∈ R := he.symm ▸ hk
        exact lt_irrefl k (Finset.mem_filter.mp hd).2⟩
      obtain ⟨l, hol, hfl, hml⟩ := ih L hL
      obtain ⟨r, hor, hfr, hmr⟩ := ih R hR
      have hleft x (hx : x ∈ l) := Finset.mem_filter.mp ((hml x).mp hx)
      have hright x (hx : x ∈ r) := Finset.mem_filter.mp ((hmr x).mp hx)
      have hless x (hx : x ∈ S) (hne : x ≠ k) : rank k < rank x :=
        lt_of_le_of_ne (hkmin x hx) (fun he => hne (hinj he.symm))
      refine ⟨.node k l r, ⟨hol, hor, all_iff_forall_mem.mpr fun x hx => (hleft x hx).2,
        all_iff_forall_mem.mpr fun x hx => (hright x hx).2⟩, ⟨hfl, hfr, ?_, ?_⟩, ?_⟩
      · exact all_iff_forall_mem.mpr fun x hx => hless x (hleft x hx).1 (hleft x hx).2.ne
      · exact all_iff_forall_mem.mpr fun x hx => hless x (hright x hx).1 (hright x hx).2.ne'
      · intro x
        rw [mem_node, hml, hmr, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
          · exact hx
          · exact hk
          · exact hx
        · intro hx
          rcases lt_trichotomy x k with hl | he | hr
          · exact Or.inl ⟨hx, hl⟩
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr ⟨hx, hr⟩)
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨.nil, trivial, trivial, by simp [he]⟩

private inductive Pruned (n : ℕ) where
  | hole (tree : BinaryTree (Fin n))
  | node (key : Fin n) (left right : Pruned n)

private def Pruned.erase {n : ℕ} : Pruned n → BinaryTree (Fin n)
  | .hole t => t
  | .node k l r => .node k l.erase r.erase

private def Pruned.keys {n : ℕ} : Pruned n → List (Fin n)
  | .hole _ => []
  | .node k l r => l.keys ++ k :: r.keys

private def Pruned.spineLength {n : ℕ} : Pruned n → ℕ
  | .hole _ => 0
  | .node _ _ r => r.spineLength + 1

private theorem Pruned.spineLength_le {n : ℕ} (s : Pruned n) : s.spineLength ≤ s.keys.length := by
  induction s with
  | hole => rfl
  | node _ _ _ _ ih =>
    simp only [Pruned.spineLength, Pruned.keys, List.length_append, List.length_cons]
    omega

private def Pruned.IsVine {n : ℕ} : Pruned n → Prop
  | .hole _ => True
  | .node _ (.hole _) r => r.IsVine
  | .node _ (.node ..) _ => False

private def Pruned.Good {n : ℕ} {α : Type*} [LT α] (M : Finset (Fin n)) (rank : Fin n → α) :
    Pruned n → Prop
  | .hole t => (∀ x ∈ t, x ∉ M) ∧ Heap rank t
  | .node k l r => k ∈ M ∧ l.Good M rank ∧ r.Good M rank

private theorem Pruned.keys_sublist {n : ℕ} (s : Pruned n) :
    List.Sublist s.keys (inorder s.erase) := by
  induction s with
  | hole => exact List.nil_sublist _
  | node k l r ihl ihr =>
    rw [Pruned.erase, inorder_node, Pruned.keys]
    exact ihl.append (ihr.cons_cons k)

private theorem Pruned.mem_keys_iff {n : ℕ} {α : Type*} [LT α] {M : Finset (Fin n)}
    {rank : Fin n → α} {s : Pruned n} (h : s.Good M rank) (x : Fin n) :
    x ∈ s.keys ↔ x ∈ s.erase ∧ x ∈ M := by
  induction s with
  | hole t =>
    simp only [Pruned.keys, List.not_mem_nil, Pruned.erase, false_iff, not_and]
    exact h.1 x
  | node k l r ihl ihr =>
    change x ∈ l.keys ++ k :: r.keys ↔ x ∈ BinaryTree.node k l.erase r.erase ∧ x ∈ M
    rw [List.mem_append, List.mem_cons, ihl h.2.1, ihr h.2.2, mem_node]
    have hk : k ∈ M := h.1
    constructor
    · rintro (⟨hl, hm⟩ | rfl | ⟨hr, hm⟩)
      · exact ⟨Or.inl hl, hm⟩
      · exact ⟨Or.inr (Or.inl rfl), hk⟩
      · exact ⟨Or.inr (Or.inr hr), hm⟩
    · rintro ⟨(hl | he | hr), hm⟩
      · exact Or.inl ⟨hl, hm⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hr, hm⟩)

private theorem Pruned.keys_length_le {n : ℕ} {α : Type*} [LT α] {M : Finset (Fin n)}
    {rank : Fin n → α} {s : Pruned n} (h : s.Good M rank) (hord : Ordered s.erase) :
    s.keys.length ≤ M.card := by
  have hnd := (inorder_nodup hord).sublist s.keys_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun x hx => ((s.mem_keys_iff h x).mp (List.mem_toFinset.mp hx)).2)

private theorem prune_measure_rotate {n : ℕ} (k j : Fin n) (a b r : Pruned n) :
    2 * (Pruned.node j a (.node k b r)).keys.length -
        (Pruned.node j a (.node k b r)).spineLength <
      2 * (Pruned.node k (.node j a b) r).keys.length -
        (Pruned.node k (.node j a b) r).spineLength := by
  have hs := r.spineLength_le
  simp only [Pruned.keys, Pruned.spineLength, List.length_append, List.length_cons]
  omega

-- A right rotation extends the right spine. Once the left child is a hole,
-- we normalize the right child and return to the root.
private theorem prune_to_vine {n : ℕ} {α : Type*} [LT α] {M : Finset (Fin n)}
    {rank : Fin n → α} (k : Fin n) (l r : Pruned n) (ctx : List (Frame n))
    (h : (Pruned.node k l r).Good M rank) :
    ∃ k' l' r' ops v,
      (Pruned.node k' l' r').Good M rank ∧ (Pruned.node k' l' r').IsVine ∧
      Walk ops ⟨k, l.erase, r.erase, ctx⟩ ⟨k', l'.erase, r'.erase, ctx⟩ v ∧
      ops.length ≤ 2 * (2 * (Pruned.node k l r).keys.length -
        (Pruned.node k l r).spineLength) ∧
      (Pruned.node k l r).keys ⊆ v := by
  cases l with
  | hole t =>
    cases r with
    | hole u =>
      refine ⟨k, .hole t, .hole u, [], _, h, trivial, .nil _, by simp, ?_⟩
      simp [Pruned.keys]
    | node j a b =>
      obtain ⟨j', a', b', ops, v, hg, hv, hw, hlen, hseen⟩ :=
        prune_to_vine j a b (.right k t :: ctx) h.2.2
      have hark : Walk [.parent] ⟨j', a'.erase, b'.erase, .right k t :: ctx⟩
          ⟨k, t, .node j' a'.erase b'.erase, ctx⟩ _ := .cons .parentOfRight (.nil _)
      obtain ⟨z, hz, hvz, _⟩ := walk_append hw hark
      refine ⟨k, .hole t, .node j' a' b', .right :: (ops ++ [.parent]), k :: z,
        ⟨h.1, h.2.1, hg⟩, hv, .cons .right hz, ?_, ?_⟩
      · have hs := (Pruned.node j a b).spineLength_le
        simp only [Pruned.keys, Pruned.spineLength, List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add] at hs hlen ⊢
        omega
      · intro x hx
        change x ∈ k :: (Pruned.node j a b).keys at hx
        exact (List.mem_cons.mp hx).elim (fun he => List.mem_cons.mpr (Or.inl he))
          (fun hm => List.mem_cons_of_mem _ (hvz (hseen hm)))
  | node j a b =>
    obtain ⟨j', a', b', ops, v, hg, hv, hw, hlen, hseen⟩ :=
      prune_to_vine j a (.node k b r) ctx ⟨h.2.1.1, h.2.1.2.1, h.1, h.2.1.2.2, h.2.2⟩
    refine ⟨j', a', b', .left :: .rotate :: ops, k :: j :: v,
      hg, hv, .cons .left (.cons .rotateLeftChild hw), ?_, ?_⟩
    · have hs := r.spineLength_le
      simp only [Pruned.keys, Pruned.spineLength, List.length_append, List.length_cons] at hlen ⊢
      omega
    · intro x hx
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply hseen
      simpa [Pruned.keys, List.append_assoc] using hx
termination_by 2 * (Pruned.node k l r).keys.length - (Pruned.node k l r).spineLength
decreasing_by
  · subst_vars
    have hs := (Pruned.node j a b).spineLength_le
    simp only [Pruned.keys, Pruned.spineLength, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at hs ⊢
    omega
  · subst_vars
    apply prune_measure_rotate

private theorem vine_heap {n : ℕ} {α : Type*} [LT α] {M : Finset (Fin n)}
    {rank : Fin n → α} {s : Pruned n} (h : s.Good M rank) (hv : s.IsVine) (ho : Ordered s.erase)
    (hmarked : ∀ k ∈ M, ∀ x, x ∉ M → rank k < rank x)
    (horder : ∀ k ∈ M, ∀ x ∈ M, k < x → rank k < rank x) :
    Heap rank s.erase := by
  induction s with
  | hole => exact h.2
  | node k l r ihl ihr =>
    cases l with
    | node => exact False.elim hv
    | hole t =>
      refine ⟨h.2.1.2, ihr h.2.2 hv ho.2.1, all_iff_forall_mem.mpr ?_,
        all_iff_forall_mem.mpr ?_⟩
      · exact fun x hx => hmarked k h.1 x (h.2.1.1 x hx)
      · intro x hx
        by_cases hm : x ∈ M
        · exact horder k h.1 x hm (all_iff_forall_mem.mp ho.2.2.2 x hx)
        · exact hmarked k h.1 x hm

private def RootWalk {n : ℕ} (start finish : Tree n) (ops : List Primitive)
    (visits : List (Fin n)) : Prop :=
  ∃ s t : Cursor n, s.parents = [] ∧ t.parents = [] ∧
    s.tree = start.tree ∧ t.tree = finish.tree ∧ Walk ops s t visits

private theorem root_cursor_unique {n : ℕ} {s t : Cursor n} (hs : s.parents = [])
    (ht : t.parents = []) (h : s.tree = t.tree) : s = t := by
  cases s with
  | mk a l r cs =>
    cases t with
    | mk b u v ct =>
      change cs = [] at hs
      change ct = [] at ht
      subst cs ct
      change BinaryTree.node a l r = BinaryTree.node b u v at h
      simp only [BinaryTree.node.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl

private theorem exists_rootWalk_of_pruned {n : ℕ} {α : Type*} [LinearOrder α] {M : Finset (Fin n)}
    {rank : Fin n → α} {start finish : Tree n} {S T : Pruned n} (hne : M.Nonempty)
    (hS : S.erase = start.tree) (hT : T.erase = finish.tree)
    (hGS : S.Good M rank) (hGT : T.Good M rank)
    (hmarked : ∀ k ∈ M, ∀ x, x ∉ M → rank k < rank x)
    (horder : ∀ k ∈ M, ∀ x ∈ M, k < x → rank k < rank x) :
    ∃ ops visits, RootWalk start finish ops visits ∧ ops.length ≤ 16 * M.card ∧
      ∀ k ∈ M, k ∈ visits := by
  obtain ⟨x, hx⟩ := hne
  cases S with
  | hole s =>
    have hxS := start.full x
    rw [← hS] at hxS
    exact (hGS.1 x hxS hx).elim
  | node k l r =>
    cases T with
    | hole s =>
      have hxT := finish.full x
      rw [← hT] at hxT
      exact (hGT.1 x hxT hx).elim
    | node j a b =>
      have hLs := Pruned.keys_length_le hGS (hS.symm ▸ start.ordered)
      have hLt := Pruned.keys_length_le hGT (hT.symm ▸ finish.ordered)
      obtain ⟨k', l', r', os, vs, gs, hs, ws, hrs, hvs⟩ := prune_to_vine k l r [] hGS
      obtain ⟨j', a', b', ot, vt, gt, ht, wt, hrt, _⟩ := prune_to_vine j a b [] hGT
      obtain ⟨s, heS⟩ := ws.preservesTree start hS
      obtain ⟨t, heT⟩ := wt.preservesTree finish hT
      change (Pruned.node k' l' r').erase = s.tree at heS
      change (Pruned.node j' a' b').erase = t.tree at heT
      have hHeapS := vine_heap gs hs (heS.symm ▸ s.ordered) hmarked horder
      have hHeapT := vine_heap gt ht (heT.symm ▸ t.ordered) hmarked horder
      have hEq := heap_tree_unique rank s.ordered t.ordered (heS ▸ hHeapS) (heT ▸ hHeapT)
        (fun x => iff_of_true (s.full x) (t.full x))
      have hc := root_cursor_unique (s := ⟨k', l'.erase, r'.erase, []⟩)
        (t := ⟨j', a'.erase, b'.erase, []⟩) rfl rfl (heS.trans (hEq.trans heT.symm))
      obtain ⟨ob, vb, wb, hb⟩ := walk_reverse wt
      rw [← hc] at wb
      obtain ⟨v, hw, hv, _⟩ := walk_append ws wb
      refine ⟨os ++ ob, v, ⟨⟨k, l.erase, r.erase, []⟩, ⟨j, a.erase, b.erase, []⟩,
        rfl, rfl, hS, hT, hw⟩, ?_, ?_⟩
      · simp only [List.length_append]
        omega
      · intro y hy
        exact hv (hvs ((Pruned.mem_keys_iff hGS y).mpr ⟨hS.symm ▸ start.full y, hy⟩))

private theorem exists_all_pruned {n : ℕ} (t : BinaryTree (Fin n)) :
    ∃ s : Pruned n, s.erase = t ∧ s.Good Finset.univ id := by
  induction t with
  | nil => exact ⟨.hole .nil, rfl, fun x hx => (mem_nil.mp hx).elim, trivial⟩
  | node k l r ihl ihr =>
    obtain ⟨sl, rfl, hl⟩ := ihl
    obtain ⟨sr, rfl, hr⟩ := ihr
    exact ⟨.node k sl sr, rfl, Finset.mem_univ _, hl, hr⟩

private theorem exists_reshape {n : ℕ} (start finish : Tree n) :
    ∃ ops visits, RootWalk start finish ops visits ∧ ops.length ≤ 16 * n := by
  obtain ⟨S, hS, hs⟩ := exists_all_pruned start.tree
  obtain ⟨T, hT, ht⟩ := exists_all_pruned finish.tree
  obtain ⟨ops, v, hw, hcost, _⟩ := exists_rootWalk_of_pruned
    ⟨⟨0, start.positive⟩, Finset.mem_univ _⟩ hS hT hs ht
    (fun _ _ x hx => (hx (Finset.mem_univ x)).elim) (fun _ _ _ _ h => h)
  exact ⟨ops, v, hw, by simpa using hcost⟩

private def KeyBetween (p q x : ℕ) : Prop := min p q ≤ x ∧ x ≤ max p q

private def ConvexKeys {n : ℕ} (s : BinaryTree (Fin n)) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ∀ x : Fin n, KeyBetween p.val q.val x.val → x ∈ s

private theorem exists_pruned_of_heap {n : ℕ} {α β : Type*} [LinearOrder α] [LT β]
    {f : Fin n → α} {rank : Fin n → β} {M : Finset (Fin n)} {s : BinaryTree (Fin n)}
    (ho : Ordered s) (hh : Heap f s) (hc : ConvexKeys s)
    (hstable : ∀ (t : BinaryTree (Fin n)), (∀ x ∈ t, x ∉ M) → Heap f t → Heap rank t)
    (hprefix : ∀ u, u ∉ M → ∀ p ∈ M,
      (∀ x : Fin n, KeyBetween u.val p.val x.val → f u ≤ f x) → False) :
    ∃ T : Pruned n, T.erase = s ∧ T.Good M rank := by
  induction s with
  | nil => exact ⟨.hole .nil, rfl, fun x hx => (mem_nil.mp hx).elim, trivial⟩
  | node k l r ihl ihr =>
    by_cases hk : k ∈ M
    · have hconvL : ConvexKeys l := by
        intro p hp q hq x hx
        have hp' := (all_iff_forall_mem.mp ho.2.2.1 p hp)
        have hq' := (all_iff_forall_mem.mp ho.2.2.1 q hq)
        have hx' := hc p (mem_node.mpr (Or.inl hp)) q (mem_node.mpr (Or.inl hq)) x hx
        apply mem_left_of_mem_lt ho hx'
        exact lt_of_le_of_lt hx.2 (max_lt hp' hq')
      have hconvR : ConvexKeys r := by
        intro p hp q hq x hx
        have hp' := (all_iff_forall_mem.mp ho.2.2.2 p hp)
        have hq' := (all_iff_forall_mem.mp ho.2.2.2 q hq)
        have hx' := hc p (mem_node.mpr (Or.inr (Or.inr hp)))
          q (mem_node.mpr (Or.inr (Or.inr hq))) x hx
        apply mem_right_of_lt_mem ho hx'
        exact lt_of_lt_of_le (lt_min hp' hq') hx.1
      obtain ⟨L, hL, hsL⟩ := ihl ho.1 hh.1 hconvL
      obtain ⟨R, hR, hsR⟩ := ihr ho.2.1 hh.2.1 hconvR
      exact ⟨.node k L R, by simp [Pruned.erase, hL, hR], hk, hsL, hsR⟩
    · have hu : ∀ p ∈ BinaryTree.node k l r, p ∉ M := by
        intro p hp hpm
        apply hprefix k hk p hpm
        intro x hx
        by_cases he : x = k
        · rw [he]
        · exact (root_lt_rank hh
            (hc k (mem_node.mpr (Or.inr (Or.inl rfl))) p hp x hx) he).le
      exact ⟨.hole (.node k l r), rfl, hu, hstable _ hu hh⟩

private def nextTimes (A : Finset GridPoint) (m t x : ℕ) : Finset ℕ :=
  Insert.insert m ((A.filter fun p => p.2 = x ∧ t ≤ p.1).image Prod.fst)

private def previousTimes (A : Finset GridPoint) (m t x : ℕ) : Finset ℕ :=
  Insert.insert m ((A.filter fun p => p.2 = x ∧ p.1 < t).image fun p => m - (p.1 + 1))

private def nextTime (A : Finset GridPoint) (m t x : ℕ) : ℕ :=
  (nextTimes A m t x).min' (Finset.insert_nonempty ..)

private def previousTime (A : Finset GridPoint) (m t x : ℕ) : ℕ :=
  (previousTimes A m t x).min' (Finset.insert_nonempty ..)

private theorem nextTime_le_end (A : Finset GridPoint) (m t x : ℕ) :
    nextTime A m t x ≤ m :=
  Finset.min'_le _ _ (Finset.mem_insert_self ..)

private theorem nextTime_le_of_mem {A : Finset GridPoint} {m t x s : ℕ}
    (ht : t ≤ s) (hp : (s, x) ∈ A) : nextTime A m t x ≤ s :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨(s, x), Finset.mem_filter.mpr ⟨hp, rfl, ht⟩, rfl⟩))

private theorem nextTime_spec {A : Finset GridPoint} {m t x : ℕ} (ht : t ≤ m) :
    t ≤ nextTime A m t x ∧ (nextTime A m t x = m ∨ (nextTime A m t x, x) ∈ A) := by
  rcases Finset.mem_insert.mp (Finset.min'_mem (nextTimes A m t x) _) with he | he
  · change nextTime A m t x = m at he
    exact ⟨by rwa [he], Or.inl he⟩
  · obtain ⟨⟨s, y⟩, hp, he⟩ := Finset.mem_image.mp he
    obtain ⟨hp, hxe, ht⟩ := Finset.mem_filter.mp hp
    change y = x at hxe
    subst y
    change s = nextTime A m t x at he
    subst s
    exact ⟨ht, Or.inr hp⟩

private theorem previousTime_touched {A : Finset GridPoint} {m t x : ℕ} (hx : (t, x) ∈ A) :
    previousTime A m (t + 1) x = m - (t + 1) := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(t, x), Finset.mem_filter.mpr ⟨hx, rfl, Nat.lt_succ_self t⟩, rfl⟩))
  · apply Finset.le_min'
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      have h := (Finset.mem_filter.mp hp).2.2
      omega

private theorem previousTime_untouched {A : Finset GridPoint} {m t x : ℕ} (hx : (t, x) ∉ A) :
    m - t ≤ previousTime A m (t + 1) x := by
  apply Finset.le_min'
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hs
  · omega
  · obtain ⟨⟨j,y⟩, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hp, he, hb⟩ := Finset.mem_filter.mp hp
    change y = x at he
    subst y
    change j < t + 1 at hb
    have hne : j ≠ t := fun he => hx (he ▸ hp)
    omega

private theorem times_untouched {A : Finset GridPoint} {m t x : ℕ} (hx : (t, x) ∉ A) :
    nextTime A m (t + 1) x = nextTime A m t x ∧
      previousTime A m (t + 1) x = previousTime A m t x := by
  have step (j : ℕ) (hj : (j, x) ∈ A) : j ≠ t := fun he => hx (he ▸ hj)
  have hnext : (A.filter fun p => p.2 = x ∧ t + 1 ≤ p.1) =
      A.filter (fun p => p.2 = x ∧ t ≤ p.1) := by
    ext p
    obtain ⟨j, y⟩ := p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, he, ht⟩
      exact ⟨hp, he, by omega⟩
    · rintro ⟨hp, he, ht⟩
      change y = x at he
      subst y
      have := step j hp
      exact ⟨hp, rfl, by omega⟩
  have hprev : (A.filter fun p => p.2 = x ∧ p.1 < t + 1) =
      A.filter (fun p => p.2 = x ∧ p.1 < t) := by
    ext p
    obtain ⟨j, y⟩ := p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, he, ht⟩
      change y = x at he
      subst y
      have := step j hp
      exact ⟨hp, rfl, by omega⟩
    · rintro ⟨hp, he, ht⟩
      exact ⟨hp, he, by omega⟩
  constructor
  · unfold nextTime nextTimes
    simp only [hnext]
  · unfold previousTime previousTimes
    simp only [hprev]

private abbrev SweepRank := ℕ ×ₗ (ℕ ×ₗ ℕ)

private def sweepRank (A : Finset GridPoint) (m t x : ℕ) : SweepRank :=
  toLex (nextTime A m t x, toLex (previousTime A m t x, x))

private theorem sweepRank_injective (A : Finset GridPoint) (m t : ℕ) :
    Function.Injective (sweepRank A m t) := by
  intro x y he
  exact congrArg (fun r : SweepRank => (ofLex (ofLex r).2).2) he

private theorem nextTime_le_of_rank_le {A : Finset GridPoint} {m t x y : ℕ}
    (h : sweepRank A m t x ≤ sweepRank A m t y) :
    nextTime A m t x ≤ nextTime A m t y := by
  rcases Prod.Lex.toLex_le_toLex.mp h with h | h
  · exact h.le
  · exact h.1.le

private theorem rank_lt_of_next_lt {A : Finset GridPoint} {m t x y : ℕ}
    (h : nextTime A m t x < nextTime A m t y) : sweepRank A m t x < sweepRank A m t y :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private theorem rank_after_lt_of_next_le {A : Finset GridPoint} {m t x y : ℕ}
    (ht : t < m) (hx : (t, x) ∈ A) (hy : (t, y) ∉ A)
    (h : nextTime A m (t + 1) x ≤ nextTime A m (t + 1) y) :
    sweepRank A m (t + 1) x < sweepRank A m (t + 1) y := by
  rcases h.lt_or_eq with h | h
  · exact rank_lt_of_next_lt h
  · have hprev := previousTime_untouched (m := m) hy
    have htouched := previousTime_touched (m := m) hx
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h,
      Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega))⟩)

private theorem sweep_before_prefix {A : Finset GridPoint} {m t x y : ℕ}
    (ht : t < m) (hx : (t, x) ∈ A) (hy : (t, y) ∉ A) :
    sweepRank A m t x < sweepRank A m t y := by
  have hx' := nextTime_le_of_mem (m := m) le_rfl hx
  obtain ⟨hy', hs | hs⟩ := nextTime_spec (A := A) (x := y) ht.le
  · exact rank_lt_of_next_lt (by omega)
  · have hne : nextTime A m t y ≠ t := fun h => hy (h ▸ hs)
    exact rank_lt_of_next_lt (by omega)

-- In a rectangle with an empty interior in time, repeatedly narrow the
-- later endpoint towards the earlier one until the earlier key is touched.
private theorem later_touch {A : Finset GridPoint}
    (hsat : ∀ p ∈ A, ∀ q ∈ A, Satisfied A p q)
    {t s p : ℕ} (q : ℕ) (ht : t < s) (hp : (t, p) ∈ A) (hq : (s, q) ∈ A)
    (hgap : ∀ j x, t ≤ j → j < s → KeyBetween p q x → (j, x) ∈ A → (j, x) = (t, p)) :
    (s, p) ∈ A := by
  by_cases he : q = p
  · rwa [← he]
  have h := hsat _ hp _ hq
  rcases h with h | h | ⟨⟨j, x⟩, hr, hrp, hrq, hb⟩
  · exact ((Nat.ne_of_lt ht) h).elim
  · exact (he h.symm).elim
  · dsimp [Between] at hb
    have hkey : KeyBetween p q x := ⟨hb.2.2.1, hb.2.2.2⟩
    have hj : j = s := by
      by_cases hjs : j < s
      · exact (hrp (hgap j x (by omega) hjs hkey hr)).elim
      · omega
    subst j
    apply later_touch hsat x ht hp hr
    intro j y hj hj' hy hm
    apply hgap j y hj hj' _ hm
    unfold KeyBetween at *
    omega
termination_by max p q - min p q
decreasing_by
  have hxne : x ≠ q := fun he => hrq (congrArg (fun y => (s, y)) he)
  unfold KeyBetween at hkey
  omega

-- The time tie is broken in favor of the most recent visit. Therefore no
-- untouched key can be minimum on the interval to a touched key after the row.
private theorem sweep_after_prefix {A : Finset GridPoint} {m t : ℕ}
    (hsat : ∀ p ∈ A, ∀ q ∈ A, Satisfied A p q) (ht : t < m)
    (u p : ℕ) (hu : (t, u) ∉ A) (hp : (t, p) ∈ A)
    (hmin : ∀ x, KeyBetween u p x → sweepRank A m (t + 1) u ≤ sweepRank A m (t + 1) x) :
    False := by
  have hup : u ≠ p := fun h => hu (h.symm ▸ hp)
  by_cases hnear : ∃ x, KeyBetween u p x ∧ x ≠ u ∧ x ≠ p ∧ (t, x) ∈ A
  · obtain ⟨x, hbetween, hxu, hxp, hx⟩ := hnear
    apply sweep_after_prefix hsat ht u x hu hx
    intro y hy
    apply hmin
    unfold KeyBetween at *
    omega
  · let s := nextTime A m (t + 1) u
    obtain ⟨hs, hspec⟩ := nextTime_spec (A := A) (x := u) (Nat.succ_le_of_lt ht)
    have hbest (h : nextTime A m (t + 1) p ≤ s) : False := by
      apply (rank_after_lt_of_next_le ht hp hu h).not_ge
      exact hmin p (by unfold KeyBetween; omega)
    rcases hspec with hsEnd | hsu
    · exact hbest (hsEnd.symm ▸ nextTime_le_end A m (t + 1) p)
    · apply hbest
      apply nextTime_le_of_mem (m := m) hs
      apply later_touch hsat u (Nat.lt_of_succ_le hs) hp hsu
      intro j x htj hjs hbt hx
      have hb : KeyBetween u p x := by simpa [KeyBetween, min_comm, max_comm] using hbt
      have hj : j = t := by
        by_contra hn
        have hnext := nextTime_le_of_mem (m := m) (by omega : t + 1 ≤ j) hx
        have hless := nextTime_le_of_rank_le (hmin x hb)
        exact (Nat.not_lt_of_ge (hless.trans hnext)) hjs
      subst j
      by_cases he : x = p
      · rw [he]
      · exact (hnear ⟨x, hb, fun he' => hu (he' ▸ hx), he, hx⟩).elim
termination_by max u p - min u p
decreasing_by
  unfold KeyBetween at hbetween
  omega

private def rowKeys {n : ℕ} (A : Finset GridPoint) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (t, i.val) ∈ A

private theorem mem_rowKeys {n : ℕ} {A : Finset GridPoint} {t : ℕ} {i : Fin n} :
    i ∈ rowKeys A t ↔ (t, i.val) ∈ A := by
  simp [rowKeys]

private theorem sweep_access {n m t : ℕ} {A : Finset GridPoint} {start finish : Tree n}
    (hsat : ∀ p ∈ A, ∀ q ∈ A, Satisfied A p q) (ht : t < m)
    (hstart : Heap (fun x => sweepRank A m t x.val) start.tree)
    (hfinish : Heap (fun x => sweepRank A m (t + 1) x.val) finish.tree)
    (x : Fin n) (hx : (t, x.val) ∈ A) :
    ∃ ops, Access start x ops finish ∧ ops.length ≤ 16 * (rowKeys (n := n) A t).card := by
  let M : Finset (Fin n) := rowKeys A t
  let f (i : Fin n) := sweepRank A m t i.val
  let g (i : Fin n) := sweepRank A m (t + 1) i.val
  let rank (i : Fin n) : ℕ ×ₗ SweepRank :=
    if i ∈ M then toLex (0, toLex (0, toLex (0, i.val))) else toLex (1, f i)
  have hm : x ∈ M := mem_rowKeys.mpr hx
  have hconst {i : Fin n} (hi : i ∉ M) : g i = f i := by
    obtain ⟨hnext, hprev⟩ := times_untouched (m := m) (fun h => hi (mem_rowKeys.mpr h))
    dsimp [g, f, sweepRank]
    rw [hnext, hprev]
  have hless {i j : Fin n} (hi : i ∉ M) (hj : j ∉ M) (h : f i < f j) :
      rank i < rank j := by
    simp only [rank, hi, hj, ite_false]
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)
  have hs : ∀ (u : BinaryTree (Fin n)), (∀ i ∈ u, i ∉ M) → Heap f u → Heap rank u :=
    fun _ hu hf => heap_transfer hf (fun i hi j hj => hless (hu i hi) (hu j hj))
  have hf : ∀ (u : BinaryTree (Fin n)), (∀ i ∈ u, i ∉ M) → Heap g u → Heap rank u := by
    intro u hu hh
    apply heap_transfer hh
    intro i hi j hj h
    exact hless (hu i hi) (hu j hj) (by rwa [hconst (hu i hi), hconst (hu j hj)] at h)
  obtain ⟨S, hS, hgS⟩ := exists_pruned_of_heap start.ordered hstart
    (fun _ _ _ _ i _ => start.full i) hs (by
      intro u hu p hp hmin
      exact (sweep_before_prefix ht (mem_rowKeys.mp hp) (fun h => hu (mem_rowKeys.mpr h))).not_ge
        (hmin p (by unfold KeyBetween; omega)))
  obtain ⟨T, hT, hgT⟩ := exists_pruned_of_heap finish.ordered hfinish
    (fun _ _ _ _ i _ => finish.full i) hf (by
      intro u hu p hp hmin
      apply sweep_after_prefix hsat ht u.val p.val (fun h => hu (mem_rowKeys.mpr h))
        (mem_rowKeys.mp hp)
      intro i hi
      have hin : i < n := hi.2.trans_lt (max_lt u.isLt p.isLt)
      exact hmin ⟨i, hin⟩ hi)
  obtain ⟨ops, visits, ⟨s, f', hs', _, hstart', hfin, walk⟩, hlen, hv⟩ :=
    exists_rootWalk_of_pruned ⟨x, hm⟩ hS hT hgS hgT
      (by
        intro i hi j hj
        simp only [rank, hi, hj, ite_true, ite_false]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl Nat.zero_lt_one))
      (by
        intro i hi j hj h
        simp only [rank, hi, hj, ite_true]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
            Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h⟩)⟩)⟩))
  exact ⟨ops, ⟨s, f', visits, hs', hstart', walk, hv x hm, hfin⟩, hlen⟩

private theorem exists_sweep_tree {n : ℕ} (hn : 0 < n) (A : Finset GridPoint) (m t : ℕ) :
    ∃ T : Tree n, Heap (fun x => sweepRank A m t x.val) T.tree := by
  obtain ⟨tree, ho, hh, hfull⟩ := exists_heap_tree (fun x : Fin n => sweepRank A m t x.val)
    ((sweepRank_injective A m t).comp Fin.val_injective) Finset.univ
  exact ⟨⟨tree, hn, ho, fun x => (hfull x).mpr (Finset.mem_univ x)⟩, hh⟩

private theorem row_and_suffix_card {n t : ℕ} (A : Finset GridPoint) :
    (rowKeys (n := n) A t).card + (A.filter (fun p => t + 1 ≤ p.1)).card ≤
      (A.filter (fun p => t ≤ p.1)).card := by
  let R := A.filter fun p => p.1 = t
  let U := A.filter fun p => t + 1 ≤ p.1
  have hr : (rowKeys (n := n) A t).card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun x : Fin n => (t, x.val))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨mem_rowKeys.mp hx, rfl⟩
    · intro x _ y _ he
      exact Fin.ext (congrArg Prod.snd he)
  have hdis : Disjoint R U := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    omega
  have hsub : R ∪ U ⊆ A.filter (fun p => t ≤ p.1) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h₁, h₂.ge⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨h₁, Nat.le_of_succ_le h₂⟩
  exact (Nat.add_le_add_right hr U.card).trans
    ((Finset.card_union_of_disjoint hdis).ge.trans (Finset.card_le_card hsub))

private theorem serves_sweep {n m : ℕ} {A : Finset GridPoint}
    (hsat : ∀ p ∈ A, ∀ q ∈ A, Satisfied A p q) (hbound : ∀ p ∈ A, p.1 < m)
    (X : List (Fin n)) (t : ℕ) (start : Tree n)
    (hstart : Heap (fun x => sweepRank A m t x.val) start.tree)
    (hreq : ∀ i : Fin X.length, (t + i.val, (X.get i).val) ∈ A) :
    ∃ plan finish cost, Serves start X plan finish cost ∧
      cost ≤ 17 * (A.filter (fun p => t ≤ p.1)).card := by
  induction X generalizing t start with
  | nil => exact ⟨[], start, 0, ⟨rfl, rfl⟩, Nat.zero_le _⟩
  | cons x X ih =>
    have hx : (t, x.val) ∈ A := by
      simpa using hreq ⟨0, by simp⟩
    obtain ⟨mid, hmid⟩ := exists_sweep_tree start.positive A m (t + 1)
    obtain ⟨ops, ho, hl⟩ := sweep_access (t := t) hsat (hbound _ hx) hstart hmid x hx
    obtain ⟨plan, finish, cost, hp, hc⟩ := ih (t + 1) mid hmid (by
      intro i
      have he := hreq i.succ
      change (t + (i.val + 1), (X.get i).val) ∈ A at he
      have ht : t + (i.val + 1) = t + 1 + i.val := by omega
      rwa [ht] at he)
    refine ⟨ops :: plan, finish, 1 + ops.length + cost, ⟨mid, cost, ho, hp, rfl⟩, ?_⟩
    have hpos : 0 < (rowKeys (n := n) A t).card := Finset.card_pos.mpr ⟨x, mem_rowKeys.mpr hx⟩
    have h₁ : 1 + ops.length ≤ 17 * (rowKeys (n := n) A t).card := by omega
    exact (Nat.add_le_add h₁ hc).trans (by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left 17 (row_and_suffix_card (n := n) (t := t) A))

private theorem serves_after_reshape {n : ℕ} {start s finish : Tree n}
    {X : List (Fin n)} {plan : List (List Primitive)} {cost : ℕ} (hne : X ≠ [])
    (h : Serves s X plan finish cost) :
    ∃ plan' cost', Serves start X plan' finish cost' ∧ cost' ≤ 16 * n + cost := by
  cases X with
  | nil => exact (hne rfl).elim
  | cons x X =>
    cases plan with
    | nil => exact h.elim
    | cons ops plan =>
      obtain ⟨mid, tailCost, ⟨v, w, hits, hv, hvS, hw, hx, hwM⟩, htail, hcost⟩ := h
      obtain ⟨pre, vs, ⟨p, q, hp, hq, hpT, hqS, hwalk⟩, hlen⟩ := exists_reshape start s
      have he := root_cursor_unique hq hv (hqS.trans hvS.symm)
      rw [he] at hwalk
      obtain ⟨visits, hall, _, hsubset⟩ := walk_append hwalk hw
      refine ⟨(pre ++ ops) :: plan, 1 + (pre ++ ops).length + tailCost,
        ⟨mid, tailCost, ⟨p, w, visits, hp, hpT, hall, hsubset hx, hwM⟩, htail, rfl⟩, ?_⟩
      simp only [List.length_append]
      omega

-- The frozen statement names the two hypotheses that the proof introduces below.
set_option linter.unusedVariables false in
/-- **The pattern-avoidance conjecture for binary search trees.** For every permutation
pattern `π` of `[k]`, there is a constant `C` depending only on `π` such that every
`π`-avoiding permutation access sequence on `[n]` has offline optimal cost at most `C * n`.
The bound is expressed by a legal plan of that cost, chosen with knowledge of the entire
sequence. Avoidance is classical subsequence avoidance. Keys `x : Fin n` are relabeled
as `x.val + 1`; the permutation hypothesis makes the number of accesses equal to `n`.

The initial tree is any strict full BST on `n > 0` keys, as required by `Tree n`, and its
reshaping cost is included. The linear cost of changing the initial tree is absorbed in
`C * n` for permutation inputs.

Sources: Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn and Thatchaphol
Saranurak, *Pattern-Avoiding Access in Binary Search Trees*, FOCS 2015, arXiv:1507.06953;
Benjamin Aram Berendsohn, László Kozma and Michal Opler, *Optimization with Pattern-Avoiding
Input*, STOC 2024, arXiv:2310.04236. -/
public theorem pattern_avoidance_linear_cost {k : ℕ} (π : List ℕ)
    (hπ : π.Perm (List.range' 1 k)) :
    ∃ C : ℕ, ∀ {n : ℕ} (start : Tree n) (X : List (Fin n))
      (hX : (X.map fun x => x.val + 1).Perm (List.range' 1 n))
      (havoid : ¬ MetaMathlibExt.ContainsPatternSeq (X.map fun x => x.val + 1) π),
      ∃ (plan : List (List Primitive)) (finish : Tree n) (cost : ℕ),
        Serves start X plan finish cost ∧ cost ≤ C * n
    := by
  obtain ⟨σ, hσ⟩ := exists_pattern_equiv hπ
  obtain ⟨C, hC, hgrid⟩ := grid_linear_bound σ
  refine ⟨16 + 17 * (1 + (6 * C) ^ 2), fun {n} start X hX havoid => ?_⟩
  have hXlen : X.length = n := by simpa using hX.length_eq
  have hXnd := List.Nodup.of_map _ (hX.nodup_iff.mpr (List.nodup_range' 1))
  have hP : ¬ gridContains σ (requestPoints X) :=
    fun h => havoid (sequence_contains_of_grid (hπ.length_eq.trans (by simp)) hσ h)
  obtain ⟨A, hA, hbounds, hsat, hsize⟩ := exists_satisfied_completion hP hC hgrid
    (fun p hp => by
      obtain ⟨i, rfl⟩ := mem_requestPoints.mp hp
      exact ⟨i.isLt, (X.get i).isLt⟩)
    (fun p hp q hq he => by
      obtain ⟨i, rfl⟩ := mem_requestPoints.mp hp
      obtain ⟨j, rfl⟩ := mem_requestPoints.mp hq
      cases Fin.ext he
      rfl)
    (fun p hp q hq he => by
      obtain ⟨i, rfl⟩ := mem_requestPoints.mp hp
      obtain ⟨j, rfl⟩ := mem_requestPoints.mp hq
      cases hXnd.get_inj_iff.mp (Fin.ext he)
      rfl)
  obtain ⟨init, hinit⟩ := exists_sweep_tree start.positive A X.length 0
  obtain ⟨plan, finish, cost, hserve, hcost⟩ :=
    serves_sweep hsat (fun p hp => (hbounds p hp).1) X 0 init hinit
      (fun i => by simpa using hA (mem_requestPoints.mpr ⟨i, rfl⟩))
  have hne : X ≠ [] := by
    intro he
    have hpos := start.positive
    simp [he] at hXlen
    omega
  obtain ⟨plan', cost', hserve', hc⟩ :=
    serves_after_reshape (start := start) hne hserve
  simp only [Nat.zero_le, Finset.filter_true] at hcost
  rw [card_requestPoints, hXlen] at hsize
  refine ⟨plan', finish, cost', hserve', hc.trans ?_⟩
  calc
    _ ≤ 16 * n + 17 * A.card := Nat.add_le_add_left hcost _
    _ ≤ 16 * n + 17 * ((1 + (6 * C) ^ 2) * n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _
    _ = _ := by ring

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
