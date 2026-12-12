/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Group
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Tactic.Push

/-!
# Cutting and joining permutation cycles

Right multiplication by a swap exchanges two outgoing edges. We use the existing
`cycleQuotientCount` transposition laws to count the change in relative cycle deficiency.
The improving pair of cuts is the cycle-count argument of D. A. Christie, *Sorting permutations
by block-interchanges*, Information Processing Letters **60** (1996), pp. 165–169.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Equiv.Perm MetaMathlibExt

namespace Equiv.Perm.CycleSplice

variable {α : Type*} [DecidableEq α]

-- Rotating the two head successors joins the two circles in list order.
/- The cycle of two concatenated nonempty disjoint words is their
cycle product with the two incoming edges at the heads exchanged. -/
lemma formPerm_append_heads (a b : α) (xs ys : List α) (h : (a :: xs ++ b :: ys).Nodup) :
    ((a :: xs) ++ (b :: ys)).formPerm =
      swap a b * ((a :: xs).formPerm * (b :: ys).formPerm) := by
  induction xs generalizing a with
  | nil => simp
  | cons c xs ih =>
    have hc : c ≠ a := fun e => h.notMem (by simp [← e])
    have hb : b ≠ a := fun e => h.notMem (by simp [← e])
    have hbc : b ≠ c := fun e => h.of_cons.notMem (by simp [← e])
    change (a :: c :: (xs ++ b :: ys)).formPerm =
      swap a b * ((a :: c :: xs).formPerm * (b :: ys).formPerm)
    rw [List.formPerm_cons_cons]
    change swap a c * ((c :: xs) ++ (b :: ys)).formPerm = _
    rw [ih c h.of_cons, List.formPerm_cons_cons]
    have he : swap a c * swap c b = swap a b * swap a c := by
      rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne hb hbc]
    simp only [← mul_assoc]
    rw [he]

/- Concatenate two nonempty disjoint words by exchanging the outgoing
edges at their respective last letters. -/
lemma formPerm_append_tails (a b : α) (xs ys : List α)
    (h : ((xs ++ [a]) ++ (ys ++ [b])).Nodup) :
    ((xs ++ [a]) ++ (ys ++ [b])).formPerm =
      ((xs ++ [a]).formPerm * (ys ++ [b]).formPerm) * swap a b := by
  have hrev : (b :: ys.reverse) ++ (a :: xs.reverse) = ((xs ++ [a]) ++ (ys ++ [b])).reverse := by
    simp [List.reverse_append, List.append_assoc]
  have hr : ((b :: ys.reverse) ++ (a :: xs.reverse)).Nodup := by
    rw [hrev, List.nodup_reverse]
    exact h
  have h' := formPerm_append_heads b a ys.reverse xs.reverse hr
  rw [hrev, List.formPerm_reverse] at h'
  have hleft : (b :: ys.reverse).formPerm = ((ys ++ [b]).formPerm)⁻¹ := by
    rw [← List.formPerm_reverse]; simp
  have hright : (a :: xs.reverse).formPerm = ((xs ++ [a]).formPerm)⁻¹ := by
    rw [← List.formPerm_reverse]; simp
  rw [hleft, hright] at h'
  simpa [mul_inv_rev, swap_inv, swap_comm] using congrArg Inv.inv h'

/- Two letters of a list without duplicates lie on the same orbit
of its cyclic successor permutation. -/
lemma formPerm_sameCycle_of_mem {l : List α} (hn : l.Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) : l.formPerm.SameCycle x y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  refine ⟨((j + l.length - i : ℕ) : ℤ), ?_⟩
  rw [zpow_natCast, List.formPerm_pow_apply_getElem _ hn]
  have h : (i + (j + l.length - i)) % l.length = j := by
    rw [show i + (j + l.length - i) = j + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  congr

private lemma formPerm_disjoint {l r : List α} (h : (l ++ r).Nodup) :
    Equiv.Perm.Disjoint l.formPerm r.formPerm := by
  intro x
  by_cases hx : x ∈ l
  · exact Or.inr (List.formPerm_apply_of_notMem (fun hy => h.disjoint hx hy))
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

section Finite
variable [Fintype α]

/- The cycle deficiency is the size of the alphabet minus the number of cycles,
counting fixed points as singleton cycles. -/
noncomputable def deficiency (p : Perm α) : ℕ := p.cycleType.sum - p.cycleType.card

private lemma cycleType_card_le_sum (p : Perm α) : p.cycleType.card ≤ p.cycleType.sum := by
  have hmem : ∀ n ∈ p.cycleType, 1 ≤ n := fun n hn =>
    (by decide : 1 ≤ 2).trans (two_le_of_mem_cycleType hn)
  generalize p.cycleType = s at hmem ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have hn := hmem n (by simp)
    have ht := ih (fun k hk => hmem k (by simp [hk]))
    omega

private lemma deficiency_one : deficiency (1 : Perm α) = 0 := by simp [deficiency]

/- Cycle deficiencies add for permutations with disjoint supports. -/
lemma deficiency_disjoint {p q : Perm α} (h : Equiv.Perm.Disjoint p q) :
    deficiency (p * q) = deficiency p + deficiency q := by
  rw [deficiency, h.cycleType_mul, Multiset.sum_add, Multiset.card_add]
  have hp := cycleType_card_le_sum p
  have hq := cycleType_card_le_sum q
  unfold deficiency
  omega

end Finite

/- Each nontrivial cycle has length at least two, so zero deficiency means identity. -/
lemma deficiency_eq_zero_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) :
    deficiency p = 0 ↔ p = 1 := by
  refine ⟨fun h => ?_, fun h => by subst p; exact deficiency_one⟩
  have htwo : ∀ k ∈ p.cycleType, 2 ≤ k := fun _ => two_le_of_mem_cycleType
  have hsum : 2 * p.cycleType.card ≤ p.cycleType.sum := by
    generalize p.cycleType = s at htwo ⊢
    induction s using Multiset.induction_on with
    | empty => simp
    | cons k t ih =>
      have hk := htwo k (Multiset.mem_cons_self _ _)
      have ht := ih (fun j hj => htwo j (Multiset.mem_cons_of_mem hj))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  apply card_cycleType_eq_zero.mp
  unfold deficiency at h
  omega

section WordOrbits
variable {α : Type*} [DecidableEq α]

private lemma mul_formPerm_agrees_on {p : Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = x) {y : α} (hy : y ∈ l) :
    (p * l.formPerm) y = l.formPerm y :=
  h _ (List.formPerm_apply_mem_of_mem hy)

private lemma mul_formPerm_sameCycle_iff [Finite α] {p : Perm α} {l : List α} (hn : l.Nodup)
    (h : ∀ x ∈ l, p x = x) {x y : α} (hx : x ∈ l) :
    (p * l.formPerm).SameCycle x y ↔ y ∈ l := by
  have key : ∀ n : ℕ, ((p * l.formPerm) ^ n) x = (l.formPerm ^ n) x ∧
      (l.formPerm ^ n) x ∈ l := by
    intro n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      simp only [pow_succ', Perm.mul_apply (p * l.formPerm), Perm.mul_apply l.formPerm, ih.1]
      rw [mul_formPerm_agrees_on h ih.2]
      exact ⟨rfl, List.formPerm_apply_mem_of_mem ih.2⟩
  constructor
  · intro hxy
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    rw [(key n).1]
    exact (key n).2
  · intro hy
    obtain ⟨n, hn'⟩ := (formPerm_sameCycle_of_mem hn hx hy).exists_nat_pow_eq
    exact ⟨(n : ℤ), by rw [zpow_natCast, (key n).1, hn']⟩

/- In the disjoint product of two cyclic words and a permutation
fixing both words, the orbit of a letter of the first word consists exactly of that word. -/
lemma formPerm_mul_pair_cycle_left [Finite α] {p : Perm α} {l r : List α} (hn : (l ++ r).Nodup)
    (hf : ∀ x ∈ l ++ r, p x = x) {x y : α} (hx : x ∈ l) :
    (p * (l.formPerm * r.formPerm)).SameCycle x y ↔ y ∈ l := by
  have hc : Commute l.formPerm r.formPerm := (formPerm_disjoint hn).commute
  rw [hc.eq, ← mul_assoc]
  apply mul_formPerm_sameCycle_iff hn.of_append_left _ hx
  intro z hz
  rw [mul_apply, List.formPerm_apply_of_notMem (fun hr => hn.disjoint hz hr)]
  exact hf _ (List.mem_append_left _ hz)

/- In the disjoint product of two cyclic words and a permutation
fixing both words, the orbit of a letter of the second word consists exactly of that word. -/
lemma formPerm_mul_pair_cycle_right [Finite α] {p : Perm α} {l r : List α} (hn : (l ++ r).Nodup)
    (hf : ∀ x ∈ l ++ r, p x = x) {x y : α} (hx : x ∈ r) :
    (p * (l.formPerm * r.formPerm)).SameCycle x y ↔ y ∈ r := by
  rw [(formPerm_disjoint hn).commute.eq]
  exact formPerm_mul_pair_cycle_left (List.nodup_append_comm.mp hn)
    (fun z hz => hf z (by simpa [List.mem_append, or_comm] using hz)) hx

end WordOrbits

section CycleCount
variable {α : Type*} [Fintype α] [DecidableEq α]

-- Counting nontrivial cycle sizes minus their number agrees with the ambient
-- alphabet size minus the number of all cycles, including fixed points.
private lemma deficiency_add_cycleQuotientCount (p : Perm α) :
    deficiency p + cycleQuotientCount p = Fintype.card α := by
  have h₁ := cycleType_card_le_sum p
  have h₂ := sum_cycleType_le p
  rw [deficiency, cycleQuotientCount_eq, card_fixedPoints]
  omega

private lemma deficiency_right_swap_split (p : Perm α) {a b : α} (ha : a ≠ b)
    (h : p.SameCycle a b) : deficiency p = deficiency (p * swap a b) + 1 := by
  have h₁ := deficiency_add_cycleQuotientCount p
  have h₂ := deficiency_add_cycleQuotientCount (p * swap a b)
  have he := cycleQuotientCount_mul_swap_of_sameCycle ha h
  omega

-- Exchanging two outgoing edges lowers the deficiency by at most one.
lemma deficiency_right_swap_le (p : Perm α) (a b : α) :
    deficiency p ≤ deficiency (p * swap a b) + 1 := by
  by_cases hab : a = b
  · subst b
    rw [swap_self, ← Equiv.Perm.one_def, mul_one]
    omega
  by_cases hc : p.SameCycle a b
  · exact le_of_eq (deficiency_right_swap_split p hab hc)
  · have h₁ := deficiency_add_cycleQuotientCount p
    have h₂ := deficiency_add_cycleQuotientCount (p * swap a b)
    have he := cycleQuotientCount_swap_mul_of_not_sameCycle (fun h => hc (sameCycle_inv.mp h))
    rw [← swap_inv, ← mul_inv_rev, cycleQuotientCount_inv, cycleQuotientCount_inv] at he
    omega

omit [Fintype α] [DecidableEq α] in
private lemma isCycleOn_univ_iff {p : Perm α} : p.IsCycleOn _root_.Set.univ ↔
    ∀ x y, p.SameCycle x y := by
  simp [IsCycleOn, p.bijective.bijOn_univ]

omit [Fintype α] [DecidableEq α] in
private lemma full_cycle_forces_cross_orbit [Finite α] (p q : Perm α)
    (hp : ¬p.IsCycleOn _root_.Set.univ)
    (hfull : (p * q⁻¹).IsCycleOn _root_.Set.univ) : ∃ a b, q.SameCycle a b ∧ ¬p.SameCycle a b := by
  classical
  by_contra h
  push Not at h
  have compatible (x : α) : p.SameCycle x ((p * q⁻¹) x) := by
    rw [Perm.mul_apply, sameCycle_apply_right]
    exact h _ _ ⟨-1, by simp⟩
  apply hp
  rw [isCycleOn_univ_iff]
  intro a b
  obtain ⟨n, rfl⟩ := (hfull.2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
  induction n with
  | zero => simp only [pow_zero, Perm.one_apply]; exact SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (compatible _)

/- For distinct cyclic orders on the same alphabet, one can cut two
outgoing edges to split the current cycle, and then exchange two other outgoing edges
across the two parts, decreasing the relative cycle deficiency by two in total. -/
lemma two_cuts_decrease {S I : Perm α} (hS : S.IsCycleOn _root_.Set.univ)
    (hI : I.IsCycleOn _root_.Set.univ) (hne : S ≠ I) :
    ∃ a b c d, a ≠ b ∧ c ≠ d ∧
      ¬(S * swap a b).SameCycle c d ∧ swap a b ≠ swap c d ∧
      deficiency (I⁻¹ * S) = deficiency (I⁻¹ * (S * swap a b * swap c d)) + 2 := by
  let C := I⁻¹ * S
  have hC : C ≠ 1 := by
    intro h
    apply hne
    simpa [C, ← mul_assoc] using congrArg (I * ·) h
  have hx : ∃ a, C a ≠ a := by
    by_contra! h
    exact hC (Equiv.ext h)
  obtain ⟨a, ha⟩ := hx
  let b := C a
  have hab : a ≠ b := Ne.symm ha
  have hp : C.SameCycle a b := ⟨1, by simp [b]⟩
  let S' := S * swap a b
  let C' := C * swap a b
  have hd : ¬S'.SameCycle a b :=
    fun h => (sameCycle_mul_swap_iff hab).mp h (hS.2 (Set.mem_univ a) (Set.mem_univ b))
  have hI' : S' * C'⁻¹ = I := by
    dsimp [S', C', C]
    rw [mul_inv_rev, mul_inv_rev, swap_inv, inv_inv, mul_assoc S, swap_mul_self_mul]
    group
  have hSplit : ¬S'.IsCycleOn _root_.Set.univ :=
    fun h => hd (h.2 (Set.mem_univ a) (Set.mem_univ b))
  obtain ⟨c, d, hcd, hcross⟩ := full_cycle_forces_cross_orbit S' C' hSplit (hI' ▸ hI)
  have hne' : c ≠ d := fun h => hcross (h.sameCycle _)
  have hswap : swap a b ≠ swap c d := by
    intro e
    have he : (C' * swap c d) = C := by rw [← e]; simp [C', mul_assoc]
    have h1 := deficiency_right_swap_split C hab hp
    have h2 := deficiency_right_swap_split C' hne' hcd
    change deficiency C = deficiency C' + 1 at h1
    rw [he] at h2
    omega
  refine ⟨a, b, c, d, hab, hne', hcross, hswap, ?_⟩
  have h1 := deficiency_right_swap_split C hab hp
  have h2 := deficiency_right_swap_split C' hne' hcd
  change deficiency C = deficiency C' + 1 at h1
  change deficiency C = _
  rw [← mul_assoc, ← mul_assoc]
  change deficiency C = deficiency (C' * swap c d) + 2
  omega

end CycleCount

end Equiv.Perm.CycleSplice
