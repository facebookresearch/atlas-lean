/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
public import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Permutations avoiding 321 and 4123

For `n ≥ 1`, the permutations of `Fin n` with neither a `321` nor a `4123`
subsequence are counted by the Fibonacci number `F_{2n-1}`. Deletion of the
maximum partitions the count according to its position in the final three slots. For every
semilength `n`, these permutations are equinumerous with Dyck words of height at most three.
The Dyck-word count removes one step at a time from walks that stay between heights zero and
three and end at zero. For every `n`, `F_{2n}` of these walks have length `2n` and start at
height two, and `F_{2n+1}` of them have length `2n + 1` and start at height one. The resulting
equivalence is by cardinality, not the paper's explicit bijection.

## References

* Juan B. Gil, Felix H. Xu, and William Y. Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
  Permutations*, INTEGERS 25 (2025), Article A79, pp. 1–19, Propositions 1 and 3
  (Proposition 3, pp. 5–6), https://math.colgate.edu/~integers/z79/z79.pdf.
* The journal's explicit bijection (not used here) is adapted from C. Krattenthaler,
  *Permutations with restricted patterns and Dyck paths*, Advances in Applied Mathematics
  27 (2001), 510–530.
* The maximum-insertion equivalence adapts the use of `Equiv.Perm.decomposeFin'Symm`
  to insert the minimum in `MathlibExt.Combinatorics.Enumerative.PartitionDiamondsEulerMahonian`
  (`insertMin` and `value_at_slot`).
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

open Equiv.Perm

private abbrev IsAvoider {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123

private abbrev Avoiders := PairAvoiders pat321 pat4123

-- Invert to insert a specified value at a specified position, and reverse the values
-- before and after the insertion to switch from inserting zero to inserting the maximum.
private noncomputable def insertMaxEquiv (n : ℕ) :
    Fin (n + 2) × Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 2)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.equivCongr (Equiv.refl _) Fin.revPerm).trans
    (Equiv.symmEquiv _ _))).trans <| decomposeFin'.symm.trans <|
    (Equiv.symmEquiv _ _).trans (Equiv.equivCongr (Equiv.refl _) Fin.revPerm)

private theorem insertMax_at {n : ℕ} (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1))) :
    insertMaxEquiv n (p, τ) p = Fin.last (n + 1) := by
  simp [insertMaxEquiv]

private theorem insertMax_other {n : ℕ} (p : Fin (n + 2)) (τ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) : insertMaxEquiv n (p, τ) (p.succAbove i) = (τ i).castSucc := by
  have h := decomposeFin'Symm_symm_succAbove p (τ.trans Fin.revPerm).symm (Fin.rev (τ i))
  simpa [insertMaxEquiv, Equiv.symmEquiv, Fin.rev_succ] using congrArg Fin.rev h

-- Any occurrence using the new maximum must start with it. A suffix of length at
-- least three either has a descent (giving 321) or supplies a witness of 4123.
private theorem avoids_insertMax_iff {n : ℕ} (p : Fin (n + 2))
    (τ : Equiv.Perm (Fin (n + 1))) :
    IsAvoider (insertMaxEquiv n (p, τ)) ↔
      IsAvoider τ ∧ n + 1 ≤ p.val + 2 ∧
        ∀ i j : Fin (n + 1), p.val ≤ i.val → i < j → τ i < τ j := by
  simp only [IsAvoider, hasPattern_pat321_iff, hasPattern_pat4123_iff]
  let σ := insertMaxEquiv n (p, τ)
  have hmax : σ p = Fin.last (n + 1) := insertMax_at p τ
  have hval (i) : σ (p.succAbove i) = (τ i).castSucc := insertMax_other p τ i
  have hlt {i j : Fin (n + 1)} : σ (p.succAbove i) < σ (p.succAbove j) ↔ τ i < τ j := by
    rw [hval, hval, Fin.castSucc_lt_castSucc_iff]
  have hne {i j : Fin (n + 2)} (h : σ i < σ j) : i ≠ p := by
    rintro rfl
    rw [hmax] at h
    exact (not_lt_of_ge (Fin.le_last _)) h
  constructor
  · rintro ⟨h321, h4123⟩
    have hsuffix (i j : Fin (n + 1)) (hi : p.val ≤ i.val) (hij : i < j) : τ i < τ j := by
      refine lt_of_not_ge fun hji => h321 ⟨p, p.succAbove i, p.succAbove j,
        (Fin.lt_succAbove_iff_le_castSucc ..).2 hi, Fin.succAbove_lt_succAbove_iff.2 hij, ?_, ?_⟩
      · exact hlt.2 (lt_of_le_of_ne hji (fun h => hij.ne (τ.injective h.symm)))
      · rw [hval, hmax]
        exact Fin.castSucc_lt_last _
    refine ⟨⟨?_, ?_⟩, ?_, hsuffix⟩
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      exact h321 ⟨p.succAbove a, p.succAbove b, p.succAbove c,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        hlt.2 hcb, hlt.2 hba⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩
      exact h4123 ⟨p.succAbove a, p.succAbove b, p.succAbove c, p.succAbove d,
        Fin.succAbove_lt_succAbove_iff.2 hab, Fin.succAbove_lt_succAbove_iff.2 hbc,
        Fin.succAbove_lt_succAbove_iff.2 hcd, hlt.2 hbc', hlt.2 hcd', hlt.2 hda⟩
    · by_contra! h
      let i : Fin (n + 1) := ⟨p.val, by omega⟩
      let j : Fin (n + 1) := ⟨p.val + 1, by omega⟩
      let k : Fin (n + 1) := ⟨p.val + 2, h⟩
      have hij : i < j := by simp [i, j, Fin.lt_def]
      have hjk : j < k := by simp [j, k, Fin.lt_def]
      exact h4123 ⟨p, p.succAbove i, p.succAbove j, p.succAbove k,
        (Fin.lt_succAbove_iff_le_castSucc ..).2 le_rfl, Fin.succAbove_lt_succAbove_iff.2 hij,
        Fin.succAbove_lt_succAbove_iff.2 hjk, hlt.2 (hsuffix i j le_rfl hij),
        hlt.2 (hsuffix j k (Nat.le_succ _) hjk), by rw [hval, hmax]; exact Fin.castSucc_lt_last _⟩
  · rintro ⟨⟨h321, h4123⟩, hsize, hsuffix⟩
    constructor
    · rintro ⟨a, b, c, hab, hbc, hcb, hba⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (hne hba)
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (hne hcb)
      have hbc := Fin.succAbove_lt_succAbove_iff.1 hbc
      by_cases ha : a = p
      · exact (hlt.1 hcb).not_gt (hsuffix b c
          ((Fin.lt_succAbove_iff_le_castSucc ..).1 (ha ▸ hab)) hbc)
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
        exact h321 ⟨a, b, c, Fin.succAbove_lt_succAbove_iff.1 hab, hbc, hlt.1 hcb, hlt.1 hba⟩
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hbc', hcd', hda⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (hne hbc')
      obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq (hne hcd')
      obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq (hne hda)
      have hbc := Fin.succAbove_lt_succAbove_iff.1 hbc
      have hcd := Fin.succAbove_lt_succAbove_iff.1 hcd
      by_cases ha : a = p
      · have hb := (Fin.lt_succAbove_iff_le_castSucc ..).1 (ha ▸ hab)
        have hd := d.is_lt
        simp only [Fin.lt_def] at hbc hcd
        omega
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq ha
        exact h4123 ⟨a, b, c, d, Fin.succAbove_lt_succAbove_iff.1 hab, hbc, hcd,
          hlt.1 hbc', hlt.1 hcd', hlt.1 hda⟩

private abbrev SlotFiber {n : ℕ} (p : Fin (n + 2)) :=
  {τ : Equiv.Perm (Fin (n + 1)) // IsAvoider (insertMaxEquiv n (p, τ))}

private abbrev AscendingEnd {n : ℕ} (τ : Equiv.Perm (Fin (n + 2))) : Prop :=
  τ (Fin.last n).castSucc < τ (Fin.last (n + 1))

private theorem card_avoiders_eq_sum_slots (n : ℕ) :
    Nat.card (Avoiders (n + 2)) = ∑ p : Fin (n + 2), Nat.card (SlotFiber p) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr <|
    ((Equiv.subtypeProdEquivSigmaSubtype
      fun p τ => IsAvoider (insertMaxEquiv n (p, τ))).symm.trans
      (insertMaxEquiv n).subtypeEquivOfSubtype).symm

private theorem card_slot_of_early {n : ℕ} (p : Fin (n + 2)) (hp : p.val + 2 < n + 1) :
    Nat.card (SlotFiber p) = 0 :=
  Nat.card_eq_zero.2 <| Or.inl ⟨fun τ => hp.not_ge ((avoids_insertMax_iff p τ.val).1 τ.2).2.1⟩

private theorem card_slot_of_final_two {n : ℕ} (p : Fin (n + 2)) (hp : n ≤ p.val) :
    Nat.card (SlotFiber p) = Nat.card (Avoiders (n + 1)) := by
  apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  rw [avoids_insertMax_iff]
  refine and_iff_left ⟨by omega, fun i j hi hij => ?_⟩
  have hj := j.is_lt
  have hij' := Fin.lt_def.mp hij
  omega

private theorem card_slot_third_last (n : ℕ) :
    Nat.card (SlotFiber (Fin.last n).castSucc.castSucc) =
      Nat.card {τ : Avoiders (n + 2) // AscendingEnd τ.val} := by
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p := IsAvoider) AscendingEnd)]
  apply Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
  rw [avoids_insertMax_iff]
  simp only [Fin.val_castSucc, Fin.val_last, le_refl, true_and, and_congr_right_iff]
  intro _
  constructor
  · intro h
    exact h _ _ (by simp) (by simp [Fin.lt_def])
  · intro h i j hi hij
    have hj := j.is_lt
    simp only [Fin.lt_def] at hij
    have hi' : i = (Fin.last n).castSucc := Fin.ext (by simp; omega)
    have hj' : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
    simpa only [hi', hj'] using h

-- A final descent in an avoider forces the maximum into the penultimate slot.
private theorem not_ascendingEnd_iff {n : ℕ} (σ : Avoiders (n + 2)) :
    ¬ AscendingEnd σ.val ↔ σ.val (Fin.last n).castSucc = Fin.last (n + 1) := by
  let p := σ.val.symm (Fin.last (n + 1))
  have hp : σ.val p = Fin.last (n + 1) := σ.val.apply_symm_apply _
  change ¬ σ.val (Fin.last n).castSucc < σ.val (Fin.last (n + 1)) ↔ _
  constructor
  · intro h
    have hd : σ.val (Fin.last (n + 1)) < σ.val (Fin.last n).castSucc :=
      lt_of_le_of_ne (le_of_not_gt h) (fun he => (Fin.castSucc_lt_last (Fin.last n)).ne
        (σ.val.injective he.symm))
    rcases lt_trichotomy p (Fin.last n).castSucc with hlt | heq | hgt
    · exact (σ.2.1 ((hasPattern_pat321_iff _).2 ⟨p, (Fin.last n).castSucc, Fin.last (n + 1),
        hlt, Fin.castSucc_lt_last _, hd, lt_of_le_of_ne (hp ▸ Fin.le_last _)
          (fun he => hlt.ne (σ.val.injective he.symm))⟩)).elim
    · simpa only [heq] using hp
    · have hp' : p = Fin.last (n + 1) := Fin.ext (by
        have h := p.is_lt
        simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hgt ⊢
        omega)
      rw [← hp', hp] at hd
      exact ((not_lt_of_ge (Fin.le_last _)) hd).elim
  · intro hp' h
    rw [hp'] at h
    exact (not_lt_of_ge (Fin.le_last _)) h

private theorem card_descending_end (n : ℕ) :
    Nat.card {σ : Avoiders (n + 2) // ¬ AscendingEnd σ.val} = Nat.card (Avoiders (n + 1)) := by
  let p := (Fin.last n).castSucc
  rw [← card_slot_of_final_two p (by simp [p])]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun τ : SlotFiber p =>
    ⟨⟨insertMaxEquiv n (p, τ.val), τ.2⟩, (not_ascendingEnd_iff _).2 (insertMax_at p τ.val)⟩) ?_
  constructor
  · intro τ₁ τ₂ h
    apply Subtype.ext
    exact congrArg Prod.snd ((insertMaxEquiv n).injective (congrArg (fun σ => σ.val.val) h))
  · intro σ
    obtain ⟨⟨q, τ⟩, h⟩ := (insertMaxEquiv n).surjective σ.val.val
    have hq : q = p := σ.val.val.injective (by
      calc
        σ.val.val q = Fin.last (n + 1) := h ▸ insertMax_at q τ
        _ = σ.val.val p := ((not_ascendingEnd_iff σ.val).1 σ.2).symm)
    subst q
    exact ⟨⟨τ, h ▸ σ.val.2⟩, Subtype.ext (Subtype.ext h)⟩

private theorem card_avoiders_recurrence (n : ℕ) :
    Nat.card (Avoiders (n + 3)) + Nat.card (Avoiders (n + 1)) =
      3 * Nat.card (Avoiders (n + 2)) := by
  classical
  rw [card_avoiders_eq_sum_slots (n + 1)]
  simp only [Fin.sum_univ_castSucc, card_slot_of_final_two (Fin.last (n + 2)) (by simp),
    card_slot_of_final_two (Fin.last (n + 1)).castSucc (by simp), card_slot_third_last]
  have hzero : ∑ i : Fin n, Nat.card (SlotFiber i.castSucc.castSucc.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact card_slot_of_early _ (Nat.add_lt_add_right i.is_lt 2)
  rw [hzero]
  simp only [show n + 1 + 1 = n + 2 from rfl, zero_add]
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun τ : Avoiders (n + 2) => AscendingEnd τ.val))
  rw [Nat.card_sum, card_descending_end] at hsplit
  omega

/-- **$(321, 4123)$-avoiding permutations are counted by odd-indexed Fibonacci numbers.** For
every $n \ge 1$, the number of permutations of $\{0, 1, \dots, n-1\}$ that avoid both patterns
$321$ and $4123$, that is, contain neither of them, is the Fibonacci number $F_{2n-1}$, where
$F_0 = 0$ and $F_1 = 1$.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", Proposition 1. -/
public theorem card_avoid_321_4123 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} =
      Nat.fib (2 * n - 1) := by
  exact card_avoiders_fib pat321 pat4123 card_avoiders_recurrence n hn


@[expose] public section

/-- A Dyck word has height at most `3` when no prefix has
more than three more `U`s than `D`s (the height-`3` analogue
of `MetaMathlibExt.IsDyckHeightAtMostTwo`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3
(Dyck paths of height at most `3`). -/
def IsDyckHeightAtMostThree (p : DyckWord) : Prop :=
  ∀ i ≤ p.toList.length,
    (p.toList.take i).count DyckStep.U ≤ (p.toList.take i).count DyckStep.D + 3

/-- The empty Dyck word has height at most `3`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3. -/
theorem isDyckHeightAtMostThree_zero : IsDyckHeightAtMostThree 0 := by
  intro i _
  rw [(DyckWord.toList_eq_nil (p := 0)).mpr rfl]
  simp

end

open DyckStep (U D)

/-- **Prefix balances in the strip from zero to three.** A Dyck word has height at most three
exactly when the signed balance of every prefix belongs to the integer interval $[0,3]$. -/
public theorem _root_.MetaMathlibExt.isDyckHeightAtMostThree_iff_prefix_balance (p : DyckWord) :
    IsDyckHeightAtMostThree p ↔ ∀ i : Fin (p.toList.length + 1),
      let b : ℤ := ((p.toList.take i).count U : ℤ) - (p.toList.take i).count D
      0 ≤ b ∧ b ≤ 3 := by
  constructor
  · intro h i
    have hl := p.count_D_le_count_U i
    have hu := h i (by omega)
    dsimp only
    omega
  · intro h i hi
    have hu := (h ⟨i, by omega⟩).2
    change ((p.toList.take i).count U : ℤ) - (p.toList.take i).count D ≤ 3 at hu
    omega

open MetaMathlibExt (isDyckHeightAtMostThree_iff_prefix_balance)

private def stepRise : DyckStep → ℤ
  | U => 1
  | D => -1

-- A walk may start above zero, but it ends at zero and stays between zero and three.
private def InStrip (h : ℤ) : List DyckStep → Prop
  | [] => h = 0
  | s :: w => (0 ≤ h ∧ h ≤ 3) ∧ InStrip (h + stepRise s) w

private def heightAfter (h : ℤ) (w : List DyckStep) : ℤ :=
  h + (w.count U : ℤ) - w.count D

private theorem heightAfter_cons (h : ℤ) (s : DyckStep) (w : List DyckStep) :
    heightAfter h (s :: w) = heightAfter (h + stepRise s) w := by
  cases s <;> simp [heightAfter, stepRise] <;> omega

private theorem inStrip_iff (h : ℤ) (w : List DyckStep) : InStrip h w ↔
    heightAfter h w = 0 ∧ ∀ i ≤ w.length,
      0 ≤ heightAfter h (w.take i) ∧ heightAfter h (w.take i) ≤ 3 := by
  induction w generalizing h with
  | nil =>
    simp only [InStrip, heightAfter, List.length_nil, List.count_nil, Nat.cast_zero,
      add_zero, sub_zero, List.take_nil]
    exact ⟨fun hh ↦ ⟨hh, fun _ _ ↦ by simp [hh]⟩, And.left⟩
  | cons s w ih =>
    rw [InStrip, ih, heightAfter_cons]
    constructor
    · rintro ⟨hh, he, hb⟩
      refine ⟨he, ?_⟩
      intro i hi
      cases i with
      | zero => simpa [heightAfter] using hh
      | succ i => simpa only [List.take_succ_cons, heightAfter_cons] using hb i (by simpa using hi)
    · rintro ⟨he, hb⟩
      refine ⟨?_, he, fun i hi ↦ ?_⟩
      · simpa [heightAfter] using hb 0 (Nat.zero_le _)
      · simpa only [List.take_succ_cons, heightAfter_cons] using hb (i + 1) (by simpa using hi)

private def StripWalk (l : ℕ) (h : ℤ) :=
  {w : List DyckStep // w.length = l ∧ InStrip h w}

private def boundedDyckEquiv (n : ℕ) :
    {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} ≃ StripWalk (2 * n) 0 where
  toFun p := ⟨p.val.toList, by rw [← p.val.two_mul_semilength_eq_length, p.property.1],
    (inStrip_iff _ _).mpr ⟨by simp [heightAfter, p.val.count_U_eq_count_D], fun i hi ↦ by
      simpa [heightAfter] using (isDyckHeightAtMostThree_iff_prefix_balance p.val).mp p.property.2
        ⟨i, by omega⟩⟩⟩
  invFun w := by
    obtain ⟨he, hb⟩ := (inStrip_iff _ _).mp w.property.2
    let p : DyckWord := ⟨w.val, by simp only [heightAfter, zero_add] at he; omega, fun i ↦ by
      obtain h | h := le_total i w.val.length
      · have hl := (hb i h).1
        simp only [heightAfter, zero_add] at hl
        omega
      · rw [List.take_of_length_le h]
        simp only [heightAfter, zero_add] at he
        omega⟩
    refine ⟨p, ?_, (isDyckHeightAtMostThree_iff_prefix_balance p).mpr fun i ↦ ?_⟩
    · have h := p.two_mul_semilength_eq_length.trans w.property.1
      omega
    · simpa [p, heightAfter] using hb i (Nat.lt_succ_iff.mp i.isLt)
  left_inv p := Subtype.ext (DyckWord.ext (by rfl))
  right_inv w := Subtype.ext (by rfl)

private instance finite_stripWalk (l : ℕ) (h : ℤ) : Finite (StripWalk l h) :=
  have : Finite DyckStep := .of_injective (· = U) fun a b ↦ by cases a <;> cases b <;> simp
  ((List.finite_length_eq DyckStep l).sep (InStrip h)).to_subtype

/-- There are no walks of length `l` from a starting height `h` outside `[0, 3]`. -/
private theorem card_stripWalk_outside (l : ℕ) {h : ℤ} (hh : ¬(0 ≤ h ∧ h ≤ 3)) :
    Nat.card (StripWalk l h) = 0 :=
  Nat.card_eq_zero.mpr <| .inl ⟨fun w ↦ hh <| by
    simpa [heightAfter] using ((inStrip_iff h w.val).mp w.property.2).2 0 (Nat.zero_le _)⟩

/-- For a starting height `h` in `[0, 3]`, removing the first step matches the walks of length
`l + 1` from `h` with the walks of length `l` from `h + 1` (first step `U`) or from `h - 1` (first
step `D`), so their numbers add up. -/
private theorem card_stripWalk_succ (l : ℕ) {h : ℤ} (hh : 0 ≤ h ∧ h ≤ 3) :
    Nat.card (StripWalk (l + 1) h) =
      Nat.card (StripWalk l (h + 1)) + Nat.card (StripWalk l (h - 1)) := by
  rw [← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun
        | ⟨U :: w, hl, hw⟩ => .inl ⟨w, Nat.succ.inj hl, hw.2⟩
        | ⟨D :: w, hl, hw⟩ => .inr ⟨w, Nat.succ.inj hl, hw.2⟩
      invFun := Sum.elim (fun w ↦ ⟨U :: w.val, congrArg Nat.succ w.property.1, hh, w.property.2⟩)
        fun w ↦ ⟨D :: w.val, congrArg Nat.succ w.property.1, hh, w.property.2⟩
      left_inv := by rintro ⟨_ | ⟨_ | _, w⟩, hl, hw⟩ <;> first | rfl | cases hl
      right_inv := by rintro (w | w) <;> rfl }

private theorem card_stripWalk_zero : Nat.card (StripWalk 0 0) = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨[], rfl, rfl⟩, fun w ↦
    Subtype.ext (List.length_eq_zero_iff.mp w.property.1)⟩

-- From height zero, the first step must be `U`.
private theorem card_stripWalk_succ_zero (l : ℕ) :
    Nat.card (StripWalk (l + 1) 0) = Nat.card (StripWalk l 1) := by
  simp [card_stripWalk_succ, card_stripWalk_outside]

-- In the order `F₀, F₁, F₂, …`, each of these counts is the sum of the previous two.
private theorem card_stripWalk_fib (n : ℕ) :
    Nat.card (StripWalk (2 * n) 2) = Nat.fib (2 * n) ∧
    Nat.card (StripWalk (2 * n + 1) 1) = Nat.fib (2 * n + 1) := by
  have h₁ (l) : Nat.card (StripWalk (l + 1) 1) =
      Nat.card (StripWalk l 2) + Nat.card (StripWalk l 0) := card_stripWalk_succ l (by decide)
  induction n with
  | zero =>
    have h₂ : Nat.card (StripWalk 0 2) = 0 :=
      Nat.card_eq_zero.mpr <| .inl ⟨fun | ⟨[], _, hw⟩ => by cases hw⟩
    exact ⟨h₂, by rw [h₁, h₂, card_stripWalk_zero, Nat.fib_one]⟩
  | succ n ih =>
    have h₂ : Nat.card (StripWalk (2 * n + 2) 2) = Nat.fib (2 * n + 2) := by
      simp [card_stripWalk_succ _ (h := 2), card_stripWalk_succ _ (h := 3), card_stripWalk_outside,
        ih, Nat.fib_add_two]
    refine ⟨h₂, ?_⟩
    rw [mul_add_one, h₁, h₂, card_stripWalk_succ_zero, ih.2, add_comm, ← Nat.fib_add_two]

/-- **Proposition 3**: for every `n`, `Sₙ(321, 4123)` is in
bijection with the Dyck paths of semilength `n` and height at
most `3` (Mathlib `DyckWord`s, `IsDyckHeightAtMostThree`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 3. -/
public theorem avoid_321_4123_equiv_dyck_height_le_three (n : ℕ) :
    Nonempty ({σ : Equiv.Perm (Fin n) //
        ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat4123} ≃
      {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p}) := by
  have : Finite {p : DyckWord // p.semilength = n ∧ IsDyckHeightAtMostThree p} :=
    .of_equiv _ (boundedDyckEquiv n).symm
  refine Finite.card_eq.mp ?_
  rw [Nat.card_congr (boundedDyckEquiv n)]
  cases n with
  | zero =>
    rw [mul_zero, card_stripWalk_zero]
    exact card_avoiders_small pat321 pat4123 0 (by decide)
  | succ n =>
    rw [card_avoid_321_4123 _ (by omega), mul_add_one, card_stripWalk_succ_zero,
      (card_stripWalk_fib n).2, Nat.add_succ_sub_one]

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
