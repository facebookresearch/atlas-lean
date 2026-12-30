/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectOne
public import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectThree
public import MathlibExt.Combinatorics.Enumerative.PermutationWordleFirstCorrectTwo
public import MathlibExt.Combinatorics.Enumerative.PermutationWordleLeftShift
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin

/-!
# Extremal inductive strategies for three-guess Permutation Wordle

Proves the remaining four statements from Aurora Hiveley, *Experimenting with Permutation Wordle*,
Journal of Integer Sequences 29 (2026), Article 26.1.7 (arXiv:2506.23452):

* `card_solvedIn_three_firstCorrectAt_two_lt` (Theorem 13): for `n ≥ 4`, any inductive strategy
  `S` of length `n` with `S n ≠ finRotate n` solves strictly fewer than `2^n - 2n - 2`
  permutations in three guesses with first correct position at guess two.
* `permWordleCoeff_three_lt_cyclicShift` (Theorem 7): among inductive strategies of length
  `n ≥ 4`, the cyclic shift strategy uniquely maximizes the number of three-guess solves.
* `card_firstCorrectAt_two_cyclicShiftLeft_lt` (Theorem 16): for `n ≥ 4`, any inductive strategy
  `S` of length `n` with `S n ≠ (finRotate n).symm` solves strictly more permutations in three
  guesses with first correct position at guess two than the left cyclic shift strategy.
* `permWordleCoeff_three_cyclicShiftLeft_lt` (Theorem 14): among inductive strategies of length
  `n ≥ 4`, the left cyclic shift strategy uniquely minimizes the number of three-guess solves.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem finRotate_val_of_lt {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    (finRotate n k).val = k.val + 1 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    exact coe_finRotate_of_ne_last (Fin.ne_of_val_ne (by simp [Fin.last]; omega))

private theorem finRotate_val_of_eq {n : ℕ} (k : Fin n) (hk : k.val + 1 = n) :
    (finRotate n k).val = 0 := by
  cases n with
  | zero => exact k.elim0
  | succ m =>
    have hlast : k = Fin.last m := by ext; simp [Fin.last]; omega
    rw [hlast, finRotate_last]; rfl

private theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : finRotate n k ≠ k := by
  rw [← Equiv.Perm.mem_support, support_finRotate_of_le hn]
  exact mem_univ k

private def pShift {n : ℕ} (I : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  (finRotate I.card).extendDomain (I.orderIsoOfFin rfl).toEquiv

private theorem pShift_apply_orderEmb {n : ℕ} (I : Finset (Fin n)) (a : Fin I.card) :
    pShift I (I.orderEmbOfFin rfl a) = I.orderEmbOfFin rfl (finRotate I.card a) := by
  simpa [pShift] using
    Equiv.Perm.extendDomain_apply_image (finRotate I.card) (I.orderIsoOfFin rfl).toEquiv a

private theorem pShift_outside {n : ℕ} (I : Finset (Fin n)) {i : Fin n} (hi : i ∉ I) :
    pShift I i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ hi

private theorem pShift_mem_ne {n : ℕ} (I : Finset (Fin n)) (hI : 2 ≤ I.card) {i : Fin n}
    (hi : i ∈ I) : pShift I i ∈ I ∧ pShift I i ≠ i := by
  let e := I.orderEmbOfFin rfl
  obtain ⟨a, rfl⟩ : i ∈ Set.range e := I.range_orderEmbOfFin rfl ▸ hi
  rw [pShift_apply_orderEmb]
  exact ⟨I.orderEmbOfFin_mem rfl _, fun h => finRotate_ne_self hI a (e.injective h)⟩

private theorem pShift_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    pShift ({a, b} : Finset (Fin n)) a = b := by
  have hcard : ({a, b} : Finset (Fin n)).card = 2 := card_pair hab
  have hmem := pShift_mem_ne ({a, b} : Finset (Fin n)) (by omega) (mem_insert_self a {b})
  rcases mem_insert.mp hmem.1 with h | h
  · exact (hmem.2 h).elim
  · exact mem_singleton.mp h

private theorem pShift_eq_finRotate_of_mem {n : ℕ} (I : Finset (Fin n))
    {i : Fin n} (hi : i ∈ I) (hrot : finRotate n i ∈ I) :
    pShift I i = finRotate n i := by
  let e := I.orderEmbOfFin rfl
  obtain ⟨a, rfl⟩ : i ∈ Set.range e := I.range_orderEmbOfFin rfl ▸ hi
  obtain ⟨b, hb⟩ : finRotate n (e a) ∈ Set.range e := I.range_orderEmbOfFin rfl ▸ hrot
  rw [pShift_apply_orderEmb, ← hb]
  congr 1
  by_cases ha : (e a).val + 1 < n
  · have hval : (e b).val = (e a).val + 1 :=
      (congrArg Fin.val hb).trans (finRotate_val_of_lt (e a) ha)
    have hab : a < b := e.lt_iff_lt.mp (by change (e a).val < (e b).val; omega)
    have ha_lt : a.val + 1 < I.card := by omega
    have hrot_a : (finRotate I.card a).val = a.val + 1 := finRotate_val_of_lt a ha_lt
    have hle : finRotate I.card a ≤ b := by change (finRotate I.card a).val ≤ b.val; omega
    by_contra hne
    have hlt : finRotate I.card a < b := lt_of_le_of_ne hle hne
    have h1 : e a < e (finRotate I.card a) := e.strictMono (by
      change a.val < (finRotate I.card a).val; omega)
    have h2 : e (finRotate I.card a) < e b := e.strictMono hlt
    have h1' : (e a).val < (e (finRotate I.card a)).val := h1
    have h2' : (e (finRotate I.card a)).val < (e b).val := h2
    omega
  · have hval : (e b).val = 0 :=
      (congrArg Fin.val hb).trans (finRotate_val_of_eq (e a) (by omega))
    have hb0 : b.val = 0 := by
      by_contra hne
      have h0 : (⟨0, by omega⟩ : Fin I.card) < b := by change 0 < b.val; omega
      have hlt : (e ⟨0, by omega⟩).val < (e b).val := e.strictMono h0
      omega
    have ha_last : a.val + 1 = I.card := by
      by_contra hne
      have hlt_a : a < ⟨a.val + 1, by omega⟩ := by change a.val < a.val + 1; omega
      have hlt_e : (e a).val < (e ⟨a.val + 1, by omega⟩).val := e.strictMono hlt_a
      have hbound := (e ⟨a.val + 1, by omega⟩).isLt
      omega
    have hrot_a : (finRotate I.card a).val = 0 := finRotate_val_of_eq a ha_last
    exact Fin.ext (by omega)

private theorem pShift_triple_succ {n : ℕ} {x z : Fin n} (hxz : x ≠ z)
    (hjz : finRotate n x ≠ z) :
    let j := finRotate n x
    pShift ({x, j, z} : Finset (Fin n)) x = j ∧
      pShift ({x, j, z} : Finset (Fin n)) j = z ∧
      pShift ({x, j, z} : Finset (Fin n)) z = x := by
  intro j
  let I : Finset (Fin n) := {x, j, z}
  have hx : x ∈ I := by simp [I]
  have hj : j ∈ I := by simp [I]
  have hz : z ∈ I := by simp [I]
  have hcard : 2 ≤ I.card := one_lt_card.mpr ⟨x, hx, z, hz, hxz⟩
  have h₁ : pShift I x = j := pShift_eq_finRotate_of_mem I hx hj
  -- The shift is injective and has no fixed points in I, so the other two images are forced.
  have h₃ : pShift I z = x := by
    obtain ⟨hm, hne⟩ := pShift_mem_ne I hcard hz
    have hnj : pShift I z ≠ j := fun h => hxz ((pShift I).injective (h₁.trans h.symm))
    simpa [I, hnj, hne] using hm
  refine ⟨h₁, ?_, h₃⟩
  obtain ⟨hm, hne⟩ := pShift_mem_ne I hcard hj
  have hnx : pShift I j ≠ x := fun h => hjz ((pShift I).injective (h.trans h₃.symm))
  simpa [I, hnx, hne] using hm

private theorem cycle_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (hsupp : σ.support = univ)
    (i : Fin n) : σ i ≠ i := by
  have hi : i ∈ σ.support := by rw [hsupp]; exact mem_univ i
  exact Equiv.Perm.mem_support.mp hi

private theorem cycle_sq_apply_ne {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (hcyc : σ.IsCycle) (hsupp : σ.support = univ) (i : Fin n) : σ (σ i) ≠ i := by
  have hlt : 2 < orderOf σ := by
    rw [hcyc.orderOf, hsupp, card_univ, Fintype.card_fin]
    omega
  have hsupp₂ := (hcyc.support_pow_of_pos_of_lt_orderOf (by decide) hlt).trans hsupp
  simpa [sq] using cycle_apply_ne (σ ^ 2) hsupp₂ i

private theorem exists_equiv_conj_finRotate {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hcyc : σ.IsCycle) (hsupp : σ.support = univ) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, e (finRotate n k) = σ (e k) := by
  obtain ⟨e, he⟩ := (isCycle_finRotate_of_le hn).isConj hcyc
    (by rw [support_finRotate_of_le hn, hsupp])
  exact ⟨e.val, Equiv.congr_fun he.eq⟩

private def validSubsets {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun I => 2 ≤ I.card ∧ I.card < n ∧ ∀ i ∈ I, pShift I i ≠ σ i

private def thirdPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    Equiv.Perm (Fin n) :=
  (pShift I).symm.trans σ

private def missesOf {n : ℕ} (σ π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => σ i ≠ π i

private theorem missesOf_thirdPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n))
    (hI : 2 ≤ I.card) : missesOf σ (thirdPerm σ I) = I := by
  ext i
  simp only [missesOf, mem_filter, mem_univ, true_and, thirdPerm, Equiv.trans_apply, ne_eq,
    Equiv.apply_eq_iff_eq, eq_comm (a := i), Equiv.symm_apply_eq]
  by_cases hi : i ∈ I
  · simpa [hi, eq_comm] using (pShift_mem_ne I hI hi).2
  · simp [hi, pShift_outside I hi]

private theorem derangement_thirdPerm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, σ i ≠ i) (I : Finset (Fin n)) :
    (∀ j, thirdPerm σ I j ≠ j) ↔ ∀ i ∈ I, pShift I i ≠ σ i := by
  have hfix : ∀ i : Fin n, thirdPerm σ I (pShift I i) = σ i := fun i => by simp [thirdPerm]
  constructor
  · intro hd i _ h
    exact hd (pShift I i) (by rw [hfix, h])
  · intro hgood j hj
    obtain ⟨i, rfl⟩ := (pShift I).surjective j
    rw [hfix] at hj
    by_cases hi : i ∈ I
    · exact hgood i hi hj.symm
    · exact hσ i (hj.trans (pShift_outside I hi))

private theorem card_solvedIn_three_firstCorrectAt_two_eq_validSubsets (n : ℕ)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S) :
    Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} =
      (validSubsets (S n).symm).card := by
  let σ : Equiv.Perm (Fin n) := (S n).symm
  have hσ_supp : σ.support = univ := (Equiv.Perm.support_inv (S n)).trans hS.2.2
  have hσ : ∀ i, σ i ≠ i := cycle_apply_ne σ hσ_supp
  have hguess2 : ∀ π : Equiv.Perm (Fin n), (∀ i, π i ≠ i) →
      (missesOf σ π).card < n →
      permWordleGuess S π 2 = ⇑(thirdPerm σ (missesOf σ π)) := by
    intro π hπ hlt
    rw [permWordleGuess_succ S π 1, permWordleGuess_one_of_forall_ne S π hπ]
    change permuteAlong (missesOf σ π) rfl (S (missesOf σ π).card) σ = _
    rw [hS.1 _ hlt]
    funext i
    by_cases hi : i ∈ missesOf σ π
    · simp [thirdPerm, permuteAlong, pShift, hi, Equiv.Perm.extendDomain_symm,
        Equiv.Perm.extendDomain_apply_subtype _ _ hi]
    · simp [thirdPerm, permuteAlong, pShift, hi, Equiv.Perm.extendDomain_symm,
        Equiv.Perm.extendDomain_apply_not_subtype _ _ hi]
  have hlt_iff (π : Equiv.Perm (Fin n)) : (missesOf σ π).card < n ↔ ∃ k, σ k = π k := by
    simpa [missesOf, ne_eq, eq_univ_iff_forall, not_forall] using
      (missesOf σ π).card_lt_iff_ne_univ
  have hiff : ∀ π : Equiv.Perm (Fin n),
      (PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2) ↔
        π ∈ thirdPerm σ '' (validSubsets σ : Set (Finset (Fin n))) := by
    intro π
    constructor
    · rintro ⟨hsolve, hfirst⟩
      have hπ : ∀ i, π i ≠ i := fun i h => hfirst.2.2 0 (by omega) i h.symm
      have hg1 : permWordleGuess S π 1 = ⇑σ := permWordleGuess_one_of_forall_ne S π hπ
      have hlt := (hlt_iff π).mpr (by rw [← hg1]; exact hfirst.2.1)
      obtain ⟨hsolved, hne⟩ := (permWordleSolvedIn_succ_succ_iff S π 1).mp hsolve
      have hcard2 : 2 ≤ (missesOf σ π).card := by
        have heq : missesOf σ π = (π⁻¹ * σ).support := by
          ext i
          simp only [missesOf, mem_filter, mem_univ, true_and, Equiv.Perm.mem_support,
            Equiv.Perm.mul_apply, ne_eq, Equiv.Perm.inv_eq_iff_eq]
        rw [heq]
        exact Equiv.Perm.two_le_card_support_of_ne_one fun h =>
          hne (by rw [hg1, inv_mul_eq_one.mp h])
      rw [hguess2 π hπ hlt] at hsolved
      have heq : thirdPerm σ (missesOf σ π) = π := Equiv.ext (congrFun hsolved)
      refine ⟨missesOf σ π, mem_filter.mpr ⟨mem_univ _, hcard2, hlt, ?_⟩, heq⟩
      exact (derangement_thirdPerm_iff σ hσ _).mp (heq.symm ▸ hπ)
    · rintro ⟨I, hI, rfl⟩
      rcases (mem_filter.mp hI).2 with ⟨hcard2, hlt, hgood⟩
      have hπ : ∀ j, thirdPerm σ I j ≠ j := (derangement_thirdPerm_iff σ hσ I).mpr hgood
      have hmiss : missesOf σ (thirdPerm σ I) = I := missesOf_thirdPerm σ I hcard2
      have hg1 : permWordleGuess S (thirdPerm σ I) 1 = ⇑σ :=
        permWordleGuess_one_of_forall_ne S _ hπ
      have hg2 : permWordleGuess S (thirdPerm σ I) 2 = ⇑(thirdPerm σ I) := by
        rw [hguess2 _ hπ (hmiss.symm ▸ hlt), hmiss]
      have hne1 : permWordleGuess S (thirdPerm σ I) 1 ≠ ⇑(thirdPerm σ I) := by
        rw [hg1]
        intro heq
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < I.card)
        rw [← hmiss] at hx
        exact (mem_filter.mp hx).2 (congrFun heq x)
      refine ⟨(permWordleSolvedIn_succ_succ_iff S _ 1).mpr ⟨hg2, hne1⟩,
        by omega, ?_, ?_⟩
      · rw [show 2 - 1 = 1 from rfl, hg1, ← hlt_iff, hmiss]
        exact hlt
      · intro j hj k
        obtain rfl : j = 0 := by omega
        exact (hπ k).symm
  have hinv : Set.LeftInvOn (missesOf σ) (thirdPerm σ) ↑(validSubsets σ) :=
    fun I hI => missesOf_thirdPerm σ I (mem_filter.mp hI).2.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_image_of_injOn hinv.injOn,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

private theorem permWordleCoeff_three_eq_sum (n : ℕ) (S : (m : ℕ) → Equiv.Perm (Fin m)) :
    permWordleCoeff S n 3 =
      Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 3} := by
  classical
  let solved := univ.filter fun π : Equiv.Perm (Fin n) => PermWordleSolvedIn S π 3
  let hit (j : ℕ) (π : Equiv.Perm (Fin n)) := ∃ k, permWordleGuess S π j k = π k
  simp only [permWordleCoeff, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_filter_add_card_filter_not (s := solved) (hit 0),
    ← card_filter_add_card_filter_not (s := solved.filter fun π => ¬hit 0 π) (hit 1),
    ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    apply congrArg Finset.card
    ext π
    simp only [solved, mem_filter, mem_univ, true_and, and_assoc]
    refine and_congr_right fun hπ => ?_
  · simp [hit, PermWordleFirstCorrectAt]
  · simp [hit, PermWordleFirstCorrectAt, and_comm]
  · -- The first guess missed some position, which the third guess gets right.
    obtain ⟨k, _⟩ := Function.ne_iff.mp (hπ.2.2 0 (by decide))
    have hhit : ∃ k, permWordleGuess S π 2 k = π k := ⟨k, congrFun hπ.2.1 k⟩
    simp [hit, PermWordleFirstCorrectAt, hhit, Nat.le_one_iff_eq_zero_or_eq_one, or_imp, forall_and]

/-- **Upper bound on three-guess solves first correct at guess two.** Let $n \ge 4$ and let $S$
be an inductive strategy of length $n$ whose component $S[n]$ is not the cyclic shift
$j \mapsto j + 1 \bmod n$ of $\{0, \dots, n-1\}$. Then fewer than $2^n - 2n - 2$ permutations
$\pi$ of $\{0, \dots, n-1\}$ are guessed by $S$ in exactly three guesses with the second guess
being the first guess that has a correct position.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 13 (`jis-2026-26.1.7-thm-13`). -/
public theorem card_solvedIn_three_firstCorrectAt_two_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ finRotate n) :
    Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} < 2 ^ n - 2 * n - 2 := by
  rw [card_solvedIn_three_firstCorrectAt_two_eq_validSubsets n S hS]
  let σ : Equiv.Perm (Fin n) := (S n).symm
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.support = univ := (Equiv.Perm.support_inv (S n)).trans hS.2.2
  have hσ_ne : ∀ i, σ i ≠ i := cycle_apply_ne σ hσ_supp
  have hσ_sq : ∀ i, σ (σ i) ≠ i := cycle_sq_apply_ne hn σ hσ_cyc hσ_supp
  have hσ_nrot : σ ≠ (finRotate n).symm := fun h =>
    hne (by rw [← Equiv.symm_symm (S n)]; exact (congrArg Equiv.symm h).trans (Equiv.symm_symm _))
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, σ i ≠ (finRotate n).symm i := by
    by_contra hall; push Not at hall
    exact hσ_nrot (Equiv.ext hall)
  have hrot_ne_i0 : finRotate n (σ i₀) ≠ i₀ := fun h =>
    hi₀ ((finRotate n).symm_apply_eq.mpr h.symm).symm
  have hrot_ne_σ : finRotate n (σ i₀) ≠ σ i₀ := finRotate_ne_self (by omega) (σ i₀)
  let mid : Finset (Finset (Fin n)) := univ.filter fun I => 2 ≤ I.card ∧ I.card < n
  let pairs : Finset (Finset (Fin n)) := univ.image fun i : Fin n => ({i, σ i} : Finset (Fin n))
  let bad3 : Finset (Fin n) := {σ i₀, finRotate n (σ i₀), i₀}
  have hbad3_card : bad3.card = 3 :=
    card_triple_eq_three_iff.mpr ⟨hrot_ne_σ.symm, hσ_ne i₀, hrot_ne_i0⟩
  have hpairs_card : pairs.card = n := by
    rw [card_image_of_injective _ (fun a b hab => ?_), card_univ, Fintype.card_fin]
    have hp : ({a, σ a} : Set (Fin n)) = {b, σ b} := by
      simpa using congrArg (fun I : Finset (Fin n) => (I : Set (Fin n))) hab
    rcases Set.pair_eq_pair_iff.mp hp with h | ⟨rfl, h⟩
    · exact h.1
    · exact (hσ_sq b h).elim
  have hbad3_notin : bad3 ∉ pairs := by
    intro hmem
    obtain ⟨a, _, ha⟩ := mem_image.mp hmem
    have h2 : bad3.card = 2 := by rw [← ha, card_pair (hσ_ne a).symm]
    omega
  have hforb_sub : insert bad3 pairs ⊆ mid := by
    intro I hI
    rcases mem_insert.mp hI with rfl | hmem
    · exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
      have hc : ({a, σ a} : Finset (Fin n)).card = 2 := card_pair (hσ_ne a).symm
      exact mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩
  have hdisj : Disjoint (validSubsets σ) (insert bad3 pairs) := by
    rw [disjoint_left]
    intro I hI hbad
    have hgood := (mem_filter.mp hI).2.2.2
    rcases mem_insert.mp hbad with rfl | hmem
    · exact hgood i₀ (by simp [bad3]) (pShift_triple_succ (hσ_ne i₀) hrot_ne_i0).2.2
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
      exact hgood a (mem_insert_self _ _) (pShift_pair (hσ_ne a).symm)
  have hmid_card : mid.card = 2 ^ n - (n + 2) := by
    have heq : mid = (insert univ (insert ∅ (powersetCard 1 (univ : Finset (Fin n)))))ᶜ := by
      ext I
      simp only [mid, mem_filter, mem_univ, true_and, mem_compl, mem_insert,
        mem_powersetCard_univ, ← card_eq_zero, ← card_eq_iff_eq_univ, Fintype.card_fin]
      have hle : I.card ≤ n := by simpa using card_le_univ I
      omega
    rw [heq, card_compl, card_insert_of_notMem (by
      simp only [mem_insert, ← card_eq_zero, mem_powersetCard_univ, card_univ, Fintype.card_fin]
      omega), card_insert_of_notMem (by simp), card_powersetCard]
    simp [Nat.add_assoc]
  have hsub_union : validSubsets σ ∪ insert bad3 pairs ⊆ mid := by
    refine union_subset (fun I hI => ?_) hforb_sub
    rcases (mem_filter.mp hI).2 with ⟨h2, hlt, _⟩
    exact mem_filter.mpr ⟨mem_univ _, h2, hlt⟩
  have hle := card_le_card hsub_union
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem hbad3_notin, hpairs_card,
    hmid_card] at hle
  change (validSubsets σ).card < 2 ^ n - 2 * n - 2
  omega

/-- For `n ≥ 4` and inductive strategies `S` and `T` of length `n`, if `S` has strictly fewer
three-guess solves first correct at guess two than `T`, then `S` has strictly fewer three-guess
solves in total than `T`. -/
private theorem permWordleCoeff_three_lt_of_firstCorrectAt_two_lt {n : ℕ} (hn : 4 ≤ n)
    {S T : (m : ℕ) → Equiv.Perm (Fin m)}
    (hS : IsInductivePermWordleStrategy n S) (hT : IsInductivePermWordleStrategy n T)
    (hlt : Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} <
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn T π 3 ∧ PermWordleFirstCorrectAt T π 2}) :
    permWordleCoeff S n 3 < permWordleCoeff T n 3 := by
  have h₁ := Nat.cast_injective (R := ℚ) ((card_solvedIn_three_firstCorrectAt_one n hn S hS.1).trans
    (card_solvedIn_three_firstCorrectAt_one n hn T hT.1).symm)
  rw [permWordleCoeff_three_eq_sum n S, permWordleCoeff_three_eq_sum n T, h₁,
    card_solvedIn_three_firstCorrectAt_three n hn S hS.2.1 hS.2.2,
    card_solvedIn_three_firstCorrectAt_three n hn T hT.2.1 hT.2.2]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left hlt _) _

/-- **Cyclic shift maximizes three-guess solves among inductive strategies.** Let $n \ge 4$ and let
$S$ be an inductive strategy of length $n$ whose component $S[n]$ is not the rotation
$i \mapsto i + 1 \pmod n$. Then strictly fewer permutations of $\{0, \dots, n-1\}$ are guessed in
exactly three guesses with $S$ than with the cyclic shift strategy.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 7 (`jis-2026-26.1.7-thm-7`). -/
public theorem permWordleCoeff_three_lt_cyclicShift (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ finRotate n) :
    permWordleCoeff S n 3 < permWordleCoeff cyclicShiftStrategy n 3 := by
  refine permWordleCoeff_three_lt_of_firstCorrectAt_two_lt hn hS
    ⟨fun _ _ => rfl, isCycle_finRotate_of_le (by omega), support_finRotate_of_le (by omega)⟩ ?_
  rw [card_solvedIn_three_firstCorrectAt_two_cyclicShift n hn]
  exact card_solvedIn_three_firstCorrectAt_two_lt n hn S hS hne

/-- For `n ≥ 2`, the left cyclic shift strategy at `n` is inductive of length `n`. -/
private theorem isInductive_cyclicShiftLeftStrategy {n : ℕ} (hn : 2 ≤ n) :
    IsInductivePermWordleStrategy n (cyclicShiftLeftStrategy n) := by
  refine ⟨fun _ hm => cyclicShiftLeftStrategy_of_ne hm.ne, ?_⟩
  rw [cyclicShiftLeftStrategy_self]
  exact ⟨(isCycle_finRotate_of_le hn).inv,
    (Equiv.Perm.support_inv (finRotate n)).trans (support_finRotate_of_le hn)⟩

/-- **Among inductive strategies, cyclic shift left minimizes three-guess solves first correct at
guess two.** Let $n \ge 4$ and let $S$ be an inductive strategy of length $n$ whose component
$S[n]$ is not the left cyclic shift $i \mapsto i - 1 \pmod n$ of $\{0, \dots, n-1\}$. Let
$\mathrm{CSL}_n$ be the cyclic shift left strategy, whose component on $n$ positions is the left
cyclic shift and whose component on $m \ne n$ positions is the rotation $i \mapsto i + 1 \pmod m$.
Then the number of permutations $\pi$ of $\{0, \dots, n-1\}$ that $\mathrm{CSL}_n$ guesses in
exactly three guesses, with the second guess being the first guess that has a correct position,
is strictly smaller than the number of permutations $\pi$ that $S$ guesses in exactly three
guesses with the second guess being the first guess that has a correct position.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 16 (`jis-2026-26.1.7-thm-16`). -/
public theorem card_firstCorrectAt_two_cyclicShiftLeft_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ (finRotate n).symm) :
    Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn (cyclicShiftLeftStrategy n) π 3 ∧
          PermWordleFirstCorrectAt (cyclicShiftLeftStrategy n) π 2} <
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} := by
  rw [card_solvedIn_three_firstCorrectAt_two_eq_validSubsets n (cyclicShiftLeftStrategy n)
      (isInductive_cyclicShiftLeftStrategy (by omega)),
    card_solvedIn_three_firstCorrectAt_two_eq_validSubsets n S hS,
    cyclicShiftLeftStrategy_self, Equiv.symm_symm]
  let σ : Equiv.Perm (Fin n) := (S n).symm
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.support = univ := (Equiv.Perm.support_inv (S n)).trans hS.2.2
  have hσ_ne : ∀ i, σ i ≠ i := cycle_apply_ne σ hσ_supp
  have hσ_sq : ∀ i, σ (σ i) ≠ i := cycle_sq_apply_ne hn σ hσ_cyc hσ_supp
  have hσ_nrot : σ ≠ finRotate n := fun h =>
    hne (by rw [← Equiv.symm_symm (S n)]; exact congrArg Equiv.symm h)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, σ i ≠ finRotate n i := by
    by_contra hall; push Not at hall
    exact hσ_nrot (Equiv.ext hall)
  have hrot_ne_i0 : finRotate n i₀ ≠ i₀ := finRotate_ne_self (by omega) i₀
  let indep : Finset (Finset (Fin n)) :=
    univ.filter fun I => 2 ≤ I.card ∧ I.card < n ∧ ∀ i ∈ I, σ i ∉ I
  obtain ⟨e, he⟩ := exists_equiv_conj_finRotate (by omega) σ hσ_cyc hσ_supp
  have hcard_eq : (validSubsets (finRotate n)).card = indep.card := by
    refine card_equiv e.finsetCongr fun I => ?_
    simp only [validSubsets, indep, mem_filter, mem_univ, true_and,
      Equiv.finsetCongr_apply, card_map]
    refine and_congr_right fun h2 => and_congr_right fun _ => ?_
    rw [forall_mem_map]
    simp only [Equiv.coe_toEmbedding, ← he, mem_map_equiv, Equiv.symm_apply_apply]
    exact ⟨fun h i hi hrot => h i hi (pShift_eq_finRotate_of_mem I hi hrot),
      fun h i hi hshift => h i hi (hshift ▸ (pShift_mem_ne I h2 hi).1)⟩
  rw [hcard_eq]
  apply card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun I hI => ?_, ?_⟩
  · rcases (mem_filter.mp hI).2 with ⟨h2, hlt, hind⟩
    refine mem_filter.mpr ⟨mem_univ _, h2, hlt, fun i hi hshift => ?_⟩
    exact hind i hi (hshift ▸ (pShift_mem_ne I h2 hi).1)
  · intro heq
    let J₃ : Finset (Fin n) := {i₀, finRotate n i₀, σ i₀}
    have hJ₃_card : J₃.card = 3 :=
      card_triple_eq_three_iff.mpr ⟨hrot_ne_i0.symm, (hσ_ne i₀).symm, hi₀.symm⟩
    have hJ₃_valid : J₃ ∈ validSubsets σ := by
      refine mem_filter.mpr ⟨mem_univ _, by omega, by omega, fun x hx => ?_⟩
      have hsh := pShift_triple_succ (hσ_ne i₀).symm hi₀.symm
      rcases mem_insert.mp hx with rfl | hx1
      · rw [hsh.1]; exact hi₀.symm
      · rcases mem_insert.mp hx1 with rfl | hx2
        · rw [hsh.2.1]; exact fun h => hrot_ne_i0 (σ.injective h.symm)
        · rw [mem_singleton.mp hx2, hsh.2.2]; exact (hσ_sq i₀).symm
    have hJ₃_indep : J₃ ∈ indep := heq ▸ hJ₃_valid
    exact (mem_filter.mp hJ₃_indep).2.2.2 i₀ (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))

/-- **Cyclic shift left minimizes three-guess solves among inductive strategies.** Let $n \ge 4$
and let $S$ be an inductive strategy of length $n$ whose component $S[n]$ is not the left cyclic
shift $i \mapsto i - 1 \pmod n$. Then strictly fewer permutations of $\{0, \dots, n-1\}$ are
guessed in exactly three guesses with the cyclic shift left strategy $\mathrm{CSL}_n$ than with
$S$.

Source: Aurora Hiveley, *Experimenting with Permutation Wordle*, Journal of Integer Sequences 29
(2026), Article 26.1.7, Theorem 14 (`jis-2026-26.1.7-thm-14`). -/
public theorem permWordleCoeff_three_cyclicShiftLeft_lt (n : ℕ) (hn : 4 ≤ n)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S)
    (hne : S n ≠ (finRotate n).symm) :
    permWordleCoeff (cyclicShiftLeftStrategy n) n 3 < permWordleCoeff S n 3 := by
  exact permWordleCoeff_three_lt_of_firstCorrectAt_two_lt hn
    (isInductive_cyclicShiftLeftStrategy (by omega)) hS
    (card_firstCorrectAt_two_cyclicShiftLeft_lt n hn S hS hne)

end

end MetaMathlibExt
