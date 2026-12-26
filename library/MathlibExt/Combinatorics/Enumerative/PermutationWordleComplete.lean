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
import Mathlib.Tactic.FinCases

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
  intro h
  have hv := congrArg Fin.val h
  by_cases hk : k.val + 1 < n
  · rw [finRotate_val_of_lt k hk] at hv; omega
  · rw [finRotate_val_of_eq k (by omega)] at hv; omega

private theorem support_finRotate_eq_univ {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm.supportFinset (finRotate n) = univ := by
  ext i
  simp only [Equiv.Perm.mem_supportFinset_iff, mem_univ, iff_true]
  exact finRotate_ne_self hn i

private theorem finRotate_pow_val {n : ℕ} (hn : 1 ≤ n) (d : ℕ) (i : Fin n) :
    ((finRotate n ^ d) i).val = (i.val + d) % n := by
  induction d with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ d ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    set j := (finRotate n ^ d) i
    by_cases hj : j.val + 1 < n
    · rw [finRotate_val_of_lt j hj, ih]
      have hlt : (i.val + d) % n + 1 < n := by omega
      rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, Nat.add_mod (i.val + d) 1 n,
        Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt hlt]
    · rw [finRotate_val_of_eq j (by omega)]
      have hmod : (i.val + d) % n = n - 1 := by omega
      have hdiv : (i.val + (d + 1)) % n = 0 := by
        rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, Nat.add_mod, hmod]
        by_cases hn1 : n = 1
        · subst hn1; simp
        · rw [Nat.mod_eq_of_lt (show 1 < n by omega), show n - 1 + 1 = n by omega, Nat.mod_self]
      exact hdiv.symm

private theorem isCycle_finRotate_eq {n : ℕ} (hn : 2 ≤ n) : (finRotate n).IsCycle := by
  refine ⟨⟨0, by omega⟩, finRotate_ne_self hn ⟨0, by omega⟩, fun y _ => ?_⟩
  refine ⟨y.val, ?_⟩
  ext
  rw [zpow_natCast, finRotate_pow_val (by omega)]
  simp [Nat.mod_eq_of_lt y.isLt]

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

private theorem pShift_triple_of_lt {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    pShift ({a, b, c} : Finset (Fin n)) a = b ∧
      pShift ({a, b, c} : Finset (Fin n)) b = c ∧
      pShift ({a, b, c} : Finset (Fin n)) c = a := by
  let I : Finset (Fin n) := {a, b, c}
  have hac : a < c := lt_trans hab hbc
  have hcard : I.card = 3 := by
    rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
  let f : Fin 3 → Fin n := ![a, b, c]
  have hf_strict : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hf_mem : ∀ i : Fin 3, f i ∈ I := by
    intro i; fin_cases i <;> simp [I, f]
  have hE : ⇑(I.orderEmbOfFin rfl) = f ∘ Fin.cast hcard :=
    (Finset.orderEmbOfFin_unique rfl (fun i => hf_mem (Fin.cast hcard i))
      (hf_strict.comp (fun _ _ h => h))).symm
  have hstep : ∀ k : Fin 3, pShift I (f k) = f (finRotate 3 k) := by
    intro k
    have hk : f k = I.orderEmbOfFin rfl (Fin.cast hcard.symm k) := by
      rw [hE]; simp
    rw [hk, pShift_apply_orderEmb, hE]
    simp only [Function.comp_apply]
    congr 1
    ext
    fin_cases k
    · rw [Fin.val_cast, finRotate_val_of_lt _ (by simp [hcard])]; rfl
    · rw [Fin.val_cast, finRotate_val_of_lt _ (by simp [hcard])]; rfl
    · rw [Fin.val_cast, finRotate_val_of_eq _ (by simp [hcard])]; rfl
  exact ⟨by simpa [f] using hstep 0, by simpa [f] using hstep 1, by simpa [f] using hstep 2⟩

private theorem pShift_triple_after {n : ℕ} {x y : Fin n} (hxy : x ≠ y)
    (hkx : finRotate n y ≠ x) :
    pShift ({x, y, finRotate n y} : Finset (Fin n)) x = y := by
  set k := finRotate n y
  by_cases hy : y.val + 1 < n
  · have hk : k.val = y.val + 1 := finRotate_val_of_lt y hy
    by_cases hlt : x < y
    · have hyk : y < k := by change y.val < k.val; omega
      exact (pShift_triple_of_lt hlt hyk).1
    · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
      have hkx_lt : k < x := by
        change k.val < x.val
        have hne : k.val ≠ x.val := fun h => hkx (Fin.ext h)
        omega
      have hset : ({x, y, k} : Finset (Fin n)) = {y, k, x} := by ext z; simp; tauto
      rw [hset]
      exact (pShift_triple_of_lt (show y < k by change y.val < k.val; omega) hkx_lt).2.2
  · have hk : k.val = 0 := finRotate_val_of_eq y (by omega)
    have hkx_lt : k < x := by
      change k.val < x.val
      have hne : k.val ≠ x.val := fun h => hkx (Fin.ext h)
      omega
    have hxy_lt : x < y := by
      change x.val < y.val
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      omega
    have hset : ({x, y, k} : Finset (Fin n)) = {k, x, y} := by ext z; simp; tauto
    rw [hset]
    exact (pShift_triple_of_lt hkx_lt hxy_lt).2.1

private theorem pShift_triple_succ {n : ℕ} {x z : Fin n} (hxz : x ≠ z)
    (hjz : finRotate n x ≠ z) :
    let j := finRotate n x
    pShift ({x, j, z} : Finset (Fin n)) x = j ∧
      pShift ({x, j, z} : Finset (Fin n)) j = z ∧
      pShift ({x, j, z} : Finset (Fin n)) z = x := by
  intro j
  by_cases hx : x.val + 1 < n
  · have hj : j.val = x.val + 1 := finRotate_val_of_lt x hx
    have hxj : x < j := by change x.val < j.val; omega
    by_cases hlt : z < x
    · have hset : ({x, j, z} : Finset (Fin n)) = {z, x, j} := by ext u; simp; tauto
      rw [hset]
      have h := pShift_triple_of_lt hlt hxj
      exact ⟨h.2.1, h.2.2, h.1⟩
    · have hxz_lt : x < z := lt_of_le_of_ne (not_lt.mp hlt) hxz
      have hjz_lt : j < z := by
        change j.val < z.val
        have hne : j.val ≠ z.val := fun h => hjz (Fin.ext h)
        omega
      exact pShift_triple_of_lt hxj hjz_lt
  · have hj : j.val = 0 := finRotate_val_of_eq x (by omega)
    have hjz_lt : j < z := by
      change j.val < z.val
      have hne : j.val ≠ z.val := fun h => hjz (Fin.ext h)
      omega
    have hzx_lt : z < x := by
      change z.val < x.val
      have hne : z.val ≠ x.val := fun h => hxz (Fin.ext h.symm)
      omega
    have hset : ({x, j, z} : Finset (Fin n)) = {j, z, x} := by ext u; simp; tauto
    rw [hset]
    have h := pShift_triple_of_lt hjz_lt hzx_lt
    exact ⟨h.2.2, h.1, h.2.1⟩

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

private theorem cycle_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (hsupp : σ.supportFinset = univ)
    (i : Fin n) : σ i ≠ i := by
  have hi : i ∈ σ.supportFinset := by rw [hsupp]; exact mem_univ i
  exact Equiv.Perm.mem_supportFinset_iff.mp hi

private theorem cycle_orderOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (hcyc : σ.IsCycle)
    (hsupp : σ.supportFinset = univ) : orderOf σ = n := by
  rw [hcyc.orderOf, hsupp, card_univ, Fintype.card_fin]

private theorem cycle_pow_apply_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) (hcyc : σ.IsCycle)
    (hsupp : σ.supportFinset = univ) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (i : Fin n) :
    (σ ^ k) i ≠ i := by
  intro heq
  have h1 : σ ^ k = 1 := by
    have hsame : ∀ j : Fin n, σ.SameCycle i j := fun j =>
      hcyc.sameCycle (cycle_apply_ne σ hsupp i) (cycle_apply_ne σ hsupp j)
    ext j
    obtain ⟨m, rfl⟩ := hsame j
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_natCast, heq, Equiv.Perm.one_apply]
  have hdvd : orderOf σ ∣ k := orderOf_dvd_of_pow_eq_one h1
  rw [cycle_orderOf σ hcyc hsupp] at hdvd
  have hle : n ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

private theorem cycle_sq_apply_ne {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n))
    (hcyc : σ.IsCycle) (hsupp : σ.supportFinset = univ) (i : Fin n) : σ (σ i) ≠ i := by
  simpa [sq] using cycle_pow_apply_ne σ hcyc hsupp (by omega : 0 < 2) (by omega : 2 < n) i

private theorem exists_equiv_conj_finRotate {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    (hcyc : σ.IsCycle) (hsupp : σ.supportFinset = univ) :
    ∃ e : Fin n ≃ Fin n, ∀ k : Fin n, e (finRotate n k) = σ (e k) := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let f : Fin n → Fin n := fun k => (σ ^ k.val) x₀
  have hfinj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with hlt | heq | hlt
    · exfalso
      have hdiff : (σ ^ (b.val - a.val)) x₀ = x₀ := by
        apply (σ ^ a.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
        exact hab.symm
      exact cycle_pow_apply_ne σ hcyc hsupp (by omega) (by omega) x₀ hdiff
    · exact Fin.ext heq
    · exfalso
      have hdiff : (σ ^ (a.val - b.val)) x₀ = x₀ := by
        apply (σ ^ b.val).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le]
        exact hab
      exact cycle_pow_apply_ne σ hcyc hsupp (by omega) (by omega) x₀ hdiff
  let e : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨e, fun k => ?_⟩
  change (σ ^ (finRotate n k).val) x₀ = σ ((σ ^ k.val) x₀)
  by_cases hk : k.val + 1 < n
  · rw [finRotate_val_of_lt k hk, pow_succ', Equiv.Perm.mul_apply]
  · rw [finRotate_val_of_eq k (by omega)]
    have hord : σ ^ n = 1 := by
      have h := pow_orderOf_eq_one σ
      rwa [cycle_orderOf σ hcyc hsupp] at h
    have hk1 : k.val + 1 = n := by omega
    have hpow : σ ((σ ^ k.val) x₀) = (σ ^ n) x₀ := by
      have h1 : σ ^ (k.val + 1) = σ ^ n := congrArg (σ ^ ·) hk1
      rw [← h1, pow_succ', Equiv.Perm.mul_apply]
    rw [hpow, hord, pow_zero]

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

private theorem support_symm_eq {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.supportFinset (τ.symm : Equiv.Perm (Fin n)) = τ.supportFinset :=
  Equiv.Perm.supportFinset_inv τ

private theorem card_solvedIn_three_firstCorrectAt_two_eq_validSubsets (n : ℕ)
    (S : (m : ℕ) → Equiv.Perm (Fin m)) (hS : IsInductivePermWordleStrategy n S) :
    Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} =
      (validSubsets (S n).symm).card := by
  let σ : Equiv.Perm (Fin n) := (S n).symm
  have hσ_supp : σ.supportFinset = univ := (support_symm_eq (S n)).trans hS.2.2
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
  have hiff : ∀ π : Equiv.Perm (Fin n),
      (PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2) ↔
        ∃ I ∈ validSubsets σ, π = thirdPerm σ I := by
    intro π
    constructor
    · rintro ⟨hsolve, hfirst⟩
      have hπ : ∀ i, π i ≠ i := fun i h => hfirst.2.2 0 (by omega) i h.symm
      have hg1 : permWordleGuess S π 1 = ⇑σ := permWordleGuess_one_of_forall_ne S π hπ
      have hlt : (missesOf σ π).card < n := by
        obtain ⟨k, hk⟩ := hfirst.2.1
        rw [hg1] at hk
        have hsub : missesOf σ π ⊂ univ := by
          rw [ssubset_univ_iff]
          intro heq
          have hk' : k ∈ missesOf σ π := by rw [heq]; exact mem_univ k
          exact (mem_filter.mp hk').2 hk
        simpa [card_univ, Fintype.card_fin] using card_lt_card hsub
      have hsolve2 : permWordleGuess S π 2 = ⇑π ∧ permWordleGuess S π 1 ≠ ⇑π :=
        (permWordleSolvedIn_succ_succ_iff S π 1).mp hsolve
      have hne_σ : ⇑σ ≠ ⇑π := by rw [← hg1]; exact hsolve2.2
      have hcard2 : 2 ≤ (missesOf σ π).card := by
        by_contra hsmall
        have hle1 : (missesOf σ π).card ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · apply hne_σ
          funext i
          by_contra hi
          have hmem : i ∈ missesOf σ π := mem_filter.mpr ⟨mem_univ i, hi⟩
          rw [card_eq_zero.mp h0] at hmem
          exact notMem_empty i hmem
        · obtain ⟨k, hk⟩ := card_eq_one.mp h1
          have hmem : k ∈ missesOf σ π := by rw [hk]; exact mem_singleton_self k
          have hkne : σ k ≠ π k := (mem_filter.mp hmem).2
          have hother : ∀ j, j ≠ k → σ j = π j := by
            intro j hj
            by_contra hne
            have hj' : j ∈ missesOf σ π := mem_filter.mpr ⟨mem_univ j, hne⟩
            rw [hk] at hj'
            exact hj (mem_singleton.mp hj')
          have hbij : σ k = π k := by
            obtain ⟨j, hj⟩ := σ.surjective (π k)
            by_cases hjk : j = k
            · exact hjk ▸ hj
            · have := hother j hjk
              rw [hj] at this
              exact absurd (π.injective this.symm) hjk
          exact hkne hbij
      have hπ_eq : π = thirdPerm σ (missesOf σ π) := by
        apply Equiv.ext
        intro i
        have := congrFun hsolve2.1 i
        rw [hguess2 π hπ hlt] at this
        exact this.symm
      refine ⟨missesOf σ π, mem_filter.mpr ⟨mem_univ _, hcard2, hlt, ?_⟩, hπ_eq⟩
      exact (derangement_thirdPerm_iff σ hσ _).mp (hπ_eq ▸ hπ)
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
      · have hsub : I ≠ univ := fun h => by
          rw [h, card_univ, Fintype.card_fin] at hlt; omega
        obtain ⟨k, hk⟩ : ∃ k : Fin n, k ∉ I := by
          by_contra hall; push Not at hall
          exact hsub (eq_univ_of_forall hall)
        rw [← hmiss] at hk
        simp only [missesOf, mem_filter, mem_univ, true_and, not_not] at hk
        exact ⟨k, by rw [hg1]; exact hk⟩
      · intro j hj k
        have hj0 : j = 0 := by omega
        subst hj0
        exact (hπ k).symm
  let e : {I : Finset (Fin n) // I ∈ validSubsets σ} ≃
      {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} :=
    { toFun := fun ⟨I, hI⟩ => ⟨thirdPerm σ I, (hiff _).mpr ⟨I, hI, rfl⟩⟩
      invFun := fun ⟨π, hπ⟩ =>
        ⟨missesOf σ π, by
          obtain ⟨I, hI, rfl⟩ := (hiff π).mp hπ
          have h2 : 2 ≤ I.card := (mem_filter.mp hI).2.1
          rwa [missesOf_thirdPerm σ I h2]⟩
      left_inv := fun ⟨I, hI⟩ =>
        Subtype.ext (missesOf_thirdPerm σ I (mem_filter.mp hI).2.1)
      right_inv := fun ⟨π, hπ⟩ => by
        obtain ⟨I, hI, rfl⟩ := (hiff π).mp hπ
        have h2 : 2 ≤ I.card := (mem_filter.mp hI).2.1
        apply Subtype.ext
        dsimp only
        rw [missesOf_thirdPerm σ I h2] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem permWordleCoeff_three_eq_sum (n : ℕ) (S : (m : ℕ) → Equiv.Perm (Fin m)) :
    permWordleCoeff S n 3 =
      Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 2} +
        Nat.card {π : Equiv.Perm (Fin n) //
          PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 3} := by
  let A := {π : Equiv.Perm (Fin n) // PermWordleSolvedIn S π 3}
  let C (r : ℕ) := {π : Equiv.Perm (Fin n) //
    PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π r}
  let f : A → C 1 ⊕ (C 2 ⊕ C 3) := fun ⟨π, hsolve⟩ =>
    if h1 : ∃ k, permWordleGuess S π 0 k = π k then
      Sum.inl ⟨π, hsolve, by omega, h1, fun j hj => by omega⟩
    else if h2 : ∃ k, permWordleGuess S π 1 k = π k then
      Sum.inr (Sum.inl ⟨π, hsolve, by omega, h2, fun j hj k => by
        have hj0 : j = 0 := by omega
        subst hj0
        exact fun hk => h1 ⟨k, hk⟩⟩)
    else
      Sum.inr (Sum.inr ⟨π, hsolve, by omega,
        ⟨⟨0, by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have heq : permWordleGuess S π 0 = ⇑π := funext fun x => x.elim0
          exact hsolve.2.2 0 (by omega) heq⟩,
          congrFun hsolve.2.1 _⟩,
        fun j hj k hk => by
          have hj' : j = 0 ∨ j = 1 := by omega
          rcases hj' with rfl | rfl
          · exact h1 ⟨k, hk⟩
          · exact h2 ⟨k, hk⟩⟩)
  let g : C 1 ⊕ (C 2 ⊕ C 3) → A := fun s =>
    match s with
    | Sum.inl ⟨π, hsolve, _⟩ => ⟨π, hsolve⟩
    | Sum.inr (Sum.inl ⟨π, hsolve, _⟩) => ⟨π, hsolve⟩
    | Sum.inr (Sum.inr ⟨π, hsolve, _⟩) => ⟨π, hsolve⟩
  have hfg : Equiv A (C 1 ⊕ (C 2 ⊕ C 3)) :=
    { toFun := f
      invFun := g
      left_inv := fun ⟨π, hsolve⟩ => by
        dsimp [f]
        split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with ⟨π, hsolve, hfirst⟩ | ⟨π, hsolve, hfirst⟩ | ⟨π, hsolve, hfirst⟩
        · dsimp [f, g]
          have h1 : ∃ k, permWordleGuess S π 0 k = π k := hfirst.2.1
          simp [h1]
        · dsimp [f, g]
          have h1 : ¬ ∃ k, permWordleGuess S π 0 k = π k := fun ⟨k, hk⟩ =>
            hfirst.2.2 0 (by omega) k hk
          have h2 : ∃ k, permWordleGuess S π 1 k = π k := hfirst.2.1
          simp [h1, h2]
        · dsimp [f, g]
          have h1 : ¬ ∃ k, permWordleGuess S π 0 k = π k := fun ⟨k, hk⟩ =>
            hfirst.2.2 0 (by omega) k hk
          have h2 : ¬ ∃ k, permWordleGuess S π 1 k = π k := fun ⟨k, hk⟩ =>
            hfirst.2.2 1 (by omega) k hk
          simp [h1, h2] }
  rw [permWordleCoeff, Nat.card_congr hfg, Nat.card_sum, Nat.card_sum, add_assoc]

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
  have hσ_supp : σ.supportFinset = univ := (support_symm_eq (S n)).trans hS.2.2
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
  let bad3 : Finset (Fin n) := {i₀, σ i₀, finRotate n (σ i₀)}
  have hbad3_card : bad3.card = 3 := by
    rw [card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(hσ_ne i₀).symm, hrot_ne_i0.symm⟩),
      card_pair hrot_ne_σ.symm]
  have hpairs_card : pairs.card = n := by
    rw [card_image_of_injective _ (fun a b hab => ?_), card_univ, Fintype.card_fin]
    have ha : a ∈ ({b, σ b} : Finset (Fin n)) := hab ▸ mem_insert_self a {σ a}
    rcases mem_insert.mp ha with rfl | ha'
    · rfl
    · have ha_eq : a = σ b := mem_singleton.mp ha'
      have hσa : σ a ∈ ({b, σ b} : Finset (Fin n)) :=
        hab ▸ mem_insert_of_mem (mem_singleton_self (σ a))
      rcases mem_insert.mp hσa with h1 | h2
      · exact (hσ_sq b (ha_eq ▸ h1)).elim
      · exact (hσ_ne a ((mem_singleton.mp h2).trans ha_eq.symm)).elim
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
    · exact hgood i₀ (mem_insert_self _ _)
        (pShift_triple_after (hσ_ne i₀).symm hrot_ne_i0)
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
      exact hgood a (mem_insert_self _ _) (pShift_pair (hσ_ne a).symm)
  have hmid_card : mid.card = 2 ^ n - (n + 2) := by
    have hcompl : mid.card + (univ.filter fun I : Finset (Fin n) =>
        I.card = 0 ∨ I.card = 1 ∨ I.card = n).card = 2 ^ n := by
      have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
        (fun I : Finset (Fin n) => 2 ≤ I.card ∧ I.card < n)
      have htot : (univ : Finset (Finset (Fin n))).card = 2 ^ n := by
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [htot] at hpart
      have hfilt : (univ.filter fun I : Finset (Fin n) =>
          I.card = 0 ∨ I.card = 1 ∨ I.card = n) =
          (univ.filter fun I : Finset (Fin n) => ¬ (2 ≤ I.card ∧ I.card < n)) := by
        ext I
        simp only [mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt]
        have hle : I.card ≤ n := by simpa using card_le_univ I
        omega
      rw [hfilt]
      exact hpart
    have hbad_card : (univ.filter fun I : Finset (Fin n) =>
        I.card = 0 ∨ I.card = 1 ∨ I.card = n).card = n + 2 := by
      let S0 := univ.filter fun I : Finset (Fin n) => I.card = 0
      let S1 := univ.filter fun I : Finset (Fin n) => I.card = 1
      let Sn := univ.filter fun I : Finset (Fin n) => I.card = n
      have heq : (univ.filter fun I : Finset (Fin n) =>
          I.card = 0 ∨ I.card = 1 ∨ I.card = n) = S0 ∪ (S1 ∪ Sn) := by
        ext I; simp [S0, S1, Sn]
      have hd1 : Disjoint S1 Sn := by
        rw [disjoint_left]; intro I h1 hn'; simp only [S1, Sn, mem_filter] at h1 hn'; omega
      have hd0 : Disjoint S0 (S1 ∪ Sn) := by
        rw [disjoint_left]; intro I h0 h1n
        simp only [S0, S1, Sn, mem_union, mem_filter] at h0 h1n; omega
      have hS0 : S0.card = 1 := by
        have : S0 = {∅} := by ext I; simp [S0]
        rw [this, card_singleton]
      have hSn : Sn.card = 1 := by
        have : Sn = {univ} := by
          ext I
          simp only [Sn, mem_filter, mem_univ, true_and, mem_singleton]
          rw [← card_eq_iff_eq_univ, Fintype.card_fin]
        rw [this, card_singleton]
      have hS1 : S1.card = n := by
        have : S1 = univ.image (fun x : Fin n => ({x} : Finset (Fin n))) := by
          ext I; simp [S1, card_eq_one, eq_comm]
        rw [this, card_image_of_injective _ singleton_injective, card_univ, Fintype.card_fin]
      rw [heq, card_union_of_disjoint hd0, card_union_of_disjoint hd1, hS0, hS1, hSn]
      omega
    omega
  have hsub_union : validSubsets σ ∪ insert bad3 pairs ⊆ mid := by
    refine union_subset (fun I hI => ?_) hforb_sub
    rcases (mem_filter.mp hI).2 with ⟨h2, hlt, _⟩
    exact mem_filter.mpr ⟨mem_univ _, h2, hlt⟩
  have hle := card_le_card hsub_union
  rw [card_union_of_disjoint hdisj, card_insert_of_notMem hbad3_notin, hpairs_card,
    hmid_card] at hle
  have h2n : 2 * n + 3 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  change (validSubsets σ).card < 2 ^ n - 2 * n - 2
  omega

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
  rw [permWordleCoeff_three_eq_sum n S, permWordleCoeff_three_eq_sum n cyclicShiftStrategy]
  have h1 : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} =
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
          PermWordleFirstCorrectAt cyclicShiftStrategy π 1} := by
    exact_mod_cast (card_solvedIn_three_firstCorrectAt_one n hn S hS.1).trans
      (card_solvedIn_three_firstCorrectAt_one n hn cyclicShiftStrategy (fun _ _ => rfl)).symm
  have h3S : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 3} = 1 :=
    card_solvedIn_three_firstCorrectAt_three n hn S hS.2.1 hS.2.2
  have h3C : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
        PermWordleFirstCorrectAt cyclicShiftStrategy π 3} = 1 :=
    card_solvedIn_three_firstCorrectAt_three n hn cyclicShiftStrategy
      (isCycle_finRotate_eq (by omega)) (support_finRotate_eq_univ (by omega))
  have h2C : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn cyclicShiftStrategy π 3 ∧
        PermWordleFirstCorrectAt cyclicShiftStrategy π 2} = 2 ^ n - 2 * n - 2 :=
    card_solvedIn_three_firstCorrectAt_two_cyclicShift n hn
  have h2lt := card_solvedIn_three_firstCorrectAt_two_lt n hn S hS hne
  omega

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
  have hCSL : IsInductivePermWordleStrategy n (cyclicShiftLeftStrategy n) :=
    ⟨fun m hm => cyclicShiftLeftStrategy_of_ne hm.ne,
      by rw [cyclicShiftLeftStrategy_self]; exact (isCycle_finRotate_eq (by omega)).inv,
      by
        have hs : Equiv.Perm.supportFinset (cyclicShiftLeftStrategy n n) = univ := by
          rw [cyclicShiftLeftStrategy_self, support_symm_eq]
          exact support_finRotate_eq_univ (by omega)
        exact hs⟩
  rw [card_solvedIn_three_firstCorrectAt_two_eq_validSubsets n (cyclicShiftLeftStrategy n) hCSL,
    card_solvedIn_three_firstCorrectAt_two_eq_validSubsets n S hS,
    cyclicShiftLeftStrategy_self, Equiv.symm_symm]
  let σ : Equiv.Perm (Fin n) := (S n).symm
  have hσ_cyc : σ.IsCycle := hS.2.1.inv
  have hσ_supp : σ.supportFinset = univ := (support_symm_eq (S n)).trans hS.2.2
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
    refine card_bij (fun I _ => I.map e.toEmbedding) ?_ ?_ ?_
    · intro I hI
      rcases (mem_filter.mp hI).2 with ⟨h2, hlt, hgood⟩
      refine mem_filter.mpr ⟨mem_univ _, by simpa using h2, by simpa using hlt, ?_⟩
      intro x hx hσx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, hba⟩ := mem_map.mp hσx
      have hrot_eq : finRotate n a = b := e.injective ((he a).trans hba.symm)
      have hrot_mem : finRotate n a ∈ I := hrot_eq ▸ hb
      exact hgood a ha (pShift_eq_finRotate_of_mem I ha hrot_mem)
    · intro I₁ _ I₂ _ h
      ext a
      have ha := Finset.ext_iff.mp h (e a)
      simpa using ha
    · intro J hJ
      rcases (mem_filter.mp hJ).2 with ⟨h2, hlt, hind⟩
      let I := J.map e.symm.toEmbedding
      refine ⟨I, mem_filter.mpr ⟨mem_univ _, by simpa [I] using h2, by simpa [I] using hlt, ?_⟩, ?_⟩
      · intro a ha hshift
        have hrot_in : finRotate n a ∈ I := hshift ▸ (pShift_mem_ne I (by simpa [I] using h2) ha).1
        obtain ⟨x, hx, hxa⟩ := mem_map.mp ha
        obtain ⟨y, hy, hya⟩ := mem_map.mp hrot_in
        simp only [Equiv.coe_toEmbedding] at hxa hya
        have hσx : σ x = y := by
          have := he a
          rw [← hxa, Equiv.apply_symm_apply] at this
          rw [← this, hxa, ← hya, Equiv.apply_symm_apply]
        exact hind x hx (hσx ▸ hy)
      · ext x
        simp [I]
  rw [hcard_eq]
  apply card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun I hI => ?_, ?_⟩
  · rcases (mem_filter.mp hI).2 with ⟨h2, hlt, hind⟩
    refine mem_filter.mpr ⟨mem_univ _, h2, hlt, fun i hi hshift => ?_⟩
    exact hind i hi (hshift ▸ (pShift_mem_ne I h2 hi).1)
  · intro heq
    let J₃ : Finset (Fin n) := {i₀, finRotate n i₀, σ i₀}
    have hJ₃_card : J₃.card = 3 := by
      rw [card_insert_of_notMem (by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hrot_ne_i0.symm, (hσ_ne i₀).symm⟩),
        card_pair hi₀.symm]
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
  rw [permWordleCoeff_three_eq_sum n (cyclicShiftLeftStrategy n),
    permWordleCoeff_three_eq_sum n S]
  have h1 : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn (cyclicShiftLeftStrategy n) π 3 ∧
        PermWordleFirstCorrectAt (cyclicShiftLeftStrategy n) π 1} =
      Nat.card {π : Equiv.Perm (Fin n) //
        PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 1} := by
    exact_mod_cast (card_solvedIn_three_firstCorrectAt_one n hn (cyclicShiftLeftStrategy n)
      (fun m hm => cyclicShiftLeftStrategy_of_ne hm.ne)).trans
      (card_solvedIn_three_firstCorrectAt_one n hn S hS.1).symm
  have h3L : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn (cyclicShiftLeftStrategy n) π 3 ∧
        PermWordleFirstCorrectAt (cyclicShiftLeftStrategy n) π 3} = 1 :=
    card_solvedIn_three_firstCorrectAt_three n hn (cyclicShiftLeftStrategy n)
      (by rw [cyclicShiftLeftStrategy_self]; exact (isCycle_finRotate_eq (by omega)).inv)
      (by rw [cyclicShiftLeftStrategy_self, support_symm_eq]
          exact support_finRotate_eq_univ (by omega))
  have h3S : Nat.card {π : Equiv.Perm (Fin n) //
      PermWordleSolvedIn S π 3 ∧ PermWordleFirstCorrectAt S π 3} = 1 :=
    card_solvedIn_three_firstCorrectAt_three n hn S hS.2.1 hS.2.2
  have h2lt := card_firstCorrectAt_two_cyclicShiftLeft_lt n hn S hS hne
  omega

end

end MetaMathlibExt
