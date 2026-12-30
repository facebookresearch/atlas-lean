/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConsensusPatternsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to CONSENSUS PATTERNS

The reduction uses a family of strings indexed by vertex pairs. A tight bound on the total
Hamming distance forces a proper three-coloring. The strings are emitted in polynomial time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsensusPatterns

open ClosestSubstring (ClosestSubstringInstance substringAt)
open Finset

private def padding (n : ℕ) (i j : Fin n) : ℕ := 3 * n + n * i + j

private theorem padding_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin n => padding n p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have he : n * i.val + j.val = n * i'.val + j'.val := by
    simpa only [padding, Nat.add_assoc, Nat.add_left_cancel_iff] using h
  have hj := congrArg (fun a => a % n) he
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add,
    Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at hj
  have hi : i.val = i'.val := by
    nlinarith [Nat.zero_lt_of_lt i.isLt]
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private theorem sum_incident {n : ℕ} (a : Fin n) :
    (∑ i : Fin n, ∑ j : Fin n, if a = i ∨ a = j then 1 else 0) = 2 * n - 1 := by
  have inner (i : Fin n) :
      (∑ j : Fin n, if a = i ∨ a = j then 1 else 0) = if a = i then n else 1 := by
    by_cases h : a = i <;> simp [h]
  simp_rw [inner]
  rw [Finset.sum_ite]
  have he : ({i : Fin n | a = i} : Finset (Fin n)) = {a} := by ext i; simp [eq_comm]
  have hn : ({i : Fin n | ¬a = i} : Finset (Fin n)) = univ.erase a := by
    ext i
    simp [eq_comm]
  rw [he, hn]
  simp
  omega

private def rowLetter (n : ℕ) (es : List (ℕ × ℕ)) (i j : Fin n) (z : ℕ) : ℕ :=
  let b := z / (2 * n)
  if i = j ∨ (i.val, j.val) ∉ es ∨ b / 3 ≠ b % 3 then
    if z % (2 * n) = i then 3 * i + b / 3
    else if z % (2 * n) = j then 3 * j + b % 3
    else padding n i j
  else padding n i j

private def row (n : ℕ) (es : List (ℕ × ℕ)) (i j : Fin n) : List ℕ :=
  List.ofFn fun z : Fin (18 * n) => rowLetter n es i j z

private theorem rowLetter_cases {n : ℕ} {es : List (ℕ × ℕ)} {i j : Fin n} {z : ℕ}
    (hz : z < 18 * n) :
    rowLetter n es i j z = padding n i j ∨
      (rowLetter n es i j z < 3 * n ∧
        (rowLetter n es i j z / 3 = i ∨ rowLetter n es i j z / 3 = j)) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hb : z / (2 * n) < 9 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have ha : z / (2 * n) / 3 < 3 := by omega
  have hc : z / (2 * n) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [rowLetter]
  by_cases hp : i = j ∨ (i.val, j.val) ∉ es ∨ z / (2 * n) / 3 ≠ z / (2 * n) % 3
  · simp only [hp, ite_true]
    by_cases hzi : z % (2 * n) = i
    · simp only [hzi, ite_true]
      right
      exact ⟨by omega, Or.inl (by simp [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt ha])⟩
    · simp only [hzi, ite_false]
      by_cases hzj : z % (2 * n) = j
      · simp only [hzj, ite_true]
        right
        refine ⟨by omega, Or.inr ?_⟩
        simp [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hc]
      · simp [hzj]
  · simp [hp]

private theorem row_padding {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) (i j : Fin n) :
    (row n es i j)[n]?.getD 0 = padding n i j := by
  have hm : n < 18 * n := by omega
  simp only [row, List.getElem?_ofFn, dite_eq_left hm, Option.getD_some]
  simp [rowLetter, Nat.mod_eq_of_lt (show n < 2 * n by omega),
    Nat.ne_of_gt i.isLt, Nat.ne_of_gt j.isLt]

private theorem row_injective {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    Function.Injective (fun p : Fin n × Fin n => row n es p.1 p.2) := by
  intro p q h
  apply padding_injective
  have := congrArg (fun s : List ℕ => s[n]?.getD 0) h
  simpa only [row_padding hn] using this

private theorem rowLetter_position {n : ℕ} {es : List (ℕ × ℕ)} {i j : Fin n} {z : ℕ}
    (hz : z < 18 * n) (hv : rowLetter n es i j z < 3 * n) :
    z % (2 * n) = rowLetter n es i j z / 3 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hb : z / (2 * n) < 9 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hi := i.isLt
  have hj := j.isLt
  have ha : z / (2 * n) / 3 < 3 := by omega
  have hc : z / (2 * n) % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases hp : i = j ∨ (i.val, j.val) ∉ es ∨ z / (2 * n) / 3 ≠ z / (2 * n) % 3
  · simp only [rowLetter, hp, ite_true] at hv ⊢
    by_cases hzi : z % (2 * n) = i
    · simp only [hzi, ite_true, Nat.mul_add_div (by decide : 0 < 3),
        Nat.div_eq_of_lt ha, Nat.add_zero]
    · simp only [hzi, ite_false] at hv ⊢
      by_cases hzj : z % (2 * n) = j
      · simp only [hzj, ite_true, Nat.mul_add_div (by decide : 0 < 3),
          Nat.div_eq_of_lt hc, Nat.add_zero]
      · simp only [hzj, ite_false, padding] at hv
        omega
  · simp only [rowLetter, hp, ite_false, padding] at hv
    omega

private theorem same_block {n a : ℕ} (k l : Fin n)
    (hk : (a + k) % (2 * n) < n) (hl : (a + l) % (2 * n) < n) :
    (a + k) / (2 * n) = (a + l) / (2 * n) := by
  have hk' := Nat.mod_add_div (a + k.val) (2 * n)
  have hl' := Nat.mod_add_div (a + l.val) (2 * n)
  have hn : 0 < n := Nat.zero_lt_of_lt k.isLt
  rcases lt_trichotomy ((a + k) / (2 * n)) ((a + l) / (2 * n)) with h | h | h
  · have hm := Nat.mul_le_mul_left (2 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega
  · exact h
  · have hm := Nat.mul_le_mul_left (2 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega

private theorem diagonal_unique {n a : ℕ} {es : List (ℕ × ℕ)} (i : Fin n) (k l : Fin n)
    (ha : a + n ≤ 18 * n)
    (hk : rowLetter n es i i (a + k) < 3 * n)
    (hl : rowLetter n es i i (a + l) < 3 * n) : k = l := by
  have hzk : a + k.val < 18 * n := by omega
  have hzl : a + l.val < 18 * n := by omega
  have pk := rowLetter_position hzk hk
  have pl := rowLetter_position hzl hl
  have ck := rowLetter_cases (es := es) (i := i) (j := i) hzk
  have cl := rowLetter_cases (es := es) (i := i) (j := i) hzl
  have hpk : (a + k) % (2 * n) = i := by
    rcases ck with he | ⟨_, he | he⟩ <;> simp_all [padding]
    omega
  have hpl : (a + l) % (2 * n) = i := by
    rcases cl with he | ⟨_, he | he⟩ <;> simp_all [padding]
    omega
  have hb := same_block k l (hpk ▸ i.isLt) (hpl ▸ i.isLt)
  have hk' := Nat.mod_add_div (a + k.val) (2 * n)
  have hl' := Nat.mod_add_div (a + l.val) (2 * n)
  rw [hb] at hk'
  exact Fin.ext (by omega)

private def potential {n : ℕ} (v : ℕ) (i j : Fin n) : ℤ :=
  if v < 3 * n then if v / 3 = i ∨ v / 3 = j then 1 else 0
  else if v = padding n i j then 1 else 0

private theorem potential_sum {n v : ℕ} (hn : 0 < n) (hv : v < 3 * n + n * n) :
    (∑ i : Fin n, ∑ j : Fin n, potential v i j) =
      if v < 3 * n then 2 * (n : ℤ) - 1 else 1 := by
  by_cases h : v < 3 * n
  · let a : Fin n := ⟨v / 3, by omega⟩
    have hi (i j : Fin n) : (if a = i ∨ a = j then (1 : ℤ) else 0) =
        (if a = i then 1 else 0) + (if a = j then 1 else 0) -
          (if a = i then (if a = j then 1 else 0) else 0) := by
      by_cases ha : a = i <;> by_cases hb : a = j <;> simp [ha, hb]
    simp only [potential, h, ite_true]
    change (∑ i : Fin n, ∑ j : Fin n, if a.val = i.val ∨ a.val = j.val then (1 : ℤ) else 0) = _
    simp only [← Fin.ext_iff]
    simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp
    ring
  · let a : Fin n := ⟨(v - 3 * n) / n,
        (Nat.div_lt_iff_lt_mul hn).2 (by omega)⟩
    let b : Fin n := ⟨(v - 3 * n) % n, Nat.mod_lt _ hn⟩
    have hp : v = padding n a b := by
      dsimp [padding, a, b]
      have := Nat.mod_add_div (v - 3 * n) n
      omega
    have hi (i j : Fin n) : v = padding n i j ↔ a = i ∧ b = j := by
      rw [hp]
      simpa only [Prod.mk.injEq] using (padding_injective.eq_iff (a := (a, b)) (b := (i, j)))
    simp only [potential, h, ite_false]
    simp_rw [hi, ite_and]
    simp

private theorem match_le_potential {n : ℕ} {es : List (ℕ × ℕ)}
    (i j : Fin n) (v z : ℕ) (hz : z < 18 * n) :
    (if v = rowLetter n es i j z then (1 : ℤ) else 0) ≤ potential v i j := by
  have hc := rowLetter_cases (es := es) (i := i) (j := j) hz
  by_cases he : v = rowLetter n es i j z
  · rw [ite_eq_left he]
    rcases hc with hc | ⟨hb, hc⟩
    · have hv : ¬v < 3 * n := by rw [he, hc, padding]; omega
      unfold potential
      rw [ite_eq_right hv, he, hc]
      simp
    · have hv : v < 3 * n := he ▸ hb
      have hi : v / 3 = i ∨ v / 3 = j := he ▸ hc
      simp [potential, hv, hi]
  · simp only [he, ite_false]
    unfold potential
    split_ifs <;> norm_num

private theorem sum_rotate {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Fin n → Fin n → Fin n → R) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem tight_matches {n : ℕ} (hn : 2 ≤ n) (es : List (ℕ × ℕ))
    (t : Fin n → ℕ) (a : Fin n → Fin n → ℕ)
    (ht : ∀ k, t k < 3 * n + n * n) (ha : ∀ i j, a i j + n ≤ 18 * n)
    (hcost : (∑ i, ∑ j, hammingDist t (fun k : Fin n =>
      rowLetter n es i j (a i j + k))) ≤ n * (n - 1) ^ 2) :
    (∀ k, t k < 3 * n) ∧
      ∀ i j k : Fin n, (t k / 3 = i ∨ t k / 3 = j) →
        t k = rowLetter n es i j (a i j + k) := by
  let M (i j k : Fin n) : ℤ := if t k = rowLetter n es i j (a i j + k) then 1 else 0
  have hle (i j k : Fin n) : M i j k ≤ potential (n := n) (t k) i j :=
    match_le_potential i j (t k) _ (by have := ha i j; omega)
  have hrow (i j : Fin n) :
      (hammingDist t (fun k : Fin n => rowLetter n es i j (a i j + k)) : ℤ) +
        ∑ k, M i j k = n := by
    simp only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ← Finset.sum_add_distrib]
    have he (k : Fin n) :
        (if t k ≠ rowLetter n es i j (a i j + k) then (1 : ℤ) else 0) + M i j k = 1 := by
      dsimp [M]
      split_ifs <;> omega
    simp_rw [he]
    simp
  have htotal :
      ((∑ i, ∑ j, hammingDist t (fun k : Fin n =>
        rowLetter n es i j (a i j + k)) : ℕ) : ℤ) +
        (∑ i, ∑ j, ∑ k, M i j k) = (n : ℤ) * n * n := by
    simp only [Nat.cast_sum, ← Finset.sum_add_distrib, hrow]
    simp [mul_assoc]
  have hc : ((∑ i, ∑ j, hammingDist t (fun k : Fin n =>
      rowLetter n es i j (a i j + k)) : ℕ) : ℤ) ≤ (n : ℤ) * (n - 1) ^ 2 := by
    have h := Int.ofNat_le.mpr hcost
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      using h
  have hlower : (n : ℤ) * (2 * n - 1) ≤ ∑ i, ∑ j, ∑ k, M i j k := by
    nlinarith
  have hcolumn (k : Fin n) : (∑ i, ∑ j, potential (n := n) (t k) i j) ≤ 2 * (n : ℤ) - 1 := by
    rw [potential_sum (by omega) (ht k)]
    split_ifs <;> omega
  have hupper : (∑ i, ∑ j, ∑ k, potential (n := n) (t k) i j) ≤ (n : ℤ) * (2 * n - 1) := by
    rw [sum_rotate]
    calc
      _ ≤ ∑ _ : Fin n, (2 * (n : ℤ) - 1) := Finset.sum_le_sum fun k _ => hcolumn k
      _ = _ := by simp; ring
  have hboth : (∑ i, ∑ j, ∑ k, M i j k) = ∑ i, ∑ j, ∑ k, potential (n := n) (t k) i j := by
    apply le_antisymm
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun k _ => hle i j k
    · exact hupper.trans hlower
  have heach (i j k : Fin n) : M i j k = potential (n := n) (t k) i j := by
    have h₁ := (Finset.sum_eq_sum_iff_of_le fun i _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun k _ => hle i j k).1 hboth i (mem_univ i)
    have h₂ := (Finset.sum_eq_sum_iff_of_le fun j _ => Finset.sum_le_sum fun k _ =>
      hle i j k).1 h₁ j (mem_univ j)
    exact (Finset.sum_eq_sum_iff_of_le fun k _ => hle i j k).1 h₂ k (mem_univ k)
  have htags (k : Fin n) : t k < 3 * n := by
    by_contra hk
    have hs := Finset.sum_lt_sum (fun k _ => hcolumn k) ⟨k, mem_univ _, by
      rw [potential_sum (by omega) (ht k), ite_eq_right hk]
      omega⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [← sum_rotate] at hs
    linarith
  refine ⟨htags, ?_⟩
  intro i j k hk
  have := heach i j k
  simp only [potential, htags k, ite_true, hk] at this
  dsimp [M] at this
  split_ifs at this <;> simp_all

private theorem coloring_of_cost {n : ℕ} (hn : 2 ≤ n) (es : List (ℕ × ℕ))
    (hedge : ∀ i j : Fin n, (i.val, j.val) ∈ es → i ≠ j)
    (t : Fin n → ℕ) (a : Fin n → Fin n → ℕ)
    (ht : ∀ k, t k < 3 * n + n * n) (ha : ∀ i j, a i j + n ≤ 18 * n)
    (hcost : (∑ i, ∑ j, hammingDist t (fun k : Fin n =>
      rowLetter n es i j (a i j + k))) ≤ n * (n - 1) ^ 2) :
    ∃ c : Fin n → Fin 3, ∀ i j, (i.val, j.val) ∈ es → c i ≠ c j := by
  obtain ⟨htags, hmatch⟩ := tight_matches hn es t a ht ha hcost
  let tag (k : Fin n) : Fin n := ⟨t k / 3, by have := htags k; omega⟩
  have hinj : Function.Injective tag := by
    intro k l he
    have hk := hmatch (tag k) (tag k) k (Or.inl rfl)
    have hl := hmatch (tag k) (tag k) l (Or.inl (congrArg Fin.val he.symm))
    apply diagonal_unique (es := es) (a := a (tag k) (tag k)) (tag k) k l (ha _ _)
    · simpa only [← hk] using htags k
    · simpa only [← hl] using htags l
  have hsurj := Finite.surjective_of_injective hinj
  choose inv hinv using hsurj
  have hv (i : Fin n) : t (inv i) / 3 = i := congrArg Fin.val (hinv i)
  refine ⟨fun i => ⟨t (inv i) % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  intro i j he hc
  have hij := hedge i j he
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  let z := a i j + (inv i).val
  let w := a i j + (inv j).val
  have hz : z < 18 * n := by have := ha i j; have := (inv i).isLt; dsimp [z]; omega
  have hw : w < 18 * n := by have := ha i j; have := (inv j).isLt; dsimp [w]; omega
  have hx : t (inv i) = rowLetter n es i j z := hmatch i j (inv i) (Or.inl (hv i))
  have hy : t (inv j) = rowLetter n es i j w := hmatch i j (inv j) (Or.inr (hv j))
  have px : z % (2 * n) = i := by
    rw [rowLetter_position hz (hx ▸ htags (inv i)), ← hx, hv]
  have py : w % (2 * n) = j := by
    rw [rowLetter_position hw (hy ▸ htags (inv j)), ← hy, hv]
  have hb : z / (2 * n) = w / (2 * n) :=
    same_block (inv i) (inv j) (px ▸ i.isLt) (py ▸ j.isLt)
  have hp : i = j ∨ (i.val, j.val) ∉ es ∨ z / (2 * n) / 3 ≠ z / (2 * n) % 3 := by
    by_contra h
    simp only [rowLetter, h, ite_false, padding] at hx
    have := htags (inv i)
    omega
  have hq : i = j ∨ (i.val, j.val) ∉ es ∨ w / (2 * n) / 3 ≠ w / (2 * n) % 3 := by
    rwa [← hb]
  have hx' : t (inv i) = 3 * i + z / (2 * n) / 3 := by
    simpa only [rowLetter, hp, ite_true, px] using hx
  have hy' : t (inv j) = 3 * j + w / (2 * n) % 3 := by
    simpa only [rowLetter, hq, ite_true, py, Ne.symm hij', ite_false] using hy
  have hne : z / (2 * n) / 3 ≠ z / (2 * n) % 3 := hp.resolve_left hij |>.resolve_left
    (not_not.mpr he)
  have hc' : t (inv i) % 3 = t (inv j) % 3 := congrArg Fin.val hc
  rw [hx', hy', ← hb] at hc'
  have hsmall : z / (2 * n) < 9 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * n)).2 (by omega)
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hc'
  have hdiv : z / (2 * n) / 3 < 3 := by omega
  rw [Nat.mod_eq_of_lt hdiv] at hc'
  exact hne hc'

private theorem cost_of_coloring {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ))
    (c : Fin n → Fin 3) (hc : ∀ i j, (i.val, j.val) ∈ es → c i ≠ c j) :
    ∃ t : Fin n → ℕ, (∀ k, t k < 3 * n + n * n) ∧
      ∃ a : Fin n → Fin n → ℕ, (∀ i j, a i j + n ≤ 18 * n) ∧
        (∑ i, ∑ j, hammingDist t (fun k : Fin n => rowLetter n es i j (a i j + k))) ≤
          n * (n - 1) ^ 2 := by
  let t (k : Fin n) : ℕ := 3 * k + c k
  let a (i j : Fin n) : ℕ := 2 * n * (3 * c i + c j)
  have ht (k : Fin n) : t k < 3 * n := by dsimp [t]; have := (c k).isLt; omega
  have ha (i j : Fin n) : a i j + n ≤ 18 * n := by
    have hi := (c i).isLt
    have hj := (c j).isLt
    dsimp [a]
    nlinarith
  have hletter (i j k : Fin n) : rowLetter n es i j (a i j + k) =
      if k = i then t k else if k = j then t k else padding n i j := by
    have hdiv : (a i j + k) / (2 * n) = 3 * c i + c j := by
      dsimp [a]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : k.val < 2 * n)]
      omega
    have hmod : (a i j + k) % (2 * n) = k := by
      simp [a, Nat.add_mod, Nat.mod_eq_of_lt (by omega : k.val < 2 * n)]
    have hd : (3 * (c i).val + c j) / 3 = c i := by
      simp [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt (c j).isLt]
    have hm : (3 * (c i).val + c j) % 3 = c j := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt (c j).isLt]
    have hp : i = j ∨ (i.val, j.val) ∉ es ∨ (c i).val ≠ (c j).val := by
      by_cases he : (i.val, j.val) ∈ es
      · exact Or.inr (Or.inr fun h => hc i j he (Fin.ext h))
      · exact Or.inr (Or.inl he)
    simp only [rowLetter, hdiv, hmod, hd, hm, hp, ite_true, ← Fin.ext_iff]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [t]
  have hdist (i j : Fin n) :
      hammingDist t (fun k : Fin n => rowLetter n es i j (a i j + k)) =
        ∑ k : Fin n, if k = i ∨ k = j then 0 else 1 := by
    rw [hammingDist, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [hletter]
    have hp : t k ≠ padding n i j := by have := ht k; unfold padding; omega
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hp]
  have hmiss (k : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, if k = i ∨ k = j then (0 : ℕ) else 1) = (n - 1) ^ 2 := by
    have hsingle : (∑ i : Fin n, if k = i then (0 : ℕ) else 1) = n - 1 := by
      rw [Finset.sum_ite]
      have he : ({i : Fin n | ¬k = i} : Finset (Fin n)) = univ.erase k := by
        ext i
        simp [eq_comm]
      simp [he]
    have hpair (i j : Fin n) : (if k = i ∨ k = j then (0 : ℕ) else 1) =
        (if k = i then 0 else 1) * (if k = j then 0 else 1) := by
      by_cases hi : k = i <;> by_cases hj : k = j <;> simp [hi, hj]
    simp_rw [hpair, ← Finset.mul_sum, hsingle, ← Finset.sum_mul, hsingle, pow_two]
  refine ⟨t, fun k => (ht k).trans_le (Nat.le_add_right _ _), a, ha, ?_⟩
  simp_rw [hdist]
  rw [sum_rotate]
  simp [hmiss]

private def rowIndex {n : ℕ} (es : List (ℕ × ℕ)) (r : Fin (n * n)) : List ℕ :=
  row n es (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

private def target (n : ℕ) (es : List (ℕ × ℕ)) : ClosestSubstringInstance :=
  (3 * n + n * n, List.ofFn (rowIndex (n := n) es), n, n * (n - 1) ^ 2)

private theorem wellFormed_target {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    WellFormed (target n es) := by
  have hlen (r : Fin (n * n)) : (rowIndex es r).length = 18 * n := by
    simp [rowIndex, row]
  refine ⟨⟨?_, ?_, hn, ?_⟩, ?_, ?_⟩
  · have : (List.ofFn (rowIndex (n := n) es)).length = n * n := List.length_ofFn
    change List.ofFn (rowIndex es) ≠ []
    intro he
    rw [he] at this
    simp only [List.length_nil] at this
    nlinarith
  · intro s hs v hv
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨z, rfl⟩ := List.mem_ofFn.mp hv
    have hc := rowLetter_cases (es := es) (i := (finProdFinEquiv.symm r).1)
      (j := (finProdFinEquiv.symm r).2) z.isLt
    change rowLetter n es _ _ z < 3 * n + n * n
    rcases hc with he | ⟨he, _⟩
    · rw [he]
      unfold padding
      have hi := (finProdFinEquiv.symm r).1.isLt
      have hj := (finProdFinEquiv.symm r).2.isLt
      nlinarith
    · omega
  · intro s hs
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs
    change n ≤ (rowIndex es r).length
    rw [hlen]
    omega
  · change (List.ofFn (rowIndex (n := n) es)).Nodup
    apply List.nodup_ofFn.mpr
    intro r s he
    exact finProdFinEquiv.symm.injective (row_injective hn es he)
  · intro s hs t ht
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp ht
    rw [hlen, hlen]

private theorem zip_functions {α β : Type*} {N : ℕ} (f : Fin N → α) (g : Fin N → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp

private theorem feasible_ofFn_iff {N alphabet L D : ℕ} (s : Fin N → List ℕ) :
    ConsensusPatternsFeasible (alphabet, List.ofFn s, L, D) ↔
      ∃ t : Fin L → ℕ, (∀ k, t k < alphabet) ∧
        ∃ j : Fin N → ℕ, (∀ r, j r + L ≤ (s r).length) ∧
          (∑ r, hammingDist t (substringAt (s r) (j r) L)) ≤ D := by
  constructor
  · rintro ⟨t, ht, js, hlen, hpos, hsum⟩
    have hN : js.length = N := by simpa using hlen
    let j (r : Fin N) : ℕ := js[r.val]'(by omega)
    have hj : js = List.ofFn j := by
      apply List.ext_getElem
      · simp [hN]
      · intro r hr hr'
        simp [j]
    rw [hj, zip_functions] at hpos hsum
    refine ⟨t, ht, j, ?_, ?_⟩
    · intro r
      exact hpos (s r, j r) (List.mem_ofFn.mpr ⟨r, rfl⟩)
    · simpa [List.map_ofFn, List.sum_ofFn] using hsum
  · rintro ⟨t, ht, j, hpos, hsum⟩
    refine ⟨t, ht, List.ofFn j, by simp, ?_, ?_⟩
    · rw [zip_functions]
      intro p hp
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
      exact hpos r
    · simpa [zip_functions, List.map_ofFn, List.sum_ofFn] using hsum

private theorem substring_row {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n)
    (a : ℕ) (ha : a + n ≤ 18 * n) (k : Fin n) :
    substringAt (row n es i j) a n k = rowLetter n es i j (a + k) := by
  have hk : a + k.val < 18 * n := by omega
  change ((List.ofFn fun z : Fin (18 * n) => rowLetter n es i j z)[a + k]?).getD 0 = _
  simp [hk]

private theorem feasible_target_iff {n : ℕ} (es : List (ℕ × ℕ)) :
    ConsensusPatternsFeasible (target n es) ↔
      ∃ t : Fin n → ℕ, (∀ k, t k < 3 * n + n * n) ∧
        ∃ a : Fin n → Fin n → ℕ, (∀ i j, a i j + n ≤ 18 * n) ∧
          (∑ i, ∑ j, hammingDist t (fun k : Fin n =>
            rowLetter n es i j (a i j + k))) ≤ n * (n - 1) ^ 2 := by
  rw [target, feasible_ofFn_iff]
  have hlen (r : Fin (n * n)) : (rowIndex es r).length = 18 * n := by
    simp [rowIndex, row]
  have hsum (t : Fin n → ℕ) (j : Fin (n * n) → ℕ)
      (hj : ∀ r, j r + n ≤ 18 * n) :
      (∑ r, hammingDist t (substringAt (rowIndex es r) (j r) n)) =
        ∑ i : Fin n, ∑ k : Fin n, hammingDist t (fun l : Fin n =>
          rowLetter n es i k (j (finProdFinEquiv (i, k)) + l)) := by
    rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    funext l
    simp only [rowIndex, Equiv.symm_apply_apply]
    exact substring_row es i k _ (hj _) l
  constructor
  · rintro ⟨t, ht, j, hj, hc⟩
    have hj' : ∀ r, j r + n ≤ 18 * n := by simpa only [hlen] using hj
    refine ⟨t, ht, fun i k => j (finProdFinEquiv (i, k)), fun i k => hj' _, ?_⟩
    rwa [hsum t j hj'] at hc
  · rintro ⟨t, ht, a, ha, hc⟩
    let j (r : Fin (n * n)) := a (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
    have hj : ∀ r, j r + n ≤ 18 * n := fun r => ha _ _
    refine ⟨t, ht, j, ?_, ?_⟩
    · simpa only [hlen] using hj
    · rw [hsum t j hj]
      simpa only [j, Equiv.symm_apply_apply] using hc

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)


private theorem polyId : IsPolyTime (id : (List Bool) → (List Bool)) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private theorem polyLengthCode : IsPolyTime (fun x : (List Bool) => encodeNat x.length) := by
  let step (_ : Unit) (_ : Bool) := ((), delimit (bitEncode (1 : ℕ)))
  have he (x : (List Bool)) :
      scan step (fun _ => []) () x = bitEncode (List.replicate x.length (1 : ℕ)) := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      change delimit (bitEncode (1 : ℕ)) ++ scan step (fun _ => []) () x =
        delimit (bitEncode (1 : ℕ)) ++ bitEncode (List.replicate x.length (1 : ℕ))
      rw [ih]
  have h := (polyScan step (fun _ => []) ()).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  convert h using 2 with x
  simp only [Function.comp_apply, he, Partition.reduceToSubsetSum, bitDecode_bitEncode]
  simp [Cslib.Complexity.Karp.encodeSS]

private def reserve (p : Polynomial ℕ) (u out : (List Bool)) : (List Bool) :=
  delimit u ++ (delimit (List.replicate (u.length * p.eval u.length) false) ++ out)

private def countdown (u : (List Bool)) : (List Bool) := delimit (firstFrame u).tail ++ afterFrame u

private def nextState (p : Polynomial ℕ) (f : (List Bool) → (List Bool)) (s : (List Bool)) : (List Bool) :=
  reserve p (countdown (firstFrame s))
    (f (countdown (firstFrame s)) ++ afterFrame (afterFrame s))

private def loopStep (p : Polynomial ℕ) (f : (List Bool) → (List Bool)) (s : (List Bool)) : (List Bool) :=
  if (firstFrame (firstFrame s)).isEmpty then s
  else if (nextState p f s).length ≤ s.length then nextState p f s else s

private theorem polyReserve (p : Polynomial ℕ) {u out : (List Bool) → (List Bool)}
    (hu : IsPolyTime u) (ho : IsPolyTime out) : IsPolyTime (fun x => reserve p (u x) (out x)) := by
  have hp := hu.comp (polySize (Polynomial.X * p))
  simp only [Polynomial.eval_mul, Polynomial.eval_X] at hp
  exact polyPack hu (polyPack hp ho)

private theorem polyLoopStep (p : Polynomial ℕ) {f : (List Bool) → (List Bool)} (hf : IsPolyTime f) :
    IsPolyTime (loopStep p f) := by
  have hc : IsPolyTime countdown := polyPack (polyFirstFrame.comp polyTail) polyAfterFrame
  have hp := polyFirstFrame.comp hc
  have hh : IsPolyTime (nextState p f) :=
    polyReserve p hp (polyAppend (hp.comp hf) (polyAfterFrame.comp polyAfterFrame))
  convert polyIte ((polyFirstFrame.comp polyFirstFrame).comp polyIsEmpty) polyId
    (polyIte ((polyPair polyId hh).comp polyLengthLe) hh polyId) using 2 with x
  simp only [loopStep, Function.comp_apply, id_eq, decide_eq_true_eq]

private theorem loop_run (p : Polynomial ℕ) (f : ℕ → (List Bool) → (List Bool))
    (hb : ∀ u, (f (firstFrame u).length (afterFrame u)).length ≤ p.eval u.length)
    (u ctx acc : (List Bool)) (steps : ℕ) (hs : u.length ≤ steps) :
    afterFrame (afterFrame ((loopStep p (fun s => f (firstFrame s).length (afterFrame s)))^[steps]
      (reserve p (delimit u ++ ctx) acc))) =
        (List.range u.length).flatMap (fun i => f i ctx) ++ acc := by
  induction steps generalizing u acc with
  | zero =>
    have hu : u = [] := by simpa using hs
    simp [hu, reserve]
  | succ steps ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | nil =>
      have he : loopStep p (fun s => f (firstFrame s).length (afterFrame s))
          (reserve p (delimit [] ++ ctx) acc) = reserve p (delimit [] ++ ctx) acc := by
        simp [loopStep, reserve]
      rw [he, ih [] acc (by simp)]
    | cons b u =>
      let v := delimit u ++ ctx
      have hv : (delimit (b :: u) ++ ctx).length = v.length + 2 := by
        simp [v, delimit]
      have hf : (f u.length ctx).length ≤ p.eval v.length := by simpa [v] using hb v
      have hpmono := TM2Composition.eval_mono p (by omega : v.length ≤ v.length + 2)
      have hm := Nat.mul_le_mul_left v.length hpmono
      have hl : (reserve p v (f u.length ctx ++ acc)).length ≤
          (reserve p (delimit (b :: u) ++ ctx) acc).length := by
        simp only [reserve, List.length_append, length_delimit, List.length_replicate, hv,
          Nat.add_mul]
        omega
      have hn : nextState p (fun s => f (firstFrame s).length (afterFrame s))
          (reserve p (delimit (b :: u) ++ ctx) acc) = reserve p v (f u.length ctx ++ acc) := by
        simp [nextState, countdown, reserve, v]
      have he : loopStep p (fun s => f (firstFrame s).length (afterFrame s))
          (reserve p (delimit (b :: u) ++ ctx) acc) = reserve p v (f u.length ctx ++ acc) := by
        have hguard : (firstFrame (firstFrame
            (reserve p (delimit (b :: u) ++ ctx) acc))).isEmpty = false := by
          simp [reserve]
        rw [loopStep, hguard]
        simp only [Bool.false_eq_true, ite_false]
        rw [hn, ite_eq_left hl]
      rw [he, ih u _ (by simpa using hs)]
      simp [List.range_succ, List.append_assoc]

private theorem polyTabulate {f : ℕ → (List Bool) → (List Bool)}
    (hf : IsPolyTime (fun s => f (firstFrame s).length (afterFrame s)))
    {count ctx : (List Bool) → (List Bool)} (hn : IsPolyTime count) (hc : IsPolyTime ctx) :
    IsPolyTime (fun x => (List.range (count x).length).flatMap (fun i => f i (ctx x))) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hs : IsPolyTime (fun x => reserve p (delimit (count x) ++ ctx x) []) :=
    polyReserve p (polyPack hn hc) (polyConst [])
  have hi := (polyLoopStep p hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold loopStep
    split
    · omega
    · split
      · omega
      · omega)
  have h := (hs.comp hi).comp (polyAfterFrame.comp polyAfterFrame)
  convert h using 2 with x
  symm
  dsimp only [Function.comp_def]
  rw [loop_run p f hp, List.append_nil]
  simp [length_bitEncode_bits, reserve, length_delimit]
  omega

private def readEdges (s : (List Bool)) : List (ℕ × ℕ) := (bitDecode s).getD []

private theorem polyAdd {a b : (List Bool) → ℕ}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => encodeNat (a s + b s)) := by
  simpa using polyEncodeAdd ha hb

private theorem polyMul {a b : (List Bool) → ℕ}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => encodeNat (a s * b s)) := by
  simpa using polyEncodeMul ha hb

private theorem polyEq {a b : (List Bool) → ℕ}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s))) :
    IsPolyTime (fun s => decide (a s = b s)) := by
  simpa using polyNatEq ha hb

private theorem polyEdge {a b : (List Bool) → ℕ} {e : (List Bool) → (List Bool)}
    (ha : IsPolyTime (fun s => encodeNat (a s))) (hb : IsPolyTime (fun s => encodeNat (b s)))
    (he : IsPolyTime e) : IsPolyTime (fun s => decide ((a s, b s) ∈ readEdges (e s))) := by
  let different (c p : (List Bool)) : Bool :=
    !(decide (decodeNat (firstFrame c) = decodeNat (firstFrame p)) &&
      decide (decodeNat (afterFrame c) = decodeNat (afterFrame p)))
  have hd : IsPolyTime (fun s => different (firstFrame s) (afterFrame s)) :=
    polyNotB (IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
  have hall := polyAllF hd (polyPack ha hb) he
  have hvalid := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat) e he
  have h := IsPolyTime.combine Bool.and hvalid (polyNotB hall)
  convert h using 2 with s
  cases hd : bitDecode (α := List (ℕ × ℕ)) (e s) with
  | none => simp [readEdges, hd]
  | some edges =>
    have hall' : allF different (delimit (encodeNat (a s)) ++ encodeNat (b s)) (e s) =
        edges.all (fun p => decide ((a s, b s) ≠ p)) := by
      apply allF_decode hd
      intro p ab hp
      have hparts := decode_pair_fields hp
      have hfst : decodeNat (firstFrame p) = ab.1 := Option.some.inj hparts.1
      have hsnd : decodeNat (afterFrame p) = ab.2 := Option.some.inj hparts.2
      apply Bool.eq_iff_iff.mpr
      simp [different, hfst, hsnd, Prod.ext_iff]
    simp only [Option.isSome_some, Bool.true_and, hall']
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    simp [readEdges, hd]

private def entry (n : ℕ) (es : List (ℕ × ℕ)) (i j b k : ℕ) : ℕ :=
  if i = j ∨ (i, j) ∉ es ∨ b / 3 ≠ b % 3 then
    if k = i then 3 * i + b / 3
    else if k = j then 3 * j + b % 3
    else 3 * n + n * i + j
  else 3 * n + n * i + j

private def rowCode (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) : (List Bool) :=
  (List.range 9).flatMap fun b => (List.range (2 * n)).flatMap fun k =>
    delimit (encodeNat (entry n es i j b k))

private theorem polyEntry (b : ℕ) {n i j k : (List Bool) → ℕ} {es : (List Bool) → (List Bool)}
    (hn : IsPolyTime (fun s => encodeNat (n s)))
    (hi : IsPolyTime (fun s => encodeNat (i s)))
    (hj : IsPolyTime (fun s => encodeNat (j s)))
    (hk : IsPolyTime (fun s => encodeNat (k s))) (he : IsPolyTime es) :
    IsPolyTime (fun s => encodeNat (entry (n s) (readEdges (es s)) (i s) (j s) b (k s))) := by
  have hp := polyAdd (polyAdd (polyMul (polyConst (encodeNat 3)) hn) (polyMul hn hi)) hj
  have hleft := polyAdd (polyMul (polyConst (encodeNat 3)) hi) (polyConst (encodeNat (b / 3)))
  have hright := polyAdd (polyMul (polyConst (encodeNat 3)) hj) (polyConst (encodeNat (b % 3)))
  have hcell := polyIte (polyEq hk hi) hleft (polyIte (polyEq hk hj) hright hp)
  have hguard := IsPolyTime.combine Bool.or (polyEq hi hj) (polyNotB (polyEdge hi hj he))
  by_cases hb : b / 3 = b % 3
  · convert polyIte hguard hcell hp using 2 with s
    simp [entry, hb, Bool.or_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl
  · convert hcell using 2 with s
    simp [entry, hb]
    split_ifs <;> rfl

private theorem polyFiniteConcat {f : ℕ → (List Bool) → (List Bool)} (m : ℕ)
    (hf : ∀ b, IsPolyTime (f b)) :
    IsPolyTime (fun s => (List.range m).flatMap (fun b => f b s)) := by
  induction m with
  | zero => simpa using polyConst []
  | succ m ih => simpa [List.range_succ] using polyAppend ih (hf m)

private theorem polyRowCode : IsPolyTime (fun s => rowCode
    (firstFrame s).length (readEdges (afterFrame (afterFrame (afterFrame s))))
    (firstFrame (afterFrame s)).length (firstFrame (afterFrame (afterFrame s))).length) := by
  unfold rowCode
  apply polyFiniteConcat
  intro b
  let F (k : ℕ) (s : (List Bool)) := delimit (encodeNat (entry (firstFrame s).length
    (readEdges (afterFrame (afterFrame (afterFrame s))))
    (firstFrame (afterFrame s)).length (firstFrame (afterFrame (afterFrame s))).length b k))
  have hbody : IsPolyTime (fun s => F (firstFrame s).length (afterFrame s)) :=
    (polyEntry b ((polyAfterFrame.comp polyFirstFrame).comp polyLengthCode)
      (((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame).comp polyLengthCode)
      ((((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame).comp
        polyLengthCode) (polyFirstFrame.comp polyLengthCode)
      (((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)).comp
        polyDelimit
  have h := polyTabulate hbody (polyAppend polyFirstFrame polyFirstFrame) polyId
  simpa [F, List.length_append, two_mul] using h


open Cslib.Complexity.Karp

private theorem feasible_target_coloring {n : ℕ} (hn : 2 ≤ n) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ConsensusPatternsFeasible (target n es) ↔ ∃ c, ColProper c es := by
  rw [feasible_target_iff]
  constructor
  · rintro ⟨t, ht, a, ha, hcost⟩
    obtain ⟨c, hc⟩ := coloring_of_cost hn es
      (fun i j he hij => (hb _ he).2.2 (congrArg Fin.val hij)) t a ht ha hcost
    refine ⟨fun v => if h : v < n then c ⟨v, h⟩ else 0, ?_⟩
    intro e he
    obtain ⟨hu, hv, _⟩ := hb e he
    simpa only [hu, hv, dite_true] using hc ⟨e.1, hu⟩ ⟨e.2, hv⟩ he
  · rintro ⟨c, hc⟩
    exact cost_of_coloring (by omega) es (fun v => c v)
      (fun i j he => hc _ he)

private theorem range_map {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

private theorem encode_list {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun a => delimit (bitEncode a)) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.map_map]
  rfl

private theorem rowCode_eq {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) :
    rowCode n es i j = bitEncode (row n es i j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have he : (List.range 9).flatMap (fun b => (List.range (2 * n)).map
      (fun k => entry n es i j b k)) = row n es i j := by
    unfold row
    rw [show 18 * n = 9 * (2 * n) by omega, List.ofFn_mul, List.flatMap_def,
      range_map]
    simp_rw [range_map]
    congr 1
    apply congrArg List.ofFn
    funext b
    apply congrArg List.ofFn
    funext k
    have hd : (b.val * (2 * n) + k.val) / (2 * n) = b.val := by
      rw [Nat.mul_comm b.val, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt]
      omega
    have hm : (b.val * (2 * n) + k.val) % (2 * n) = k.val := by
      simp [Nat.add_mod, Nat.mod_eq_of_lt k.isLt]
    simp only [rowLetter, hd, hm, entry, padding, Fin.ext_iff]
  rw [← he, encode_list]
  simp [rowCode, List.flatMap_assoc, List.flatMap_map, BinaryNatEncoding.bitEncode_nat]

private theorem rowsCode_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    (List.range n).flatMap (fun i => (List.range n).flatMap
      (fun j => delimit (rowCode n es i j))) = bitEncode (target n es).2.1 := by
  rw [encode_list]
  change _ = (List.ofFn (rowIndex (n := n) es)).flatMap _
  have hf (xs : List (List (List ℕ))) :
      xs.flatten.flatMap (fun a => delimit (bitEncode a)) =
        xs.flatMap (fun ys => ys.flatMap (fun a => delimit (bitEncode a))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_append, ih]
  rw [List.ofFn_mul, hf]
  simp only [List.flatMap_def, List.map_ofFn]
  rw [range_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [range_map]
  apply congrArg List.flatten
  simp only [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  rw [rowCode_eq es i j]
  congr 2
  unfold rowIndex
  congr 1 <;> apply Fin.ext
  · change i.val = (i.val * n + j.val) / n
    rw [Nat.mul_comm i.val, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · change j.val = (i.val * n + j.val) % n
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem polyRow {u i j es : (List Bool) → (List Bool)} (hu : IsPolyTime u)
    (hi : IsPolyTime i) (hj : IsPolyTime j) (he : IsPolyTime es) :
    IsPolyTime (fun x => rowCode (u x).length (readEdges (es x))
      (i x).length (j x).length) := by
  have h := (polyPack hu (polyPack hi (polyPack hj he))).comp polyRowCode
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem polyRows {u es : (List Bool) → (List Bool)} (hu : IsPolyTime u) (he : IsPolyTime es) :
    IsPolyTime (fun x => bitEncode (target (u x).length (readEdges (es x))).2.1) := by
  let f (j : ℕ) (s : (List Bool)) := delimit (rowCode (firstFrame (afterFrame s)).length
    (readEdges (afterFrame (afterFrame s))) (firstFrame s).length j)
  let g (i : ℕ) (s : (List Bool)) := (List.range (firstFrame s).length).flatMap
    (fun j => delimit (rowCode (firstFrame s).length (readEdges (afterFrame s)) i j))
  have cell : IsPolyTime (fun s => f (firstFrame s).length (afterFrame s)) :=
    (polyRow ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
      (polyAfterFrame.comp polyFirstFrame) polyFirstFrame
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)).comp polyDelimit
  have inner : IsPolyTime (fun s => g (firstFrame s).length (afterFrame s)) := by
    simpa only [f, g, Function.comp_def, id_eq] using
      polyTabulate cell (polyAfterFrame.comp polyFirstFrame) polyId
  have outer := polyTabulate inner hu (polyPack hu he)
  convert outer using 2 with x
  simp only [g, firstFrame_delimit, afterFrame_delimit]
  exact (rowsCode_eq _ _).symm

private def vertices (x : (List Bool)) : (List Bool) := x ++ x ++ x ++ [false, false]

private def edgePayload (x : (List Bool)) : (List Bool) :=
  firstFrame (afterFrame (GraphColoring.Transducer.convF x))

private def build (x : (List Bool)) : ClosestSubstringInstance :=
  target (vertices x).length (readEdges (edgePayload x))

private theorem polyVertices : IsPolyTime vertices :=
  polyAppend (polyAppend (polyAppend polyId polyId) polyId) (polyConst [false, false])

private theorem polyEdgePayload : IsPolyTime edgePayload :=
  (GraphColoring.Transducer.isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyBuild : IsPolyTime (fun x => bitEncode (build x)) := by
  have hn := polyVertices.comp polyLengthCode
  have hm := (polyVertices.comp polyTail).comp polyLengthCode
  have ha := polyAdd (polyMul (polyConst (encodeNat 3)) hn) (polyMul hn hn)
  have hd := polyMul hn (polyMul hm hm)
  have hr := polyRows polyVertices polyEdgePayload
  have h := polyPack ha (polyPack hr (polyPack hn hd))
  convert h using 2 with x
  change delimit (encodeNat _) ++ (delimit (bitEncode _) ++
    (delimit (encodeNat _) ++ encodeNat _)) = _
  simp only [Function.comp_apply, List.length_tail, build, target, pow_two]

private theorem edgePayload_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    readEdges (edgePayload (encodeE n es)) = GraphColoring.Hardness.gad n es := by
  unfold edgePayload
  rw [GraphColoring.Hardness.convF_encodeE]
  change readEdges (firstFrame (afterFrame
    (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (GraphColoring.Hardness.gad n es)) ++ bitEncode (3 : ℕ))))) = _
  simp [readEdges]

private theorem build_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = consensusPatternsDec (bitEncode (build (encodeE n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hsize : es.length ≤ (edgeBits es).length := by
    clear hb hr
    induction es with
    | nil => simp
    | cons e es ih => simp only [edgeBits, List.flatMap_cons, List.length_append,
        List.length_replicate, List.length_cons, List.length_nil] at *; omega
  have hn : 2 ≤ (vertices (encodeE n es)).length := by simp [vertices]; omega
  have hbound : n + 3 * es.length ≤ (vertices (encodeE n es)).length := by
    simp only [vertices, encodeE_eq, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  have hg : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨_, hu, hv, hne, _⟩ := (GraphColoring.Hardness.gad_good n es n le_rfl hr).2 e he
    exact ⟨hu, hv, hne⟩
  have hg' : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < (vertices (encodeE n es)).length ∧
      e.2 < (vertices (encodeE n es)).length ∧ e.1 ≠ e.2 := by
    intro e he
    exact ⟨(hg e he).1.trans_le hbound, (hg e he).2.1.trans_le hbound, (hg e he).2.2⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (GraphColoring.Hardness.gad n es)).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hg]
  simp only [consensusPatternsDec, bitDecode_bitEncode, decide_eq_true_eq, build,
    edgePayload_graph, wellFormed_target (by omega : 0 < (vertices (encodeE n es)).length),
    true_and, feasible_target_coloring hn _ hg']

/-- **SAT reduces to CONSENSUS PATTERNS.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Li, Ma and Wang (2002), Theorem 1. -/
public theorem satDec_polyManyOneRed_consensusPatterns :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consensusPatternsDec
    := by
  refine ⟨_, isPolyTime_reduceCol.comp polyBuild, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [he]
  exact build_correct hb

end MetaMathlibExt.Complexity.NPComplete.ConsensusPatterns
