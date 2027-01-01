/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimitivePairs.Sieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer bounds from lower estimates on prime factors

For each possible split, replace the remaining primes by componentwise lower bounds.
Compute the reciprocal sum with their product as common denominator. Rounding the resulting
upper bound down is valid since the size is an integer.
-/

namespace MetaMathlibExt.PrimitivePairs

open Finset

/-- Sum of the products obtained by deleting one entry. For positive entries this
is the numerator of the reciprocal sum over the product denominator. -/
@[expose] public def numerator : List ℕ → ℕ
  | [] => 0
  | p :: ps => ps.prod + p * numerator ps

/-- Best integer bound with `j` primes already in the core. -/
@[expose] public def limitAux (j : ℕ) : List ℕ → ℕ
  | [] => (2 * 4 ^ j) ^ 2
  | p :: ps =>
    let d := (p :: ps).prod
    let r := d - 2 * numerator (p :: ps)
    let b := limitAux (j + 1) ps
    if r = 0 then b else
      min b ((2 * 4 ^ j * ((2 * ps.length + 1) * d + 2 * r)) ^ 2 / r ^ 2)

/-- The smallest of the integer bounds given by all initial core lengths, using a list
of lower bounds for the prime divisors of the multiplicative group order. -/
@[expose] public def sizeLimit (ps : List ℕ) : ℕ := limitAux 0 ps

private lemma reciprocal_le {l m : List ℕ} (h : List.Forall₂ (· ≤ ·) l m)
    (hp : ∀ p ∈ l, 0 < p) :
    (m.map fun p : ℕ => 1 / (p : ℝ)).sum ≤ (numerator l : ℝ) / l.prod := by
  induction h with
  | nil => simp [numerator]
  | @cons p q l m hpq _ ih =>
    have hp' := hp p (by simp)
    have hl : ∀ a ∈ l, 0 < a := fun a ha => hp a (by simp [ha])
    have hd := List.prod_pos hl
    rw [List.map_cons, List.sum_cons]
    calc
      _ ≤ 1 / (p : ℝ) + (numerator l : ℝ) / l.prod := add_le_add
        (one_div_le_one_div_of_le (by exact_mod_cast hp') (by exact_mod_cast hpq)) (ih hl)
      _ = _ := by
        rw [numerator, List.prod_cons]
        simp only [Nat.cast_mul, Nat.cast_add]
        field_simp

private lemma integer_bound {q j s d u : ℕ} (hd : 2 * u < d)
    (h : (1 - 2 * (u / (d : ℝ))) * √q ≤
      2 * 4 ^ j * (2 * ((s : ℝ) + 1) + 1 - 4 * (u / (d : ℝ)))) :
    q ≤ (2 * 4 ^ j * ((2 * s + 1) * d + 2 * (d - 2 * u))) ^ 2 / (d - 2 * u) ^ 2 := by
  have hpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr : 0 < d - 2 * u := by omega
  have he : √q * ((d - 2 * u : ℕ) : ℝ) ≤
      2 * 4 ^ j * ((2 * (s : ℝ) + 1) * d + 2 * ((d - 2 * u : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hd.le]
    push_cast
    field_simp at h
    linarith only [h]
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at he'
  apply (Nat.le_div_iff_mul_le (pow_pos hr 2)).mpr
  exact_mod_cast he'

variable {F : Type} [Field F] [Fintype F]

private lemma card_le_limitAux (hq : 4 ≤ Fintype.card F)
    (hbad : ¬ ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1))
    (S : Finset ℕ) {l m : List ℕ} (h : List.Forall₂ (· ≤ ·) l m)
    (hp : ∀ p ∈ l, 0 < p) (hm : m.Nodup) (hs : Disjoint S m.toFinset)
    (he : S ∪ m.toFinset = (Fintype.card F - 1).primeFactors) :
    Fintype.card F ≤ limitAux S.card l := by
  induction h generalizing S with
  | nil =>
    have hb := sieve_bound hq hbad S _ hs he 0 (by simp) (by simp) (by simp)
    simp only [List.toFinset_nil, card_empty, Nat.cast_zero, mul_zero, sub_zero, one_mul,
      zero_add, mul_one] at hb
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
    rw [Real.sq_sqrt (by positivity)] at ht
    rw [limitAux]
    exact_mod_cast ht
  | @cons p q l m hpq hl ih =>
    rw [List.toFinset_cons] at hs
    have hs' := disjoint_insert_right.mp hs
    have hi : Fintype.card F ≤ limitAux (S.card + 1) l := by
      rw [← card_insert_of_notMem hs'.1]
      apply ih (insert q S) (fun a ha => hp a (by simp [ha])) (List.nodup_cons.mp hm).2
      · exact disjoint_insert_left.mpr ⟨by simpa using (List.nodup_cons.mp hm).1, hs'.2⟩
      · simpa only [List.toFinset_cons, union_insert, insert_union] using he
    rw [limitAux]
    split
    · exact hi
    refine le_min hi ?_
    have hd : 2 * numerator (p :: l) < (p :: l).prod := by omega
    have hu := reciprocal_le (.cons hpq hl) hp
    rw [← List.sum_toFinset _ hm] at hu
    have hb := sieve_bound hq hbad S _ (by rwa [List.toFinset_cons]) he _ hu (by simp) (by
      have hd' : (2 : ℝ) * numerator (p :: l) < (p :: l).prod := by exact_mod_cast hd
      have hpos : (0 : ℝ) < (p :: l).prod := by exact_mod_cast List.prod_pos hp
      rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ hpos, one_mul]
      exact hd')
    rw [List.toFinset_card_of_nodup hm, List.length_cons, ← hl.length_eq, Nat.cast_add,
      Nat.cast_one] at hb
    exact integer_bound hd hb

/-- Let `F : Type` be a field of size `Q ≥ 4` with no primitive pair. If `m` lists
the prime divisors of `Q - 1` without repetition, and `l` lists positive lower bounds
matched to `m` entry by entry, then `Q ≤ sizeLimit l`. -/
public theorem card_le_sizeLimit (hq : 4 ≤ Fintype.card F)
    (hbad : ¬ ∃ x : F, IsPrimitiveRoot x (Fintype.card F - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card F - 1))
    {l m : List ℕ} (h : List.Forall₂ (· ≤ ·) l m) (hp : ∀ p ∈ l, 0 < p) (hm : m.Nodup)
    (he : m.toFinset = (Fintype.card F - 1).primeFactors) :
    Fintype.card F ≤ sizeLimit l :=
  card_le_limitAux hq hbad ∅ h hp hm (by simp) (by simpa using he)

end MetaMathlibExt.PrimitivePairs
