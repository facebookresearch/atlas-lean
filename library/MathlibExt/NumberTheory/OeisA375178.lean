/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd multichoose-power supercongruence

For positive `m`, let `b m n` be the sum of the `(2 * m + 1)`st powers of
`n.multichoose k` over `k < n`. For `r ≥ 2` and prime `p ≥ 2 * m + 5`, the theorem
`MathlibExt.NumberTheory.OeisA375178Wanted.odd_multichoose_power_supercongruence_holds`
gives `b m (p ^ r) ≡ b m (p ^ (r - 1))` modulo `p ^ (3 * r + 2 * m + 1)`.

The proof works in the p-adic integers and splits the difference of the sums by the
p-adic valuation of the summation index. It compares multichoose factors at consecutive
prime power levels and uses cancellation of inverse-power sums for the resulting
congruences.

* https://oeis.org/A375178
Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):


## Attribution
OEIS A375178, revision22 (archived `SOURCE-CONTEXT.md` kept in pull request #15683).
* https://oeis.org/A375178
* https://arxiv.org/abs/1111.3057
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_375178_conjecture_2b.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/375178_e6c832a6.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/375178_e6c832a6.lean
-/

namespace MathlibExt.NumberTheory.OeisA375178Wanted

open Finset
open PadicInt

@[expose] public section

/-- Σ_{k=0}^{n−1} C(n+k−1,k)^(2m+1). -/
def oddMultichoosePowerSum (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (n.multichoose k) ^ (2 * m + 1)

/-- OEIS A375178: for every m ≥ 1, r ≥ 2 and prime p ≥ 2m + 5, b_m(pʳ) ≡ b_m(pʳ⁻¹) (mod
p^(3r+2m+1)). -/
def odd_multichoose_power_supercongruence : Prop :=
  ∀ m r p : ℕ, 1 ≤ m → 2 ≤ r → p.Prime → 2 * m + 5 ≤ p →
    Nat.ModEq (p ^ (3 * r + 2 * m + 1)) (oddMultichoosePowerSum m (p ^ r))
      (oddMultichoosePowerSum m (p ^ (r - 1)))

end

section Congruence

variable {R : Type*} [CommRing R]

private def Approx (q : R) (x y : R) : Prop := q ∣ x - y

private lemma Approx.refl (q x : R) : Approx q x x := by
  simp [Approx]

private lemma Approx.zero {q x : R} : Approx q x 0 ↔ q ∣ x := by
  simp [Approx]

private lemma Approx.trans {q x y z : R} (h₁ : Approx q x y) (h₂ : Approx q y z) :
    Approx q x z := by
  change q ∣ x - z
  rw [show x - z = (x - y) + (y - z) by ring]
  exact dvd_add h₁ h₂

private lemma Approx.symm {q x y : R} (h : Approx q x y) : Approx q y x := by
  change q ∣ y - x
  rw [← neg_sub]
  exact dvd_neg.mpr h

private lemma Approx.add {q x y u v : R} (h₁ : Approx q x y) (h₂ : Approx q u v) :
    Approx q (x + u) (y + v) := by
  change q ∣ (x + u) - (y + v)
  rw [show (x + u) - (y + v) = (x - y) + (u - v) by ring]
  exact dvd_add h₁ h₂

private lemma Approx.mul {q x y u v : R} (h₁ : Approx q x y) (h₂ : Approx q u v) :
    Approx q (x * u) (y * v) := by
  change q ∣ x * u - y * v
  rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)

private lemma Approx.pow {q x y : R} (h : Approx q x y) (d : ℕ) :
    Approx q (x ^ d) (y ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; exact Approx.refl _ _
  | succ d ih => simpa only [pow_succ] using ih.mul h

private lemma Approx.mono {q w x y : R} (h : Approx q x y) (hw : w ∣ q) :
    Approx w x y :=
  dvd_trans hw h

private lemma Approx.cancel {q w x y : R} (hw : IsUnit w) (h : Approx q (w * x) (w * y)) :
    Approx q x y := by
  obtain ⟨w, rfl⟩ := hw
  have h' := (Approx.refl q (↑w⁻¹ : R)).mul h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using h'

private lemma Approx.sum {ι : Type*} {q : R} {s : Finset ι} {x y : ι → R}
    (h : ∀ i ∈ s, Approx q (x i) (y i)) :
    Approx q (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  change q ∣ (∑ i ∈ s, x i) - ∑ i ∈ s, y i
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum h

private lemma Approx.prod {ι : Type*} {q : R} {s : Finset ι} {x y : ι → R}
    (h : ∀ i ∈ s, Approx q (x i) (y i)) :
    Approx q (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using Approx.refl q 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma prod_linear {ι : Type*} (s : Finset ι) (q : R) (x : ι → R) :
    Approx (q ^ 2) (∏ i ∈ s, (1 + q * x i)) (1 + q * ∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Approx.refl (q ^ 2) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine ((Approx.refl _ _).mul ih).trans ?_
    refine ⟨x i * ∑ j ∈ s, x j, ?_⟩
    ring

private lemma pow_linear (q x y : R) (d : ℕ) :
    Approx (q ^ 2) ((x + q * y) ^ d) (x ^ d + (d : R) * q * y * x ^ (d - 1)) := by
  cases d with
  | zero => simpa using Approx.refl (q ^ 2) 1
  | succ d =>
    induction d with
    | zero => simpa using Approx.refl (q ^ 2) (x + q * y)
    | succ d ih =>
      rw [pow_succ (x + q * y)]
      refine (ih.mul (Approx.refl _ _)).trans ?_
      refine ⟨(↑(d + 1) : R) * y ^ 2 * x ^ d, ?_⟩
      simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ x (d + 1), pow_succ x d]
      ring

end Congruence

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "P" => (p : ℤ_[p])

private noncomputable def recip (p : ℕ) [Fact p.Prime] (i : ℕ) : ℤ_[p] :=
  (i : ℤ_[p]).inv

private lemma recip_mul {i : ℕ} (hi : ¬p ∣ i) : recip p i * (i : ℤ_[p]) = 1 :=
  PadicInt.inv_mul (PadicInt.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hi))

private lemma recip_eq_zero {i : ℕ} (hi : p ∣ i) : recip p i = 0 := by
  have h := PadicInt.norm_natCast_lt_one_iff.mpr hi
  unfold recip PadicInt.inv
  exact dite_eq_right (by simpa only [PadicInt.norm_coe] using h.ne)

private lemma unit_nat {i : ℕ} (hi : ¬p ∣ i) : IsUnit (i : ℤ_[p]) :=
  isUnit_of_dvd_one ⟨recip p i, by rw [mul_comm, recip_mul hi]⟩

private lemma unit_two (hp : 2 < p) : IsUnit (2 : ℤ_[p]) := by
  simpa using (unit_nat (p := p) (i := 2) (Nat.not_dvd_of_pos_of_lt (by decide) hp))

private lemma residue_zero {x : ℤ_[p]} (s : ℕ) :
    toZModPow s x = 0 ↔ P ^ s ∣ x := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

private lemma approx_residue {x y : ℤ_[p]} (s : ℕ) :
    Approx (P ^ s) x y ↔ toZModPow s x = toZModPow s y := by
  rw [Approx, ← residue_zero, map_sub, sub_eq_zero]

private lemma residue_prime_zero {x : ℤ_[p]} : toZMod x = 0 ↔ P ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd]

private lemma recip_succ_shift {a b : ℕ} (ha : ¬p ∣ a) (hab : p ∣ b) :
    recip p (a + b) - recip p a = -(b : ℤ_[p]) * recip p a * recip p (a + b) := by
  have hb : ¬p ∣ a + b := fun h => ha ((Nat.dvd_add_iff_left hab).mpr h)
  have h₁ := recip_mul ha
  have h₂ := recip_mul hb
  push_cast at h₂
  linear_combination recip p a * h₂ - recip p (a + b) * h₁


private lemma Approx.mul_error {R : Type*} [CommRing R] {q t x y z : R}
    (h : Approx q x y) (hz : t ∣ z) : Approx (t * q) (z * x) (z * y) := by
  change q ∣ x - y at h
  change t * q ∣ z * x - z * y
  rw [← mul_sub]
  exact mul_dvd_mul hz h

private lemma Approx.sub {R : Type*} [CommRing R] {q x y u v : R}
    (h₁ : Approx q x y) (h₂ : Approx q u v) : Approx q (x - u) (y - v) := by
  change q ∣ (x - u) - (y - v)
  rw [show (x - u) - (y - v) = (x - y) - (u - v) by ring]
  exact dvd_sub h₁ h₂

private lemma dvd_mul_pow {R : Type*} [CommRing R] {q x y : R} {a b : ℕ}
    (hx : q ^ a ∣ x) (hy : q ^ b ∣ y) : q ^ (a + b) ∣ x * y := by
  rw [pow_add]
  exact mul_dvd_mul hx hy

private lemma recip_shift_linear (e a b : ℕ) (hb : p ∣ b) :
    Approx ((b : ℤ_[p]) ^ 2) (recip p (a + b) ^ e)
      (recip p a ^ e - (e : ℤ_[p]) * b * recip p a ^ (e + 1)) := by
  by_cases he : e = 0
  · subst e
    simpa using Approx.refl ((b : ℤ_[p]) ^ 2) 1
  by_cases ha : p ∣ a
  · simp only [recip_eq_zero ha, recip_eq_zero (dvd_add ha hb), zero_pow he,
      zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
    exact Approx.refl _ _
  have h := recip_succ_shift ha hb
  have hl : Approx ((b : ℤ_[p]) ^ 2) (recip p (a + b))
      (recip p a + (b : ℤ_[p]) * (-(recip p a ^ 2))) := by
    refine ⟨recip p a ^ 2 * recip p (a + b), ?_⟩
    linear_combination (1 - (b : ℤ_[p]) * recip p a) * h
  refine (hl.pow e).trans ?_
  convert pow_linear (b : ℤ_[p]) (recip p a) (-(recip p a ^ 2)) e using 2
  have hexp : 2 + (e - 1) = e + 1 := by omega
  rw [← hexp, pow_add]
  ring

private lemma recip_shift_square (a b : ℕ) (hb : p ∣ b) :
    Approx ((b : ℤ_[p]) ^ 3) (recip p (a + b) ^ 2)
      (recip p a ^ 2 - 2 * b * recip p a ^ 3 + 3 * (b : ℤ_[p]) ^ 2 * recip p a ^ 4) := by
  by_cases ha : p ∣ a
  · simp only [recip_eq_zero ha, recip_eq_zero (dvd_add ha hb), zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), mul_zero, sub_zero, add_zero]
    exact Approx.refl _ _
  have h := recip_succ_shift ha hb
  let x := recip p a
  let y := recip p (a + b)
  let z : ℤ_[p] := b
  change y - x = -z * x * y at h
  change Approx (z ^ 3) (y ^ 2) (x ^ 2 - 2 * z * x ^ 3 + 3 * z ^ 2 * x ^ 4)
  have h' : y = x - z * x ^ 2 + z ^ 2 * x ^ 3 - z ^ 3 * x ^ 3 * y := by
    linear_combination (1 - z * x + z ^ 2 * x ^ 2) * h
  have h'' : Approx (z ^ 3) y (x - z * x ^ 2 + z ^ 2 * x ^ 3) := by
    refine ⟨-x ^ 3 * y, ?_⟩
    linear_combination h'
  refine (h''.pow 2).trans ?_
  exact ⟨-2 * x ^ 5 + z * x ^ 6, by ring⟩

private noncomputable def harmonicUnits (p : ℕ) [Fact p.Prime] (e k : ℕ) : ℤ_[p] :=
  ∑ i ∈ range k, recip p i ^ e

private lemma residue_recip (i : ℕ) : toZMod (recip p i) = (i : ZMod p)⁻¹ := by
  by_cases hi : p ∣ i
  · rw [recip_eq_zero hi, map_zero, (ZMod.natCast_eq_zero_iff i p).mpr hi, inv_zero]
  have h := congrArg (toZMod (p := p)) (recip_mul hi)
  simp only [map_mul, map_natCast, map_one] at h
  exact eq_inv_of_mul_eq_one_left h

private lemma harmonic_prime {e : ℕ} (he : e < p - 1) :
    P ∣ harmonicUnits p e p := by
  have hp : p.Prime := Fact.out
  let instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  rw [← residue_prime_zero, harmonicUnits, map_sum]
  simp only [map_pow, residue_recip]
  have hb : (∑ i ∈ range p, ((i : ZMod p)⁻¹) ^ e) =
      ∑ x : ZMod p, (x⁻¹) ^ e := by
    refine sum_nbij' (fun i => (i : ZMod p)) ZMod.val ?_ ?_ ?_ ?_ ?_
    · simp
    · intro i _
      exact mem_range.mpr (ZMod.val_lt i)
    · intro i hi
      exact ZMod.val_natCast_of_lt (mem_range.mp hi)
    · intro i _
      exact ZMod.natCast_zmod_val i
    · simp
  rw [hb]
  exact (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ e)).trans
    (FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa only [ZMod.card] using he))

private lemma sum_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (b u : ℕ) :
    (∑ i ∈ range (b * u), f i) =
      ∑ j ∈ range u, ∑ i ∈ range b, f (i + b * j) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [Nat.add_comm]

private lemma cast_dvd {a b : ℕ} (h : a ∣ b) : (a : ℤ_[p]) ∣ (b : ℤ_[p]) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by simp⟩

private lemma harmonic_lift {e : ℕ} (he : e < p - 1) (hp2 : 2 < p) (s : ℕ) :
    P ^ s ∣ harmonicUnits p e (p ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    cases s with
    | zero => simpa using harmonic_prime (p := p) he
    | succ s =>
      let b := p ^ (s + 1)
      have hb (j : ℕ) : p ∣ b * j :=
        dvd_mul_of_dvd_left (by exact dvd_pow_self _ (by omega)) j
      have ht (j : ℕ) : Approx (P ^ (s + 1 + 1))
          (∑ i ∈ range b, recip p (i + b * j) ^ e)
          (harmonicUnits p e b -
            (e : ℤ_[p]) * P ^ (s + 1) * j * harmonicUnits p (e + 1) b) := by
        rw [harmonicUnits, harmonicUnits, mul_sum, ← sum_sub_distrib]
        apply Approx.sum
        intro i _
        have h := recip_shift_linear e i (b * j) (hb j)
        push_cast [b] at h
        have hd : P ^ (s + 1 + 1) ∣ (P ^ (s + 1) * (j : ℤ_[p])) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow P (by omega)) _
        simpa only [mul_assoc] using h.mono hd
      have hsum := Approx.sum (s := range p) (fun j _ => ht j)
      rw [← sum_blocks (fun i => recip p i ^ e) b p] at hsum
      simp only [b, ← pow_succ] at hsum
      apply Approx.zero.mp (hsum.trans (Approx.zero.mpr ?_))
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      apply dvd_sub
      · simpa only [pow_succ, mul_comm P] using mul_dvd_mul_left P ih
      · calc
          P ^ (s + 1 + 1) ∣
              ((∑ j ∈ range p, j : ℕ) : ℤ_[p]) *
                (P ^ (s + 1) * ((e : ℤ_[p]) * harmonicUnits p (e + 1) (p ^ (s + 1)))) := by
            have hp : p.Prime := Fact.out
            have hn : p ∣ ∑ j ∈ range p, j := by
              have hh : p ∣ (∑ j ∈ range p, j) * 2 := by
                rw [sum_range_id_mul_two]
                exact dvd_mul_right _ _
              exact (hp.dvd_mul.mp hh).resolve_right (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
            rw [pow_succ, mul_comm (P ^ (s + 1))]
            exact mul_dvd_mul (cast_dvd hn) (dvd_mul_right _ _)
          _ = ∑ j ∈ range p, (e : ℤ_[p]) * P ^ (s + 1) * j *
              harmonicUnits p (e + 1) (p ^ (s + 1)) := by
            push_cast
            simp only [sum_mul]
            apply sum_congr rfl
            intro i _
            ring

private lemma harmonic_multiple {e : ℕ} (he : e < p - 1) (hp2 : 2 < p)
    {s : ℕ} (hs : 0 < s) {k : ℕ} (hk : p ^ s ∣ k) :
    P ^ s ∣ harmonicUnits p e k := by
  obtain ⟨u, rfl⟩ := hk
  rw [harmonicUnits, sum_blocks]
  apply Finset.dvd_sum
  intro j _
  have hj : (P ^ s) ∣ ((p ^ s * j : ℕ) : ℤ_[p]) := by
    push_cast
    exact dvd_mul_right _ _
  have h (i : ℕ) : Approx (P ^ s) (recip p (i + p ^ s * j) ^ e) (recip p i ^ e) := by
    have hb := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') j
    have hl := (recip_shift_linear e i (p ^ s * j) hb).mono
      (dvd_trans hj (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)))
    apply hl.trans
    change P ^ s ∣ _
    rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _)
  exact Approx.zero.mp ((Approx.sum fun i _ => h i).trans
    (Approx.zero.mpr (harmonic_lift he hp2 s)))

private lemma sum_recip_Ico {e k : ℕ} (he : 0 < e) (hk : 0 < k) :
    (∑ i ∈ Ico 1 k, recip p i ^ e) = harmonicUnits p e k := by
  rw [harmonicUnits, sum_range_eq_add_Ico _ hk, recip_eq_zero (dvd_zero p), zero_pow he.ne',
    zero_add]

private lemma reflect_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k : ℕ} :
    (∑ i ∈ Ico 1 k, f (k - i)) = ∑ i ∈ Ico 1 k, f i := by
  have h := sum_Ico_reflect f 1 (m := k) (n := k) (by omega)
  simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using h


omit [Fact p.Prime] in
private lemma dvd_sub_iff_of_dvd {k i : ℕ} (hk : p ∣ k) (hi : i ≤ k) :
    p ∣ k - i ↔ p ∣ i := by
  constructor
  · intro h
    simpa only [Nat.sub_sub_self hi] using Nat.dvd_sub hk h
  · exact Nat.dvd_sub hk

private lemma recip_reflect {k i : ℕ} (hk : p ∣ k) (hi : i ≤ k) :
    recip p (k - i) + recip p i = (k : ℤ_[p]) * recip p i * recip p (k - i) := by
  by_cases hd : p ∣ i
  · simp [recip_eq_zero hd, recip_eq_zero ((dvd_sub_iff_of_dvd hk hi).2 hd)]
  have h₁ := recip_mul hd
  have h₂ := recip_mul (fun h => hd ((dvd_sub_iff_of_dvd hk hi).1 h))
  rw [Nat.cast_sub hi] at h₂
  linear_combination -recip p (k - i) * h₁ - recip p i * h₂

private lemma recip_reflect_linear {e k i : ℕ} (hk : p ∣ k) (hi : i ≤ k) :
    Approx ((k : ℤ_[p]) ^ 2) (recip p (k - i) ^ e)
      ((-recip p i) ^ e - (e : ℤ_[p]) * k * recip p i ^ 2 * (-recip p i) ^ (e - 1)) := by
  have h := recip_reflect hk hi
  have hl : Approx ((k : ℤ_[p]) ^ 2) (recip p (k - i))
      (-recip p i + (k : ℤ_[p]) * (-(recip p i ^ 2))) := by
    refine ⟨recip p i ^ 2 * recip p (k - i), ?_⟩
    linear_combination (1 + (k : ℤ_[p]) * recip p i) * h
  refine (hl.pow e).trans ?_
  convert pow_linear (k : ℤ_[p]) (-recip p i) (-(recip p i ^ 2)) e using 2
  ring

private lemma odd_harmonic {e k s : ℕ} (he : Odd e) (hep : e + 1 < p - 1) (hp2 : 2 < p)
    (hs : 0 < s) (hks : p ^ s ∣ k) :
    P ^ (s + 1) ∣ harmonicUnits p e k := by
  by_cases hk : k = 0
  · simp [hk, harmonicUnits]
  have hkpos := Nat.pos_of_ne_zero hk
  have hkp := (dvd_pow_self p hs.ne').trans hks
  have hcast : P ^ s ∣ (k : ℤ_[p]) := by simpa using cast_dvd hks
  have hsum : Approx (P ^ (s + 1)) (harmonicUnits p e k)
      (-harmonicUnits p e k - (e : ℤ_[p]) * k * harmonicUnits p (e + 1) k) := by
    rw [← sum_recip_Ico (p := p) (e := e) he.pos hkpos]
    conv_lhs => rw [← reflect_Ico (fun i => recip p i ^ e) (k := k)]
    rw [← sum_recip_Ico (p := p) (e := e + 1) (by omega) hkpos,
      ← sum_neg_distrib, mul_sum, ← sum_sub_distrib]
    refine Approx.sum fun i hi => ?_
    have hv := (mem_Ico.mp hi).2.le
    have hd : P ^ (s + 1) ∣ (k : ℤ_[p]) ^ 2 :=
      (pow_dvd_pow P (by omega : s + 1 ≤ s * 2)).trans (by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hcast 2)
    have ht := (recip_reflect_linear (e := e) hkp hv).mono hd
    have heven : Even (e - 1) := Nat.Odd.sub_odd he odd_one
    rw [he.neg_pow, heven.neg_pow] at ht
    convert ht using 2
    have hpos := he.pos
    rw [show e + 1 = 2 + (e - 1) by omega, pow_add]
    ring
  have hmul : P ^ (s + 1) ∣ (e : ℤ_[p]) * k * harmonicUnits p (e + 1) k := by
    have h := dvd_mul_pow hcast (harmonic_multiple hep hp2 hs hks)
    exact (pow_dvd_pow P (by omega : s + 1 ≤ s + s)).trans
      (by simpa [mul_assoc] using dvd_mul_of_dvd_right h (e : ℤ_[p]))
  have h0 : Approx (P ^ (s + 1))
      ((-harmonicUnits p e k - (e : ℤ_[p]) * k * harmonicUnits p (e + 1) k) +
        harmonicUnits p e k) 0 := by
    apply Approx.zero.mpr
    convert dvd_neg.mpr hmul using 1
    ring
  have h := (hsum.add (Approx.refl _ (harmonicUnits p e k))).trans h0
  apply Approx.zero.mp
  apply Approx.cancel (unit_two hp2)
  simpa only [two_mul, mul_zero] using h

private lemma harmonic_square_blocks (hp : 5 < p) {s : ℕ} (hs : 0 < s) (u : ℕ) :
    Approx (P ^ (s + 2)) (harmonicUnits p 2 (p ^ s * u))
      ((u : ℤ_[p]) * harmonicUnits p 2 (p ^ s)) := by
  have hconst : ((u : ℤ_[p]) * harmonicUnits p 2 (p ^ s)) =
      ∑ _ ∈ range u, harmonicUnits p 2 (p ^ s) := by
    simp only [sum_const, card_range, nsmul_eq_mul]
  rw [hconst, harmonicUnits, sum_blocks]
  refine Approx.sum fun j _ => ?_
  let b := p ^ s
  have hb : p ∣ b * j := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') j
  have hcast : P ^ s ∣ ((b * j : ℕ) : ℤ_[p]) := by
    push_cast [b]
    exact dvd_mul_right _ _
  let z : ℤ_[p] := (b * j : ℕ)
  have ht : Approx (P ^ (s + 2)) (∑ i ∈ range b, recip p (i + b * j) ^ 2)
      (harmonicUnits p 2 b - 2 * z * harmonicUnits p 3 b +
        3 * z ^ 2 * harmonicUnits p 4 b) := by
    rw [harmonicUnits, harmonicUnits, harmonicUnits, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_add_distrib]
    exact Approx.sum fun i _ => (recip_shift_square i (b * j) hb).mono (by
      apply (pow_dvd_pow P (by omega : s + 2 ≤ s * 3)).trans
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hcast 3)
  apply ht.trans
  change P ^ (s + 2) ∣ _
  rw [show harmonicUnits p 2 b - 2 * z * harmonicUnits p 3 b +
      3 * z ^ 2 * harmonicUnits p 4 b - harmonicUnits p 2 b =
      3 * (z ^ 2 * harmonicUnits p 4 b) - 2 * (z * harmonicUnits p 3 b) by ring]
  apply dvd_sub
  · have hsquare : P ^ (s * 2) ∣ z ^ 2 := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hcast 2
    have h := dvd_mul_pow hsquare (harmonic_lift (p := p) (e := 4) (by omega) (by omega) s)
    exact dvd_mul_of_dvd_right ((pow_dvd_pow P (by omega)).trans h) _
  · have h := dvd_mul_pow hcast
      (odd_harmonic (p := p) (e := 3) (by decide) (by omega) (by omega) hs
        (dvd_refl (p ^ s)))
    exact dvd_mul_of_dvd_right ((pow_dvd_pow P (by omega)).trans h) _

private noncomputable def reflectedSum (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ_[p] :=
  ∑ i ∈ Ico 1 k, recip p i * recip p (k - i)

private lemma reflectedSum_approx (hp : 5 < p) {s k : ℕ} (hs : 0 < s)
    (hk : 0 < k) (hks : p ^ s ∣ k) :
    Approx (P ^ (s + 2)) (reflectedSum p k) (-harmonicUnits p 2 k) := by
  have hkp := (dvd_pow_self p hs.ne').trans hks
  let z : ℤ_[p] := k
  have hz : P ^ s ∣ z := by simpa [z] using cast_dvd hks
  have ht : Approx (P ^ (s + 2)) (reflectedSum p k)
      (-harmonicUnits p 2 k - z * harmonicUnits p 3 k - z ^ 2 * harmonicUnits p 4 k) := by
    rw [reflectedSum, ← sum_recip_Ico (p := p) (e := 2) (by decide) hk,
      ← sum_recip_Ico (p := p) (e := 3) (by decide) hk,
      ← sum_recip_Ico (p := p) (e := 4) (by decide) hk, ← sum_neg_distrib,
      mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine Approx.sum fun i hi => ?_
    let x := recip p i
    let y := recip p (k - i)
    have h := recip_reflect hkp (mem_Ico.mp hi).2.le
    change y + x = z * x * y at h
    apply Approx.mono (q := z ^ 3)
    · refine ⟨x ^ 4 * y, ?_⟩
      change x * y - (-x ^ 2 - z * x ^ 3 - z ^ 2 * x ^ 4) = _
      linear_combination (x + z * x ^ 2 + z ^ 2 * x ^ 3) * h
    · apply (pow_dvd_pow P (by omega : s + 2 ≤ s * 3)).trans
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hz 3
  apply ht.trans
  change P ^ (s + 2) ∣ _
  rw [show -harmonicUnits p 2 k - z * harmonicUnits p 3 k -
      z ^ 2 * harmonicUnits p 4 k - -harmonicUnits p 2 k =
      -(z * harmonicUnits p 3 k) - z ^ 2 * harmonicUnits p 4 k by ring]
  apply dvd_sub
  · exact dvd_neg.mpr ((pow_dvd_pow P (by omega)).trans
      (dvd_mul_pow hz (odd_harmonic (by decide : Odd 3) (by omega) (by omega) hs hks)))
  · have hsquare : P ^ (s * 2) ∣ z ^ 2 := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hz 2
    have h := dvd_mul_pow hsquare (harmonic_multiple (e := 4) (by omega) (by omega) hs hks)
    exact (pow_dvd_pow P (by omega)).trans h


private noncomputable def increment (p : ℕ) [Fact p.Prime] (r i : ℕ) : ℤ_[p] :=
  (p : ℤ_[p]) ^ (r - i.factorization p) * recip p (ordCompl[p] i)

private noncomputable def choosePrefix (p : ℕ) [Fact p.Prime] (r k : ℕ) : ℤ_[p] :=
  ∏ i ∈ range k, (1 + increment p r i)

private noncomputable def unitPrefix (p : ℕ) [Fact p.Prime] (r k : ℕ) : ℤ_[p] :=
  ∏ i ∈ range k, (1 + (p : ℤ_[p]) ^ r * recip p i)

private lemma increment_zero (r : ℕ) : increment p r 0 = 0 := by
  simp [increment, recip_eq_zero (dvd_zero p)]

private lemma increment_unit (r : ℕ) {i : ℕ} (hi : ¬p ∣ i) :
    increment p r i = P ^ r * recip p i := by
  have hv := (Nat.factorization_eq_zero_iff i p).mpr (Or.inr (Or.inl hi))
  simp only [increment, hv, Nat.sub_zero, pow_zero, Nat.div_one]

private lemma increment_mul_idx {r : ℕ} (i : ℕ) :
    increment p r (p * i) = increment p (r - 1) i := by
  by_cases hi : i = 0
  · simp [hi, increment_zero]
  have hp : p.Prime := Fact.out
  have hpart : ordCompl[p] (p * i) = ordCompl[p] i := by
    simpa only [pow_one] using (Nat.ordCompl_self_pow_mul i 1 hp)
  rw [increment, increment, hpart, Nat.factorization_mul hp.ne_zero hi, Finsupp.add_apply,
    hp.factorization_self, show r - (1 + i.factorization p) = r - 1 - i.factorization p by omega]

private lemma factorization_lt {i r : ℕ} (hi : 0 < i) (hir : i < p ^ r) :
    i.factorization p < r := by
  have hp : p.Prime := Fact.out
  by_contra! h
  exact (Nat.not_dvd_of_pos_of_lt hi hir) ((hp.pow_dvd_iff_le_factorization hi.ne').mpr h)

private lemma increment_dvd {i r a : ℕ} (ha : a ≤ r - i.factorization p) :
    P ^ a ∣ increment p r i :=
  dvd_mul_of_dvd_left (pow_dvd_pow _ ha) _

private lemma increment_mul_index {i r : ℕ} (hi : 0 < i) (hir : i < p ^ r) :
    increment p r i * (i : ℤ_[p]) = P ^ r := by
  have hp : p.Prime := Fact.out
  have h := recip_mul (Nat.not_dvd_ordCompl hp hi.ne')
  have hi' : ((i : ℕ) : ℤ_[p]) = P ^ i.factorization p * (ordCompl[p] i : ℕ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self i p).symm
  calc
    increment p r i * (i : ℤ_[p]) =
        P ^ (r - i.factorization p) * P ^ i.factorization p *
          (recip p (ordCompl[p] i) * (ordCompl[p] i : ℕ)) := by
      conv_lhs => rw [hi', increment]
      ring
    _ = P ^ r := by rw [h, mul_one, ← pow_add, Nat.sub_add_cancel (factorization_lt hi hir).le]

private lemma multichoose_succ_mul {n : ℕ} (hn : 0 < n) (k : ℕ) :
    n.multichoose (k + 1) * (k + 1) = (n + k) * n.multichoose k := by
  have h := Nat.add_one_mul_choose_eq (n + k - 1) k
  rw [show n + k - 1 + 1 = n + k by omega] at h
  simpa only [Nat.multichoose_eq, show n + (k + 1) - 1 = n + k by omega] using h.symm

private lemma choose_eq_increment_mul_prefix {r k : ℕ} (hk : 0 < k) (hkr : k < p ^ r) :
    (Nat.multichoose (p ^ r) k : ℤ_[p]) = increment p r k * choosePrefix p r k := by
  have hp : p.Prime := Fact.out
  have hn := pow_pos hp.pos r
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction k with
  | zero =>
    have hi := increment_mul_index (p := p) (i := 1) (r := r) (by decide) hkr
    simpa [Nat.multichoose_one_right, choosePrefix, increment_zero] using hi.symm
  | succ k ih =>
    have hk' : 0 < k + 1 := by omega
    have hlt : k + 1 < p ^ r := by omega
    have hstep := multichoose_succ_mul hn (k + 1)
    have hcast := congrArg (fun n : ℕ => (n : ℤ_[p])) hstep
    push_cast at hcast
    rw [ih hk' hlt] at hcast
    have hi := increment_mul_index (p := p) (r := r) hk' hlt
    have hj := increment_mul_index (p := p) (r := r)
      (show 0 < k + 1 + 1 by omega) hkr
    apply mul_right_cancel₀ (show ((k + 1 + 1 : ℕ) : ℤ_[p]) ≠ 0 by exact_mod_cast (by omega :
      (k + 1 + 1 : ℕ) ≠ 0))
    have hprefix : choosePrefix p r (k + 1 + 1) =
        choosePrefix p r (k + 1) * (1 + increment p r (k + 1)) := by
      simp only [choosePrefix, prod_range_succ (fun i => 1 + increment p r i) (k + 1)]
    rw [hprefix]
    push_cast at hi hj ⊢
    linear_combination hcast -
      choosePrefix p r (k + 1) * (1 + increment p r (k + 1)) * hj +
      choosePrefix p r (k + 1) * hi

private lemma multiples_range (p k : ℕ) (hp : 0 < p) :
    ((range (p * k)).filter (p ∣ ·)) =
      (range k).map ⟨fun i => p * i, fun {_ _} h => Nat.eq_of_mul_eq_mul_left hp h⟩ := by
  ext i
  simp only [mem_filter, mem_range, mem_map]
  constructor
  · rintro ⟨hi, j, rfl⟩
    exact ⟨j, (Nat.mul_lt_mul_left hp).mp hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left hj hp, dvd_mul_right _ _⟩

private lemma prefix_mul_idx {r : ℕ} (k : ℕ) :
    choosePrefix p r (p * k) = choosePrefix p (r - 1) k * unitPrefix p r (p * k) := by
  have hp : p.Prime := Fact.out
  rw [choosePrefix, ← prod_filter_mul_prod_filter_not _ (p ∣ ·),
    multiples_range p k hp.pos, prod_map]
  congr 1
  · rw [choosePrefix]
    refine prod_congr rfl fun i _ => ?_
    change 1 + increment p r (p * i) = 1 + increment p (r - 1) i
    rw [increment_mul_idx]
  · rw [unitPrefix]
    trans ∏ i ∈ (range (p * k)).filter (fun i => ¬p ∣ i), (1 + P ^ r * recip p i)
    · exact prod_congr rfl fun i hi => by rw [increment_unit r (mem_filter.mp hi).2]
    · apply prod_subset (filter_subset _ _)
      intro i hi hni
      have hd : p ∣ i := by
        by_contra hn
        exact hni (mem_filter.mpr ⟨hi, hn⟩)
      simp [recip_eq_zero hd]

private lemma prefix_one {r k : ℕ} (hk : k ≤ p ^ r) : Approx P (choosePrefix p r k) 1 := by
  rw [choosePrefix]
  conv_rhs => rw [← prod_const_one (s := range k)]
  refine Approx.prod fun i hi => ?_
  change P ∣ 1 + increment p r i - 1
  rw [add_sub_cancel_left]
  by_cases h : i = 0
  · simp [h, increment_zero]
  have hv := factorization_lt (p := p) (Nat.pos_of_ne_zero h) ((mem_range.mp hi).trans_le hk)
  simpa only [pow_one] using (increment_dvd (p := p) (r := r) (i := i) (a := 1) (by omega))

private lemma unitPrefix_one (r k : ℕ) : Approx (P ^ r) (unitPrefix p r k) 1 := by
  rw [unitPrefix]
  conv_rhs => rw [← prod_const_one (s := range k)]
  refine Approx.prod fun i _ => ?_
  change P ^ r ∣ 1 + P ^ r * recip p i - 1
  rw [add_sub_cancel_left]
  exact dvd_mul_right _ _

private lemma unitPrefix_linear (r k : ℕ) :
    Approx (P ^ (r + r)) (unitPrefix p r k) (1 + P ^ r * harmonicUnits p 1 k) := by
  simpa only [pow_add, pow_two, harmonicUnits, pow_one, unitPrefix] using
    (prod_linear (range k) (P ^ r) (recip p))

private lemma unit_of_residue_ne_zero {x : ℤ_[p]} (hx : toZMod x ≠ 0) : IsUnit x := by
  rw [PadicInt.isUnit_iff]
  have h : ¬‖x‖ < 1 := by rwa [PadicInt.norm_lt_one_iff_dvd, ← residue_prime_zero]
  exact le_antisymm (PadicInt.norm_le_one x) (le_of_not_gt h)

private lemma unit_of_approx {x y : ℤ_[p]} (h : Approx P x y) (hy : IsUnit y) : IsUnit x := by
  have he := residue_prime_zero.mpr h
  rw [map_sub, sub_eq_zero] at he
  exact unit_of_residue_ne_zero (he ▸ (hy.map (toZMod (p := p))).ne_zero)

private lemma unitPrefix_sq {r s u : ℕ} (hr : 2 ≤ r) (hs : 0 < s) (hsr : s ≤ r) (hu : 0 < u) :
    Approx (P ^ (r + 2 * s + 2)) (unitPrefix p r (p ^ s * u) ^ 2)
      (1 + P ^ r * (P ^ r + (p ^ s * u : ℕ)) * reflectedSum p (p ^ s * u)) := by
  have hp : p.Prime := Fact.out
  let k := p ^ s * u
  let z : ℤ_[p] := k
  let a := P ^ r
  have hk : 0 < k := Nat.mul_pos (pow_pos hp.pos _) hu
  have hkp : p ∣ k := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') _
  have hprod : unitPrefix p r k =
      ∏ i ∈ Ico 1 k, (1 + a * recip p i) := by
    rw [unitPrefix, prod_range_eq_mul_Ico _ hk, recip_eq_zero (dvd_zero p), mul_zero, add_zero,
      one_mul]
  have hreflect : (∏ i ∈ Ico 1 k, (1 + a * recip p (k - i))) =
      ∏ i ∈ Ico 1 k, (1 + a * recip p i) := by
    have h := prod_Ico_reflect (fun i => 1 + a * recip p i) 1 (m := k) (n := k) (by omega)
    simpa only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] using h
  rw [pow_two, hprod]
  nth_rewrite 1 [← hreflect]
  rw [← prod_mul_distrib]
  have hfactor (i : ℕ) (hi : i ∈ Ico 1 k) :
      (1 + a * recip p (k - i)) * (1 + a * recip p i) =
        1 + (a * (a + z)) * (recip p i * recip p (k - i)) := by
    linear_combination a * recip_reflect hkp (mem_Ico.mp hi).2.le
  rw [prod_congr rfl hfactor]
  apply (prod_linear (Ico 1 k) (a * (a + z)) _).mono
  have hdiv : P ^ (r + s) ∣ a * (a + z) := by
    apply dvd_mul_pow (dvd_refl a)
    apply dvd_add
    · exact pow_dvd_pow P hsr
    · change P ^ s ∣ ((p ^ s * u : ℕ) : ℤ_[p])
      push_cast
      exact dvd_mul_right _ _
  exact (pow_dvd_pow P (by omega : r + 2 * s + 2 ≤ (r + s) * 2)).trans
    (by simpa only [pow_mul] using pow_dvd_pow_of_dvd hdiv 2)


private lemma double_harmonic {a b N s : ℕ} (ha : Odd a) (hb : Odd b)
    (hab : a + b < p - 1) (hp2 : 2 < p) (hs : 0 < s) (hN : p ^ s ∣ N) :
    P ∣ ∑ i ∈ range N, recip p i ^ a * harmonicUnits p b i := by
  by_cases hN0 : N = 0
  · simp [hN0]
  have hNpos := Nat.pos_of_ne_zero hN0
  let f (i : ℕ) := ((i : ZMod p)⁻¹) ^ a
  let g (i : ℕ) := ((i : ZMod p)⁻¹) ^ b
  rw [← residue_prime_zero]
  simp only [harmonicUnits, map_sum, map_mul, map_pow, residue_recip]
  change (∑ i ∈ range N, f i * ∑ j ∈ range i, g j) = 0
  have hNp := (dvd_pow_self p hs.ne').trans hN
  have hneg (i : ℕ) (hi : i ≤ N) : ((N - i : ℕ) : ZMod p) = -(i : ZMod p) := by
    rw [Nat.cast_sub hi, (ZMod.natCast_eq_zero_iff N p).2 hNp, zero_sub]
  have hf (i : ℕ) (hi : i ≤ N) : f (N - i) = -f i := by
    simp only [f, hneg i hi, inv_neg, ha.neg_pow]
  have hg (i : ℕ) (hi : i ≤ N) : g (N - i) = -g i := by
    simp only [g, hneg i hi, inv_neg, hb.neg_pow]
  have hg0 : g 0 = 0 := by simp [g, hb.pos.ne']
  have hsumg : ∑ j ∈ range N, g j = 0 := by
    have hd : P ∣ harmonicUnits p b N := (dvd_pow_self P hs.ne').trans
      (harmonic_multiple (p := p) (e := b) (by omega) hp2 hs hN)
    simpa only [harmonicUnits, map_sum, map_pow, residue_recip] using residue_prime_zero.mpr hd
  have hdiag : ∑ i ∈ range N, f i * g i = 0 := by
    simp only [f, g, ← pow_add]
    have hd : P ∣ harmonicUnits p (a + b) N :=
      (dvd_pow_self P hs.ne').trans (harmonic_multiple hab hp2 hs hN)
    simpa only [harmonicUnits, map_sum, map_pow, residue_recip] using residue_prime_zero.mpr hd
  have hG (i : ℕ) (hi : i ∈ Ico 1 N) :
      (∑ j ∈ range (N - i), g j) = (∑ j ∈ range i, g j) + g i := by
    have hi' := mem_Ico.mp hi
    have ht := sum_range_add_sum_Ico g (show N - i ≤ N by omega)
    rw [hsumg] at ht
    have href : (∑ j ∈ Ico 1 (i + 1), g (N - j)) = ∑ j ∈ Ico (N - i) N, g j := by
      have h := sum_Ico_reflect g 1 (m := i + 1) (n := N) (by omega)
      simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using h
    have heq : (∑ j ∈ Ico (N - i) N, g j) = -(∑ j ∈ range i, g j) - g i := by
      rw [← href, sum_congr rfl (fun j hj => hg j (by have := mem_Ico.mp hj; omega)),
        sum_neg_distrib, sub_eq_add_neg, ← neg_add, ← sum_range_succ]
      rw [sum_range_eq_add_Ico _ (by omega : 0 < i + 1), hg0, zero_add]
    rw [heq] at ht
    linear_combination ht
  let G (i : ℕ) := ∑ j ∈ range i, g j
  have hflip := reflect_Ico (fun i => f i * G i) (k := N)
  have hflip' : (∑ i ∈ Ico 1 N, (-(f i * G i) - f i * g i)) =
      ∑ i ∈ Ico 1 N, f i * G i := by
    rw [← hflip]
    refine sum_congr rfl fun i hi => ?_
    rw [hf i (mem_Ico.mp hi).2.le, show G (N - i) = G i + g i from hG i hi]
    ring
  have hdiag' : ∑ i ∈ Ico 1 N, f i * g i = 0 := by
    rwa [sum_range_eq_add_Ico _ hNpos, hg0, mul_zero, zero_add] at hdiag
  rw [sum_sub_distrib, sum_neg_distrib, hdiag', sub_zero] at hflip'
  rw [sum_range_eq_add_Ico _ hNpos]
  change f 0 * G 0 + (∑ i ∈ Ico 1 N, f i * G i) = 0
  have htwo : (2 : ZMod p) ≠ 0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp2
      ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  have hzero : (∑ i ∈ Ico 1 N, f i * G i) = 0 := by
    apply (mul_eq_zero.mp (show (2 : ZMod p) * (∑ i ∈ Ico 1 N, f i * G i) = 0 by
      linear_combination -hflip')).resolve_left htwo
  simp [G, hzero]

private noncomputable def multiplePrefix (p : ℕ) [Fact p.Prime] (r k : ℕ) : ℤ_[p] :=
  ∏ i ∈ range k, (1 + if p ∣ i then increment p r i else 0)

private lemma prefix_split (r k : ℕ) :
    choosePrefix p r k = multiplePrefix p r k * unitPrefix p r k := by
  rw [choosePrefix, multiplePrefix, unitPrefix, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : p ∣ i
  · simp [h, recip_eq_zero h]
  · simp [h, increment_unit r h]

private lemma multiplePrefix_one {r k : ℕ} (hr : 0 < r) (hk : k ≤ p ^ r) :
    Approx P (multiplePrefix p r k) 1 := by
  have h₁ := (unitPrefix_one r k).mono (dvd_pow_self P hr.ne')
  have h₂ := (Approx.refl P (multiplePrefix p r k)).mul h₁
  rw [← prefix_split, mul_one] at h₂
  exact h₂.symm.trans (prefix_one hk)

private lemma weighted_prefix_identity {R : Type*} [CommRing R] (x w : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, x i * w i) = (∑ i ∈ range n, x i) * w n +
      ∑ j ∈ range n, (∑ i ∈ range (j + 1), x i) * (w j - w (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => x i * w i), ih,
      sum_range_succ (fun j => (∑ i ∈ range (j + 1), x i) * (w j - w (j + 1))),
      sum_range_succ (n := n) x]
    ring

private lemma weighted_units {r d : ℕ} (hr : 2 ≤ r) (hd : Odd d) (hdp : d + 1 < p - 1)
    (hp2 : 2 < p) :
    P ^ 3 ∣ ∑ i ∈ range (p ^ r), recip p i ^ d * multiplePrefix p r i ^ d := by
  rw [weighted_prefix_identity]
  apply dvd_add
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow P (by omega : 3 ≤ r + 1)).trans
      (odd_harmonic hd hdp hp2 (by omega) (dvd_refl (p ^ r)))) _
  · refine Finset.dvd_sum fun j hj => ?_
    by_cases hdj : p ∣ j
    · by_cases h0 : j = 0
      · simp [h0, recip_eq_zero (dvd_zero p), hd.pos.ne']
      let s := j.factorization p
      have hjpos := Nat.pos_of_ne_zero h0
      have hsr : s < r := factorization_lt hjpos (mem_range.mp hj)
      have hs : 0 < s := Nat.Prime.factorization_pos_of_dvd Fact.out h0 hdj
      have hdj' : p ^ s ∣ j := (Fact.out : p.Prime).pow_dvd_iff_le_factorization h0 |>.mpr le_rfl
      rw [sum_range_succ (fun i => recip p i ^ d), recip_eq_zero hdj, zero_pow hd.pos.ne', add_zero]
      have hd₁ := odd_harmonic hd hdp hp2 hs hdj'
      have hd₂ : P ^ (r - s) ∣ multiplePrefix p r j ^ d - multiplePrefix p r (j + 1) ^ d := by
        have ht : Approx (P ^ (r - s)) (1 + increment p r j) 1 := by
          change P ^ (r - s) ∣ 1 + increment p r j - 1
          rw [add_sub_cancel_left]
          exact increment_dvd le_rfl
        have h := ((Approx.refl _ (multiplePrefix p r j)).mul ht).pow d
        have hstep : multiplePrefix p r (j + 1) =
            multiplePrefix p r j * (1 + increment p r j) := by
          simp only [multiplePrefix, prod_range_succ, ite_eq_left hdj]
        rw [← hstep, mul_one] at h
        exact h.symm
      exact (pow_dvd_pow P (by omega : 3 ≤ (s + 1) + (r - s))).trans (dvd_mul_pow hd₁ hd₂)
    · have hstep : multiplePrefix p r (j + 1) = multiplePrefix p r j := by
        simp only [multiplePrefix, prod_range_succ, ite_eq_right hdj, add_zero, mul_one]
      rw [hstep, sub_self, mul_zero]
      exact dvd_zero _

private lemma prefix_odd_nonmultiples {r d : ℕ} (hr : 2 ≤ r) (hd : Odd d)
    (hdp : d + 1 < p - 1) (hp2 : 2 < p) :
    P ^ 3 ∣ ∑ i ∈ range (p ^ r), recip p i ^ d * choosePrefix p r i ^ d := by
  have H (k : ℕ) (hk : k < p ^ r) :
      Approx (P ^ 3) (choosePrefix p r k ^ d)
        (multiplePrefix p r k ^ d + (d : ℤ_[p]) * P ^ r * harmonicUnits p 1 k) := by
    let B := multiplePrefix p r k
    let H := harmonicUnits p 1 k
    let q := P ^ r
    have hlin : Approx (P ^ (r + r)) ((1 + q * H) ^ d) (1 + (d : ℤ_[p]) * q * H) := by
      simpa only [q, one_pow, mul_one, pow_add, pow_two] using (pow_linear q 1 H d)
    have h := ((unitPrefix_linear (p := p) r k).pow d).trans hlin
    have h' := (Approx.refl (P ^ (r + r)) (B ^ d)).mul h
    rw [prefix_split, mul_pow]
    refine (h'.mono (pow_dvd_pow P (by omega))).trans ?_
    have hB := (multiplePrefix_one (p := p) (by omega) hk.le).pow d
    rw [one_pow] at hB
    have hdiv : P ^ 2 ∣ (d : ℤ_[p]) * q * H := by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow P hr) _) _
    have ht := hB.mul_error hdiv
    rw [← pow_succ P 2] at ht
    convert (Approx.refl (P ^ 3) (B ^ d)).add ht using 2 <;> ring
  have h := Approx.sum (s := range (p ^ r)) (fun k hk =>
    (Approx.refl (P ^ 3) (recip p k ^ d)).mul (H k (mem_range.mp hk)))
  apply Approx.zero.mp (h.trans (Approx.zero.mpr ?_))
  simp only [mul_add, sum_add_distrib]
  apply dvd_add (weighted_units hr hd hdp hp2)
  have hdbl : P ∣ ∑ k ∈ range (p ^ r), recip p k ^ d * harmonicUnits p 1 k :=
    double_harmonic hd odd_one hdp hp2 (by omega) (dvd_refl (p ^ r))
  have heq :
      (∑ k ∈ range (p ^ r), recip p k ^ d * ((d : ℤ_[p]) * P ^ r * harmonicUnits p 1 k)) =
        ((d : ℤ_[p]) * P ^ r) *
          (∑ k ∈ range (p ^ r), recip p k ^ d * harmonicUnits p 1 k) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [heq]
  exact (pow_dvd_pow P (by omega : 3 ≤ r + 1)).trans
    (dvd_mul_pow (dvd_mul_of_dvd_right (dvd_refl (P ^ r)) _) (by simpa using hdbl))


private lemma increment_scale {a r : ℕ} (ha : a ≤ r) (i : ℕ) :
    increment p r (p ^ a * i) = increment p (r - a) i := by
  induction a generalizing r with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, increment_mul_idx, ih (by omega)]
    congr 1
    omega

private lemma prefix_top (s u : ℕ) (hu : u ≤ p) :
    Approx (P ^ 2) (choosePrefix p (s + 1) (p ^ s * u))
      (1 + P * harmonicUnits p 1 u) := by
  have hp : p.Prime := Fact.out
  let k := p ^ s * u
  let F (i : ℕ) := 1 + increment p (s + 1) i
  rw [choosePrefix, ← prod_filter_mul_prod_filter_not _ (p ^ s ∣ ·),
    multiples_range _ _ (pow_pos hp.pos _), prod_map]
  have h₁ : (∏ i ∈ range u, F (p ^ s * i)) = unitPrefix p 1 u := by
    rw [unitPrefix]
    refine prod_congr rfl fun i hiu => ?_
    change 1 + increment p (s + 1) (p ^ s * i) = 1 + P ^ 1 * recip p i
    rw [increment_scale (by omega), Nat.add_sub_cancel_left]
    by_cases h : p ∣ i
    · rw [recip_eq_zero h, mul_zero]
      by_cases hi : i = 0
      · rw [hi, increment_zero]
      · have hi' : i < p := (mem_range.mp hiu).trans_le hu
        exact False.elim ((Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi) hi') h)
    · rw [increment_unit 1 h]
  have h₂ : Approx (P ^ 2) (∏ i ∈ (range k).filter (fun i => ¬p ^ s ∣ i), F i) 1 := by
    conv_rhs => rw [← prod_const_one (s := (range k).filter (fun i => ¬p ^ s ∣ i))]
    refine Approx.prod fun i hi => ?_
    have hn := (mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
    have hlt : i.factorization p < s :=
      Nat.lt_of_not_ge (fun h => hn ((hp.pow_dvd_iff_le_factorization hi0).mpr h))
    change P ^ 2 ∣ (1 + increment p (s + 1) i) - 1
    rw [add_sub_cancel_left]
    exact increment_dvd (by omega)
  change Approx (P ^ 2) ((∏ i ∈ range u, F (p ^ s * i)) *
    ∏ i ∈ (range k).filter (fun i => ¬p ^ s ∣ i), F i) _
  rw [h₁]
  have hu := (unitPrefix_linear (p := p) 1 u)
  simpa only [pow_one, mul_one] using hu.mul h₂

private lemma paired_unit_power {r s t u d : ℕ} (hr : 2 ≤ r) (hs : 0 < s) (hrt : r = s + t)
    (hu : 0 < u) (hp : 5 < p) {C : ℤ_[p]}
    (hC : harmonicUnits p 2 (p ^ s) = P ^ s * C) :
    Approx (P ^ (r + 2 * s + 2)) (2 * (unitPrefix p r (p ^ s * u) ^ d - 1))
      (P ^ (r + 2 * s) * (-(d : ℤ_[p]) * C) * ((P ^ t + u) * u)) := by
  let q := P ^ (r + 2 * s)
  let M := P ^ (r + 2 * s + 2)
  let U := unitPrefix p r (p ^ s * u)
  let v : ℤ_[p] := -C * ((P ^ t + u) * u)
  have hblocks := (Approx.refl (P ^ (s + 2)) (-(1 : ℤ_[p]))).mul
    (harmonic_square_blocks (p := p) hp hs u)
  simp only [neg_one_mul] at hblocks
  have H := (reflectedSum_approx (p := p) hp hs
    (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hu) (dvd_mul_right (p ^ s) u)).trans hblocks
  have hcast : P ^ r * (P ^ r + (p ^ s * u : ℕ)) =
      P ^ (r + s) * (P ^ t + u) := by
    push_cast
    have h : P ^ r = P ^ s * P ^ t := by rw [hrt, pow_add]
    rw [pow_add P r s]
    nth_rewrite 2 [h]
    ring
  have hdiv : P ^ (r + s) ∣ P ^ r * (P ^ r + (p ^ s * u : ℕ)) := by
    rw [hcast]
    exact dvd_mul_right _ _
  have hscale := H.mul_error hdiv
  have h₂ : Approx M (U ^ 2) (1 + q * v) := by
    refine (unitPrefix_sq (p := p) hr hs (by omega) hu).trans ?_
    have hh := (Approx.refl M (1 : ℤ_[p])).add (by
      rw [← pow_add, show r + s + (s + 2) = r + 2 * s + 2 by omega] at hscale
      exact hscale)
    convert hh using 2
    rw [hcast, hC]
    simp only [q, v]
    rw [show r + 2 * s = (r + s) + s by omega, pow_add P (r + s) s]
    ring
  have hq : q ∣ M := pow_dvd_pow P (by omega)
  have hU : Approx P (U ^ d) 1 := by
    simpa only [one_pow] using ((unitPrefix_one (p := p) r (p ^ s * u)).mono
      (dvd_pow_self P (by omega))).pow d
  have hu' : IsUnit (U ^ d + 1) :=
    unit_of_approx (by simpa only [one_add_one_eq_two] using hU.add (Approx.refl P 1))
      (unit_two (by omega))
  have hsquare : Approx M ((U ^ d) ^ 2) (1 + q * ((d : ℤ_[p]) * v)) := by
    rw [← pow_mul, mul_comm d 2, pow_mul]
    refine (h₂.pow d).trans ((pow_linear q 1 v d).mono ?_ |>.trans ?_)
    · dsimp [q, M]
      rw [← pow_mul]
      exact pow_dvd_pow P (by omega)
    · simpa only [one_pow, mul_one, mul_assoc, mul_left_comm (d : ℤ_[p]) q] using
        (Approx.refl M (1 + q * ((d : ℤ_[p]) * v)))
  have h₃ : q ∣ U ^ d - 1 := by
    have h := (hsquare.mono hq).trans (show Approx q (1 + q * ((d : ℤ_[p]) * v)) 1 by
      exact ⟨(d : ℤ_[p]) * v, by ring⟩)
    apply Approx.zero.mp
    apply Approx.cancel hu'
    change q ∣ (U ^ d + 1) * (U ^ d - 1) - (U ^ d + 1) * 0
    rw [show (U ^ d + 1) * (U ^ d - 1) - (U ^ d + 1) * 0 = (U ^ d) ^ 2 - 1 by ring]
    exact h
  have h₄ : Approx M ((U ^ d) ^ 2) (1 + 2 * (U ^ d - 1)) := by
    change M ∣ (U ^ d) ^ 2 - (1 + 2 * (U ^ d - 1))
    rw [show (U ^ d) ^ 2 - (1 + 2 * (U ^ d - 1)) = (U ^ d - 1) ^ 2 by ring]
    have hpow : P ^ ((r + 2 * s) * 2) ∣ (U ^ d - 1) ^ 2 := by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd h₃ 2
    exact (pow_dvd_pow P (by omega : r + 2 * s + 2 ≤ (r + 2 * s) * 2)).trans hpow
  have h := (h₄.symm.trans hsquare).sub (Approx.refl M (1 : ℤ_[p]))
  simp only [add_sub_cancel_left] at h
  have hv : q * ((d : ℤ_[p]) * v) =
      P ^ (r + 2 * s) * (-(d : ℤ_[p]) * C) * ((P ^ t + u) * u) := by
    dsimp only [q, v]
    ring
  rwa [hv] at h


private lemma recip_power_step {e i : ℕ} (he : 0 < e) :
    (i : ℤ_[p]) * recip p i ^ (e + 1) = recip p i ^ e := by
  by_cases hi : p ∣ i
  · simp [recip_eq_zero hi, he.ne']
  rw [pow_succ, mul_left_comm, mul_comm (i : ℤ_[p]), recip_mul hi, mul_one]

private lemma profile_sum {s t e : ℕ} (ht : 0 < t) (he : Odd e) (hep : e + 2 < p - 1)
    (hp2 : 2 < p) :
    P ^ (if t = 1 then 2 else 1) ∣
      ∑ u ∈ range (p ^ t), ((P ^ t + u) * u) * recip p u ^ (e + 2) *
        choosePrefix p (s + t) (p ^ s * u) ^ (e + 2) := by
  have hp : p.Prime := Fact.out
  have hterm (u : ℕ) :
      ((P ^ t + u) * u) * recip p u ^ (e + 2) =
        recip p u ^ e + P ^ t * recip p u ^ (e + 1) := by
    calc
      _ = (P ^ t + u) * ((u : ℤ_[p]) * recip p u ^ (e + 2)) := by ring
      _ = _ := by rw [recip_power_step (by omega : 0 < e + 1), add_mul, recip_power_step he.pos,
          add_comm]
  simp_rw [hterm]
  by_cases h : t = 1
  · subst t
    simp only [pow_one]
    let d : ℕ := e + 2
    let A (u : ℕ) := recip p u ^ e
    let B (u : ℕ) := recip p u ^ (e + 1)
    let H (u : ℕ) := harmonicUnits p 1 u
    have hprefix (u : ℕ) (hu : u ∈ range p) :
        Approx (P ^ 2) (choosePrefix p (s + 1) (p ^ s * u) ^ d) (1 + (d : ℤ_[p]) * P * H u) := by
      apply ((prefix_top (p := p) s u (mem_range.mp hu).le).pow d).trans
      simpa only [one_pow, mul_one] using pow_linear P 1 (H u) d
    have hsum := Approx.sum (s := range p) (fun u hu =>
      (Approx.refl (P ^ 2) (A u + P * B u)).mul (hprefix u hu))
    have hlin (u : ℕ) :
        Approx (P ^ 2) ((A u + P * B u) * (1 + (d : ℤ_[p]) * P * H u))
          (A u + P * B u + ((d : ℤ_[p]) * P) * (A u * H u)) := by
      exact ⟨B u * (d : ℤ_[p]) * H u, by ring⟩
    apply Approx.zero.mp ((hsum.trans (Approx.sum fun u _ => hlin u)).trans (Approx.zero.mpr ?_))
    simp only [sum_add_distrib, ← mul_sum]
    have ha : P ^ 2 ∣ ∑ u ∈ range p, A u :=
      odd_harmonic he (by omega) hp2 (by decide : 0 < 1) (by rw [pow_one] : p ^ 1 ∣ p)
    have hb : P ∣ ∑ u ∈ range p, B u := harmonic_prime (p := p) (e := e + 1) (by omega)
    have hh : P ∣ ∑ u ∈ range p, A u * H u :=
      double_harmonic he odd_one (by omega) hp2 (by decide : 0 < 1)
        (by rw [pow_one] : p ^ 1 ∣ p)
    rw [pow_two] at ha ⊢
    exact dvd_add (dvd_add ha (mul_dvd_mul_left P hb))
      (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul_left P hh) _)
  · rw [ite_eq_right h, pow_one]
    have hsum : Approx P
        (∑ u ∈ range (p ^ t), (recip p u ^ e + P ^ t * recip p u ^ (e + 1)) *
          choosePrefix p (s + t) (p ^ s * u) ^ (e + 2)) (harmonicUnits p e (p ^ t)) := by
      rw [harmonicUnits]
      refine Approx.sum fun u hu => ?_
      have hku : p ^ s * u ≤ p ^ (s + t) := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (mem_range.mp hu).le
      have h₁ : Approx P (recip p u ^ e + P ^ t * recip p u ^ (e + 1)) (recip p u ^ e) := by
        change P ∣ _
        rw [add_sub_cancel_left]
        exact dvd_mul_of_dvd_left (dvd_pow_self P ht.ne') _
      simpa only [one_pow, mul_one] using h₁.mul ((prefix_one hku).pow (e + 2))
    apply Approx.zero.mp (hsum.trans (Approx.zero.mpr ?_))
    exact (dvd_pow_self P ht.ne').trans (harmonic_lift (by omega) hp2 t)

private noncomputable def difference (p : ℕ) [Fact p.Prime] (r d k : ℕ) : ℤ_[p] :=
  (Nat.multichoose (p ^ r) (p * k) : ℤ_[p]) ^ d -
    (Nat.multichoose (p ^ (r - 1)) k : ℤ_[p]) ^ d

private lemma layer {r s t e : ℕ} (hr : r = s + 1 + t) (ht : 0 < t)
    (he : Odd e) (hep : e + 3 < p - 1) :
    P ^ (3 * r + (e + 2)) ∣
      ∑ u ∈ range (p ^ t), if p ∣ u then 0 else difference p r (e + 2) (p ^ s * u) := by
  have hp : p.Prime := Fact.out
  have hepos := he.pos
  let d := e + 2
  let a := r + 2 * (s + 1)
  let b := d * t
  let j := if t = 1 then 2 else 1
  let W (u : ℕ) := recip p u ^ d * choosePrefix p (s + t) (p ^ s * u) ^ d
  let U (u : ℕ) := unitPrefix p r (p ^ (s + 1) * u) ^ d - 1
  obtain ⟨C, hC⟩ := harmonic_lift (p := p) (e := 2) (by omega) (by omega) (s + 1)
  have ht' (u : ℕ) (hu : u ∈ range (p ^ t)) :
      (if p ∣ u then 0 else difference p r d (p ^ s * u)) = P ^ b * (W u * U u) := by
    by_cases h : p ∣ u
    · simp [h, W, recip_eq_zero h, show d ≠ 0 by dsimp [d]; omega]
    have hu0 : 0 < u := Nat.pos_of_ne_zero (fun hu => h (hu ▸ dvd_zero p))
    have h₁ : 0 < p ^ s * u := Nat.mul_pos (pow_pos hp.pos _) hu0
    have h₂ : p ^ s * u < p ^ (r - 1) := by
      rw [show r - 1 = s + t by omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hu) (pow_pos hp.pos _)
    have h₃ : p * (p ^ s * u) < p ^ r := by
      rw [show p ^ r = p * p ^ (r - 1) by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']]
      exact Nat.mul_lt_mul_of_pos_left h₂ hp.pos
    have h₄ : p * (p ^ s * u) = p ^ (s + 1) * u := by rw [pow_succ', mul_assoc]
    rw [ite_eq_right h, difference, choose_eq_increment_mul_prefix (Nat.mul_pos hp.pos h₁) h₃,
      choose_eq_increment_mul_prefix h₁ h₂, increment_mul_idx, prefix_mul_idx, h₄,
      increment_scale (by omega), show r - 1 - s = t by omega, increment_unit t h,
      show r - 1 = s + t by omega]
    simp only [W, U, b, mul_pow, ← pow_mul, Nat.mul_comm t d]
    ring
  rw [sum_congr rfl ht']
  rw [← mul_sum]
  have hmain :
      P ^ (a + j) ∣ ∑ u ∈ range (p ^ t), W u * (2 * U u) := by
    have htaylor (u : ℕ) :
        Approx (P ^ (a + j)) (W u * (2 * U u))
          (P ^ a * (-(d : ℤ_[p]) * C) * (((P ^ t + u) * u) * W u)) := by
      by_cases hu : u = 0
      · simp only [hu, Nat.cast_zero, mul_zero, zero_mul, W, recip_eq_zero (dvd_zero p),
          zero_pow (by dsimp [d]; omega : d ≠ 0)]
        exact Approx.refl _ _
      have hpair := paired_unit_power (p := p) (s := s + 1) (t := t) (d := d)
        (by omega : 2 ≤ r) (by omega) hr (Nat.pos_of_ne_zero hu) (by omega) hC
      have hj : a + j ≤ r + 2 * (s + 1) + 2 := by
        dsimp only [a, j]
        split <;> omega
      have hpair' := (Approx.refl (P ^ (a + j)) (W u)).mul (hpair.mono (pow_dvd_pow P hj))
      have heq : W u * (P ^ a * (-(d : ℤ_[p]) * C) * ((P ^ t + u) * u)) =
          P ^ a * (-(d : ℤ_[p]) * C) * (((P ^ t + u) * u) * W u) := by ring
      rw [← heq]
      exact hpair'
    apply Approx.zero.mp ((Approx.sum fun u _ => htaylor u).trans (Approx.zero.mpr ?_))
    rw [← mul_sum, pow_add P a j, mul_assoc]
    apply mul_dvd_mul_left
    have hprofile := profile_sum (p := p) (s := s) (t := t) ht he (by omega) (by omega)
    have hsum :
        (∑ u ∈ range (p ^ t), ((P ^ t + u) * u) * W u) =
          ∑ u ∈ range (p ^ t), ((P ^ t + u) * u) * recip p u ^ (e + 2) *
            choosePrefix p (s + t) (p ^ s * u) ^ (e + 2) := by
      exact sum_congr rfl fun u _ => by dsimp [W, d]; ring
    rw [hsum]
    exact dvd_mul_of_dvd_right hprofile _
  have hcancel : P ^ (a + j) ∣ ∑ u ∈ range (p ^ t), W u * U u := by
    apply Approx.zero.mp
    apply Approx.cancel (unit_two (by omega))
    rw [mul_zero]
    apply Approx.zero.mpr
    rw [mul_sum]
    have hsum :
        (∑ u ∈ range (p ^ t), 2 * (W u * U u)) = ∑ u ∈ range (p ^ t), W u * (2 * U u) :=
      sum_congr rfl fun u _ => by ring
    rwa [hsum]
  apply (pow_dvd_pow P (show 3 * r + (e + 2) ≤ b + (a + j) by
    dsimp [a, b, j, d]
    split
    · subst t; simp; omega
    · have hh := Nat.mul_le_mul (show 1 ≤ e by exact he.pos)
        (show 1 ≤ t - 1 by omega)
      have heq : e * (t - 1) + e = e * t := by
        rw [← Nat.mul_succ, show (t - 1).succ = t by omega]
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega)).trans
  rw [pow_add]
  exact mul_dvd_mul_left _ hcancel

private lemma sum_strata {R : Type*} [AddCommMonoid R] (p n : ℕ) (hp : 0 < p)
    (f : ℕ → R) :
    (∑ k ∈ range (p ^ n), f k) =
      f 0 + ∑ s ∈ range n, ∑ u ∈ range (p ^ (n - s)), if p ∣ u then 0 else f (p ^ s * u) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', ← sum_filter_add_sum_filter_not _ (p ∣ ·),
      multiples_range p (p ^ n) hp, sum_map]
    change (∑ k ∈ range (p ^ n), f (p * k)) +
      (∑ k ∈ (range (p * p ^ n)).filter (fun k => ¬p ∣ k), f k) = _
    rw [ih (fun k => f (p * k)), sum_range_succ', add_assoc]
    simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul, sum_filter, ite_not,
      Nat.add_sub_add_right, pow_succ', mul_assoc]

private lemma main_congruence {r e : ℕ} (hr : 2 ≤ r) (he : Odd e) (hep : e + 3 < p - 1) :
    P ^ (3 * r + (e + 2)) ∣
      (∑ k ∈ range (p ^ r), (Nat.multichoose (p ^ r) k : ℤ_[p]) ^ (e + 2)) -
        ∑ k ∈ range (p ^ (r - 1)), (Nat.multichoose (p ^ (r - 1)) k : ℤ_[p]) ^ (e + 2) := by
  have hp : p.Prime := Fact.out
  let d := e + 2
  let F (n k : ℕ) := (Nat.multichoose (p ^ n) k : ℤ_[p]) ^ d
  have hdecomp :
      (∑ k ∈ range (p ^ r), F r k) - ∑ k ∈ range (p ^ (r - 1)), F (r - 1) k =
      (∑ k ∈ range (p ^ (r - 1)), difference p r d k) +
        ∑ k ∈ range (p ^ r), if p ∣ k then 0 else F r k := by
    rw [← sum_filter_add_sum_filter_not _ (p ∣ ·)]
    have hpow : p ^ r = p * p ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hm : (∑ k ∈ (range (p ^ r)).filter (p ∣ ·), F r k) =
        ∑ k ∈ range (p ^ (r - 1)), F r (p * k) := by
      rw [hpow, multiples_range p _ hp.pos, sum_map]
      rfl
    rw [hm, sum_filter, add_sub_right_comm, ← sum_sub_distrib]
    simp only [ite_not]
    rfl
  change P ^ (3 * r + d) ∣ (∑ k ∈ range (p ^ r), F r k) -
    ∑ k ∈ range (p ^ (r - 1)), F (r - 1) k
  rw [hdecomp]
  apply dvd_add
  · rw [sum_strata p (r - 1) hp.pos, show difference p r d 0 = 0 by simp [difference], zero_add]
    apply Finset.dvd_sum
    intro s hs
    have hs' := mem_range.mp hs
    exact layer (r := r) (s := s) (t := r - 1 - s) (by omega) (by omega) he hep
  · have hodd : Odd d := by
      obtain ⟨z, hz⟩ := he
      exact ⟨z + 1, by dsimp [d]; omega⟩
    have hscale :
        (∑ k ∈ range (p ^ r), if p ∣ k then 0 else F r k) =
          P ^ (d * r) * ∑ k ∈ range (p ^ r), recip p k ^ d * choosePrefix p r k ^ d := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      by_cases h : p ∣ k
      · simp [h, recip_eq_zero h, hodd.pos.ne']
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun hk => h (hk ▸ dvd_zero p))
      simp only [ite_eq_right h, F, choose_eq_increment_mul_prefix hk0 (mem_range.mp hk),
        increment_unit r h, mul_pow, ← pow_mul, Nat.mul_comm r d, mul_assoc]
    rw [hscale]
    apply (pow_dvd_pow P (show 3 * r + d ≤ d * r + 3 by
      dsimp [d]
      have hh := Nat.mul_le_mul_right (r - 1) he.pos
      have heq : e * (r - 1) + e = e * r := by
        rw [← Nat.mul_succ, show (r - 1).succ = r by omega]
      simp only [Nat.add_mul, Nat.one_mul] at *
      omega)).trans
    rw [pow_add]
    exact mul_dvd_mul_left _ (prefix_odd_nonmultiples hr hodd hep (by omega))

end Padic

/-- OEIS A375178: for every m ≥ 1, r ≥ 2 and prime p ≥ 2m + 5, b_m(pʳ) ≡ b_m(pʳ⁻¹) (mod
p^(3r+2m+1)).

Moved from `OpenConjectures/NumberTheory/OeisA375178`. -/
public theorem odd_multichoose_power_supercongruence_holds : odd_multichoose_power_supercongruence
    := by
  intro m r p hm hr hp hp'
  let instPrimeP : Fact p.Prime := ⟨hp⟩
  let e := 2 * m - 1
  have he : Odd e := ⟨m - 1, by dsimp [e]; omega⟩
  have he' : e + 3 < p - 1 := by dsimp [e]; omega
  have h := main_congruence (p := p) hr he he'
  rw [show e + 2 = 2 * m + 1 by dsimp [e]; omega] at h
  change Nat.ModEq _ _ _
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have h' := (approx_residue (p := p) (3 * r + (2 * m + 1))).mp h
  simpa only [oddMultichoosePowerSum, Nat.cast_sum, Nat.cast_pow, map_sum, map_pow,
    map_natCast, Nat.add_assoc] using h'

end MathlibExt.NumberTheory.OeisA375178Wanted
