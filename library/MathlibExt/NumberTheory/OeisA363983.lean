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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Formal Conjectures notice above covers the adapted statement declarations
(`alternatingTripleBinomialSum` and `alternating_triple_binomial_supercongruence`).
The Meta notice covers the new proof, integration/adaptation changes, and freshly written
documentation; no software license is assigned to website or paper prose.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Alternating triple-binomial supercongruence

For a prime `p ≥ 5` and positive integers `n` and `r`, the sums of
[OEIS A363983](https://oeis.org/A363983) at `n * p ^ r` and `n * p ^ (r - 1)`
are congruent modulo `p ^ (3 * r)`.

We absorb the sign `(-1) ^ k` in a binomial coefficient with negative upper index.
At indices divisible by `p`, pairing the factors of falling factorials gives a
termwise congruence. At the other indices, summation by parts reduces the claim
to vanishing sums of inverse squares.


## Statement sources

Statement from OEIS A363983, revision 18 (full statement credits in PR #15683); the proof in this file is newly written.

* https://oeis.org/A363983
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A363983_conjecture_supercongruence.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/363983_3f7e4c53.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/363983_3f7e4c53.lean
* https://mathworld.wolfram.com/StrehlIdentities.html
-/

namespace MathlibExt.NumberTheory.OeisA363983Wanted

/-- Σ_{k=0}^{n} (−1)^(n+k)·C(n,k)·C(n+k−1,k)·C(2k,n). -/
def alternatingTripleBinomialSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) *
    (n.choose k : ℤ) * ((n + k - 1).choose k : ℤ) * ((2 * k).choose n : ℤ)

/-- OEIS A363983: for every prime p ≥ 5 and n, r ≥ 1, a(n·pʳ) ≡ a(n·pʳ⁻¹) (mod p^(3r)). -/
def alternating_triple_binomial_supercongruence : Prop :=
  ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    Int.ModEq (p ^ (3 * r)) (alternatingTripleBinomialSum (n * p ^ r))
      (alternatingTripleBinomialSum (n * p ^ (r - 1)))

open Finset

variable {p r s : ℕ} {w : ℕ → ℤ}

private lemma cop (hp : p.Prime) {i : ℕ} (hi : ¬p ∣ i) :
    IsCoprime (i : ℤ) (p : ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hi).symm

private lemma not_dvd_two (hp5 : 5 ≤ p) : ¬p ∣ 2 :=
  Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

private lemma cancel {a b c : ℤ} (hc : IsCoprime c (p : ℤ))
    (h : c * a ≡ c * b [ZMOD (p : ℤ) ^ r]) : a ≡ b [ZMOD (p : ℤ) ^ r] := by
  apply Int.modEq_iff_dvd.mpr
  apply hc.pow_right.symm.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact h.dvd

private lemma lift_mod {a b c : ℤ} (hc : (p : ℤ) ^ r ∣ c)
    (h : a ≡ b [ZMOD (p : ℤ) ^ s]) :
    c * a ≡ c * b [ZMOD (p : ℤ) ^ (r + s)] := by
  rw [pow_add, Int.modEq_iff_dvd, ← mul_sub]
  exact mul_dvd_mul hc h.dvd

private lemma cast_dvd {i : ℕ} (hi : p ^ s ∣ i) : (p : ℤ) ^ s ∣ (i : ℤ) := by
  exact_mod_cast hi

private lemma cast_dvd_pow (p : ℕ) (hs : s ≤ r) : (p : ℤ) ^ s ∣ (p : ℤ) ^ r := by
  exact_mod_cast Nat.pow_dvd_pow p hs

-- Represent inverse squares by integers so we can reduce the same weights modulo smaller powers.
private structure Weights (p r : ℕ) (w : ℕ → ℤ) : Prop where
  zero : ∀ i, p ∣ i → w i = 0
  inv : ∀ i, ¬p ∣ i → (i : ℤ) ^ 2 * w i ≡ 1 [ZMOD (p : ℤ) ^ r]

private lemma Weights.of_le (hw : Weights p r w) (hs : s ≤ r) : Weights p s w :=
  ⟨hw.zero, fun i hi => (hw.inv i hi).of_dvd (cast_dvd_pow p hs)⟩

private lemma weights_exist (hp : p.Prime) (r : ℕ) : ∃ w, Weights p r w := by
  have h (i : ℕ) : ∃ a : ℤ, (p ∣ i → a = 0) ∧
      (¬p ∣ i → (i : ℤ) ^ 2 * a ≡ 1 [ZMOD (p : ℤ) ^ r]) := by
    by_cases hi : p ∣ i
    · exact ⟨0, fun _ => rfl, fun h => (h hi).elim⟩
    obtain ⟨a, b, hab⟩ := ((cop hp hi).pow_left (m := 2)).pow_right (n := r)
    refine ⟨a, fun h => (hi h).elim, fun _ => Int.modEq_iff_dvd.mpr ⟨b, ?_⟩⟩
    linear_combination -hab
  choose w hw using h
  exact ⟨w, fun i => (hw i).1, fun i => (hw i).2⟩

private def harm (w : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range k, w (i + 1)

private lemma reflect_weight (hp : p.Prime) (hw : Weights p r w) (hs : s ≤ r)
    {i j : ℕ} (hd : p ∣ i ↔ p ∣ j)
    (he : (i : ℤ) ^ 2 ≡ (j : ℤ) ^ 2 [ZMOD (p : ℤ) ^ s]) :
    w i ≡ w j [ZMOD (p : ℤ) ^ s] := by
  by_cases hi : p ∣ i
  · rw [hw.zero i hi, hw.zero j (hd.mp hi)]
  apply cancel (cop hp hi).pow_left (r := s) (c := (i : ℤ) ^ 2)
  have hw' := hw.of_le hs
  exact (hw'.inv i hi).trans ((he.mul_right _).trans (hw'.inv j (mt hd.mpr hi))).symm

private lemma mirrored (hp : p.Prime) (hw : Weights p r w) (hs : s ≤ r)
    (hs0 : 0 < s) {i j : ℕ} (h : p ^ s ∣ i + j) :
    w i ≡ w j [ZMOD (p : ℤ) ^ s] := by
  have h' := (dvd_pow_self p hs0.ne').trans h
  apply reflect_weight hp hw hs
  · exact ⟨fun hi => (Nat.dvd_add_iff_right hi).mpr h',
      fun hj => (Nat.dvd_add_iff_left hj).mpr h'⟩
  have e : -(i : ℤ) ≡ (j : ℤ) [ZMOD (p : ℤ) ^ s] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm, ← Nat.cast_add]
    exact cast_dvd h
  simpa using e.pow 2

private lemma even_sum (w : ℕ → ℤ) (k : ℕ) :
    harm w (2 * k) = (∑ i ∈ range k, w (2 * i + 1)) +
      ∑ i ∈ range k, w (2 * (i + 1)) := by
  unfold harm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ,
      Nat.mul_succ]
    ring

-- The map i ↦ 2k + 1 - i pairs the two halves and also the odd and even indices.
-- If H is the first half and E the even-index sum, we get 2H ≡ 2E and 4E ≡ H, hence 6H ≡ 0.
private lemma harmonic_half (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs : s ≤ r) (hs0 : 0 < s) {k : ℕ} (hk : p ^ s ∣ 2 * k + 1) :
    harm w k ≡ 0 [ZMOD (p : ℤ) ^ s] ∧ harm w (2 * k + 1) ≡ 0 [ZMOD (p : ℤ) ^ s] := by
  have full : harm w (2 * k + 1) = harm w (2 * k) := by
    unfold harm
    rw [sum_range_succ, hw.zero _ ((dvd_pow_self p hs0.ne').trans hk), add_zero]
  have mirror : harm w (2 * k) ≡ harm w k + harm w k [ZMOD (p : ℤ) ^ s] := by
    unfold harm
    rw [two_mul, sum_range_add]
    apply Int.ModEq.add (Int.ModEq.refl _)
    conv_rhs => rw [← sum_range_reflect]
    apply Int.ModEq.sum
    intro i hi
    have := mem_range.mp hi
    apply mirrored hp hw hs hs0
    rwa [show k + i + 1 + (k - 1 - i + 1) = 2 * k + 1 by omega]
  have pair : (∑ i ∈ range k, w (2 * i + 1)) ≡
      ∑ i ∈ range k, w (2 * (i + 1)) [ZMOD (p : ℤ) ^ s] := by
    conv_rhs => rw [← sum_range_reflect]
    apply Int.ModEq.sum
    intro i hi
    have := mem_range.mp hi
    apply mirrored hp hw hs hs0
    rwa [show 2 * i + 1 + 2 * (k - 1 - i + 1) = 2 * k + 1 by omega]
  have dbl : 4 * (∑ i ∈ range k, w (2 * (i + 1))) ≡ harm w k [ZMOD (p : ℤ) ^ s] := by
    rw [mul_sum]
    apply Int.ModEq.sum
    intro i _
    have h2 := not_dvd_two hp5
    by_cases hi : p ∣ i + 1
    · rw [hw.zero _ (dvd_mul_of_dvd_right hi 2), hw.zero _ hi, mul_zero]
    apply cancel (c := ((↑(i + 1 : ℕ)) : ℤ) ^ 2) (cop hp hi).pow_left
    rw [← mul_assoc, show (↑(i + 1 : ℕ) : ℤ) ^ 2 * 4 =
      (↑(2 * (i + 1) : ℕ) : ℤ) ^ 2 by push_cast; ring]
    exact ((hw.inv _ (mt hp.dvd_mul.mp (not_or.mpr ⟨h2, hi⟩))).trans
      (hw.inv _ hi).symm).of_dvd (cast_dvd_pow p hs)
  rw [even_sum] at mirror
  have aux := mirror.symm.trans (pair.add (Int.ModEq.refl _))
  have h := (aux.mul_left 4)
  rw [mul_add 4 (∑ _ ∈ _, _) _] at h
  have e := h.trans (dbl.add dbl)
  have hz : harm w k ≡ 0 [ZMOD (p : ℤ) ^ s] := by
    have h3 : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hc : IsCoprime (6 : ℤ) (p : ℤ) :=
      (cop hp (not_dvd_two hp5)).mul_left (cop hp h3)
    apply cancel hc
    rw [mul_zero, Int.modEq_zero_iff_dvd]
    convert e.symm.dvd using 1
    ring
  exact ⟨hz, by rw [full, even_sum]; exact mirror.trans (by simpa using hz.add hz)⟩

private lemma harmonic_full (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs : s ≤ r) (hs0 : 0 < s) {k : ℕ} (hk : p ^ s ∣ k) :
    harm w k ≡ 0 [ZMOD (p : ℤ) ^ s] := by
  have odd_case (n : ℕ) (hn : p ^ s ∣ n) (ho : Odd n) :
      harm w n ≡ 0 [ZMOD (p : ℤ) ^ s] := by
    obtain ⟨j, rfl⟩ := ho
    exact (harmonic_half hp hp5 hw hs hs0 hn).2
  rcases Nat.even_or_odd k with he | ho
  · have hq : Odd (p ^ s) := (hp.odd_of_ne_two (by omega)).pow
    have h := odd_case (k + p ^ s) (dvd_add hk dvd_rfl) (he.add_odd hq)
    have e : (∑ i ∈ range (p ^ s), w (k + i + 1)) ≡ harm w (p ^ s) [ZMOD (p : ℤ) ^ s] := by
      apply Int.ModEq.sum
      intro i _
      rw [add_assoc]
      apply reflect_weight hp hw hs
      · exact (Nat.dvd_add_iff_right ((dvd_pow_self p hs0.ne').trans hk)).symm
      rw [Nat.cast_add]
      exact ((Int.modEq_zero_iff_dvd.mpr (cast_dvd hk)).add_right _ |>.pow 2).trans
        (by rw [zero_add])
    unfold harm at h
    rw [sum_range_add] at h
    simpa [harm] using h.sub (e.trans (odd_case _ dvd_rfl hq))
  · exact odd_case _ hk ho

-- In the falling factorial of x, omit the factors whose indices are multiples of p.
private def factor (p : ℕ) (x : ℤ) (i : ℕ) := if p ∣ i then (1 : ℤ) else x - i

private def unitsProd (p : ℕ) (x : ℤ) (k : ℕ) := ∏ i ∈ range k, factor p x i

private lemma paired (p : ℕ) (x : ℤ) {k : ℕ} (hk : p ∣ k) :
    unitsProd p x k ^ 2 =
      ∏ i ∈ range (k + 1), factor p x i * factor p x (k - i) := by
  rw [prod_mul_distrib]
  have h := prod_range_reflect (factor p x) (k + 1)
  rw [Nat.add_sub_cancel] at h
  rw [h, prod_range_succ, show factor p x k = 1 by simp [factor, hk], mul_one, sq]
  rfl

private lemma expand_prod {z : ℤ} (hz : (p : ℤ) ^ (r + s) ∣ z)
    (w : ℕ → ℤ) (k : ℕ) :
    (∏ i ∈ range k, (1 + z * w i)) ≡ 1 + z * ∑ i ∈ range k, w i
      [ZMOD (p : ℤ) ^ (r + s + s)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, sum_range_succ]
    refine (ih.mul_right _).trans ?_
    rw [Int.modEq_iff_dvd, pow_add]
    convert mul_dvd_mul hz (dvd_mul_of_dvd_left
      ((cast_dvd_pow p (show s ≤ r + s by omega)).trans hz)
      (-(∑ i ∈ range k, w i) * w k)) using 1
    ring

private lemma unit_cop (hp : p.Prime) {k : ℕ} (hk : p ∣ k) :
    IsCoprime (unitsProd p k k) (p : ℤ) := by
  apply IsCoprime.prod_left
  intro i hi
  unfold factor
  split
  · exact isCoprime_one_left
  · rename_i h
    have hle := (mem_range.mp hi).le
    rw [← Nat.cast_sub hle]
    exact cop hp (mt (Nat.dvd_sub_iff_right hle hk).mp h)

private lemma pair_congr (hw : Weights p r w) (hs : s ≤ r) {k i : ℕ}
    (hk : p ^ s ∣ k) (hk' : p ∣ k) (hi : i ≤ k) {x : ℤ}
    (hz : (p : ℤ) ^ (r + s) ∣ x * (k - x)) :
    factor p x i * factor p x (k - i) ≡
      factor p k i * factor p k (k - i) * (1 + x * (k - x) * w i)
      [ZMOD (p : ℤ) ^ (r + s + s)] := by
  by_cases h : p ∣ i
  · simp [factor, h, (Nat.dvd_sub_iff_right hi hk').mpr h, hw.zero i h]
  simp only [factor, ite_eq_right h, ite_eq_right (mt (Nat.dvd_sub_iff_right hi hk').mp h),
    Nat.cast_sub hi]
  have e : -1 ≡ ((k : ℤ) - i) * i * w i [ZMOD (p : ℤ) ^ s] := by
    have ha := ((hw.of_le hs).inv i h).neg.symm
    refine ha.trans ?_
    rw [Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_left (cast_dvd hk) ((i : ℤ) * w i) using 1
    ring
  rw [Int.modEq_iff_dvd]
  convert (lift_mod hz e).dvd using 1
  ring

-- Pairing i with k - i gives a congruence of squares. The two products agree modulo p
-- and are units there, so their sum cancels from the difference of squares.
private lemma unit_congr (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs : s ≤ r) (hs0 : 0 < s) {k : ℕ} (hk : p ^ s ∣ k) {x : ℤ}
    (hx : (p : ℤ) ∣ x) (hz : (p : ℤ) ^ (r + s) ∣ x * (k - x)) :
    unitsProd p x k ≡ unitsProd p k k [ZMOD (p : ℤ) ^ (r + s + s)] := by
  have hk' := (dvd_pow_self p hs0.ne').trans hk
  have hsum : (∑ i ∈ range (k + 1), w i) ≡ 0 [ZMOD (p : ℤ) ^ s] := by
    rw [sum_range_succ', hw.zero _ (dvd_zero p), add_zero]
    exact harmonic_full hp hp5 hw hs hs0 hk
  have hprod := (expand_prod hz w (k + 1)).trans ((lift_mod hz hsum).add_left 1)
  rw [mul_zero, add_zero] at hprod
  have hsq : unitsProd p x k ^ 2 ≡ unitsProd p k k ^ 2 [ZMOD (p : ℤ) ^ (r + s + s)] := by
    rw [paired p x hk', paired p (k : ℤ) hk']
    refine (Int.ModEq.prod (s := range (k + 1)) (fun i hi =>
      pair_congr hw hs hk hk' (Nat.le_of_lt_succ (mem_range.mp hi)) hz)).trans ?_
    rw [prod_mul_distrib]
    simpa only [mul_one] using hprod.mul_left
      (∏ i ∈ range (k + 1), factor p k i * factor p k (k - i))
  have he : unitsProd p x k ≡ unitsProd p k k [ZMOD (p : ℤ)] := by
    apply Int.ModEq.prod
    intro i _
    unfold factor
    split
    · rfl
    exact ((Int.modEq_zero_iff_dvd.mpr hx).trans
      (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hk')).symm).sub_right _
  have h2 : IsCoprime (2 : ℤ) (p : ℤ) := cop hp (not_dvd_two hp5)
  obtain ⟨t, ht⟩ := he.symm.dvd
  have hc := (h2.mul_left (unit_cop hp hk')).add_mul_left_left t
  rw [← ht, show 2 * unitsProd p k k + (unitsProd p x k - unitsProd p k k) =
    unitsProd p x k + unitsProd p k k by ring] at hc
  apply cancel hc
  rw [Int.modEq_iff_dvd]
  convert hsq.dvd using 1
  ring

private lemma choose_step (x : ℤ) (k : ℕ) :
    (↑(k + 1 : ℕ) : ℤ) * Ring.choose x (k + 1) = x * Ring.choose (x - 1) k := by
  simpa only [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.cast_one,
    Nat.add_sub_cancel] using Ring.choose_smul_choose x (show 1 ≤ k + 1 by omega)

private lemma falling (x : ℤ) (k : ℕ) :
    (∏ i ∈ range k, (x - i)) = (k.factorial : ℤ) * Ring.choose x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Ring.choose_smul_choose x (show k ≤ k + 1 by omega)
    rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
      Ring.choose_one_right] at h
    rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    linear_combination -(k.factorial : ℤ) * h

private lemma multiples (hp : p.Prime) (k : ℕ) :
    {i ∈ range (p * k) | p ∣ i} = (range k).image (p * ·) := by
  ext i
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hlt, j, rfl⟩
    exact ⟨j, (Nat.mul_lt_mul_left hp.pos).mp hlt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hp.pos).mpr hj, dvd_mul_right _ _⟩

private lemma split_falling (hp : p.Prime) (x : ℤ) (k : ℕ) :
    ((p * k).factorial : ℤ) * Ring.choose (p * x) (p * k) =
      (p : ℤ) ^ k * ((k.factorial : ℤ) * Ring.choose x k) * unitsProd p (p * x) (p * k) := by
  rw [← falling, ← falling, ← prod_filter_mul_prod_filter_not (range (p * k))
    (fun i => p ∣ i),
    multiples hp, prod_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  congr 1
  · rw [show (p : ℤ) ^ k = ∏ _i ∈ range k, (p : ℤ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  · unfold unitsProd
    rw [prod_filter]
    apply prod_congr rfl
    intro i _
    simp [factor]

private lemma factorial_split (hp : p.Prime) (k : ℕ) :
    ((p * k).factorial : ℤ) =
      (p : ℤ) ^ k * (k.factorial : ℤ) * unitsProd p (p * k : ℕ) (p * k) := by
  have h := split_falling hp (k : ℤ) k
  rw [← Nat.cast_mul, Ring.choose_natCast, Ring.choose_natCast, Nat.choose_self,
    Nat.choose_self, Nat.cast_one, mul_one, mul_one] at h
  exact h

private lemma scale_choose (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs : s ≤ r) (hs0 : 0 < s) {k : ℕ} (hk : p ^ s ∣ p * k) (x : ℤ)
    (hz : (p : ℤ) ^ (r + s) ∣ (p * x) * (↑(p * k : ℕ) - p * x))
    {t : ℕ} (hd : (p : ℤ) ^ t ∣ Ring.choose x k) :
    Ring.choose (p * x) (p * k) ≡ Ring.choose x k [ZMOD (p : ℤ) ^ (t + (r + s + s))] := by
  have h := split_falling hp x k
  rw [factorial_split hp] at h
  have hn : (p : ℤ) ^ k * (k.factorial : ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
      (by exact_mod_cast Nat.factorial_ne_zero k)
  have he : unitsProd p (p * k : ℕ) (p * k) * Ring.choose (p * x) (p * k) =
      unitsProd p (p * x) (p * k) * Ring.choose x k := by
    apply mul_left_cancel₀ hn
    convert h using 1 <;> ring
  apply cancel (unit_cop hp (dvd_mul_right p k))
  rw [he]
  rw [mul_comm _ (Ring.choose x k), mul_comm (unitsProd p (p * k : ℕ) _) _]
  exact lift_mod hd (unit_congr hp hp5 hw hs hs0 hk (dvd_mul_right _ _) hz)

-- The exponent of p in k, capped at r. This gives s = r also when k = 0.
private structure OrderAt (p r k s : ℕ) : Prop where
  le : s ≤ r
  dvd : p ^ s ∣ k
  top : s < r → ¬p ^ (s + 1) ∣ k

private lemma order_exists (p r k : ℕ) : ∃ s, OrderAt p r k s := by
  refine ⟨Nat.findGreatest (fun n => p ^ n ∣ k) r, Nat.findGreatest_le _,
    Nat.findGreatest_spec (P := fun n => p ^ n ∣ k) (Nat.zero_le r) (by simp), ?_⟩
  intro h
  exact Nat.findGreatest_is_greatest (P := fun n => p ^ n ∣ k) (n := r)
    (Nat.lt_succ_self _) h

private lemma OrderAt.pos {k : ℕ} (h : OrderAt p r k s) (hr : 0 < r)
    (hk : p ∣ k) : 0 < s := by
  by_contra! he
  have := h.top (by omega)
  rw [show s = 0 by omega, zero_add, pow_one] at this
  exact this hk

private lemma OrderAt.remove {k : ℕ} (h : OrderAt p r k s) (hp : p.Prime)
    {a : ℤ} (ha : (p : ℤ) ^ r ∣ k * a) : (p : ℤ) ^ (r - s) ∣ a := by
  by_cases hs : s < r
  · obtain ⟨u, hu⟩ := h.dvd
    have hnu : ¬p ∣ u := by
      intro hd
      apply h.top hs
      rw [pow_succ, hu]
      exact mul_dvd_mul_left _ hd
    apply (cop hp hnu).pow_right.symm.dvd_of_dvd_mul_left
    rw [hu, Nat.cast_mul, Nat.cast_pow, mul_assoc] at ha
    rw [← mul_dvd_mul_iff_left (pow_ne_zero s (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)),
      ← pow_add, Nat.add_sub_of_le h.le]
    exact ha
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hs)]

private lemma scale_side (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs0 : 0 < s) {k : ℕ} (hk : OrderAt p r (p * k) s)
    {x : ℤ} (hx : (p : ℤ) ^ r ∣ p * x) :
    (p : ℤ) ^ (r - s) ∣ Ring.choose x k ∧
    Ring.choose (p * x) (p * k) ≡ Ring.choose x k
      [ZMOD (p : ℤ) ^ (r - s + (r + s + s))] := by
  have hd : (p : ℤ) ^ (r - s) ∣ Ring.choose x k := by
    apply hk.remove hp
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.cast_mul, mul_assoc, choose_step, ← mul_assoc]
      exact dvd_mul_of_dvd_left hx _
  refine ⟨hd, scale_choose hp hp5 hw hk.le hs0 hk.dvd x ?_ hd⟩
  rw [pow_add]
  exact mul_dvd_mul hx (dvd_sub (cast_dvd hk.dvd) ((cast_dvd_pow p hk.le).trans hx))

private lemma scale_last (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hs : s ≤ r) (hs0 : 0 < s) {n m : ℕ} (hn : p ^ r ∣ p * n) (hm : p ^ s ∣ p * m) :
    (↑((p * m).choose (p * n)) : ℤ) ≡ m.choose n [ZMOD (p : ℤ) ^ (r + s + s)] := by
  rcases le_or_gt n m with h | h
  · have hmn : p ^ s ∣ p * (m - n) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_sub hm ((Nat.pow_dvd_pow p hs).trans hn)
    have hz : (p : ℤ) ^ (r + s) ∣ (p * (m : ℤ)) * (↑(p * (m - n) : ℕ) - p * (m : ℤ)) := by
      rw [Nat.mul_sub, Nat.cast_sub (Nat.mul_le_mul_left p h), Nat.cast_mul,
        sub_right_comm, sub_self, zero_sub, mul_comm, pow_add]
      exact mul_dvd_mul (dvd_neg.mpr (cast_dvd hn)) (by simpa using cast_dvd hm)
    have he := scale_choose hp hp5 hw hs hs0 hmn m hz (t := 0) (by simp)
    rw [zero_add, ← Nat.cast_mul, Ring.choose_natCast, Ring.choose_natCast, Nat.mul_sub,
      Nat.choose_symm (Nat.mul_le_mul_left p h), Nat.choose_symm h] at he
    exact he
  · rw [Nat.choose_eq_zero_of_lt ((Nat.mul_lt_mul_left hp.pos).mpr h), Nat.choose_eq_zero_of_lt h]

private def term (n k : ℕ) : ℤ :=
  Ring.choose (n : ℤ) k * Ring.choose (-(n : ℤ)) k * ((2 * k).choose n : ℤ)

-- Each of the first two factors contributes p^(r-s) and the scaling congruences
-- supply an additional p^(r+2s). The exponents add up to 3r.
private lemma scale_term (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    (hr : 0 < r) {n : ℕ} (hn : p ^ r ∣ p * n) (k : ℕ) :
    term (p * n) (p * k) ≡ term n k [ZMOD (p : ℤ) ^ (3 * r)] := by
  obtain ⟨s, hk⟩ := order_exists p r (p * k)
  have hs0 := hk.pos hr (dvd_mul_right _ _)
  have hs := hk.le
  have hx : (p : ℤ) ^ r ∣ p * (n : ℤ) := by simpa using cast_dvd hn
  obtain ⟨ha, ea⟩ := scale_side hp hp5 hw hs0 hk hx
  obtain ⟨hb, eb⟩ := scale_side hp hp5 hw hs0 hk (x := -(n : ℤ)) (by simpa using hx)
  have ec := scale_last hp hp5 hw hs hs0 hn (m := 2 * k)
    (by rw [mul_left_comm]; exact dvd_mul_of_dvd_right hk.dvd _)
  have hd : (p : ℤ) ^ (r - s) ∣ Ring.choose (p * (n : ℤ)) (p * k) :=
    (Int.modEq_zero_iff_dvd.mp ((ea.of_dvd (cast_dvd_pow p (by omega))).trans
      (Int.modEq_zero_iff_dvd.mpr ha)))
  have e1 := lift_mod hd eb
  have e2 := lift_mod hb ea
  have e3 := lift_mod (show (p : ℤ) ^ (r - s + (r - s)) ∣
      Ring.choose (n : ℤ) k * Ring.choose (-(n : ℤ)) k by rw [pow_add]; exact mul_dvd_mul ha hb) ec
  rw [show r - s + (r - s + (r + s + s)) = 3 * r by omega] at e1 e2
  rw [show r - s + (r - s) + (r + s + s) = 3 * r by omega] at e3
  rw [mul_comm (Ring.choose (-(n : ℤ)) _), mul_comm (Ring.choose (-(n : ℤ)) _)] at e2
  unfold term
  rw [Nat.cast_mul, ← mul_neg, mul_left_comm 2 p k]
  exact ((e1.trans e2).mul_right _).trans e3

private lemma weighted_eq (hp : p.Prime) {i : ℕ} {a b c : ℤ}
    (hc : ∀ s, 0 < s → s ≤ r → p ^ s ∣ i → c ≡ 0 [ZMOD (p : ℤ) ^ s])
    (h : (p : ℤ) ^ r ∣ i * (b - a)) :
    c * a ≡ c * b [ZMOD (p : ℤ) ^ r] := by
  obtain ⟨s, hi⟩ := order_exists p r i
  have hd : (p : ℤ) ^ s ∣ c := by
    by_cases hs : 0 < s
    · exact Int.modEq_zero_iff_dvd.mp (hc s hs hi.le hi.dvd)
    simp [show s = 0 by omega]
  rw [Int.modEq_iff_dvd, ← mul_sub]
  simpa only [← pow_add, Nat.add_sub_of_le hi.le] using mul_dvd_mul hd (hi.remove hp h)

private lemma weighted_mul {m a b c d u : ℤ}
    (h : u * a ≡ u * b [ZMOD m]) (h' : u * c ≡ u * d [ZMOD m]) :
    u * (a * c) ≡ u * (b * d) [ZMOD m] := by
  rw [← mul_assoc, ← mul_assoc]
  refine (h.mul_right c).trans ?_
  rw [mul_right_comm, mul_right_comm u b d]
  exact h'.mul_right b

private lemma side_step (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    {x : ℤ} (hx : (p : ℤ) ^ r ∣ x) (k : ℕ) :
    harm w (k + 1) * Ring.choose (x - 1) k ≡
      harm w (k + 1) * -Ring.choose (x - 1) (k + 1) [ZMOD (p : ℤ) ^ r] := by
  apply weighted_eq hp (i := k + 1) (fun _ hs hle hk => harmonic_full hp hp5 hw hle hs hk)
  have e := Ring.choose_succ_succ (x - 1) k
  rw [sub_add_cancel] at e
  rw [show -Ring.choose (x - 1) (k + 1) - Ring.choose (x - 1) k =
    -(Ring.choose (x - 1) k + Ring.choose (x - 1) (k + 1)) by ring, ← e, mul_neg,
    choose_step, dvd_neg]
  exact dvd_mul_of_dvd_left hx _

private lemma top_step (hp : p.Prime) {n : ℕ} (hn : p ^ r ∣ n) (hn0 : 0 < n)
    (t : ℕ) {c : ℤ} (hc : ∀ s, 0 < s → s ≤ r → p ^ s ∣ t + 1 →
      c ≡ 0 [ZMOD (p : ℤ) ^ s]) :
    c * (t.choose n : ℤ) ≡ c * ((t + 1).choose n : ℤ) [ZMOD (p : ℤ) ^ r] := by
  apply weighted_eq hp hc
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.choose_succ_succ', Nat.cast_add (t.choose n), add_sub_cancel_right]
    have e := choose_step (↑(t + 1 : ℕ)) n
    rw [Ring.choose_natCast, Nat.cast_add t, Nat.cast_one, add_sub_cancel_right,
      Ring.choose_natCast] at e
    rw [Nat.cast_add, Nat.cast_one, ← e]
    exact dvd_mul_of_dvd_left (cast_dvd hn) _

private lemma last_step (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    {n : ℕ} (hn : p ^ r ∣ n) (hn0 : 0 < n) (k : ℕ) :
    harm w k * ((2 * k).choose n : ℤ) ≡ harm w k * ((2 * (k + 1)).choose n : ℤ)
      [ZMOD (p : ℤ) ^ r] := by
  rw [Nat.mul_succ]
  refine (top_step hp hn hn0 (2 * k) (c := harm w k) (fun _ hs hle hk =>
    (harmonic_half hp hp5 hw hle hs hk).1)).trans ?_
  apply top_step hp hn hn0 (2 * k + 1)
  intro s hs hle hk
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hk
  have h2 := not_dvd_two hp5
  have hd := ((hp.coprime_iff_not_dvd.mpr h2).pow_left s).dvd_of_dvd_mul_left hk
  have h := harmonic_full hp hp5 hw hle hs hd
  unfold harm at h
  rw [sum_range_succ, hw.zero _ ((dvd_pow_self p hs.ne').trans hd), add_zero] at h
  exact h

private def coeff (n k : ℕ) : ℤ :=
  Ring.choose ((n : ℤ) - 1) k * Ring.choose (-(n : ℤ) - 1) k *
    ((2 * (k + 1)).choose n : ℤ)

-- Summation by parts leaves only the endpoint. Each change in the coefficient vanishes
-- modulo p^r after multiplication by the corresponding partial sum of inverse squares.
private lemma telescope (hp : p.Prime) (hp5 : 5 ≤ p) (hw : Weights p r w)
    {n : ℕ} (hn : p ^ r ∣ n) (hn0 : 0 < n) (m : ℕ) :
    (∑ k ∈ range m, w (k + 1) * coeff n k) ≡ harm w m * coeff n m [ZMOD (p : ℤ) ^ r] := by
  induction m with
  | zero => simp [harm]
  | succ k ih =>
    rw [sum_range_succ]
    refine (ih.add (Int.ModEq.refl _)).trans ?_
    rw [← add_mul, show harm w k + w (k + 1) = harm w (k + 1) by
      unfold harm; rw [sum_range_succ]]
    apply weighted_mul _ (last_step hp hp5 hw hn hn0 (k + 1))
    simpa only [neg_mul_neg] using weighted_mul (side_step hp hp5 hw (cast_dvd hn) k)
      (side_step hp hp5 hw (dvd_neg.mpr (cast_dvd hn)) k)

private lemma term_identity (n k : ℕ) :
    (↑(k + 1 : ℕ) : ℤ) ^ 2 * term n (k + 1) = -((n : ℤ) ^ 2) * coeff n k := by
  unfold term coeff
  have h := congrArg₂ (· * ·) (choose_step (n : ℤ) k) (choose_step (-(n : ℤ)) k)
  linear_combination (↑((2 * (k + 1)).choose n) : ℤ) * h

private lemma unscaled (hp : p.Prime) (hp5 : 5 ≤ p) (hw' : Weights p (3 * r) w) (hr : 0 < r)
    {n : ℕ} (hn : p ^ r ∣ n) (hn0 : 0 < n) :
    (∑ k ∈ range (n + 1) with ¬p ∣ k, term n k) ≡ 0 [ZMOD (p : ℤ) ^ (3 * r)] := by
  have hw : Weights p r w := hw'.of_le (by omega)
  rw [sum_filter, sum_range_succ', ite_eq_right (not_not.mpr (dvd_zero p)), add_zero]
  have h := (telescope hp hp5 hw hn hn0 n).trans
    ((harmonic_full hp hp5 hw le_rfl hr hn).mul_right (coeff n n))
  rw [zero_mul] at h
  have hd : (p : ℤ) ^ (r + r) ∣ -((n : ℤ) ^ 2) := by
    rw [dvd_neg, pow_add, sq]
    exact mul_dvd_mul (cast_dvd hn) (cast_dvd hn)
  have he := lift_mod hd h
  rw [mul_zero, mul_sum, show r + r + r = 3 * r by omega] at he
  refine (Int.ModEq.sum ?_).trans he
  intro k _
  by_cases hk : p ∣ k + 1
  · simp [hk, hw.zero _ hk]
  rw [ite_eq_left hk, mul_left_comm, ← term_identity, mul_left_comm (w _)]
  have hi := ((hw'.inv _ hk).symm.mul_right (term n (k + 1)))
  rw [one_mul, mul_assoc] at hi
  exact hi

private lemma sum_eq {n : ℕ} (hn : 0 < n) :
    alternatingTripleBinomialSum n = (-1 : ℤ) ^ n * ∑ k ∈ range (n + 1), term n k := by
  rw [alternatingTripleBinomialSum, mul_sum]
  apply sum_congr rfl
  intro k _
  have he : (n : ℤ) + k - 1 = ↑(n + k - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n + k), Nat.cast_add, Nat.cast_one]
  rw [term, Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_id,
    Int.coe_negOnePow_natCast, he, Ring.choose_natCast, Ring.choose_natCast, pow_add]
  ring

private lemma scale_sum (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r)
    {n : ℕ} (hn : p ^ r ∣ p * n) (hn0 : 0 < n) :
    alternatingTripleBinomialSum (p * n) ≡ alternatingTripleBinomialSum n
      [ZMOD (p : ℤ) ^ (3 * r)] := by
  obtain ⟨w, hw⟩ := weights_exist hp (3 * r)
  have hw0 : Weights p r w := hw.of_le (by omega)
  have hpn := Nat.mul_pos hp.pos hn0
  have hset : {i ∈ range (p * n + 1) | p ∣ i} = (range (n + 1)).image (p * ·) := by
    rw [range_add_one, filter_insert, ite_eq_left (dvd_mul_right p n), multiples hp,
      range_add_one, image_insert]
  rw [sum_eq hpn, sum_eq hn0, pow_mul (-1 : ℤ), (hp.odd_of_ne_two (by omega)).neg_one_pow]
  apply Int.ModEq.mul_left
  rw [← sum_filter_add_sum_filter_not (range (p * n + 1)) (fun k => p ∣ k), hset,
    sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  have h := Int.ModEq.sum (s := range (n + 1)) (fun k _ => scale_term hp hp5 hw0 hr hn k)
  simpa only [add_zero] using h.add (unscaled hp hp5 hw hr hn hpn)

/-- OEIS A363983: for every prime p ≥ 5 and n, r ≥ 1, a(n·pʳ) ≡ a(n·pʳ⁻¹) (mod p^(3r)).

Moved from `OpenConjectures/NumberTheory/OeisA363983`. -/
public theorem alternating_triple_binomial_supercongruence_holds :
    alternating_triple_binomial_supercongruence := by
  intro p n r hp hp5 hn hr
  have he : n * p ^ r = p * (n * p ^ (r - 1)) := by
    rw [mul_left_comm p, ← pow_succ', Nat.sub_add_cancel hr]
  rw [he]
  apply scale_sum hp hp5 hr
  · rw [← he]
    exact dvd_mul_left _ _
  · exact Nat.mul_pos hn (pow_pos hp.pos _)

end MathlibExt.NumberTheory.OeisA363983Wanted
