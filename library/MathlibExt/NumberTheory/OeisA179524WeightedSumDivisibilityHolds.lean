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
The Meta notice covers only adaptation and integration changes.
Original upstream code retains its original notice and license above.
-/

/-
Portions of this file are adapted from:

`proofs/OeisA179524.conjecture4.lean` (Left to Solve, open-math-agents):
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.NumberTheory.OeisA179524Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted sum divisibility for OEIS A179524

This module proves `weightedSumDivisibility_holds`: for every `n ≥ 1`, `n` divides
`∑_{k<n} (20k + 17) a(k)`, where `a(n) = ∑_{k=0}^{n} (-4)^k C(n,k)^2 C(n-k,k)^2`.

The proof first reduces the weighted sum modulo `n` to a double sum of squared binomial
coefficients. The `2`-primary part follows from `2`-adic periodicity of `(1 + 2X)^k`. The odd
part uses a `q`-analogue of the reduced sum: its cleared numerator vanishes at every odd
primitive root of unity, by `q`-Lucas block reduction, reflection, and a terminating `q`-WZ
contiguous relation.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA179524Wanted

section Helpers

open Finset Polynomial

-- 1. Unified q-Pochhammer symbol and q-lift definitions

private def poch {R : Type*} [CommRing R] (u a : R) (t : ℕ) : R :=
  ∏ i ∈ range t, (1 - a * u ^ i)

private lemma poch_succ {R : Type*} [CommRing R] (u a : R) (t : ℕ) :
    poch u a (t + 1) = poch u a t * (1 - a * u ^ t) := prod_range_succ _ _

private lemma poch_shift {R : Type*} [CommRing R] (u a : R) (t : ℕ) :
    (1 - a) * poch u (a * u) t = (1 - a * u ^ t) * poch u a t := by
  induction t with
  | zero => simp [poch]
  | succ t ih => rw [poch_succ, poch_succ, ← mul_assoc, ih, pow_succ]; ring

private lemma poch_two_succ {R : Type*} [CommRing R] (u a : R) (t : ℕ) :
    poch u a (2 * (t + 1)) = poch u a (2 * t) * (1 - a * (u ^ t) ^ 2) *
        (1 - a * u * (u ^ t) ^ 2) := by
  rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, poch_succ, poch_succ, pow_succ,
    Nat.mul_comm 2 t, pow_mul]
  ring

private abbrev fac (Q : ℂ) (k : ℕ) : ℂ := poch Q Q k
private abbrev plus (Q : ℂ) (k : ℕ) : ℂ := poch Q (-Q) k

private lemma fac_eq (Q : ℂ) (k : ℕ) : fac Q k = ∏ i ∈ range k, (1 - Q ^ (i + 1)) :=
  prod_congr rfl fun i _ => by rw [pow_succ']

private lemma plus_eq (Q : ℂ) (k : ℕ) : plus Q k = ∏ i ∈ range k, (1 + Q ^ (i + 1)) :=
  prod_congr rfl fun i _ => by rw [neg_mul, sub_neg_eq_add, pow_succ']

private noncomputable def geom (q : ℂ) (n : ℕ) : ℂ := ∑ i ∈ range n, q ^ i

private noncomputable def qnum (q : ℂ) : ℤ → ℂ
  | .ofNat n => geom q n
  | .negSucc n => -(q ^ (n + 1))⁻¹ * geom q (n + 1)

private noncomputable def weight (q : ℂ) (v : ℤ) : ℂ :=
  (qnum q (3 * v + 1) - q ^ (2 * v + 1) * qnum q (2 * v + 1) / (1 + q ^ (v + 1)) ^ 2) / (1 + q)

private noncomputable def amp (q : ℂ) (j : ℕ) : ℂ :=
  -8 * (-1) ^ j * q ^ (j ^ 2 + 4 * j) * (plus q (2 * j)) ^ 3 / (plus q j) ^ 4 *
      weight q (-1 - 2 * (j : ℤ))

private noncomputable def gb (Q : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gb Q n (k + 1) + Q ^ (n - k) * gb Q n k

private noncomputable def lift (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range n, amp q j * (gb q (2 * j) j) ^ 2 * ∑ k ∈ range n, q ^ k * (gb q k (2 * j)) ^ 2

-- 2. Denominator clearing at odd roots of unity

private def OddRoot (z : ℂ) := ∃ d : ℕ, Odd d ∧ z ^ d = 1

private lemma root_one : OddRoot 1 := ⟨1, by decide, by simp⟩
private lemma root_ne_zero {z : ℂ} (hz : OddRoot z) : z ≠ 0 := by
  obtain ⟨_, ⟨k, rfl⟩, hp⟩ := hz; exact fun h => by simp_all
private lemma root_zpow {z : ℂ} (hz : OddRoot z) (e : ℤ) : OddRoot (z ^ e) := by
  obtain ⟨d, hd, hp⟩ := hz
  exact ⟨d, hd, by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp, one_zpow]⟩
private lemma root_plus_ne_zero {z : ℂ} (hz : OddRoot z) : 1 + z ≠ 0 := by
  obtain ⟨d, hd, hp⟩ := hz; intro hf
  rw [show z = -1 by linear_combination hf, hd.neg_pow, one_pow] at hp; norm_num at hp
private lemma one_add_pow_nz {Q : ℂ} {d : ℕ} (hQ : IsPrimitiveRoot Q d) (hd : Odd d) (n : ℕ) :
    1 + Q ^ n ≠ 0 := by
  simpa only [zpow_natCast] using root_plus_ne_zero (root_zpow ⟨d, hd, hQ.pow_eq_one⟩ n)

private def Clear (f : ℂ → ℂ) : Prop :=
  ∃ P D : ℤ[X], ∃ e : ℕ, D.eval 1 = 2 ^ e ∧
    ∀ z, OddRoot z → aeval z D ≠ 0 ∧ aeval z P = f z * aeval z D

private lemma Clear.poly (P : ℤ[X]) : Clear (fun z : ℂ => aeval z P) := ⟨P, 1, 0, by simp, by simp⟩
private lemma Clear.const (c : ℤ) : Clear (fun _ : ℂ => (c : ℂ)) := by simpa using Clear.poly (C c)
private lemma Clear.x : Clear (fun z : ℂ => z) := by simpa using Clear.poly X

private lemma Clear.add {f g : ℂ → ℂ} (hf : Clear f) (hg : Clear g) :
    Clear (fun z => f z + g z) := by
  obtain ⟨P, D, e, he, H⟩ := hf; obtain ⟨R, B, k, hk, K⟩ := hg
  refine ⟨P * B + R * D, D * B, e + k, by simp [he, hk, pow_add], fun z hz => ?_⟩
  obtain ⟨h₁, h₂⟩ := H z hz; obtain ⟨h₃, h₄⟩ := K z hz
  simp only [map_mul, map_add, h₂, h₄]; exact ⟨mul_ne_zero h₁ h₃, by ring⟩

private lemma Clear.mul {f g : ℂ → ℂ} (hf : Clear f) (hg : Clear g) :
    Clear (fun z => f z * g z) := by
  obtain ⟨P, D, e, he, H⟩ := hf; obtain ⟨R, B, k, hk, K⟩ := hg
  refine ⟨P * R, D * B, e + k, by simp [he, hk, pow_add], fun z hz => ?_⟩
  obtain ⟨h₁, h₂⟩ := H z hz; obtain ⟨h₃, h₄⟩ := K z hz
  simp only [map_mul, h₂, h₄]; exact ⟨mul_ne_zero h₁ h₃, by ring⟩

private lemma Clear.pow {f : ℂ → ℂ} (hf : Clear f) (k : ℕ) : Clear (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using Clear.const 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

private lemma Clear.sub {f g : ℂ → ℂ} (hf : Clear f) (hg : Clear g) :
    Clear (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add ((Clear.const (-1)).mul hg)

private lemma eval_at_one (B : ℤ[X]) : aeval (1 : ℂ) B = ((B.eval 1 : ℤ) : ℂ) := by
  simpa only [aeval_def, map_one, eq_intCast] using eval₂_hom (algebraMap ℤ ℂ) (p := B) 1

private lemma Clear.inv {f : ℂ → ℂ} (hf : Clear f) {k : ℕ} (h1 : f 1 = 2 ^ k)
    (hn : ∀ z, OddRoot z → f z ≠ 0) : Clear (fun z => (f z)⁻¹) := by
  obtain ⟨P, D, e, he, H⟩ := hf
  refine ⟨D, P, k + e, ?_, fun z hz => ?_⟩
  · have hP := (H 1 root_one).2
    rw [eval_at_one, eval_at_one, h1, he] at hP; rw [pow_add]; exact_mod_cast hP
  · obtain ⟨hD, hP⟩ := H z hz; rw [hP]
    exact ⟨mul_ne_zero (hn z hz) hD, by rw [← mul_assoc, inv_mul_cancel₀ (hn z hz), one_mul]⟩

private lemma Clear.sum {f : ℕ → ℂ → ℂ} (h : ∀ k, Clear (f k)) (n : ℕ) :
    Clear (fun z => ∑ k ∈ range n, f k z) := by
  induction n with
  | zero => simpa using Clear.const 0
  | succ n ih => simpa only [sum_range_succ] using ih.add (h n)

private lemma Clear.prod {f : ℕ → ℂ → ℂ} (h : ∀ k, Clear (f k)) (n : ℕ) :
    Clear (fun z => ∏ k ∈ range n, f k z) := by
  induction n with
  | zero => simpa using Clear.const 1
  | succ n ih => simpa only [prod_range_succ] using ih.mul (h n)

private lemma clear_zpow (i : ℤ) : Clear (fun z => z ^ i) := by
  cases i with
  | ofNat k => simpa using Clear.x.pow k
  | negSucc k => simpa using (Clear.x.pow (k + 1)).inv (k := 0) (by simp) fun z hz =>
      pow_ne_zero _ (root_ne_zero hz)

private lemma clear_qnum (i : ℤ) : Clear (fun z => qnum z i) := by
  have hgeom (k : ℕ) : Clear (fun z => geom z k) := Clear.sum (fun j => Clear.x.pow j) k
  cases i with
  | ofNat k => exact hgeom k
  | negSucc k =>
    exact ((Clear.const (-1)).mul ((Clear.x.pow (k + 1)).inv (k := 0) (by simp)
      fun z hz => pow_ne_zero _ (root_ne_zero hz))).mul (hgeom (k + 1)) |>
          fun h => by simpa [qnum] using h

private lemma clear_gb (n k : ℕ) : Clear (fun z => gb z n k) := by
  induction n generalizing k with
  | zero => cases k <;> [simpa [gb] using Clear.const 1; simpa [gb] using Clear.const 0]
  | succ n ih =>
    cases k with
    | zero => simpa [gb] using Clear.const 1
    | succ k => exact (ih (k + 1)).add ((Clear.x.pow (n - k)).mul (ih k))

private lemma plus_ne_zero {z : ℂ} (hz : OddRoot z) (n : ℕ) : plus z n ≠ 0 := by
  rw [plus_eq]
  exact prod_ne_zero_iff.mpr fun i _ =>
    root_plus_ne_zero (by simpa only [zpow_natCast] using root_zpow hz ((i + 1 : ℕ) : ℤ))

private lemma clear_lift (n : ℕ) : Clear (fun z => lift z n) := by
  have hinv (e : ℤ) : Clear (fun z : ℂ => (1 + z ^ e)⁻¹) := by
    have h1 : Clear (fun z : ℂ => 1 + z ^ e) := by simpa using (Clear.const 1).add (clear_zpow e)
    exact h1.inv (k := 1) (by norm_num) fun z hz => root_plus_ne_zero (root_zpow hz e)
  have hweight (v : ℤ) : Clear (fun z => weight z v) := by
    simpa [weight, div_eq_mul_inv] using ((clear_qnum (3 * v + 1)).sub
      (((clear_zpow (2 * v + 1)).mul (clear_qnum (2 * v + 1))).mul ((hinv (v + 1)).pow 2))).mul
          (hinv 1)
  have hplus (k : ℕ) : Clear (fun z => plus z k) := by
    simpa [plus_eq] using Clear.prod
        (fun i => by simpa using (Clear.const 1).add (Clear.x.pow (i + 1))) k
  have hamp (j : ℕ) : Clear (fun z => amp z j) := by
    have hi := (hplus j).inv (k := j) (by norm_num [plus_eq]) fun z hz => plus_ne_zero hz j
    simpa [amp, div_eq_mul_inv] using (((((Clear.const (-8)).mul ((Clear.const (-1)).pow j)).mul
      (Clear.x.pow (j ^ 2 + 4 * j))).mul ((hplus (2 * j)).pow 3)).mul (hi.pow 4)).mul
        (hweight (-1 - 2 * (j : ℤ)))
  exact Clear.sum (fun j => ((hamp j).mul ((clear_gb (2 * j) j).pow 2)).mul
    (Clear.sum (fun k => (Clear.x.pow k).mul ((clear_gb k (2 * j)).pow 2)) n)) n

-- 3. Gaussian binomials, q-Lucas, and specialization at q = 1

@[simp] private lemma gb_zero (Q : ℂ) (n : ℕ) : gb Q n 0 = 1 := by cases n <;> rfl

private lemma gb_zero_of_lt (Q : ℂ) {n k : ℕ} (h : n < k) : gb Q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [gb]
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp [gb, ih (show n < k + 1 by omega), ih (show n < k by omega)]

@[simp] private lemma gb_self (Q : ℂ) (n : ℕ) : gb Q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gb, gb_zero_of_lt Q (Nat.lt_succ_self n), ih]

private lemma gb_mul_fac (Q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    gb Q n k * fac Q k * fac Q (n - k) = fac Q n := by
  have fs (j : ℕ) : fac Q (j + 1) = fac Q j * (1 - Q ^ (j + 1)) := by
    rw [fac, poch_succ, ← pow_succ']
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := (by omega); simp [poch]
  | succ n ih =>
    cases k with
    | zero => simp [poch]
    | succ k =>
      by_cases h : k = n
      · subst k; simp [poch]
      have hF : fac Q (n - k) = fac Q (n - (k + 1)) * (1 - Q ^ (n - k)) := by
        rw [show n - k = n - (k + 1) + 1 by omega, fs]
      simp only [Nat.succ_sub_succ_eq_sub, gb, add_mul]
      calc _ = (gb Q n (k + 1) * fac Q (k + 1) * fac Q (n - (k + 1))) * (1 - Q ^ (n - k)) +
              Q ^ (n - k) * (gb Q n k * fac Q k * fac Q (n - k)) * (1 - Q ^ (k + 1)) := by
            nth_rw 1 [hF]; nth_rw 2 [fs k]; ring
        _ = _ := by
            rw [ih (by omega), ih (by omega), fs,
                show n + 1 = n - k + (k + 1) by omega, pow_add]; ring

private lemma gb_one (n k : ℕ) : gb 1 n k = (n.choose k : ℂ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gb]
  | succ n ih => cases k with
    | zero => simp
    | succ k => simp [gb, Nat.choose_succ_succ, ih, add_comm]

private lemma fac_nz {Q : ℂ} {d n : ℕ} (hQ : IsPrimitiveRoot Q d) (hn : n < d) : fac Q n ≠ 0 := by
  rw [fac_eq]
  exact prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr (hQ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
        (lt_of_le_of_lt (mem_range.mp hi) hn)).symm

private lemma gb_quot {Q : ℂ} {d n k : ℕ} (hQ : IsPrimitiveRoot Q d) (hn : n < d) (hk : k ≤ n) :
    gb Q n k = fac Q n / (fac Q k * fac Q (n - k)) :=
  (eq_div_iff (mul_ne_zero (fac_nz hQ (by omega)) (fac_nz hQ (by omega)))).mpr
    (by rw [← mul_assoc, gb_mul_fac Q hk])

private noncomputable def gaussianProduct (q : ℂ) (n : ℕ) : ℂ[X] :=
  ∏ i ∈ range n, (1 + C (q ^ i) * X)

private lemma gaussianProduct_coeff (Q : ℂ) (n k : ℕ) :
    (gaussianProduct Q n).coeff k = Q ^ (k.choose 2) * gb Q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussianProduct, gb, coeff_one]
  | succ n ih =>
    rw [gaussianProduct, prod_range_succ, mul_add, mul_one, ← mul_assoc, coeff_add]
    cases k with
    | zero => rw [coeff_mul_X_zero, ← gaussianProduct, ih]; simp
    | succ k =>
      rw [coeff_mul_X, coeff_mul_C, ← gaussianProduct, ih, ih, Nat.choose_succ_succ,
          Nat.choose_one_right, gb]
      by_cases hk : k ≤ n
      · rw [pow_add, show Q ^ n = Q ^ k * Q ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk]]; ring
      · rw [gb_zero_of_lt Q (by omega), gb_zero_of_lt Q (by omega)]; ring

private lemma gb_lucas {d : ℕ} (hd : Odd d) {Q : ℂ} (hQ : IsPrimitiveRoot Q d)
    (a b c e : ℕ) (hb : b < d) (he : e < d) :
    gb Q (a * d + b) (c * d + e) = (a.choose c : ℂ) * gb Q b e := by
  have dh : 0 < d := by obtain ⟨t, rfl⟩ := hd; omega
  have hgp : gaussianProduct Q d = 1 + X ^ d := by
    have H := congrArg (Polynomial.eval (1 : ℂ[X]))
      (X_pow_sub_C_eq_prod (hQ.map_of_injective C_injective) dh (hd.neg_pow (X : ℂ[X])))
    simpa [gaussianProduct, eval_prod, ← map_pow] using H.symm
  have hblocks : ∀ a b, gaussianProduct Q (a * d + b) = (1 + X ^ d) ^ a * gaussianProduct Q b := by
    intro a; induction a with
    | zero => simp
    | succ a ih =>
      intro b; rw [Nat.succ_mul, Nat.add_assoc, ih]
      have h : gaussianProduct Q (d + b) = gaussianProduct Q d * gaussianProduct Q b := by
        simp only [gaussianProduct, prod_range_add, pow_add, hQ.pow_eq_one, one_mul]
      rw [h, hgp, pow_succ, mul_assoc]
  have hdeg : (gaussianProduct Q b).natDegree ≤ b :=
    (natDegree_prod_le _ _).trans <| (sum_le_sum (g := fun _ => (1 : ℕ)) fun _ _ =>
      natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_le ..).trans (by simp))).trans
          (by simp)
  have hbc : ∀ a c, (((1 + X ^ d) ^ a * gaussianProduct Q b).coeff (c * d + e)) =
      (a.choose c : ℂ) * (gaussianProduct Q b).coeff e := by
    intro a; induction a with
    | zero =>
      intro c; cases c with
      | zero => simp
      | succ c =>
        rw [pow_zero, one_mul, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        exact coeff_eq_zero_of_natDegree_lt (by rw [Nat.succ_mul]; omega)
    | succ a ih =>
      intro c; rw [pow_succ', add_mul, one_mul, add_mul, mul_assoc, coeff_add]
      cases c with
      | zero => simpa [coeff_X_pow_mul', he.not_ge] using ih 0
      | succ c =>
        rw [ih, show (c + 1) * d + e = (c * d + e) + d by ring, coeff_X_pow_mul, ih,
          Nat.choose_succ_succ, Nat.cast_add]; ring
  have hphase : Q ^ ((c * d + e).choose 2) = Q ^ (e.choose 2) := by
    have step (m : ℕ) : Q ^ ((d + m).choose 2) = Q ^ (m.choose 2) := by
      induction m with
      | zero =>
        obtain ⟨t, ht⟩ := hd
        have h : d.choose 2 = d * t := by
          rw [Nat.choose_two_right, ht]; simp only [Nat.add_sub_cancel]
          rw [show (2 * t + 1) * (2 * t) = ((2 * t + 1) * t) * 2 by
              ring, Nat.mul_div_cancel _ (by decide)]
        simp [h, pow_mul, hQ.pow_eq_one]
      | succ m ih =>
        rw [← Nat.add_assoc, Nat.choose_succ_succ (d + m) 1, Nat.choose_succ_succ m 1,
          Nat.choose_one_right, Nat.choose_one_right, pow_add, pow_add, ih, pow_add, hQ.pow_eq_one,
              one_mul]
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, Nat.add_comm (c * d) d, Nat.add_assoc, step, ih]
  apply mul_left_cancel₀ (pow_ne_zero (e.choose 2) (hQ.ne_zero (by omega)))
  calc Q ^ (e.choose 2) * gb Q (a * d + b) (c * d + e)
      = (gaussianProduct Q (a * d + b)).coeff (c * d + e) := by rw [gaussianProduct_coeff, hphase]
    _ = (a.choose c : ℂ) * (gaussianProduct Q b).coeff e := by rw [hblocks, hbc]
    _ = Q ^ (e.choose 2) * ((a.choose c : ℂ) * gb Q b e) := by rw [gaussianProduct_coeff]; ring

-- 4. Reduction of Sun's weighted sum and 2-primary divisibility

private def sqWeight (j : ℕ) : ℤ := (-4 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2

private def reduced (n : ℕ) : ℤ :=
  ∑ j ∈ range n, (20 * (j : ℤ) + 7) * sqWeight j * ∑ k ∈ range n, (k.choose (2 * j) : ℤ) ^ 2

private lemma weight_reduction (n : ℕ) : (n : ℤ) ∣
    (∑ k ∈ range n, (20 * (k : ℤ) + 17) * a k) - reduced n := by
  have row (k : ℕ) (hk : k < n) : a k = ∑ j ∈ range n, sqWeight j * (k.choose (2 * j) : ℤ) ^ 2 := by
    unfold a
    calc _ = ∑ j ∈ range (k + 1), sqWeight j * (k.choose (2 * j) : ℤ) ^ 2 :=
        sum_congr rfl fun j _ => by
            have h := Nat.choose_mul (n := k) (k := 2 * j) (s := j) (by omega)
            rw [show 2 * j - j = j by omega] at h
            have H : (k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) = (k.choose j : ℤ) *
                ((k - j).choose j : ℤ) := by
              exact_mod_cast h
            unfold sqWeight
            linear_combination -((-4 : ℤ) ^ j) * ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ) +
              (k.choose j : ℤ) * ((k - j).choose j : ℤ)) * H
      _ = _ := sum_subset (range_mono (by omega)) fun j _ hj => by
            simp [Nat.choose_eq_zero_of_lt
                (show k < 2 * j by simp only [mem_range, not_lt] at hj; omega)]
  have tel (m : ℕ) : (n : ℤ) ∣ ∑ k ∈ range n, (2 * (k : ℤ) - m + 1) * (k.choose m : ℤ) ^ 2 := by
    have htel : ∀ N, ∑ k ∈ range N, (2 * (k : ℤ) - m + 1) * (k.choose m : ℤ) ^ 2 =
        ((m : ℤ) + 1) * (N.choose (m + 1) : ℤ) ^ 2 := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
        by_cases h : m ≤ N
        · have H : (N.choose (m + 1) : ℤ) * ((m : ℤ) + 1) = (N.choose m : ℤ) * ((N : ℤ) - m) := by
            have := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq N m)
            push_cast [h] at this; exact this
          linear_combination -2 * (N.choose m : ℤ) * H
        · simp [Nat.choose_eq_zero_of_lt (show N < m by omega)]
    rw [htel]
    cases n with
    | zero => simp
    | succ n =>
      refine ⟨(n.choose m : ℤ) * ((n + 1).choose (m + 1) : ℤ), ?_⟩
      have h : ((n : ℤ) + 1) * (n.choose m : ℤ) = ((n + 1).choose (m + 1) : ℤ) * ((m : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n m
      push_cast; linear_combination -((n + 1).choose (m + 1) : ℤ) * h
  have expand : (∑ k ∈ range n, (20 * (k : ℤ) + 17) * a k) =
      ∑ j ∈ range n, ∑ k ∈ range n, (20 * (k : ℤ) + 17) * sqWeight j *
          (k.choose (2 * j) : ℤ) ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k hk => by rw [row k (mem_range.mp hk), mul_sum]; simp [mul_assoc]
  rw [expand, reduced, ← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [show (∑ k ∈ range n, (20 * (k : ℤ) + 17) * sqWeight j * (k.choose (2 * j) : ℤ) ^ 2) -
        (20 * (j : ℤ) + 7) * sqWeight j * (∑ k ∈ range n, (k.choose (2 * j) : ℤ) ^ 2) =
      (10 * sqWeight j) * ∑ k ∈ range n, (2 * (k : ℤ) - (2 * j : ℕ) + 1) *
          (k.choose (2 * j) : ℤ) ^ 2 by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by push_cast; ring]
  exact dvd_mul_of_dvd_right (tel (2 * j)) _

private lemma two_primary (n r : ℕ) (hr : 2 ^ r ∣ n) : (2 : ℤ) ^ r ∣
    ∑ k ∈ range n, (20 * (k : ℤ) + 17) * a k := by
  have h2pow : ∀ s : ℕ, (2 : ℤ[X]) ^ (s + 1) ∣ (1 + 2 * X) ^ (2 ^ s) - 1 := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b * (1 + 2 ^ s * b), ?_⟩
      rw [Nat.pow_succ 2 s, pow_mul,
          show (1 + 2 * X : ℤ[X]) ^ (2 ^ s) = 1 + 2 ^ (s + 1) * b by linear_combination hb,
        pow_succ (2 : ℤ[X]) (s + 1), pow_succ (2 : ℤ[X]) s]; ring
  have wcoeff (a m : ℕ) : ((1 + 2 * X : ℤ[X]) ^ a).coeff m = (a.choose m : ℤ) * 2 ^ m := by
    have e := Polynomial.comp_C_mul_X_coeff (p := (1 + X : ℤ[X]) ^ a) (r := 2) (n := m)
    rw [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
      map_ofNat, Polynomial.coeff_one_add_X_pow] at e
    exact e
  have rper (j s k d : ℕ) (hd : 2 ^ s ∣ d) :
      (2 : ℤ) ^ (s + 1) ∣ sqWeight j * ((k + d).choose (2 * j) : ℤ) ^ 2 - sqWeight j *
          (k.choose (2 * j) : ℤ) ^ 2 := by
    let F : ℤ[X] := 1 + 2 * X
    have h' : (2 : ℤ[X]) ^ (s + 1) ∣ F ^ (k + d) - F ^ k := by
      rw [show F ^ (k + d) - F ^ k = F ^ k * (F ^ d - 1) by rw [pow_add]; ring]
      exact dvd_mul_of_dvd_right ((h2pow s).trans (dvd_pow_sub_one_of_dvd hd)) _
    obtain ⟨b, hb⟩ := h'
    rw [show (2 : ℤ[X]) ^ (s + 1) = C ((2 : ℤ) ^ (s + 1)) by simp] at hb
    have hbp : (((k + d).choose (2 * j) : ℤ) - (k.choose (2 * j) : ℤ)) * 2 ^ (2 * j) =
        (2 : ℤ) ^ (s + 1) * b.coeff (2 * j) := by
      simpa only [F, coeff_sub, wcoeff, coeff_C_mul,
          sub_mul] using congrArg (fun p : ℤ[X] => p.coeff (2 * j)) hb
    refine ⟨b.coeff (2 * j) * (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (((k + d).choose (2 * j) : ℤ) + (k.choose (2 * j) : ℤ)), ?_⟩
    unfold sqWeight; rw [show (-4 : ℤ) = (-1) * 2 ^ 2 by decide, mul_pow, ← pow_mul]
    linear_combination (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (((k + d).choose (2 * j) : ℤ) + (k.choose (2 * j) : ℤ)) * hbp
  have pref (f : ℕ → ℤ) (hp : ∀ s k d, 2 ^ s ∣ d → (2 : ℤ) ^ (s + 1) ∣ f (k + d) - f k) (s t : ℕ) :
      (2 : ℤ) ^ s ∣ ∑ k ∈ range (2 ^ s * t), f k := by
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨u, hu⟩ := ih
      have hd : (2 : ℤ) ^ (s + 1) ∣ ∑ k ∈ range (2 ^ s * t), (f (2 ^ s * t + k) - f k) :=
        dvd_sum fun k _ => by rw [Nat.add_comm (2 ^ s * t) k]; exact hp s k _ (dvd_mul_right _ _)
      obtain ⟨v, hv⟩ := hd
      rw [sum_sub_distrib] at hv
      refine ⟨u + v, ?_⟩
      rw [show 2 ^ (s + 1) * t = 2 ^ s * t + 2 ^ s * t by ring, sum_range_add]
      rw [pow_succ] at hv ⊢; linear_combination 2 * hu + hv
  have hR : (2 : ℤ) ^ r ∣ reduced n := dvd_sum fun j _ => by
    rw [mul_assoc, mul_sum]; apply dvd_mul_of_dvd_right
    obtain ⟨t, rfl⟩ := hr; exact pref _ (rper j) r t
  simpa using dvd_add ((show (2 : ℤ) ^ r ∣ (n : ℤ) by exact_mod_cast hr).trans
      (weight_reduction n)) hR

private lemma lift_one (n : ℕ) : lift 1 n = (reduced n : ℂ) := by
  have hq (v : ℤ) : qnum 1 v = (v : ℂ) := by cases v <;> simp [qnum, geom, Int.cast_negSucc]
  have hw (v : ℤ) : weight 1 v = (10 * (v : ℂ) + 3) / 8 := by
    simp only [weight, hq, one_zpow, Int.cast_add, Int.cast_one, Int.cast_mul, one_mul,
        Int.cast_ofNat]; ring
  have ha (j : ℕ) : amp 1 j = (20 * (j : ℂ) + 7) * (-4) ^ j := by
    have hp (k : ℕ) : plus 1 k = 2 ^ k := by norm_num [plus_eq]
    have hh : (-4 : ℂ) ^ j = (-1) ^ j * (2 ^ j) ^ 2 := by
      rw [show (-4 : ℂ) = (-1) * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
    rw [amp, hp, hp, hw, hh, Nat.mul_comm 2 j, pow_mul]
    push_cast
    simp only [one_pow, mul_one]
    field_simp
    ring
  unfold lift reduced sqWeight; push_cast; simp only [ha, gb_one, one_pow, one_mul]
  exact sum_congr rfl fun _ _ => by ring

-- 5. Periodicity, block reduction, and cyclotomic divisibility

private lemma plus_period {d : ℕ} (hd : Odd d) {q : ℂ} (hq : IsPrimitiveRoot q d) :
    plus q d = 2 := by
  have dh : 0 < d := by obtain ⟨t, rfl⟩ := hd; omega
  have H := congrArg (Polynomial.eval (1 : ℂ)) (X_pow_sub_C_eq_prod hq dh (hd.neg_pow q))
  simpa [plus_eq, eval_prod, pow_succ, hq.pow_eq_one, one_add_one_eq_two] using H.symm

private lemma plus_blocks {d : ℕ} (hd : Odd d) {q : ℂ} (hq : IsPrimitiveRoot q d) (a b : ℕ) :
    plus q (a * d + b) = 2 ^ a * plus q b := by
  induction a generalizing b with
  | zero => simp [poch]
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_assoc, ih]
    have h : plus q (d + b) = plus q d * plus q b := by
      simp only [plus_eq, prod_range_add, Nat.add_assoc, pow_add q d, hq.pow_eq_one, one_mul]
    rw [h, plus_period hd hq, pow_succ, mul_assoc]

private lemma qnum_mul_sub (q : ℂ) (hq : q ≠ 0) (v : ℤ) : qnum q v * (q - 1) = q ^ v - 1 := by
  cases v with
  | ofNat n => simpa [qnum, geom] using geom_sum_mul q n
  | negSucc n =>
    simp only [qnum, geom, zpow_negSucc]; rw [mul_assoc, geom_sum_mul]
    have : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq; field_simp; ring

private lemma weight_shift {d : ℕ} (hd : 1 < d) {q : ℂ} (hq : IsPrimitiveRoot q d) (v k : ℤ) :
    weight q (v + (d : ℤ) * k) = weight q v := by
  have h0 := hq.ne_zero (by omega); have h1 := hq.sub_one_ne_zero hd
  have qp (x i : ℤ) : q ^ (x + (d : ℤ) * i) = q ^ x := by
    rw [zpow_add₀ h0, zpow_mul, zpow_natCast, hq.pow_eq_one, one_zpow, mul_one]
  have qn (x i : ℤ) : qnum q (x + (d : ℤ) * i) = qnum q x :=
    mul_right_cancel₀ h1 (by rw [qnum_mul_sub q h0, qnum_mul_sub q h0, qp])
  unfold weight
  rw [show 3 * (v + (d : ℤ) * k) + 1 = (3 * v + 1) + (d : ℤ) * (3 * k) by ring, qn,
    show 2 * (v + (d : ℤ) * k) + 1 = (2 * v + 1) + (d : ℤ) * (2 * k) by ring, qp, qn,
    show v + (d : ℤ) * k + 1 = (v + 1) + (d : ℤ) * k by ring, qp]

private lemma amp_blocks {d : ℕ} (hd : Odd d) (hd1 : 1 < d) {q : ℂ} (hq : IsPrimitiveRoot q d)
    (a b : ℕ) :
    amp q (a * d + b) = (-4) ^ a * amp q b := by
  have hs : (-1 : ℂ) ^ (a * d + b) = (-1) ^ a * (-1) ^ b := by
    rw [pow_add, Nat.mul_comm a d, pow_mul, hd.neg_one_pow]
  have phase : q ^ ((a * d + b) ^ 2 + 4 * (a * d + b)) = q ^ (b ^ 2 + 4 * b) := by
    rw [show (a * d + b) ^ 2 + 4 * (a * d + b) =
        d * (a ^ 2 * d + 2 * a * b + 4 * a) + (b ^ 2 + 4 * b) by ring,
      pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  have w : weight q (-1 - 2 * ((a * d + b : ℕ) : ℤ)) = weight q (-1 - 2 * (b : ℤ)) := by
    push_cast
    rw [show -1 - 2 * ((a : ℤ) * d + b) = (-1 - 2 * (b : ℤ)) + (d : ℤ) * (-2 * a) by ring,
      weight_shift hd1 hq]
  unfold amp
  rw [hs, phase, w, show 2 * (a * d + b) = (2 * a) * d + 2 * b by ring, plus_blocks hd hq,
    plus_blocks hd hq, Nat.mul_comm 2 a, pow_mul,
    show (-4 : ℂ) ^ a = (-1) ^ a * (2 ^ a) ^ 2 by
      rw [← pow_mul, Nat.mul_comm a 2, pow_mul, ← mul_pow]; norm_num]
  by_cases H : plus q b = 0
  · simp [H]
  · field_simp [H]

private lemma gb_vanish_multiple {d : ℕ} (hd : Odd d) (hd1 : 1 < d) {q : ℂ}
    (hq : IsPrimitiveRoot q d)
    (vanish : lift q d = 0) {n : ℕ} (hn : d ∣ n) : lift q n = 0 := by
  have sblocks (m : ℕ) (f : ℕ → ℂ) : ∑ i ∈ range (m * d), f i =
      ∑ a ∈ range m, ∑ b ∈ range d, f (a * d + b) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  let tm j k := amp q j * (gb q (2 * j) j) ^ 2 * (q ^ k * (gb q k (2 * j)) ^ 2)
  have leq (N : ℕ) : lift q N = ∑ j ∈ range N, ∑ k ∈ range N, tm j k := by simp [lift, tm, mul_sum]
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.mul_comm d m, leq, sblocks]
  refine sum_eq_zero fun J _ => ?_
  simp_rw [sblocks m]; rw [sum_comm]
  refine sum_eq_zero fun K _ => ?_
  calc _ = ∑ s ∈ range d, ∑ b ∈ range d,
          ((-4 : ℂ) ^ J * ((2 * J).choose J : ℂ) ^ 2 * (K.choose (2 * J) : ℂ) ^ 2) * tm s b := by
        refine sum_congr rfl fun s hs => sum_congr rfl fun b hb => ?_
        have hs' := mem_range.mp hs; have hb' := mem_range.mp hb
        dsimp only [tm]
        by_cases h : 2 * s < d
        · rw [show 2 * (J * d + s) = (2 * J) * d + 2 * s by ring, gb_lucas hd hq _ _ _ _ h hs',
            gb_lucas hd hq _ _ _ _ hb' h, amp_blocks hd hd1 hq, pow_add, Nat.mul_comm K d, pow_mul,
            hq.pow_eq_one, one_pow, one_mul]; ring
        · have r : 2 * s - d < d := by omega
          have hz : gb q (2 * s - d) s = 0 := gb_zero_of_lt q (by omega)
          have hc : gb q (2 * s) s = 0 := by
            simpa only [one_mul, Nat.add_sub_of_le (by omega : d ≤ 2 * s), zero_mul, zero_add, hz,
                mul_zero] using
              gb_lucas hd hq 1 (2 * s - d) 0 s r hs'
          have hz' : gb q (2 * (J * d + s)) (J * d + s) = 0 := by
            rw [show 2 * (J * d + s) = (2 * J + 1) * d + (2 * s - d) by
              rw [add_mul, one_mul, Nat.add_assoc, Nat.add_sub_of_le (by omega : d ≤ 2 * s)]; ring,
              gb_lucas hd hq _ _ _ _ r hs', hz, mul_zero]
          simp only [hz', hc, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
    _ = 0 := by simp_rw [← mul_sum]; rw [← leq, vanish, mul_zero]

private lemma odd_dvd_of_cleared_vanishing {m e : ℕ} (hm : Odd m) (P : ℤ[X]) (T : ℤ)
    (spec : P.eval 1 = (2 : ℤ) ^ e * T)
    (vanish : ∀ d, d ∣ m → 1 < d → ∀ z : ℂ, IsPrimitiveRoot z d → aeval z P = 0) : (m : ℤ) ∣ T := by
  classical
  have hpos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
  have hdiv : (m : ℤ) ∣ P.eval 1 := by
    let t := m.divisors.erase 1
    have ht {d : ℕ} (hd : d ∈ t) : d ∣ m ∧ 1 < d := by
      obtain ⟨hn, hd⟩ := mem_erase.mp hd
      have := Nat.pos_of_mem_divisors hd
      exact ⟨(Nat.mem_divisors.mp hd).1, by omega⟩
    have hp : (∏ d ∈ t, cyclotomic d ℤ) ∣ P := Finset.prod_dvd_of_isRelPrime
      (fun d hd c hc hne => by
        have hd' := cyclotomic.irreducible (show 0 < d by have := (ht hd).2; omega)
        have hc' := cyclotomic.irreducible (show 0 < c by have := (ht hc).2; omega)
        exact hd'.isRelPrime_iff_not_dvd.mpr fun hdv => hne <| cyclotomic_injective <|
          eq_of_monic_of_associated (cyclotomic.monic d ℤ) (cyclotomic.monic c ℤ)
              (hd'.associated_of_dvd hc' hdv))
      (fun d hd => by
        obtain ⟨hdm, hd1⟩ := ht hd; have hd0 : 0 < d := by omega
        have hz := Complex.isPrimitiveRoot_exp d hd0.ne'
        rw [cyclotomic_eq_minpoly hz hd0]
        exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd0) (vanish d hdm hd1 _ hz))
    change (∏ d ∈ m.divisors.erase 1, cyclotomic d ℤ) ∣ P at hp
    rw [prod_cyclotomic_eq_geom_sum hpos] at hp
    obtain ⟨Q, hQ⟩ := hp; exact ⟨Q.eval 1, by rw [hQ, eval_mul, eval_finsetSum]; simp⟩
  rw [spec] at hdiv
  exact (show IsCoprime (m : ℤ) ((2 : ℤ) ^ e) by
      exact_mod_cast (hm.coprime_two_right.pow_right e).isCoprime).dvd_of_dvd_mul_left hdiv

-- 6. Gaussian convolution, reflection, and poch reversals at a primitive root

private lemma gaussian_convolution (Q : ℂ) (r s N : ℕ) :
    (∑ i ∈ range (N + 1), Q ^ ((s + 1) * i) * gb Q (r + i) r * gb Q (s + (N - i)) s) =
      gb Q (r + s + 1 + N) (r + s + 1) := by
  have hstep (b i : ℕ) : gb Q (b + 1 + (i + 1)) (b + 1) = gb Q (b + 1 + i) (b + 1) + Q ^ (i + 1) *
      gb Q (b + (i + 1)) b := by
    rw [show b + 1 + (i + 1) = (b + (i + 1)) + 1 by omega, gb,
      show b + (i + 1) - b = i + 1 by omega,
      show b + 1 + i = b + (i + 1) by omega]
  induction s generalizing N with
  | zero =>
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [zero_add, one_mul, gb_zero, mul_one] at ih ⊢
      rw [sum_range_succ, ih]
      simpa only [Nat.add_zero] using (hstep r N).symm
  | succ s ih =>
    induction N with
    | zero => simp
    | succ N ihN =>
      have hsucc : (∑ i ∈ range (N + 1 + 1), Q ^ ((s + 1 + 1) * i) * gb Q (r + i) r *
          gb Q (s + 1 + (N + 1 - i)) (s + 1)) =
          (∑ i ∈ range (N + 1), Q ^ ((s + 1 + 1) * i) * gb Q (r + i) r *
              gb Q (s + 1 + (N - i)) (s + 1)) +
          Q ^ (N + 1) * ∑ i ∈ range (N + 1 + 1), Q ^ ((s + 1) * i) * gb Q (r + i) r *
              gb Q (s + (N + 1 - i)) s := by
        rw [sum_range_succ (n := N + 1), sum_range_succ (n := N + 1) (f := fun i =>
          Q ^ ((s + 1) * i) * gb Q (r + i) r *
              gb Q (s + (N + 1 - i)) s), mul_add (Q ^ (N + 1)), mul_sum]
        simp only [Nat.sub_self, add_zero, gb_self, mul_one]
        rw [← add_assoc (∑ i ∈ range (N + 1), _)]
        refine congrArg₂ (· + ·) ?_ (by
          rw [show (s + 1 + 1) * (N + 1) = (N + 1) + (s + 1) * (N + 1) by ring, pow_add]; ring)
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range_succ_iff.mp hi
        rw [show N + 1 - i = N - i + 1 by omega, hstep s (N - i),
          show (s + 1 + 1) * i = (s + 1) * i + i by ring, pow_add]
        have e : Q ^ i * Q ^ (N - i + 1) = Q ^ (N + 1) := by rw [← pow_add]; congr 1; omega
        linear_combination Q ^ ((s + 1) * i) * gb Q (r + i) r * gb Q (s + (N - i + 1)) s * e
      rw [hsucc, ihN, ih, show r + (s + 1) + 1 = (r + s + 1) + 1 by omega]
      exact (hstep (r + s + 1) N).symm

private lemma primitive_sum_square {Q : ℂ} {d : ℕ} (hq : IsPrimitiveRoot Q d) (j : ℕ)
    (hj : 2 * j < d) :
    (∑ k ∈ range d, Q ^ k * (gb Q k (2 * j)) ^ 2) = Q ^ (j * (2 * j + 3)) *
        gb Q (d + 2 * j) (4 * j + 1) := by
  have gb_reflect {k : ℕ} (hk : k < d) (b : ℕ) (hb : b ≤ k) :
      gb Q (d - 1 + b - k) b * Q ^ (b * k) = (-1) ^ b * Q ^ (b.choose 2) * gb Q k b := by
    induction b with
    | zero => simp
    | succ b ih =>
      let x := d - 1 + b - k
      have hstep : gb Q (x + 1) (b + 1) * (1 - Q ^ (b + 1)) = gb Q x b * (1 - Q ^ (x + 1)) := by
        have l := gb_mul_fac Q (n := x + 1) (k := b + 1) (by dsimp [x]; omega)
        have r := gb_mul_fac Q (n := x) (k := b) (by dsimp [x]; omega)
        simp only [Nat.succ_sub_succ_eq_sub, fac, poch_succ, ← pow_succ'] at l
        exact mul_right_cancel₀ (mul_ne_zero (fac_nz (n := b) hq (by omega))
            (fac_nz (n := x - b) hq (by dsimp [x]; omega)))
          (by linear_combination l - (1 - Q ^ (x + 1)) * r)
      have hlow : gb Q k (b + 1) * (1 - Q ^ (b + 1)) = gb Q k b * (1 - Q ^ (k - b)) := by
        have l := gb_mul_fac Q (n := k) (k := b + 1) (by omega)
        have r := gb_mul_fac Q (n := k) (k := b) (by omega)
        have ef : fac Q (k - b) = fac Q (k - (b + 1)) * (1 - Q ^ (k - b)) := by
          rw [show k - b = k - (b + 1) + 1 by omega, fac, poch_succ, ← pow_succ']
        rw [ef] at r; rw [fac, poch_succ, ← pow_succ'] at l
        exact mul_right_cancel₀ (mul_ne_zero (fac_nz (n := b) hq (by omega))
            (fac_nz (n := k - (b + 1)) hq (by omega)))
          (by linear_combination l - r)
      have er : (1 - Q ^ (x + 1)) * Q ^ (k - b) = -(1 - Q ^ (k - b)) := by
        have e : Q ^ (x + 1) * Q ^ (k - b) = 1 := by
          rw [← pow_add, show x + 1 + (k - b) = d by dsimp [x]; omega, hq.pow_eq_one]
        linear_combination -e
      have ep : Q ^ ((b + 1) * k) = Q ^ (b * k) * Q ^ b * Q ^ (k - b) := by
        rw [← pow_add, ← pow_add, Nat.add_mul, one_mul]; congr 1; omega
      have ec : (b + 1).choose 2 = b.choose 2 + b := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      rw [show d - 1 + (b + 1) - k = x + 1 by dsimp [x]; omega, ec, pow_add Q, pow_succ (-1 : ℂ) b]
      apply mul_right_cancel₀ (sub_ne_zero.mpr
          (Ne.symm (hq.pow_ne_one_of_pos_of_lt (l := b + 1) (by omega) (by omega))))
      calc _ = (gb Q x b * Q ^ (b * k)) * Q ^ b * ((1 - Q ^ (x + 1)) * Q ^ (k - b)) := by
            rw [ep]; linear_combination Q ^ (b * k) * Q ^ b * Q ^ (k - b) * hstep
        _ = _ := by
          rw [er, ih (by omega)]; linear_combination (-1 : ℂ) ^ b * Q ^ (b.choose 2) * Q ^ b * hlow
  let b := 2 * j; let N := d - 1 - b; let E := j * (2 * j + 3)
  have hsign : (-1 : ℂ) ^ b = 1 := by simp [b, pow_mul]
  have hc : b.choose 2 + E = b * b + b := by
    dsimp [b, E]; rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    cases j with | zero => decide | succ j => rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring
  have front : ∑ k ∈ range b, Q ^ k * (gb Q k b) ^ 2 = 0 :=
      sum_eq_zero fun k hk => by simp [gb_zero_of_lt Q (mem_range.mp hk)]
  change (∑ k ∈ range d, Q ^ k * (gb Q k b) ^ 2) = Q ^ E * _
  calc _ = ∑ i ∈ range (N + 1), Q ^ (b + i) * (gb Q (b + i) b) ^ 2 := by
          conv_lhs => rw [show d = b + (N + 1) by dsimp [N]; omega]
          rw [sum_range_add, front, zero_add]
    _ = Q ^ E * ∑ i ∈ range (N + 1), Q ^ ((b + 1) * i) * gb Q (b + i) b * gb Q (b + (N - i)) b := by
          rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
          have hi' := mem_range_succ_iff.mp hi
          have hh := gb_reflect (k := b + i) (by dsimp [N] at hi'; omega) b (by omega)
          rw [hsign, one_mul, show d - 1 + b - (b + i) = b + (N - i) by dsimp [N] at *; omega] at hh
          have ep : Q ^ (b * (b + i)) * Q ^ (b + i) = Q ^ (b.choose 2) * Q ^ E *
              Q ^ ((b + 1) * i) := by
            rw [← pow_add, ← pow_add, ← pow_add, hc]; congr 1; ring
          apply mul_left_cancel₀ (pow_ne_zero (b.choose 2) (hq.ne_zero (by omega)))
          calc _ = (gb Q (b + (N - i)) b * Q ^ (b * (b + i))) * Q ^ (b + i) *
              gb Q (b + i) b := by rw [hh]; ring
            _ = _ := by linear_combination gb Q (b + (N - i)) b * gb Q (b + i) b * ep
    _ = _ := by
      rw [gaussian_convolution,
        show b + b + 1 + N = d + 2 * j by dsimp [b, N]; omega,
        show b + b + 1 = 4 * j + 1 by dsimp [b]; omega]

private lemma reverse_poch (u ε X : ℂ) (hε : ε * ε = 1) {H : ℕ} (hX : u ^ H * X = 1) (t : ℕ)
    (ht : t ≤ H) :
    poch u (ε * u) H * (X ^ t * u ^ (t.choose 2)) = poch u (ε * u) (H - t) * (-ε) ^ t *
        poch u (ε * X) t := by
  induction t with
  | zero => simp [poch]
  | succ t ih =>
    have hpow : u ^ (H - t) * (X * u ^ t) = 1 := by
      rw [mul_comm X, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), hX]
    have hfac : (1 - ε * u ^ (H - t)) * (X * u ^ t) = -ε * (1 - ε * X * u ^ t) := by
      calc _ = X * u ^ t - ε * (u ^ (H - t) * (X * u ^ t)) := by ring
        _ = -ε * (1 - ε * X * u ^ t) := by rw [hpow]; linear_combination -(X * u ^ t) * hε
    calc _ = (poch u (ε * u) H * (X ^ t * u ^ (t.choose 2))) * (X * u ^ t) := by
          rw [Nat.choose_succ_succ t 1, Nat.choose_one_right, pow_add, pow_succ X]; ring
      _ = (poch u (ε * u) (H - (t + 1)) * (1 - ε * u ^ (H - t))) * (-ε) ^ t * poch u (ε * X) t *
          (X * u ^ t) := by
          rw [ih (by omega), show H - t = (H - (t + 1)) + 1 by omega, poch_succ,
            show ε * u * u ^ (H - (t + 1)) = ε * u ^ (H - (t + 1) + 1) by rw [pow_succ']; ring]
      _ = poch u (ε * u) (H - (t + 1)) * (-ε) ^ (t + 1) * poch u (ε * X) (t + 1) := by
          rw [poch_succ, pow_succ]; linear_combination (poch u (ε * u) (H - (t + 1)) * (-ε) ^ t *
              poch u (ε * X) t) * hfac

private lemma twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]; nlinarith

private lemma split_fac (q : ℂ) (t : ℕ) : fac q (2 * t) = fac (q ^ 2) t * poch (q ^ 2) q t := by
  induction t with
  | zero => simp [poch]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, fac, poch_succ, poch_succ, ← fac, ih]
    simp only [fac, poch_succ, ← pow_mul]
    rw [pow_succ q (2 * t)]; ring

private lemma square_fac (q : ℂ) (t : ℕ) : fac q t * plus q t = fac (q ^ 2) t := by
  induction t with
  | zero => simp [poch]
  | succ t ih =>
    rw [fac, plus, fac, poch_succ, poch_succ, poch_succ, ← pow_mul, Nat.mul_comm 2, pow_mul]
    have : (1 - q * q ^ t) * (1 - -q * q ^ t) = 1 - q ^ 2 * (q ^ t) ^ 2 := by ring
    linear_combination (1 - q ^ 2 * (q ^ t) ^ 2) * ih + fac q t * plus q t * this

private lemma fac_sq_nz {Q : ℂ} {d n : ℕ} (hQ : IsPrimitiveRoot Q d) (hd : Odd d) (hn : n < d) :
    fac (Q ^ 2) n ≠ 0 := by
  rw [← square_fac]; exact mul_ne_zero (fac_nz hQ hn) (plus_ne_zero ⟨d, hd, hQ.pow_eq_one⟩ _)

private lemma reflect_poch {Q : ℂ} (ε : ℂ) (hε : ε * ε = 1) {H : ℕ} (hp : Q ^ (H + 1) = 1) (t : ℕ)
    (ht : 2 * t ≤ H) :
    poch Q (ε * Q) H * Q ^ (t * (2 * t + 1)) = poch Q (ε * Q) (H - 2 * t) *
        poch Q (ε * Q) (2 * t) := by
  have h := reverse_poch Q ε Q hε (by simpa [pow_succ] using hp : Q ^ H * Q = 1) (2 * t) ht
  have hev : 2 * t + (2 * t).choose 2 = t * (2 * t + 1) := by
    have := twice_choose_two (2 * t); nlinarith
  rwa [← pow_add, hev, pow_mul (-ε), pow_two,
      show (-ε) * (-ε) = 1 by linear_combination hε, one_pow, mul_one] at h

private lemma reflect_fac {Q : ℂ} {H : ℕ} (hQ : IsPrimitiveRoot Q (H + 1)) (t : ℕ)
    (ht : 2 * t ≤ H) :
    fac Q (H - 2 * t) = fac Q H * Q ^ (t * (2 * t + 1)) / fac Q (2 * t) :=
  (eq_div_iff (fac_nz hQ (by omega))).mpr
    (by simpa only [fac, one_mul] using (reflect_poch 1 (by norm_num) hQ.pow_eq_one t ht).symm)

private lemma reflect_plus {Q : ℂ} {H : ℕ} (hQ : IsPrimitiveRoot Q (H + 1)) (hd : Odd (H + 1))
    (t : ℕ) (ht : 2 * t ≤ H) :
    plus Q (H - 2 * t) = plus Q H * Q ^ (t * (2 * t + 1)) / plus Q (2 * t) :=
  (eq_div_iff (plus_ne_zero ⟨H + 1, hd, hQ.pow_eq_one⟩ _)).mpr
    (by simpa only [plus, neg_one_mul] using
      (reflect_poch (-1) (by norm_num) hQ.pow_eq_one t ht).symm)

private noncomputable def normalized (Q : ℂ) (t : ℕ) : ℂ := gb Q (2 * t) t / (plus Q t) ^ 2

private lemma normalized_eq {Q : ℂ} {d t : ℕ} (hQ : IsPrimitiveRoot Q d) (ht : 2 * t < d) :
    normalized Q t = fac Q (2 * t) / fac (Q ^ 2) t ^ 2 := by
  rw [normalized, gb_quot hQ ht (by omega), show 2 * t - t = t by omega, ← square_fac]; ring

private lemma normalized_reflect {Q : ℂ} {h t : ℕ} (hQ : IsPrimitiveRoot Q (2 * h + 1))
    (ht : t ≤ h) :
    normalized Q (h - t) = normalized Q h * Q ^ t * normalized Q t := by
  have hodd : Odd (2 * h + 1) := ⟨h, rfl⟩
  have rev := reverse_poch (Q ^ 2) 1 Q (by norm_num)
      (by rw [← pow_mul, ← pow_succ, hQ.pow_eq_one]) t ht
  simp only [one_mul, ← pow_mul, ← pow_add, Nat.add_comm t, twice_choose_two] at rev
  have sqrev := congrArg (· ^ 2) rev
  simp only [mul_pow, show ((-1 : ℂ) ^ t) ^ 2 = 1 by
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num, mul_one] at sqrev
  have ft := fac_sq_nz hQ hodd (show t < 2 * h + 1 by omega)
  have fh := fac_sq_nz hQ hodd (show h < 2 * h + 1 by omega)
  have fj := fac_sq_nz hQ hodd (show h - t < 2 * h + 1 by omega)
  have f2 := fac_nz hQ (show 2 * t < 2 * h + 1 by omega)
  have hs : poch (Q ^ 2) Q t = fac Q (2 * t) / fac (Q ^ 2) t :=
      (eq_div_iff ft).mpr (by rw [mul_comm, ← split_fac])
  rw [hs, div_pow] at sqrev
  have ratio : fac (Q ^ 2) (h - t) ^ 2 = fac (Q ^ 2) h ^ 2 * (Q ^ (t * t)) ^ 2 * fac (Q ^ 2) t ^ 2 /
      fac Q (2 * t) ^ 2 := by
    field_simp [ft, f2] at sqrev ⊢; linear_combination -sqrev
  rw [normalized_eq hQ (by omega), normalized_eq hQ (by omega), normalized_eq hQ (by omega), ratio,
    show 2 * (h - t) = 2 * h - 2 * t by omega, reflect_fac hQ t (by omega),
    show Q ^ (t * (2 * t + 1)) = (Q ^ (t * t)) ^ 2 * Q ^ t by
      rw [← pow_mul, ← pow_add]; congr 1; ring]
  field_simp [ft, fh, fj, f2, hQ.ne_zero (by omega)]

-- 7. Reflected expansion of lift at a primitive odd root

private noncomputable def gaussianTerm (Q : ℂ) (t : ℕ) : ℂ :=
  (-1) ^ t * Q ^ (3 * t ^ 2) * (normalized Q t) ^ 2 * gb Q (4 * t) (2 * t) / (plus Q (2 * t)) ^ 3 *
      weight Q (2 * (t : ℤ))

private lemma reflected_vanishing {Q : ℂ} {h : ℕ} (hq : IsPrimitiveRoot Q (2 * h + 1)) (hh : 0 < h)
    (vanish : (∑ t ∈ range (h / 2 + 1), gaussianTerm Q t) = 0) : lift Q (2 * h + 1) = 0 := by
  have odd : Odd (2 * h + 1) := ⟨h, rfl⟩
  have hQ0 := hq.ne_zero (by omega)
  have reflect_row (t : ℕ) (ht : 4 * t ≤ 2 * h) : gb Q (2 * h - 2 * t) (2 * t) =
      gb Q (4 * t) (2 * t) / Q ^ (6 * t ^ 2 + t) := by
    have f2 := fac_nz hq (show 2 * t < 2 * h + 1 by omega)
    have f4 := fac_nz hq (show 4 * t < 2 * h + 1 by omega)
    have fH := fac_nz hq (show 2 * h < 2 * h + 1 by omega)
    rw [gb_quot hq (by omega) (by omega), gb_quot hq (by omega) (by omega),
      show 2 * h - 2 * t - 2 * t = 2 * h - 4 * t by omega, show 4 * t - 2 * t = 2 * t by omega,
      reflect_fac hq t (by omega),
          show 4 * t = 2 * (2 * t) by omega, reflect_fac hq (2 * t) (by omega)]
    have phase : Q ^ (t * (2 * t + 1)) * Q ^ (6 * t ^ 2 + t) =
        Q ^ ((2 * t) * (2 * (2 * t) + 1)) := by
      rw [← pow_add]; congr 1; ring
    field_simp [hQ0, f2, f4, fH]; linear_combination phase * (fac Q (2 * h) * fac Q (2 * (2 * t)))
  have low_row {j t : ℕ} (hjt : j + t = h) (ht : 2 * t ≤ h) :
      gb Q ((2 * h + 1) + 2 * j) (4 * j + 1) = gb Q (4 * t) (2 * t) / Q ^ (6 * t ^ 2 + t) := by
    have H := gb_lucas odd hq 1 (2 * j) 1 (2 * h - 4 * t) (by omega) (by omega)
    simp only [one_mul, Nat.choose_self, Nat.cast_one] at H
    rw [show 4 * j + 1 = 2 * h + 1 + (2 * h - 4 * t) by omega, H, ← reflect_row t (by omega),
      show 2 * j = 2 * h - 2 * t by omega, gb_quot hq (by omega) (by omega),
      gb_quot hq (by omega) (by omega), show 2 * h - 2 * t - (2 * h - 4 * t) = 2 * t by omega,
      show 2 * h - 2 * t - 2 * t = 2 * h - 4 * t by omega,
      mul_comm (fac Q (2 * h - 4 * t))]
  let f (j : ℕ) := amp Q j * (gb Q (2 * j) j) ^ 2 * ∑ k ∈ range (2 * h + 1), Q ^ k *
      (gb Q k (2 * j)) ^ 2
  change (∑ j ∈ range (2 * h + 1), f j) = 0
  have H₁ : (∑ j ∈ range (h + 1), f j) = ∑ j ∈ range (2 * h + 1), f j :=
    sum_subset (range_mono (by omega)) fun j hj hnj => by
      simp only [mem_range] at hj hnj
      have H0 : (∑ k ∈ range (2 * h + 1), Q ^ k * (gb Q k (2 * j)) ^ 2) = 0 :=
        sum_eq_zero fun k hk => by
          simp [gb_zero_of_lt Q (show k < 2 * j by have := mem_range.mp hk; omega)]
      simp [f, H0]
  rw [← H₁, ← sum_range_reflect f (h + 1)]; simp only [Nat.add_sub_cancel]
  have H₂ : (∑ t ∈ range (h / 2 + 1), f (h - t)) = ∑ t ∈ range (h + 1), f (h - t) :=
    sum_subset (range_mono (by omega)) fun t ht hnt => by
      simp only [mem_range] at ht hnt
      have hhi : gb Q ((2 * h + 1) + 2 * (h - t)) (4 * (h - t) + 1) = 0 := by
        simpa [gb_zero_of_lt Q (show 2 * (h - t) < 4 * (h - t) + 1 by omega)] using
          gb_lucas odd hq 1 (2 * (h - t)) 0 (4 * (h - t) + 1) (by omega) (by omega)
      simp only [f, primitive_sum_square hq (h - t) (by omega), hhi, mul_zero]
  let facH := -8 * (-1) ^ h * Q ^ (3 * h ^ 2 + 7 * h) * (plus Q (2 * h)) ^ 3 * (normalized Q h) ^ 2
  rw [← H₂, show (∑ t ∈ range (h / 2 + 1), f (h - t)) = ∑ t ∈ range (h / 2 + 1),
      facH * gaussianTerm Q t from
    sum_congr rfl fun t ht => by
      have ht' := mem_range.mp ht; let j := h - t
      have hjt : j + t = h := by dsimp [j]; omega
      have phase : Q ^ (3 * j ^ 2 + 7 * j) * (Q ^ (t * (2 * t + 1))) ^ 3 * (Q ^ t) ^ 2 =
          Q ^ (3 * h ^ 2 + 7 * h) * Q ^ (3 * t ^ 2) * Q ^ (6 * t ^ 2 + t) := by
        simp only [← pow_mul, ← pow_add]
        have e : (3 * j ^ 2 + 7 * j + t * (2 * t + 1) * 3 + t * 2) + (2 * h + 1) * (3 * t) =
            (3 * h ^ 2 + 7 * h + 3 * t ^ 2) + (6 * t ^ 2 + t) := by rw [← hjt]; ring
        rw [← e, pow_add Q _ ((2 * h + 1) * (3 * t)), pow_mul Q (2 * h + 1), hq.pow_eq_one, one_pow,
            mul_one]
      have plusR := reflect_plus hq odd t (by omega)
      rw [show 2 * h - 2 * t = 2 * j by dsimp [j]; omega] at plusR
      have normR := normalized_reflect hq (show t ≤ h by omega)
      have sgn : (-1 : ℂ) ^ j = (-1) ^ h * (-1) ^ t := by
        rw [← hjt, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      have wgt : weight Q (-1 - 2 * (j : ℤ)) = weight Q (2 * (t : ℤ)) := by
        rw [show -1 - 2 * (j : ℤ) = 2 * (t : ℤ) + ((2 * h + 1 : ℕ) : ℤ) * (-1) by
            push_cast; omega, weight_shift (by omega) hq]
      change amp Q j * (gb Q (2 * j) j) ^ 2 * ∑ k ∈ range (2 * h + 1), Q ^ k *
          (gb Q k (2 * j)) ^ 2 = _
      rw [primitive_sum_square hq j (by omega)]
      calc _ = -8 * (-1) ^ j * Q ^ (3 * j ^ 2 + 7 * j) * (plus Q (2 * j)) ^ 3 *
          (normalized Q j) ^ 2 *
              (gb Q (4 * t) (2 * t) / Q ^ (6 * t ^ 2 + t)) * weight Q (2 * (t : ℤ)) := by
            rw [low_row hjt (by omega), amp, wgt, normalized,
                show 3 * j ^ 2 + 7 * j = j ^ 2 + 4 * j + j * (2 * j + 3) by ring, pow_add]; ring
        _ = _ := by
            rw [show normalized Q j = normalized Q (h - t) from rfl, normR, plusR, sgn,
                gaussianTerm]
            dsimp only [facH]; field_simp [hQ0,
                plus_ne_zero ⟨2 * h + 1, odd, hq.pow_eq_one⟩ (2 * t)]
            apply congrArg Neg.neg
            linear_combination (norm := ring)
              ((plus Q (2 * h)) ^ 3 * (normalized Q h) ^ 2 * (normalized Q t) ^ 2 *
                  gb Q (4 * t) (2 * t) * weight Q (2 * (t : ℤ))) * phase,
    ← mul_sum, vanish, mul_zero]

-- 8. Terminating q-WZ certificate and specialization to gaussianTerm

private def weightNum {R : Type*} [CommRing R] (q b x : R) : R :=
  (1 - x) * (1 + q * x) * (1 - b * q * x ^ 2) + x * (1 - b * q ^ 2 * x ^ 3) * (1 - b * x ^ 2)

private def num {R : Type*} [CommRing R] (q b : R) (t : ℕ) : R :=
  (-1) ^ t * q ^ (3 * t * t) * poch (q ^ 2) q t ^ 2 * poch (q ^ 2) b t * poch (q ^ 2) b (2 * t)

private def den {R : Type*} [CommRing R] (q b : R) (t : ℕ) : R :=
  poch (q ^ 2) (q ^ 2) t * poch (q ^ 2) (q ^ 2) (2 * t) * poch (q ^ 2) (b * q) (2 * t)

private noncomputable def kernel (q b : ℂ) (t : ℕ) := num q b t / den q b t
private noncomputable def bracket (q b x : ℂ) := weightNum q b x /
    ((1 + q * x) * (1 - b * q * x ^ 2))
private noncomputable def flux (q b : ℂ) (t : ℕ) :=
  let x := (q ^ 2) ^ t; b * (1 - x) ^ 2 * (1 + x) / (1 - b) * kernel q b t
private noncomputable def wzTerm (q b : ℂ) (t : ℕ) := kernel q b t * bracket q b ((q ^ 2) ^ t)

set_option maxHeartbeats 1500000 in
private lemma contiguous (q b : ℂ) (t : ℕ) (hd : den q b t ≠ 0) (hd' : den q (b * q ^ 2) t ≠ 0)
    (hds : den q b (t + 1) ≠ 0) (hb : 1 - b ≠ 0) (hc : 1 - b * q ≠ 0) :
    wzTerm q b t - ((1 - b) / (1 - b * q)) * wzTerm q (b * q ^ 2) t = flux q b (t + 1) -
        flux q b t := by
  let x := (q ^ 2) ^ t
  have n₁ : (1 - b) ^ 2 * num q (b * q ^ 2) t = num q b t * (1 - b * x) * (1 - b * x ^ 2) := by
    have h₁ := poch_shift (q ^ 2) b t; have h₂ := poch_shift (q ^ 2) b (2 * t)
    rw [Nat.mul_comm 2 t, pow_mul] at h₂
    dsimp [num, x]; rw [Nat.mul_comm 2 t]
    linear_combination (norm := ring) (-1) ^ t * q ^ (3 * t * t) * poch (q ^ 2) q t ^ 2 *
      ((1 - b) * poch (q ^ 2) (b * q ^ 2) (t * 2) * h₁ + (1 - b * (q ^ 2) ^ t) *
          poch (q ^ 2) b t * h₂)
  have d₁ : (1 - b * q) * den q (b * q ^ 2) t = (1 - b * q * x ^ 2) * den q b t := by
    have h := poch_shift (q ^ 2) (b * q) (2 * t)
    rw [Nat.mul_comm 2 t, pow_mul] at h
    dsimp [den, x]; rw [Nat.mul_comm 2 t, show b * q ^ 2 * q = b * q * q ^ 2 by ring]
    linear_combination (norm := ring) poch (q ^ 2) (q ^ 2) t * poch (q ^ 2) (q ^ 2) (t * 2) * h
  have n₂ : num q b (t + 1) = num q b t * (-q ^ 3 * x ^ 3) * (1 - q * x) ^ 2 * (1 - b * x) *
      (1 - b * x ^ 2) * (1 - b * q ^ 2 * x ^ 2) := by
    dsimp [num, x]
    rw [show 3 * (t + 1) * (t + 1) = 3 * t * t + 2 * t * 3 + 3 by ring, pow_add q _ 3,
      pow_add q (3 * t * t) (2 * t * 3), pow_mul q (2 * t) 3, pow_mul q 2 t, pow_succ (-1 : ℂ),
      poch_succ, poch_succ, poch_two_succ]
    ring
  have d₂ : den q b (t + 1) = den q b t * (1 - q ^ 2 * x) * (1 - q ^ 2 * x ^ 2) *
      (1 - q ^ 4 * x ^ 2) * (1 - b * q * x ^ 2) * (1 - b * q ^ 3 * x ^ 2) := by
    dsimp [den, x]; rw [poch_succ, poch_two_succ, poch_two_succ]; ring
  have hnz := d₂ ▸ hds; simp only [mul_ne_zero_iff] at hnz
  obtain ⟨⟨⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩, hy⟩, hz⟩ := hnz
  have hx : 1 + q * x ≠ 0 := fun hh => h₂ (by linear_combination (norm := ring) (1 - q * x) * hh)
  have hx' : 1 - q * x ≠ 0 := fun hh => h₂ (by linear_combination (norm := ring) (1 + q * x) * hh)
  have hx₂ : 1 + q ^ 2 * x ≠ 0 := fun hh => h₃
      (by linear_combination (norm := ring) (1 - q ^ 2 * x) * hh)
  have r₁ : kernel q (b * q ^ 2) t = kernel q b t * ((1 - b * x) * (1 - b * x ^ 2) * (1 - b * q)) /
      ((1 - b) ^ 2 * (1 - b * q * x ^ 2)) := by
    unfold kernel; field_simp [hd, hd', pow_ne_zero 2 hb, hy]
    linear_combination (norm := ring) den q b t * (1 - b * q * x ^ 2) * n₁ - num q b t *
        ((1 - b * x) * (1 - b * x ^ 2)) * d₁
  have r₂ : kernel q b (t + 1) = kernel q b t *
      ((-q ^ 3 * x ^ 3) * (1 - q * x) * (1 - b * x) * (1 - b * x ^ 2) * (1 - b * q ^ 2 * x ^ 2)) /
      ((1 - q ^ 2 * x) ^ 2 * (1 + q ^ 2 * x) * (1 + q * x) * (1 - b * q * x ^ 2) *
          (1 - b * q ^ 3 * x ^ 2)) := by
    unfold kernel; rw [n₂, d₂, show 1 - q ^ 2 * x ^ 2 = (1 - q * x) * (1 + q * x) by ring,
      show 1 - q ^ 4 * x ^ 2 = (1 - q ^ 2 * x) * (1 + q ^ 2 * x) by ring]
    field_simp [hd, h₁, hx', hx, hx₂, hy, hz]
  unfold wzTerm bracket flux
  change kernel q b t * (weightNum q b x / ((1 + q * x) * (1 - b * q * x ^ 2))) -
      ((1 - b) / (1 - b * q)) * (kernel q (b * q ^ 2) t *
          (weightNum q (b * q ^ 2) x / ((1 + q * x) * (1 - b * q ^ 2 * q * x ^ 2)))) =
    b * (1 - (q ^ 2) ^ (t + 1)) ^ 2 * (1 + (q ^ 2) ^ (t + 1)) / (1 - b) * kernel q b (t + 1) -
      b * (1 - x) ^ 2 * (1 + x) / (1 - b) * kernel q b t
  rw [r₁, r₂, pow_succ (q ^ 2) t, show b * q ^ 2 * q * x ^ 2 = b * q ^ 3 * x ^ 2 by ring]
  change _ = b * (1 - x * q ^ 2) ^ 2 * (1 + x * q ^ 2) / (1 - b) * _ - _
  rw [mul_comm x (q ^ 2)]; simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
  field_simp [hx, hy, hz, h₁, hx₂, hb, hc]; unfold weightNum; ring

private lemma normalized_vanish {Q : ℂ} {h : ℕ} (hQ : IsPrimitiveRoot Q (2 * h + 1)) (hh : 0 < h) :
    ∑ t ∈ range (h / 2 + 1), gaussianTerm Q t = 0 := by
  have hodd : Odd (2 * h + 1) := ⟨h, rfl⟩
  have hd : 1 < 2 * h + 1 := by omega
  have evenF {i : ℕ} (hi : 0 < i) (hj : i < 2 * h + 1) : 1 - Q ^ (2 * i) ≠ 0 := fun h0 => by
    have hdvd := hQ.dvd_of_pow_eq_one (2 * i) (sub_eq_zero.mp h0).symm
    exact (not_lt.mpr (Nat.le_of_dvd hi
      ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd))) hj
  let par (k : ℕ) := Q ^ (2 * h + 1 - 2 * k)
  have denR {k t : ℕ} (hk : k ≤ h) (_ : 2 * t < 2 * h + 1)
      (hj : h - k + 2 * t < 2 * h + 1) : den Q (par k) t ≠ 0 := by
    have hu (s : ℕ) (hs : s ≤ 2 * t) : poch (Q ^ 2) (Q ^ 2) s ≠ 0 :=
      prod_ne_zero_iff.mpr fun i hi => by
        have := mem_range.mp hi
        rw [← pow_succ' (Q ^ 2), ← pow_mul]
        exact evenF (by omega) (by omega)
    refine mul_ne_zero (mul_ne_zero (hu t (by omega)) (hu (2 * t) le_rfl))
        (prod_ne_zero_iff.mpr fun i hi => ?_)
    have := mem_range.mp hi; change 1 - (Q ^ (2 * h + 1 - 2 * k) * Q) * (Q ^ 2) ^ i ≠ 0
    rw [← pow_succ, ← pow_mul, ← pow_add,
        show 2 * h + 1 - 2 * k + 1 + 2 * i = 2 * (h - k + 1 + i) by omega]
    exact evenF (by omega) (by omega)
  have kout {k t : ℕ} (hk : k ≤ h) (ht : k < 2 * t) : kernel Q (par k) t = 0 := by
    have hf : poch (Q ^ 2) (par k) (2 * t) = 0 := prod_eq_zero (mem_range.mpr ht) (by
      change 1 - Q ^ (2 * h + 1 - 2 * k) * (Q ^ 2) ^ k = 0
      rw [← pow_mul, ← pow_add,
          show 2 * h + 1 - 2 * k + 2 * k = 2 * h + 1 by omega, hQ.pow_eq_one, sub_self])
    simp [kernel, num, hf]
  have hterm : ∀ k ≤ h, ∑ t ∈ range (h / 2 + 1), wzTerm Q (par k) t = 0 := fun k hk => by
    induction k with
    | zero =>
      refine sum_eq_zero fun t _ => ?_
      rcases t with _ | t
      · simp [wzTerm, bracket, weightNum, par, hQ.pow_eq_one]
      · simp [wzTerm, kout (by omega) (by omega : 0 < 2 * (t + 1))]
    | succ k ih =>
      have hps : par (k + 1) * Q ^ 2 = par k := by
        dsimp [par]; rw [← pow_add, show 2 * h + 1 - 2 * (k + 1) + 2 = 2 * h + 1 - 2 * k by omega]
      have hct (t : ℕ) : wzTerm Q (par (k + 1)) t - ((1 - par (k + 1)) / (1 - par (k + 1) * Q)) *
          wzTerm Q (par k) t =
          flux Q (par (k + 1)) (t + 1) - flux Q (par (k + 1)) t := by
        by_cases ht : 2 * t ≤ k + 1
        · rw [← hps]
          exact contiguous Q (par (k + 1)) t (denR hk (by omega) (by omega))
            (by rw [hps]; exact denR (by omega) (by omega) (by omega))
                (denR hk (by omega) (by omega))
            (sub_ne_zero.mpr (Ne.symm <| hQ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
            (by
                dsimp [par]; rw [← pow_succ,
                    show 2 * h + 1 - 2 * (k + 1) + 1 = 2 * (h - k) by omega]; exact evenF (by omega)
                        (by omega))
        · simp [wzTerm, flux, kout hk (by omega : k + 1 < 2 * t),
            kout (by omega) (by omega : k < 2 * t),
            kout hk (by omega : k + 1 < 2 * (t + 1))]
      have hrec := sum_congr (s₁ := range (h / 2 + 1)) rfl fun t _ => hct t
      rw [sum_sub_distrib, ← mul_sum, ih (by omega), mul_zero, sub_zero,
          sum_range_sub (flux Q (par (k + 1)))] at hrec
      simpa [flux, kout hk (by omega : k + 1 < 2 * (h / 2 + 1))] using hrec
  have hs : ∑ t ∈ range (h / 2 + 1), wzTerm Q Q t = 0 := by
    simpa only [show par h = Q by dsimp [par]; rw [show 2 * h + 1 - 2 * h = 1 by omega, pow_one]]
        using hterm h le_rfl
  have H : (1 - Q ^ 2) * ∑ t ∈ range (h / 2 + 1), gaussianTerm Q t = 0 := by
    rw [← hs, mul_sum]; refine sum_congr rfl fun t ht => ?_
    have ht4 : 4 * t < 2 * h + 1 := by have := mem_range.mp ht; omega
    have hker : kernel Q Q t = (-1) ^ t * Q ^ (3 * t ^ 2) * (normalized Q t) ^ 2 *
        gb Q (4 * t) (2 * t) / (plus Q (2 * t)) ^ 3 := by
      have pOdd {n : ℕ} (hn : n < 2 * h + 1) : poch (Q ^ 2) Q n = fac Q (2 * n) / fac (Q ^ 2) n :=
        (eq_div_iff (fac_sq_nz hQ hodd hn)).mpr (by rw [mul_comm, ← split_fac])
      unfold kernel num den
      rw [show Q * Q = Q ^ 2 by ring, pOdd (by omega), pOdd (by omega),
        show 2 * (2 * t) = 4 * t by omega,
        normalized_eq hQ (by omega), gb_quot hQ ht4 (by omega), show 4 * t - 2 * t = 2 * t by omega,
        show poch (Q ^ 2) (Q ^ 2) t = fac (Q ^ 2) t from rfl,
        show poch (Q ^ 2) (Q ^ 2) (2 * t) = fac (Q ^ 2) (2 * t) from rfl,
        ← square_fac, ← square_fac, show 3 * t * t = 3 * t ^ 2 by ring]
      field_simp [fac_nz hQ (show t < 2 * h + 1 by omega),
          fac_nz hQ (show 2 * t < 2 * h + 1 by omega),
        plus_ne_zero ⟨2 * h + 1, hodd, hQ.pow_eq_one⟩ t,
        plus_ne_zero ⟨2 * h + 1, hodd, hQ.pow_eq_one⟩ (2 * t)]
    have hbrk : bracket Q Q ((Q ^ 2) ^ t) = (1 - Q ^ 2) * weight Q (2 * (t : ℤ)) := by
      let x := (Q ^ 2) ^ t
      have h₀ := hQ.ne_zero (by omega); have h₁ := hQ.sub_one_ne_zero hd
      have E (m : ℕ) : Q ^ (m * (2 * (t : ℤ)) + 1) = Q * x ^ m := by
        rw [show (m : ℤ) * (2 * (t : ℤ)) + 1 = ((m * (2 * t) + 1 : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, pow_succ, Nat.mul_comm m, pow_mul, pow_mul]; ring
      have N (m : ℕ) : qnum Q (m * (2 * (t : ℤ)) + 1) = (1 - Q * x ^ m) / (1 - Q) := by
        have hq' := qnum_mul_sub Q h₀ (m * (2 * (t : ℤ)) + 1); rw [E] at hq'
        exact (eq_div_iff (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h₁)))).mpr
            (by linear_combination -hq')
      have hw : (1 - Q ^ 2) * weight Q (2 * (t : ℤ)) = 1 - Q * x ^ 3 - Q * x ^ 2 * (1 - Q * x ^ 2) /
          (1 + Q * x) ^ 2 := by
        have N₃ := N 3; have N₂ := N 2; have E₂ := E 2
        have E₁ : Q ^ (2 * (t : ℤ) + 1) = Q * x := by simpa using E 1
        norm_num only [Nat.cast_ofNat] at N₃ N₂ E₂
        unfold weight; rw [N₃, N₂, E₂, E₁, show 1 - Q ^ 2 = (1 - Q) * (1 + Q) by ring]
        field_simp [by simpa using one_add_pow_nz hQ hodd 1,
          sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h₁))]
      rw [hw]; unfold bracket; change weightNum Q Q x / ((1 + Q * x) * (1 - Q * Q * x ^ 2)) = _
      have Hx : Q * x = Q ^ (2 * t + 1) := by dsimp [x]; rw [pow_succ Q (2 * t), pow_mul]; ring
      have hm : 1 - Q * x ≠ 0 := by
        rw [Hx]; exact sub_ne_zero.mpr (hQ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      have hp : 1 + Q * x ≠ 0 := by rw [Hx]; exact one_add_pow_nz hQ hodd _
      have hden : 1 - Q * Q * x ^ 2 ≠ 0 := by
        rw [show 1 - Q * Q * x ^ 2 = (1 - Q * x) * (1 + Q * x) by ring]; exact mul_ne_zero hm hp
      rw [sub_div' (pow_ne_zero 2 hp), div_eq_div_iff (mul_ne_zero hp hden) (pow_ne_zero 2 hp)]
      unfold weightNum; ring
    unfold wzTerm gaussianTerm; rw [hker, hbrk]; ring
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr
      (hQ.pow_ne_one_of_pos_of_lt (by decide) (by omega)).symm)

end Helpers

/-- Zhi-Wei Sun, July 1, 2010. Source clause 4: for every n ≥ 1, n divides ∑_{k<n} (20k + 17)
a(k).

Moved from `OpenConjectures/NumberTheory/OeisA179524`. -/
public theorem weightedSumDivisibility_holds : weightedSumDivisibility
    := by
  intro n hn
  obtain ⟨k, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hmD : m ∣ n := heq ▸ dvd_mul_left _ _
  have hkD : 2 ^ k ∣ n := heq ▸ dvd_mul_right _ _
  obtain ⟨P, D, e, hD, hP⟩ := clear_lift n
  have h1 := (hP 1 root_one).2
  dsimp only at h1
  rw [eval_at_one, eval_at_one, lift_one, hD, mul_comm] at h1
  have hodd : (m : ℤ) ∣ reduced n :=
    odd_dvd_of_cleared_vanishing hm P _ (e := e) (by exact_mod_cast h1) fun d hdm hd q hq => by
      have ho := hm.of_dvd_nat hdm
      obtain ⟨h, rfl⟩ := ho
      have hper : lift q (2 * h + 1) = 0 :=
        reflected_vanishing hq (by omega) (normalized_vanish hq (by omega))
      rw [(hP q ⟨2 * h + 1, ⟨h, rfl⟩, hq.pow_eq_one⟩).2]
      dsimp only
      rw [gb_vanish_multiple ⟨h, rfl⟩ hd hq hper (hdm.trans hmD), zero_mul]
  have hmS := dvd_add ((show (m : ℤ) ∣ (n : ℤ) by exact_mod_cast hmD).trans
      (weight_reduction n)) hodd
  rw [sub_add_cancel] at hmS
  have hcop : IsCoprime ((2 : ℤ) ^ k) (m : ℤ) := by
    exact_mod_cast (hm.coprime_two_right.symm.pow_left k).isCoprime
  have h := hcop.mul_dvd (two_primary n k hkD) hmS
  rwa [← (show (n : ℤ) = (2 : ℤ) ^ k * (m : ℤ) by exact_mod_cast heq)] at h

end MathlibExt.NumberTheory.OeisA179524Wanted
