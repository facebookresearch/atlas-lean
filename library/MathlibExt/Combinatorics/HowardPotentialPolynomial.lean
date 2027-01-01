/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.PartialBellPolynomial
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.BellPolynomialConvolutionRecurrence

@[expose] public section

namespace MetaMathlibExt

/-- Polynomial interpolation is unique: over an integral domain, two polynomials of
`natDegree ≤ n` that agree at the `n + 1` points `σ 0, …, σ n` of an injective
`σ : ℕ → K` are equal. -/
private theorem eq_of_natDegree_le_of_eval_eq_range {K : Type*} [CommRing K] [IsDomain K]
    (n : ℕ) (σ : ℕ → K) (hσ : Function.Injective σ) (P Q : Polynomial K)
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (heq : ∀ m : ℕ, m ≤ n → P.eval (σ m) = Q.eval (σ m)) :
    P = Q := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q
    (f := fun i : Fin (n + 1) => σ i.val) (hσ.comp Fin.val_injective)
  · intro i
    exact heq i.val (Nat.lt_succ_iff.mp i.isLt)
  · rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (max_le hP hQ)

private theorem bell_bridge (N k : ℕ) {K : Type*} [Field K] [CharZero K] (c : ℕ → K) :
    PowerSeries.coeff N ((PowerSeries.mk (fun m => if m = 0 then 0 else c m)) ^ k)
    = ((k.factorial : ℕ) : K) / ((N.factorial : ℕ) : K)
      * partialBellPolynomial N k (fun j => ((j.factorial : ℕ) : K) * c j) := by
  rw [coeff_pow_mk_eq_factorial_mul_sum_prod_pow_div_factorial,
    factorial_mul_sum_prod_pow_div_factorial_eq_partialBellPolynomial]

private theorem natDegree_C_mul_mul_le {R : Type*} [Semiring R]
    (a : R) (p q : Polynomial R) (m1 m2 : ℕ)
    (hp : p.natDegree ≤ m1) (hq : q.natDegree ≤ m2) :
    (Polynomial.C a * p * q).natDegree ≤ m1 + m2 := by
  calc (Polynomial.C a * p * q).natDegree
      ≤ (Polynomial.C a * p).natDegree + q.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ p.natDegree + q.natDegree :=
        Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
    _ ≤ m1 + m2 := Nat.add_le_add hp hq

private theorem asc_mul_C_degree (i : ℕ) {K : Type*} [Field K] (c : K) :
    ((ascPochhammer K i) * Polynomial.C c : Polynomial K).natDegree ≤ i := by
  calc ((ascPochhammer K i) * Polynomial.C c : Polynomial K).natDegree
      ≤ (ascPochhammer K i).natDegree := Polynomial.natDegree_mul_C_le _ _
    _ = i := ascPochhammer_natDegree K i

private theorem asc_at_neg (i j : ℕ) {K : Type*} [Field K] :
    Polynomial.eval (-(j : K)) (ascPochhammer K i)
    = (-1 : K) ^ i * ((j.descFactorial i : ℕ) : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

private theorem desc_comp_at_neg (n i j : ℕ) {K : Type*} [Field K]
    (hj : j ≤ n) :
    Polynomial.eval (-(j : K))
      ((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K)))
    = ((((n - j).descFactorial (n - i) : ℕ))) := by
  rw [Polynomial.eval_comp]
  have hXn : Polynomial.eval (-(j : K)) (Polynomial.X + Polynomial.C (n : K))
      = (((n - j : ℕ)) : K) := by
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_sub hj]
    abel
  rw [hXn, descPochhammer_eval_eq_descFactorial]

private theorem coeff_ghat_mul_g (n k : ℕ) {K : Type*} [Field K]
    (g ghat : PowerSeries K)
    (hg1 : PowerSeries.constantCoeff g = 1) :
    PowerSeries.coeff n (ghat ^ n * g ^ k)
    = ∑ j ∈ Finset.range (n + 1),
      ((k.choose j : ℕ) : K) * PowerSeries.coeff n (ghat ^ n * (g - 1) ^ j) := by
  set u : PowerSeries K := g - 1 with hu
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [hu, map_sub]
    simp [hg1]
  have hXu : PowerSeries.X ∣ u := PowerSeries.X_dvd_iff.mpr hu0
  have hug : u + 1 = g := by rw [hu]; abel
  have hterm : ∀ m : ℕ, PowerSeries.coeff n
      (ghat ^ n * (u ^ m * ((k.choose m : ℕ) : PowerSeries K)))
      = ((k.choose m : ℕ) : K) * PowerSeries.coeff n (ghat ^ n * u ^ m) := by
    intro m
    have hrw : ghat ^ n * (u ^ m * ((k.choose m : ℕ) : PowerSeries K))
        = ((k.choose m : ℕ) : PowerSeries K) * (ghat ^ n * u ^ m) := by ring
    rw [hrw, PowerSeries.coeff_natCast_mul]
  have hbase : PowerSeries.coeff n (ghat ^ n * g ^ k)
      = ∑ m ∈ Finset.range (k + 1),
        ((k.choose m : ℕ) : K) * PowerSeries.coeff n (ghat ^ n * u ^ m) := by
    have hgg : ghat ^ n * g ^ k
        = ∑ m ∈ Finset.range (k + 1),
          (ghat ^ n * (u ^ m * ((k.choose m : ℕ) : PowerSeries K))) := by
      conv_lhs => rw [← hug]
      rw [add_pow u 1 k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp only [one_pow, mul_one]
    rw [hgg, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    exact hterm m
  have hvan_n : ∀ m ∈ Finset.range (k + 1), m ∉ Finset.range (n + 1) →
      ((k.choose m : ℕ) : K) * PowerSeries.coeff n (ghat ^ n * u ^ m) = 0 := by
    intro m _ hmn
    have hmn' : n < m := by
      have : ¬ m < n + 1 := fun h => hmn (Finset.mem_range.mpr h)
      omega
    have hdvd : PowerSeries.X ^ m ∣ ghat ^ n * u ^ m := by
      have h1 : PowerSeries.X ^ m ∣ u ^ m := pow_dvd_pow_of_dvd hXu m
      have h2 : u ^ m ∣ ghat ^ n * u ^ m := dvd_mul_left _ _
      exact dvd_trans h1 h2
    obtain ⟨H, hH⟩ := hdvd
    have hcoeff : PowerSeries.coeff n (ghat ^ n * u ^ m) = 0 := by
      rw [hH, PowerSeries.coeff_X_pow_mul']
      exact ite_eq_right (by omega : ¬ m ≤ n)
    rw [hcoeff, mul_zero]
  have hvan_k : ∀ m ∈ Finset.range (n + 1), m ∉ Finset.range (k + 1) →
      ((k.choose m : ℕ) : K) * PowerSeries.coeff n (ghat ^ n * u ^ m) = 0 := by
    intro m _ hmk
    have hmk' : k < m := by
      have : ¬ m < k + 1 := fun h => hmk (Finset.mem_range.mpr h)
      omega
    have hchoose : ((k.choose m : ℕ) : K) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hmk']
      simp
    rw [hchoose, zero_mul]
  by_cases hle : n ≤ k
  · have hsub : Finset.range (n + 1) ⊆ Finset.range (k + 1) := by
      rw [Finset.range_subset]
      intro x hx
      exact Finset.mem_range.mpr (by omega)
    rw [hbase]
    symm
    exact Finset.sum_subset hsub hvan_n
  · have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) := by
      rw [Finset.range_subset]
      intro x hx
      have hlt : k < n := Nat.lt_of_not_ge hle
      exact Finset.mem_range.mpr (by omega)
    rw [hbase]
    exact Finset.sum_subset hsub hvan_k

/-- Auxiliary polynomial `Q` for interpolation: `n! * Σ d_j * desc_j(X+n)/j!`. -/
private noncomputable def howardQGen (n : ℕ) {K : Type*} [Field K] (d : ℕ → K) : Polynomial K :=
  Polynomial.C (n.factorial : K) * ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (d j) * (((descPochhammer K j).comp
      (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))

private theorem howardQ_degree (n : ℕ) {K : Type*} [Field K] (d : ℕ → K) :
    (howardQGen n d).natDegree ≤ n := by
  unfold howardQGen
  have hsum : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C (d j) * (((descPochhammer K j).comp
        (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))
      : Polynomial K).natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hdesc : ((descPochhammer K j).comp
        (Polynomial.X + Polynomial.C (n : K))).natDegree = j := by
      rw [Polynomial.natDegree_comp, descPochhammer_natDegree,
        Polynomial.natDegree_X_add_C]
      ring
    have hterm : (Polynomial.C (d j) * (((descPochhammer K j).comp
        (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))
        : Polynomial K).natDegree ≤ j := by
      calc (Polynomial.C (d j) * (((descPochhammer K j).comp
          (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))
          : Polynomial K).natDegree
          ≤ (((descPochhammer K j).comp
            (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C
                (((j.factorial : K))⁻¹)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
        _ ≤ ((descPochhammer K j).comp
            (Polynomial.X + Polynomial.C (n : K))).natDegree :=
            Polynomial.natDegree_mul_C_le _ _
        _ = j := hdesc
    omega
  calc (Polynomial.C (n.factorial : K) * ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (d j) * (((descPochhammer K j).comp
        (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))
      : Polynomial K).natDegree
      ≤ (∑ j ∈ Finset.range (n + 1),
        Polynomial.C (d j) * (((descPochhammer K j).comp
          (Polynomial.X + Polynomial.C (n : K))) * Polynomial.C (((j.factorial : K))⁻¹))
        : Polynomial K).natDegree := Polynomial.natDegree_C_mul_le _ _
    _ ≤ n := hsum

private theorem howardQ_eval (n k : ℕ) {K : Type*} [Field K] [CharZero K] (d : ℕ → K) :
    Polynomial.eval ((k : K) - (n : K)) (howardQGen n d)
    = (n.factorial : K) * ∑ j ∈ Finset.range (n + 1),
      (d j) * ((k.choose j : ℕ) : K) := by
  unfold howardQGen
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C]
  have hX : Polynomial.eval ((k : K) - (n : K))
      (Polynomial.X + Polynomial.C (n : K)) = (k : K) := by
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    abel
  have hdesc : Polynomial.eval ((k : K) - (n : K))
      ((descPochhammer K j).comp (Polynomial.X + Polynomial.C (n : K)))
      = (((k.choose j : ℕ)) : K) * ((j.factorial : ℕ) : K) := by
    rw [Polynomial.eval_comp, hX, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  rw [hdesc]
  have hfj : (((j.factorial : ℕ)) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private theorem howard_S_eq (r : ℕ) {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) (hr : 1 ≤ r) (har : a r ≠ 0) :
    PowerSeries.mk (fun m => if m = 0 then (0 : K) else
        (if r ≤ m then a m / ((m.factorial : ℕ) : K) else 0))
    = PowerSeries.C ((a r) / ((r.factorial : ℕ) : K)) *
      (PowerSeries.X ^ r * PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
        (a r * (((r + k).factorial : ℕ) : K)))) := by
  apply PowerSeries.ext_iff.mpr
  intro n
  rw [PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hrn : r ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hnr : r + (n - r) = n := Nat.add_sub_cancel' hrn
    have hcoeff : PowerSeries.coeff (n - r)
          (PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
            (a r * (((r + k).factorial : ℕ) : K))))
          = ((r.factorial : ℕ) : K) * a n / (a r * (((n.factorial : ℕ)) : K)) := by
      rw [PowerSeries.coeff_mk, hnr]
    rw [ite_eq_left hrn, ite_eq_right hn0, ite_eq_left hrn, hcoeff]
    have hrF : (((r.factorial : ℕ)) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnF : (((n.factorial : ℕ)) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · have hRHS : ((a r) / ((r.factorial : ℕ) : K)) *
          (if r ≤ n then PowerSeries.coeff (n - r)
            (PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
              (a r * (((r + k).factorial : ℕ) : K)))) else 0) = 0 := by
      rw [ite_eq_right hrn, mul_zero]
    have hLHS : (if n = 0 then (0 : K) else
        (if r ≤ n then a n / (((n.factorial : ℕ)) : K) else 0)) = 0 := by
      by_cases hn0 : n = 0
      · rw [ite_eq_left hn0]
      · rw [ite_eq_right hn0, ite_eq_right hrn]
    rw [hLHS, hRHS]

private theorem howard_factorial_mul_c (r j : ℕ) {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) :
    (((j.factorial : ℕ)) : K) * (if r ≤ j then a j / (((j.factorial : ℕ)) : K) else 0)
    = (if r ≤ j then a j else 0) := by
  by_cases h : r ≤ j
  · rw [ite_eq_left h, ite_eq_left h]
    have hj : ((((j.factorial : ℕ))) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private theorem howard_coeff_S (r n j : ℕ) {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) (hr : 1 ≤ r) (har : a r ≠ 0) :
    PowerSeries.coeff (n + r * j)
      ((PowerSeries.mk (fun m => if m = 0 then (0 : K)
        else (if r ≤ m then a m / (((m.factorial : ℕ)) : K) else 0))) ^ j)
    = (((a r) / (((r.factorial : ℕ)) : K)) ^ j)
      * PowerSeries.coeff n
        ((PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
          (a r * (((r + k).factorial : ℕ) : K)))) ^ j) := by
  have hCpow : (PowerSeries.C ((a r) / (((r.factorial : ℕ)) : K)) : PowerSeries K) ^ j
      = PowerSeries.C ((((a r) / (((r.factorial : ℕ)) : K)) ^ j)) := by
    rw [← map_pow]
  have hXpow : (PowerSeries.X ^ r : PowerSeries K) ^ j = PowerSeries.X ^ (r * j) := by
    rw [← pow_mul]
  have hpow : (PowerSeries.mk (fun m => if m = 0 then (0 : K)
        else (if r ≤ m then a m / (((m.factorial : ℕ)) : K) else 0))) ^ j
      = PowerSeries.C ((((a r) / (((r.factorial : ℕ)) : K)) ^ j)) *
        (PowerSeries.X ^ (r * j) *
          (PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
            (a r * (((r + k).factorial : ℕ) : K)))) ^ j) := by
    conv_lhs => rw [howard_S_eq r a hr har]
    rw [mul_pow, mul_pow, hXpow, hCpow]
  rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [ite_eq_left (Nat.le_add_left _ _)]
  have hsub : (n + r * j) - (r * j) = n := Nat.add_sub_cancel n (r * j)
  rw [hsub]

private theorem howard_Bell_eq (r n j : ℕ) {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) (hr : 1 ≤ r) (har : a r ≠ 0) :
    partialBellPolynomial (n + r * j) j (fun t => if r ≤ t then a t else 0)
    = ((((n + r * j).factorial : ℕ)) : K) / ((((j.factorial : ℕ))) : K)
      * (((((a r) / (((r.factorial : ℕ)) : K)) ^ j))
        * PowerSeries.coeff n
          ((PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
            (a r * (((r + k).factorial : ℕ) : K)))) ^ j)) := by
  have hbridge := bell_bridge (n + r * j) j
    (fun m => if r ≤ m then a m / (((m.factorial : ℕ)) : K) else 0)
  have hcoeffS := howard_coeff_S r n j a hr har
  have hfun : (fun t => (((t.factorial : ℕ)) : K) *
        (if r ≤ t then a t / (((t.factorial : ℕ)) : K) else 0))
      = (fun t => if r ≤ t then a t else 0) := by
    funext t
    exact howard_factorial_mul_c r t a
  rw [hfun] at hbridge
  rw [hcoeffS] at hbridge
  have hj : ((((j.factorial : ℕ))) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN : ((((n + r * j).factorial : ℕ)) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel : ((((n + r * j).factorial : ℕ)) : K) / ((((j.factorial : ℕ))) : K)
      * (((((j.factorial : ℕ))) : K) / ((((n + r * j).factorial : ℕ)) : K)) = 1 := by
    field_simp
  calc partialBellPolynomial (n + r * j) j (fun t => if r ≤ t then a t else 0)
      = 1 * partialBellPolynomial (n + r * j) j (fun t => if r ≤ t then a t else 0) := by
        rw [one_mul]
    _ = (((((n + r * j).factorial : ℕ)) : K) / ((((j.factorial : ℕ))) : K)
          * (((((j.factorial : ℕ))) : K) / ((((n + r * j).factorial : ℕ)) : K)))
        * partialBellPolynomial (n + r * j) j (fun t => if r ≤ t then a t else 0) := by
        rw [hcancel]
    _ = ((((n + r * j).factorial : ℕ)) : K) / ((((j.factorial : ℕ))) : K)
        * ((((((j.factorial : ℕ))) : K) / ((((n + r * j).factorial : ℕ)) : K))
          * partialBellPolynomial (n + r * j) j (fun t => if r ≤ t then a t else 0)) := by
        ring
    _ = ((((n + r * j).factorial : ℕ)) : K) / ((((j.factorial : ℕ))) : K)
        * (((((a r) / (((r.factorial : ℕ)) : K)) ^ j))
          * PowerSeries.coeff n
            ((PowerSeries.mk (fun k => ((r.factorial : ℕ) : K) * a (r + k) /
              (a r * (((r + k).factorial : ℕ) : K)))) ^ j)) := by
        congr 1
        exact hbridge.symm

private theorem howard_g_coeff_one (r : ℕ) {K : Type*} [Field K] [CharZero K]
    (a : ℕ → K) (har : a r ≠ 0) :
    PowerSeries.constantCoeff
      (PowerSeries.mk (fun k => (r.factorial : K) * a (r + k) /
        (a r * ((r + k).factorial : K)))) = 1 := by
  rw [PowerSeries.constantCoeff_mk]
  simp only [Nat.add_zero]
  have hrF : (((r.factorial : ℕ)) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private theorem natDegree_C_mul4_le {R : Type*} [Semiring R]
    (a : R) (p q r : Polynomial R) (m1 m2 m3 : ℕ)
    (hp : p.natDegree ≤ m1) (hq : q.natDegree ≤ m2) (hr : r.natDegree ≤ m3) :
    (Polynomial.C a * p * q * r).natDegree ≤ m1 + m2 + m3 := by
  calc (Polynomial.C a * p * q * r).natDegree
      ≤ (Polynomial.C a * p * q).natDegree + r.natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ (m1 + m2) + m3 := Nat.add_le_add
        (natDegree_C_mul_mul_le a p q m1 m2 hp hq) hr

/-- **Howard's formula for potential polynomials.** Let $K$ be a field of characteristic zero,
let $r \ge 1$ and $n$ be natural numbers, and let $a_0, a_1, a_2, \dots$ be a sequence in $K$
with $a_r \ne 0$. Let $g$ be the formal power series
$$g(x) = \sum_{k \ge 0} \frac{r!\, a_{r+k}}{a_r\, (r+k)!}\, x^k,$$
let $g^{-1}$ be its inverse in $K[[x]]$, and write $[x^n]\, f$ for the coefficient of $x^n$ in a
power series $f$. Let $P \in K[X]$ be a polynomial of degree at most $n$ such that
$P(m) = n!\, [x^n]\, (g^{-1})^m$ for every natural number $m \le n$. Then
$$P(X) = \sum_{i=0}^{n} (-1)^i \left(\frac{r!}{a_r}\right)^i \frac{n!\, i!}{(n+ri)!} \cdot
\frac{X(X+1)\cdots(X+i-1)}{i!} \cdot \frac{(X+n)(X+n-1)\cdots(X+i+1)}{(n-i)!} \cdot
B_{n+ri,\,i}(\tilde a),$$
where empty products equal $1$, $B_{n+ri,\,i}$ is the partial Bell polynomial, and $\tilde a$
is the sequence with $\tilde a_j = a_j$ for $j \ge r$ and $\tilde a_j = 0$ for $j < r$.

Source: G. Nemes, Journal of Integer Sequences 13 (2010).
Source URL: https://cs.uwaterloo.ca/journals/JIS/VOL13/Nemes/nemes2.tex
Generic span: lines 120-133; specialization span: lines 166-173.
File SHA256: f3556d7fdb4d3f9366c3505d2cd20564f431d71a337e9f3a4fc7c24431df2daf
Span SHA256 (generic): c3e6c35fd19388416b9e1105e7b027a70c3956f58c8d204c44e88a0936273a04
Span SHA256 (specialization): bcc9e205ea075840eda33c04ff69e3f762b50e16bdc4627ed06ac9351fd4348c
Statement IDs: jis_f8773fd39faf6ec979df6672 and jis_rank35_proof_specialization_lines_166_173
Grounded concept ID: jis_grounded_097dd40d7498e5b441a12749
Exact-rational probe: passed 75 comparisons across r=1,2,3, n=0,...,4, natural z=0,...,n+2; finite
evidence only.

Proves `Wanted` entry `howard_potentialPolynomial_eq_partialBell`.
-/
theorem howard_potentialPolynomial_eq_partialBell
  {K : Type*} [Field K] [CharZero K]
  (r n : ℕ) (hr : 1 ≤ r) (a : ℕ → K) (har : a r ≠ 0)
  (P : Polynomial K)
  (hdeg : P.natDegree ≤ n)
  (heval : ∀ m : ℕ, m ≤ n →
    P.eval (↑m : K) = (n.factorial : K) *
      PowerSeries.coeff n
        ((PowerSeries.inv (PowerSeries.mk (fun k => (r.factorial : K) * a (r + k) /
          (a r * ((r + k).factorial : K))))) ^ m)) :
  P = Finset.sum (Finset.range (n + 1)) (fun i =>
    Polynomial.C (((-1 : K) ^ i) * (((r.factorial : K) / a r) ^ i) *
      (((n.factorial : K) * (i.factorial : K)) / (((n + r * i).factorial : K)))) *
    ((ascPochhammer K i) * Polynomial.C (((i.factorial : K))⁻¹)) *
    (((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K))) *
      Polynomial.C ((((n - i).factorial : K))⁻¹)) *
    Polynomial.C (MetaMathlibExt.partialBellPolynomial (n + r * i) i
      (fun j => if r ≤ j then a j else 0))) := by
  set g : PowerSeries K := PowerSeries.mk (fun k => (r.factorial : K) * a (r + k) /
    (a r * ((r + k).factorial : K))) with hgdef
  have hg1 : PowerSeries.constantCoeff g = 1 := howard_g_coeff_one r a har
  set ghat : PowerSeries K := PowerSeries.inv g with hghatdef
  have hg0 : PowerSeries.constantCoeff g ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgg1 : ghat * g = 1 := PowerSeries.inv_mul_cancel _ hg0
  have hgg2 : g * ghat = 1 := PowerSeries.mul_inv_cancel _ hg0
  set R : Polynomial K := Finset.sum (Finset.range (n + 1)) (fun i =>
    Polynomial.C (((-1 : K) ^ i) * (((r.factorial : K) / a r) ^ i) *
      (((n.factorial : K) * (i.factorial : K)) / (((n + r * i).factorial : K)))) *
    ((ascPochhammer K i) * Polynomial.C (((i.factorial : K))⁻¹)) *
    (((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K))) *
      Polynomial.C ((((n - i).factorial : K))⁻¹)) *
    Polynomial.C (MetaMathlibExt.partialBellPolynomial (n + r * i) i
      (fun j => if r ≤ j then a j else 0))) with hRdef
  have hRdeg : R.natDegree ≤ n := by
      rw [hRdef]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hA : ((ascPochhammer K i) * Polynomial.C (((i.factorial : K))⁻¹) : Polynomial
          K).natDegree ≤ i :=
        asc_mul_C_degree i _
      have hD : ((((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K))) *
          Polynomial.C ((((n - i).factorial : K))⁻¹) : Polynomial K)).natDegree ≤ n - i := by
        calc ((((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K))) *
            Polynomial.C ((((n - i).factorial : K))⁻¹) : Polynomial K)).natDegree
            ≤ ((descPochhammer K (n - i)).comp
              (Polynomial.X + Polynomial.C (n : K))).natDegree :=
              Polynomial.natDegree_mul_C_le _ _
          _ = n - i := by
              rw [Polynomial.natDegree_comp, descPochhammer_natDegree,
                Polynomial.natDegree_X_add_C]
              ring
      have hE : (Polynomial.C (MetaMathlibExt.partialBellPolynomial (n + r * i) i
          (fun j => if r ≤ j then a j else 0)) : Polynomial K).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      have hle := natDegree_C_mul4_le
        (((-1 : K) ^ i) * (((r.factorial : K) / a r) ^ i) *
          (((n.factorial : K) * (i.factorial : K)) / (((n + r * i).factorial : K))))
        _ _ _ i (n - i) 0 hA hD hE
      have heq : i + (n - i) + 0 = n := by omega
      rw [heq] at hle
      exact hle
  have hRneg : ∀ j : ℕ, j ≤ n →
        Polynomial.eval (-(j : K)) R
        = (n.factorial : K) * PowerSeries.coeff n (g ^ j) := by
      intro j hj
      rw [hRdef, Polynomial.eval_finsetSum]
      have hmem : j ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      refine (Finset.sum_eq_single j ?hvan ?hmem0).trans ?hcompute
      · intro i hi hne
        by_cases hij : j < i
        · have hdesc0 : (((j.descFactorial i : ℕ)) : K) = 0 := by
            have hNat : j.descFactorial i = 0 :=
              Nat.descFactorial_eq_zero_iff_lt.mpr hij
            rw [hNat, Nat.cast_zero]
          have hasc0 : Polynomial.eval (-(j : K)) (ascPochhammer K i) = 0 := by
            rw [asc_at_neg, hdesc0, mul_zero]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, hasc0, mul_zero, zero_mul]
        · have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hlt : n - j < n - i := by omega
          have hNat : (n - j).descFactorial (n - i) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr hlt
          have hdesc0 : Polynomial.eval (-(j : K))
              ((descPochhammer K (n - i)).comp (Polynomial.X + Polynomial.C (n : K))) = 0 := by
            rw [desc_comp_at_neg n i j hj, hNat, Nat.cast_zero]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, hdesc0, mul_zero, zero_mul]
      · intro hcon
        exact absurd hmem hcon
      · have hascJ : Polynomial.eval (-(j : K)) (ascPochhammer K j)
            = (-1 : K) ^ j * ((j.factorial : K)) := by
          rw [asc_at_neg, Nat.descFactorial_self]
        have hdescJ : Polynomial.eval (-(j : K))
            ((descPochhammer K (n - j)).comp (Polynomial.X + Polynomial.C (n : K)))
            = (((n - j).factorial : K)) := by
          rw [desc_comp_at_neg n j j hj, Nat.descFactorial_self]
        have hjF : ((j.factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnjF : (((n - j).factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hNF : (((n + r * j).factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hnF : ((n.factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrF : ((r.factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hneg : ((-1 : K) ^ j) * ((-1 : K) ^ j) = 1 := by
          rw [← pow_add]
          exact Even.neg_one_pow ⟨j, rfl⟩
        have hneg2 : (((-1 : K) ^ j)) ^ 2 = 1 := by
          rw [pow_two]
          exact hneg
        have hneg3 : (-1 : K) ^ (j + j) = 1 :=
          Even.neg_one_pow ⟨j, rfl⟩
        simp only [Polynomial.eval_mul, Polynomial.eval_C]
        rw [hascJ, hdescJ]
        rw [hgdef]
        rw [howard_Bell_eq r n j a hr har]
        field_simp
        simp only [hneg2]
        rw [one_mul]
        have hAB : (((r.factorial : K) / a r) ^ j) * (((a r) / ((r.factorial : K))) ^ j) = 1 := by
          rw [← mul_pow, div_mul_div_comm, mul_comm (a r) ((r.factorial : K)), div_self
              (mul_ne_zero hrF har), one_pow]
        rw [hAB, one_mul]
  set u : PowerSeries K := g - 1 with hudef
  set d : ℕ → K := fun j => PowerSeries.coeff n (ghat ^ n * u ^ j) with hddef
  set Q : Polynomial K := howardQGen n d with hQdef
  have hQdeg : Q.natDegree ≤ n := by
    rw [hQdef]
    exact howardQ_degree n d
  have hQeval : ∀ k : ℕ, Polynomial.eval ((k : K) - (n : K)) Q
      = (n.factorial : K) * PowerSeries.coeff n (ghat ^ n * g ^ k) := by
    intro k
    rw [hQdef, howardQ_eval n k d, coeff_ghat_mul_g n k g ghat hg1]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  set Qt : Polynomial K := Q.comp (-Polynomial.X) with hQtdef
  have hQtdeg : Qt.natDegree ≤ n := by
    have hneg : (-Polynomial.X : Polynomial K).natDegree = 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    rw [hQtdef, Polynomial.natDegree_comp, hneg, mul_one]
    exact hQdeg
  have hpow1 : ∀ m : ℕ, m ≤ n → ghat ^ n * g ^ (n - m) = ghat ^ m := by
    intro m hm
    have hn : n = (n - m) + m := (Nat.sub_add_cancel hm).symm
    have e1 : ghat ^ n * g ^ (n - m) = ghat ^ m * ((ghat * g) ^ (n - m)) := by
      nth_rewrite 1 [hn]
      rw [pow_add, mul_pow]
      ring
    rw [e1, hgg1, one_pow, mul_one]
  have hPeq : ∀ m : ℕ, m ≤ n →
      Polynomial.eval (m : K) P = Polynomial.eval (m : K) Qt := by
    intro m hm
    have hevX : Polynomial.eval (m : K) (-Polynomial.X) = -((m : K)) := by
      rw [Polynomial.eval_neg, Polynomial.eval_X]
    have hQm : Polynomial.eval (m : K) Qt
        = (n.factorial : K) * PowerSeries.coeff n (ghat ^ m) := by
      rw [hQtdef, Polynomial.eval_comp, hevX]
      have hpt : (-((m : K))) = ((((n - m : ℕ)) : K) - (n : K)) := by
        rw [Nat.cast_sub hm]
        ring
      rw [hpt, hQeval (n - m), hpow1 m hm]
    rw [hQm]
    exact heval m hm
  have hpow2 : ∀ j : ℕ, ghat ^ n * g ^ (n + j) = g ^ j := by
    intro j
    have e2 : ghat ^ n * g ^ (n + j) = g ^ j * ((ghat * g) ^ n) := by
      rw [pow_add, mul_pow]
      ring
    rw [e2, hgg1, one_pow, mul_one]
  have hReq : ∀ j : ℕ, j ≤ n →
      Polynomial.eval (-(j : K)) R = Polynomial.eval (-(j : K)) Qt := by
    intro j hj
    have hevX : Polynomial.eval (-(j : K)) (-Polynomial.X) = ((j : K)) := by
      rw [Polynomial.eval_neg, Polynomial.eval_X, neg_neg]
    have hQj : Polynomial.eval (-(j : K)) Qt
        = (n.factorial : K) * PowerSeries.coeff n (g ^ j) := by
      rw [hQtdef, Polynomial.eval_comp, hevX]
      have hpt2 : ((j : K)) = ((((n + j : ℕ)) : K) - (n : K)) := by
        rw [Nat.cast_add]
        abel
      rw [hpt2, hQeval (n + j), hpow2 j]
    rw [hQj]
    exact hRneg j hj
  have hPQt : P = Qt :=
    eq_of_natDegree_le_of_eval_eq_range n Nat.cast Nat.cast_injective P Qt hdeg hQtdeg hPeq
  have hRQt : R = Qt :=
    eq_of_natDegree_le_of_eval_eq_range n (fun j : ℕ => -(j : K))
      (neg_injective.comp Nat.cast_injective) R Qt hRdeg hQtdeg hReq
  rw [hPQt, hRQt]

/-- **Howard's formula for the series $\sum_{k \ge 0} 2x^k/(k+2)!$.** Let $n$ be a natural
number, let
$$h(x) = \sum_{k \ge 0} \frac{2}{(k+2)!}\, x^k \in \mathbb{Q}[[x]],$$
let $h^{-1}$ be its inverse in $\mathbb{Q}[[x]]$, and write $[x^n]\, f$ for the coefficient of
$x^n$ in a power series $f$. Let $G_n \in \mathbb{Q}[X]$ be a polynomial of degree at most $n$
such that $G_n(m) = n!\, [x^n]\, (h^{-1})^m$ for every natural number $m \le n$. Then
$$G_n(X) = \sum_{i=0}^{n} (-1)^i\, 2^i\, \frac{n!\, i!}{(n+2i)!} \cdot
\frac{X(X+1)\cdots(X+i-1)}{i!} \cdot \frac{(X+n)(X+n-1)\cdots(X+i+1)}{(n-i)!} \cdot
B_{n+2i,\,i}(0, 1, 1, \dots),$$
where empty products equal $1$ and $B_{n+2i,\,i}(0, 1, 1, \dots)$ is the partial Bell
polynomial evaluated at the sequence whose first term is $0$ and whose other terms are all $1$.

Source: G. Nemes, Journal of Integer Sequences 13 (2010).
Source URL: https://cs.uwaterloo.ca/journals/JIS/VOL13/Nemes/nemes2.tex
Generic span: lines 120-133; specialization span: lines 166-173.
File SHA256: f3556d7fdb4d3f9366c3505d2cd20564f431d71a337e9f3a4fc7c24431df2daf
Span SHA256 (generic): c3e6c35fd19388416b9e1105e7b027a70c3956f58c8d204c44e88a0936273a04
Span SHA256 (specialization): bcc9e205ea075840eda33c04ff69e3f762b50e16bdc4627ed06ac9351fd4348c
Statement IDs: jis_f8773fd39faf6ec979df6672 and jis_rank35_proof_specialization_lines_166_173
Grounded concept ID: jis_grounded_097dd40d7498e5b441a12749
Exact-rational probe: passed 75 comparisons across r=1,2,3, n=0,...,4, natural z=0,...,n+2; finite
evidence only.

Proves `Wanted` entry `howard_potentialPolynomial_rTwo_eq_partialBell`.
-/
theorem howard_potentialPolynomial_rTwo_eq_partialBell
  (G : ℕ → Polynomial Rat) (n : ℕ)
  (hdeg : (G n).natDegree ≤ n)
  (heval : ∀ m : ℕ, m ≤ n →
    (G n).eval (↑m : Rat) = (n.factorial : Rat) *
      PowerSeries.coeff n
        ((PowerSeries.inv (PowerSeries.mk (fun k => (2 : Rat) /
          (((k + 2).factorial : Rat))))) ^ m)) :
  G n = Finset.sum (Finset.range (n + 1)) (fun i =>
    Polynomial.C (((-1 : Rat) ^ i) * ((2 : Rat) ^ i) *
      (((n.factorial : Rat) * (i.factorial : Rat)) / (((n + 2 * i).factorial : Rat)))) *
    ((ascPochhammer Rat i) * Polynomial.C (((i.factorial : Rat))⁻¹)) *
    (((descPochhammer Rat (n - i)).comp (Polynomial.X + Polynomial.C (n : Rat))) *
      Polynomial.C ((((n - i).factorial : Rat))⁻¹)) *
    Polynomial.C (MetaMathlibExt.partialBellPolynomial (n + 2 * i) i
      (fun j => if 2 ≤ j then (1 : Rat) else 0))) := by
  simpa only [Nat.factorial_two, Nat.cast_ofNat, div_one] using
    howard_potentialPolynomial_eq_partialBell 2 n one_le_two (fun _ => (1 : ℚ)) one_ne_zero (G n)
      hdeg (by simpa only [Nat.factorial_two, Nat.cast_ofNat, mul_one, one_mul, Nat.add_comm 2]
        using heval)

end MetaMathlibExt
