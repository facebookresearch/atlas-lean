/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.VirtualTraces
public import Mathlib.NumberTheory.Wilson
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.AddCharacter.Trace
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Adjoin.FG

public noncomputable section

/-!
# A splitting function for additive characters of finite fields

Internal helpers for `MathlibExt.AlgebraicGeometry.ZetaFunction.Rationality`.

A power series over the integers of the completed algebraic closure of the `p`-adic numbers, with
coefficients divisible by linearly growing powers of `p`, whose products of truncations along each
Frobenius orbit converge to a primitive additive character of the finite extensions of a finite
field. Its coefficients, the values of these characters and multiplicative lifts of the base field
lie in one compact ring with a `ℤ_[p]`-linear retraction onto the `p`-adic integers; the
multiplicative lifts of the extension fields take values in the `p`-adic complex numbers.
-/

section Numerator

open Finset

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

/- Numerators for the splitting series after removing the powers of the parameter and the
factorial denominators. -/
private def num (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => num p n + n.descFactorial (p - 1) * num p (n - (p - 1))
termination_by n => n

variable {p : ℕ} [hp : Fact p.Prime]

private lemma boundary {m : ℕ} (hm : p ∣ m) :
    p ∣ (m + (p - 1)).descFactorial (p - 1) + 1 := by
  have he : ((m + (p - 1)).descFactorial (p - 1) : ZMod p) =
      ((p - 1).factorial : ZMod p) := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Nat.add_sub_assoc (Finset.mem_range.mp hi).le, Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr hm, zero_add]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, he, ZMod.wilsons_lemma,
    neg_add_cancel]

omit hp in
private lemma interior {m j : ℕ} (hm : p ∣ m) (hj : j < p - 1) :
    p ∣ (m + j).descFactorial (p - 1) := by
  rw [Nat.descFactorial_eq_prod_range]
  exact (show p ∣ m + j - j by simpa using hm).trans
    (Finset.dvd_prod_of_mem (fun i => m + j - i) (Finset.mem_range.mpr hj))

omit hp in
private lemma flat {k m : ℕ} (hm : p ∣ m) (hprev : ∀ n, m - p ≤ n → p ^ k ∣ num p n)
    {j : ℕ} (hj : j < p) :
    (num p (m + j) : ZMod (p ^ (k + 1))) = num p m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : p ^ (k + 1) ∣ (m + j).descFactorial (p - 1) * num p (m + j - (p - 1)) := by
      rw [pow_succ']
      exact mul_dvd_mul (interior hm (by omega)) (hprev _ (by omega))
    rw [← Nat.add_assoc, num, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero]
    exact ih (by omega)

private lemma next_block {k m : ℕ} (hm : p ∣ m)
    (hprev : ∀ n, m - p ≤ n → p ^ k ∣ num p n) : p ^ (k + 1) ∣ num p (m + p) := by
  have hp' := hp.out.pos
  have hd : p ^ (k + 1) ∣ ((m + (p - 1)).descFactorial (p - 1) + 1) * num p m := by
    rw [pow_succ']
    exact mul_dvd_mul (boundary hm) (hprev _ (by omega))
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  rw [show m + p = m + (p - 1) + 1 by omega, num, Nat.add_sub_cancel, Nat.cast_add,
    flat hm hprev (by omega), Nat.cast_mul]
  rw [add_mul, one_mul, Nat.cast_add, Nat.cast_mul] at hd
  exact (add_comm _ _).trans hd

private lemma num_dvd_aux (k : ℕ) : ∀ n, 2 * p * k ≤ n → p ^ k ∣ num p n := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro n hn
    have hp' := hp.out.pos
    let m := p * (n / p)
    have he : m + n % p = n := Nat.div_add_mod _ _
    have hr := Nat.mod_lt n hp'
    rw [Nat.mul_succ, two_mul] at hn
    have hmp : p ≤ m := by omega
    have hm : p ∣ m := dvd_mul_right ..
    have hk : 2 * p * k + 2 * p ≤ m := by
      have hd : p ∣ 2 * p * k + 2 * p := by
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _)
      exact le_trans (Nat.mul_div_cancel' hd).symm.le (Nat.mul_le_mul_left p
        (Nat.div_le_div_right (by rw [two_mul]; exact hn)))
    have h0 : p ^ (k + 1) ∣ num p m := by
      have hb := next_block (k := k) (m := m - p) (Nat.dvd_sub hm (dvd_refl p))
        (fun i hi => ih i (by omega))
      rwa [Nat.sub_add_cancel hmp] at hb
    rw [← ZMod.natCast_eq_zero_iff] at h0 ⊢
    exact (congrArg (fun a => (num p a : ZMod (p ^ (k + 1)))) he.symm).trans
      ((flat (k := k) hm (fun i hi => ih i (by omega)) hr).trans h0)

/- The numerator gains at least one power of `p` for every `2p` degrees. -/
private theorem num_dvd (n : ℕ) : p ^ (n / (2 * p)) ∣ num p n :=
  num_dvd_aux _ n (Nat.mul_div_le _ _)

/- The first gain already occurs in degree `p`. -/
private theorem num_dvd_prime {n : ℕ} (hn : p ≤ n) : p ∣ num p n := by
  by_cases h : 2 * p ≤ n
  · simpa using num_dvd_aux (p := p) 1 n (by simpa using h)
  have h0 := next_block (k := 0) (m := 0) (dvd_zero p) (by simp)
  rw [Nat.zero_add p, ← ZMod.natCast_eq_zero_iff] at h0
  have he := flat (m := p) (k := 0) (j := n - p) (dvd_refl p) (by simp) (by omega)
  rw [Nat.add_sub_of_le hn] at he
  have he' := he.trans h0
  simpa [ZMod.natCast_eq_zero_iff] using he'

variable {R : Type*} [CommRing R] [Algebra ℤ_[p] R] {π : R} (hπ : π ^ (p - 1) = -(p : R))

private lemma unit_nat {k : ℕ} (hk : p.Coprime k) : IsUnit (k : R) := by
  have hu : IsUnit (k : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact hk
  simpa using hu.map (algebraMap ℤ_[p] R)

include hπ in
private lemma factorial_dvd_pred (n : ℕ) (hn : n ≠ 0) : (n.factorial : R) ∣ π ^ (n - 1) := by
  obtain ⟨k, hk⟩ := pow_multiplicity_dvd p n.factorial
  have hcop : p.Coprime k := by
    rw [hp.out.coprime_iff_not_dvd]
    intro h
    apply pow_succ_multiplicity_not_dvd (p := p) (Nat.factorial_ne_zero n)
    rw [pow_succ]
    exact (mul_dvd_mul_left _ h).trans (dvd_of_eq hk.symm)
  have hd : (p : R) ∣ π ^ (p - 1) := by rw [hπ]; simp
  have hle : (p - 1) * multiplicity p n.factorial ≤ n - 1 :=
    Nat.le_sub_one_of_lt (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn)
  have he : (n.factorial : R) ∣ (p : R) ^ multiplicity p n.factorial := by
    calc
      (n.factorial : R) = (p : R) ^ multiplicity p n.factorial * (k : R) := by
        simpa only [Nat.cast_pow, Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hk
      _ ∣ (p : R) ^ multiplicity p n.factorial := by
        simpa only [mul_one] using mul_dvd_mul_left ((p : R) ^ multiplicity p n.factorial)
          ((unit_nat (R := R) hcop).dvd : (k : R) ∣ 1)
  refine he.trans ((pow_dvd_pow_of_dvd hd _).trans ?_)
  rw [← pow_mul]
  exact pow_dvd_pow _ hle

include hπ in
private lemma factorial_dvd (n : ℕ) : (n.factorial : R) ∣ π ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  exact (factorial_dvd_pred hπ n hn).trans (pow_dvd_pow _ (Nat.sub_le _ _))

/- Divided powers of a root of `X^(p-1) + p`. They lie in the coefficient ring itself. -/
private def divided (hπ : π ^ (p - 1) = -(p : R)) (n : ℕ) : R := (factorial_dvd hπ n).choose

private lemma factorial_divided (n : ℕ) : (n.factorial : R) * divided hπ n = π ^ n :=
  (factorial_dvd hπ n).choose_spec.symm

/- The coefficients of the splitting series. -/
private def theta (hπ : π ^ (p - 1) = -(p : R)) (n : ℕ) : R := (num p n : R) * divided hπ n

private theorem theta_dvd (n : ℕ) : (p : R) ^ (n / (2 * p)) ∣ theta hπ n := by
  refine dvd_mul_of_dvd_left ?_ _
  simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α := R) (num_dvd (p := p) n))

variable [IsDomain R] [CharZero R]

private lemma divided_dvd {n : ℕ} (hn : n ≠ 0) : π ∣ divided hπ n := by
  obtain ⟨a, ha⟩ := factorial_dvd_pred hπ n hn
  refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) :
    (n.factorial : R) ≠ 0) ?_⟩
  rw [factorial_divided, mul_left_comm, ← ha, ← pow_succ', Nat.sub_add_cancel (by omega)]

/- After the linear term all coefficients are divisible by the square of the parameter. -/
private theorem theta_dvd_sq {n : ℕ} (hn : 2 ≤ n) : π ^ 2 ∣ theta hπ n := by
  by_cases h : p ≤ n
  · have h₁ : π ∣ (num p n : R) := by
      have hd := Nat.cast_dvd_cast (α := R) (num_dvd_prime h)
      have hp' := hp.out.two_le
      refine dvd_trans ?_ hd
      rw [← dvd_neg, ← hπ]
      exact dvd_pow_self _ (by omega)
    rw [pow_two]
    exact mul_dvd_mul h₁ (divided_dvd hπ (by omega))
  · have hu := unit_nat (R := R) (hp.out.coprime_factorial_of_lt (not_le.mp h))
    refine dvd_mul_of_dvd_right ?_ _
    rw [← hu.dvd_mul_left, factorial_divided]
    exact pow_dvd_pow _ hn

omit [IsDomain R] [CharZero R] in
@[simp] private lemma divided_zero : divided hπ 0 = 1 := by
  simpa using factorial_divided hπ 0

omit [IsDomain R] [CharZero R] in
@[simp] private lemma theta_zero : theta hπ 0 = 1 := by simp [theta, num]

omit [IsDomain R] [CharZero R] in
@[simp] private lemma theta_one : theta hπ 1 = π := by
  have hd : divided hπ 1 = π := by simpa using factorial_divided hπ 1
  have h₁ : 0 < p - 1 := by have := hp.out.two_le; omega
  simp [theta, num, Nat.descFactorial_eq_zero_iff_lt.mpr h₁, hd]

private lemma divided_succ (n : ℕ) : divided hπ (n + 1) * (n + 1 : R) = π * divided hπ n := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : R) ≠ 0)
  rw [mul_left_comm _ π, factorial_divided, ← pow_succ', ← factorial_divided hπ (n + 1),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma divided_desc {n : ℕ} (hn : p - 1 ≤ n) :
    (n.descFactorial (p - 1) : R) * divided hπ n = -(p : R) * divided hπ (n - (p - 1)) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - (p - 1))) :
    ((n - (p - 1)).factorial : R) ≠ 0)
  rw [← mul_assoc, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hn, factorial_divided,
    mul_left_comm, factorial_divided, ← hπ, ← pow_add, Nat.add_sub_of_le hn]

open PowerSeries

/- The formal splitting series. -/
private def series (hπ : π ^ (p - 1) = -(p : R)) : PowerSeries R := mk (theta hπ)

/- The auxiliary series with coefficient `(p * π)^n / n!`. -/
private def aux (hπ : π ^ (p - 1) = -(p : R)) : PowerSeries R :=
  mk (fun n => (p : R) ^ n * divided hπ n)

private lemma derivative_series : derivative (series hπ) =
    C π * series hπ - C ((p : R) * π) * (series hπ * X ^ (p - 1)) := by
  ext n
  rw [coeff_derivative, map_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
  simp only [series, coeff_mk, theta, mul_assoc, divided_succ]
  rw [num, Nat.cast_add, Nat.cast_mul]
  split_ifs with hn
  · have h := divided_desc hπ hn
    linear_combination π * (num p (n - (p - 1)) : R) * h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hn), Nat.cast_zero]
    ring

private lemma derivative_aux : derivative (aux hπ) = C ((p : R) * π) * aux hπ := by
  ext n
  rw [coeff_derivative, coeff_C_mul]
  simp only [aux, coeff_mk, mul_assoc, divided_succ, pow_succ]
  ring

private lemma aux_unique (F : PowerSeries R) (h0 : constantCoeff F = 1)
    (h : derivative F = C ((p : R) * π) * F) : F = aux hπ := by
  ext n
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff, h0, aux]
  | succ n ih =>
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : R) ≠ 0)
    rw [Nat.cast_add, Nat.cast_one, ← coeff_derivative, ← coeff_derivative, h, derivative_aux,
      coeff_C_mul, coeff_C_mul, ih]

/- The `p`-th power of the splitting function is a quotient of two convergent exponentials,
where the second argument is the `p`-th power of the first. -/
private theorem series_pow_mul_aux :
    series hπ ^ p * expand p hp.out.ne_zero (aux hπ) = aux hπ := by
  apply aux_unique
  · simp [series, aux]
  have hd : derivative (expand p hp.out.ne_zero (aux hπ)) =
      C ((p : R) * π) * expand p hp.out.ne_zero (aux hπ) * ((p : PowerSeries R) * X ^ (p - 1)) := by
    rw [expand_apply, derivative_subst (HasSubst.X_pow hp.out.ne_zero), derivative_aux,
      ← expand_apply p hp.out.ne_zero, map_mul, expand_C, derivative_pow, derivative_X, mul_one,
      ← expand_apply p hp.out.ne_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hd, derivative_pow, derivative_series,
    map_mul, map_natCast]
  have he : series hπ ^ (p - 1) * series hπ = series hπ ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
  linear_combination ((p : PowerSeries R) * C π * expand p hp.out.ne_zero (aux hπ) *
    (1 - p * X ^ (p - 1))) * he

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Numerator

section Evaluation

open Filter Topology PowerSeries

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

variable {R B : Type*} [CommRing R] [NormedField B] [CompleteSpace B] (φ : R →+* B)

/- The absolute convergence and value of a series at a point in an extension ring. -/
private def Sums (f : PowerSeries R) (x b : B) : Prop :=
  Summable (fun n => ‖φ (coeff n f) * x ^ n‖) ∧ HasSum (fun n => φ (coeff n f) * x ^ n) b

namespace Sums

variable {φ} {f g : PowerSeries R} {x a b : B}

omit [CompleteSpace B] in
private lemma unique (h : Sums φ f x a) (h' : Sums φ f x b) : a = b := h.2.unique h'.2

private lemma mul (h : Sums φ f x a) (h' : Sums φ g x b) : Sums φ (f * g) x (a * b) := by
  let u := fun n => φ (coeff n f) * x ^ n
  let v := fun n => φ (coeff n g) * x ^ n
  have he : (fun n => φ (coeff n (f * g)) * x ^ n) =
      fun n => ∑ k ∈ Finset.antidiagonal n, u k.1 * v k.2 := by
    funext n
    rw [coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, ← Finset.mem_antidiagonal.mp hk, pow_add]
    unfold u v
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1
  rw [h.2.tsum_eq, h'.2.tsum_eq] at ht
  unfold Sums
  simp_rw [congrFun he]
  exact ⟨hs, ht.symm ▸ hs.of_norm.hasSum⟩

omit [CompleteSpace B] in
private lemma one (φ : R →+* B) (x : B) : Sums φ 1 x 1 := by
  have he : (fun n => φ (coeff n 1) * x ^ n) = fun n : ℕ => if n = 0 then (1 : B) else 0 := by
    funext n
    by_cases h : n = 0 <;> simp [coeff_one, h]
  unfold Sums
  simp_rw [congrFun he]
  constructor
  · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  · simpa using hasSum_ite_eq (0 : ℕ) (1 : B)

private lemma pow (h : Sums φ f x a) (n : ℕ) : Sums φ (f ^ n) x (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one φ x
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

omit [CompleteSpace B] in
private lemma expand {p : ℕ} (hp : p ≠ 0) (h : Sums φ f (x ^ p) a) :
    Sums φ (PowerSeries.expand p hp f) x a := by
  let i : ℕ → ℕ := (p * ·)
  have hi : Function.Injective i := fun _ _ h => mul_left_cancel₀ hp h
  let u := fun n => φ (coeff n (PowerSeries.expand p hp f)) * x ^ n
  have hv : ∀ n ∉ Set.range i, u n = 0 := by
    intro n hn
    have hn' : ¬p ∣ n := fun ⟨a, ha⟩ => hn ⟨a, ha.symm⟩
    simp [u, coeff_expand_of_not_dvd _ _ _ hn']
  constructor
  · refine (hi.summable_iff (f := fun n => ‖u n‖) (fun n hn => by rw [hv n hn, norm_zero])).mp ?_
    simpa only [Function.comp_def, i, u, coeff_expand_mul, pow_mul] using h.1
  · refine (hi.hasSum_iff hv).mp ?_
    simpa only [Function.comp_def, i, u, coeff_expand_mul, pow_mul] using h.2

end Sums

private lemma geometric_div {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {T : ℕ} (hT : 0 < T) :
    Summable (fun n : ℕ => r ^ (n / T)) := by
  have : NeZero T := ⟨hT.ne'⟩
  have hs := (summable_geometric_of_lt_one hr hr').mul_of_nonneg
    (hasSum_fintype (fun _ : Fin T => (1 : ℝ))).summable (fun i => pow_nonneg hr i)
    (fun _ => zero_le_one)
  simpa [Function.comp_def, Nat.divModEquiv] using hs.comp_injective (Nat.divModEquiv T).injective

variable {p : ℕ} [hp : Fact p.Prime] [Algebra ℤ_[p] R] {π : R} (hπ : π ^ (p - 1) = -(p : R))
  (hφ : ∀ a, ‖φ a‖ ≤ 1) (hn : ‖(p : B)‖ < 1)

include hφ in
omit [CompleteSpace B] in
private lemma term_le {a z : R} {x : B} (hx : ‖x‖ ≤ 1) (n : ℕ) (hd : z ∣ a) :
    ‖φ a * x ^ n‖ ≤ ‖φ z‖ := by
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, mul_assoc, norm_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hx)).trans (hφ _))

include hn hφ in
omit hp [Algebra ℤ_[p] R] in
private lemma sums_of_dvd (f : PowerSeries R) {T : ℕ} (hT : 0 < T)
    (h : ∀ n, (p : R) ^ (n / T) ∣ coeff n f) {x : B} (hx : ‖x‖ ≤ 1) :
    Sums φ f x (∑' n, φ (coeff n f) * x ^ n) := by
  have hs : Summable fun n => ‖φ (coeff n f) * x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun n => ?_)
      (geometric_div (norm_nonneg _) hn hT)
    simpa only [map_pow, map_natCast, norm_pow] using term_le φ hφ hx n (h n)
  exact ⟨hs, hs.of_norm.hasSum⟩

/- The value of the splitting series at `x`. -/
private def value (hπ : π ^ (p - 1) = -(p : R)) (x : B) : B := ∑' n, φ (theta hπ n) * x ^ n

/- The auxiliary exponential on the closed unit ball. -/
private def auxValue (hπ : π ^ (p - 1) = -(p : R)) (x : B) : B :=
  ∑' n, φ (coeff n (aux hπ)) * x ^ n

include hn hφ in
private lemma sums_series {x : B} (hx : ‖x‖ ≤ 1) : Sums φ (series hπ) x (value φ hπ x) := by
  have ht : 0 < 2 * p := Nat.mul_pos (by decide) hp.out.pos
  simpa only [series, coeff_mk, value] using
    sums_of_dvd φ hφ hn (series hπ) ht (fun n => by rw [series, coeff_mk]; exact theta_dvd hπ n) hx

include hn hφ in
private lemma sums_aux {x : B} (hx : ‖x‖ ≤ 1) : Sums φ (aux hπ) x (auxValue φ hπ x) := by
  refine sums_of_dvd φ hφ hn (aux hπ) (T := 1) (by decide) (fun n => ?_) hx
  rw [aux, coeff_mk, Nat.div_one]
  exact dvd_mul_right _ _

variable [IsDomain R] [CharZero R]

include hn hφ in
private lemma value_pow {x : B} (hx : ‖x‖ ≤ 1) :
    value φ hπ x ^ p * auxValue φ hπ (x ^ p) = auxValue φ hπ x := by
  have hx' : ‖x ^ p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h := ((sums_series φ hπ hφ hn hx).pow p).mul
    ((sums_aux φ hπ hφ hn hx').expand hp.out.ne_zero)
  rw [series_pow_mul_aux] at h
  exact h.unique (sums_aux φ hπ hφ hn hx)

variable [IsUltrametricDist B]

include hn hφ in
omit [IsDomain R] [CharZero R] in
private lemma auxValue_ne_zero {x : B} (hx : ‖x‖ ≤ 1) : auxValue φ hπ x ≠ 0 := by
  have h := (sums_aux φ hπ hφ hn hx).2
  have he := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq, aux, coeff_mk, divided_zero, pow_zero, one_mul, map_one, pow_zero, mul_one] at he
  have hl : ‖auxValue φ hπ x - 1‖ ≤ ‖(p : B)‖ := by
    rw [he, add_sub_cancel_left]
    apply IsUltrametricDist.norm_tsum_le_of_forall_le
    intro n
    rw [coeff_mk]
    simpa only [map_natCast] using term_le φ hφ hx (n + 1)
      (dvd_mul_of_dvd_left (dvd_pow_self (p : R) (Nat.succ_ne_zero n)) (divided hπ (n + 1)))
  intro h0
  simp only [h0, zero_sub, norm_neg, norm_one] at hl
  exact hn.not_ge hl

include hn hφ in
private lemma value_linear {x : B} (hx : ‖x‖ ≤ 1) :
    ‖value φ hπ x - (1 + φ π * x)‖ ≤ ‖φ π‖ ^ 2 := by
  have h := (sums_series φ hπ hφ hn hx).2
  have he := h.summable.sum_add_tsum_nat_add 2
  rw [h.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one, series, coeff_mk, coeff_mk,
    theta_zero, theta_one, map_one, pow_zero, mul_one, pow_one] at he
  rw [← he, add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro n
  rw [coeff_mk]
  simpa only [map_pow, norm_pow] using term_le φ hφ hx (n + 2) (theta_dvd_sq hπ (n := n + 2)
    (by omega))

/- A complete orbit of power maps gives a `p`-th root of unity. -/
private def orbitValue (hπ : π ^ (p - 1) = -(p : R)) (m : ℕ) (x : B) : B :=
  ∏ j ∈ Finset.range m, value φ hπ (x ^ (p ^ j))

include hn hφ in
omit [IsUltrametricDist B] in
private lemma orbitValue_pow_aux (m : ℕ) {x : B} (hx : ‖x‖ ≤ 1) :
    orbitValue φ hπ m x ^ p * auxValue φ hπ (x ^ (p ^ m)) = auxValue φ hπ x := by
  induction m with
  | zero => simp [orbitValue]
  | succ m ih =>
    have hx' : ‖x ^ (p ^ m)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    rw [orbitValue, Finset.prod_range_succ, mul_pow, mul_assoc, pow_succ, pow_mul,
      value_pow φ hπ hφ hn hx']
    exact ih

include hn hφ in
private lemma orbitValue_pow (m : ℕ) {x : B} (hx : ‖x‖ ≤ 1) (hm : x ^ (p ^ m) = x) :
    orbitValue φ hπ m x ^ p = 1 := by
  have he := orbitValue_pow_aux φ hπ hφ hn m hx
  rw [hm] at he
  exact mul_right_cancel₀ (auxValue_ne_zero φ hπ hφ hn hx) (he.trans (one_mul _).symm)

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Evaluation

section Orbit

open Filter Topology

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

variable {B : Type*} [NormedField B] [IsUltrametricDist B]

private def First (z u x : B) := ‖u‖ ≤ 1 ∧ ‖x - (1 + z * u)‖ < ‖z‖

namespace First

variable {z u v x y : B}

private lemma same (hu : First z u x) (hv : First z v x) : ‖u - v‖ < 1 := by
  have he : z * (u - v) = (x - (1 + z * v)) + -(x - (1 + z * u)) := by ring
  have hl : ‖z‖ * ‖u - v‖ < ‖z‖ * 1 := by
    rw [← norm_mul, he, mul_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hv.2 ?_)
    rw [norm_neg]; exact hu.2
  exact lt_of_mul_lt_mul_left hl (norm_nonneg _)

private lemma bound (hz : ‖z‖ < 1) (hu : ‖u‖ ≤ 1) : ‖1 + z * u‖ ≤ 1 := by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans hz.le

private lemma mul (hz : ‖z‖ < 1) (hu : First z u x) (hv : First z v y) :
    First z (u + v) (x * y) := by
  have hy : ‖y‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (y - (1 + z * v)) (1 + z * v)
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hv.2.trans hz).le (bound hz hv.1))
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu.1 hv.1), ?_⟩
  have he : x * y - (1 + z * (u + v)) = (x - (1 + z * u)) * y +
      ((1 + z * u) * (y - (1 + z * v)) + z * u * (z * v)) := by ring
  rw [he]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hu.2
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bound hz hu.1)).trans_lt hv.2
  rw [norm_mul, norm_mul, norm_mul]
  have hp : 0 < ‖z‖ := (norm_nonneg _).trans_lt hu.2
  exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hu.1)
    (mul_le_of_le_one_right (norm_nonneg _) hv.1) (by positivity) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hp hz)

omit [IsUltrametricDist B] in
private lemma one (hz : 0 < ‖z‖) : First z 0 1 := by simp [First, hz]

private lemma prod (hz : ‖z‖ < 1) (hz' : 0 < ‖z‖) (s : Finset ℕ) (a b : ℕ → B)
    (h : ∀ i, First z (a i) (b i)) : First z (∑ i ∈ s, a i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one hz'
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul hz (h i) ih

end First

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [Algebra ℤ_[p] R] [CompleteSpace B] [CharZero B] (φ : R →+* B) {π : R}
  (hπ : π ^ (p - 1) = -(p : R)) (hφ : ∀ a, ‖φ a‖ ≤ 1) (hn : ‖(p : B)‖ < 1)

omit [CompleteSpace B] [IsUltrametricDist B] [Algebra ℤ_[p] R] [IsDomain R] [CharZero R] in
include hπ hn in
private lemma parameter_norm : 0 < ‖φ π‖ ∧ ‖φ π‖ < 1 := by
  have he : ‖φ π‖ ^ (p - 1) = ‖(p : B)‖ := by
    rw [← norm_pow, ← map_pow, hπ, map_neg, norm_neg, map_natCast]
  constructor
  · have h := hp.out.two_le
    by_contra! hz
    rw [le_antisymm hz (norm_nonneg _), zero_pow (by omega : p - 1 ≠ 0)] at he
    exact (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : B) ≠ 0)).ne he
  · exact lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one (by rw [he, one_pow]; exact hn)

include hφ hn in
private lemma first_value {x : B} (hx : ‖x‖ ≤ 1) : First (φ π) x (value φ hπ x) := by
  obtain ⟨hz, hz'⟩ := parameter_norm φ hπ hn
  exact ⟨hx, (value_linear φ hπ hφ hn hx).trans_lt (by
    rw [pow_two]; exact mul_lt_of_lt_one_right hz hz')⟩

include hφ hn in
/- The value at `1` is a primitive `p`-th root of unity. -/
private theorem primitive_value_one : IsPrimitiveRoot (value φ hπ 1) p := by
  have he := orbitValue_pow φ hπ hφ hn 1 (x := 1) (by simp) (by simp)
  simp only [orbitValue, Finset.prod_range_one, one_pow] at he
  rw [IsPrimitiveRoot.iff_orderOf]
  rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_iff_pow_eq_one.mpr he) with h | h
  · have hf := first_value φ hπ hφ hn (x := 1) (by simp)
    rw [orderOf_eq_one_iff.mp h] at hf
    have ht := hf.same (First.one (parameter_norm φ hπ hn).1)
    simp at ht
  · exact h

include hφ hn in
private lemma orbit_exponent (m : ℕ) {x : B} (hx : ‖x‖ ≤ 1) (hm : x ^ (p ^ m) = x) :
    ∃ k : ℕ, value φ hπ 1 ^ k = orbitValue φ hπ m x ∧
      ‖(∑ j ∈ Finset.range m, x ^ (p ^ j)) - (k : B)‖ < 1 := by
  obtain ⟨k, _, hk⟩ := (primitive_value_one φ hπ hφ hn).eq_pow_of_pow_eq_one
    (orbitValue_pow φ hπ hφ hn m hx hm)
  obtain ⟨hz, hz'⟩ := parameter_norm φ hπ hn
  have h₁ := First.prod hz' hz (Finset.range m) (fun j => x ^ (p ^ j))
    (fun j => value φ hπ (x ^ (p ^ j))) (fun j => first_value φ hπ hφ hn (by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx))
  have h₂ := First.prod hz' hz (Finset.range k) (fun _ => 1) (fun _ => value φ hπ 1)
    (fun _ => first_value φ hπ hφ hn (by simp))
  rw [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hk] at h₂
  exact ⟨k, hk, h₁.same h₂⟩

include hφ hn in
/- If `x` reduces to `y` and its orbit closes after `[E : 𝔽_p]` steps, the orbit product at
`x` is the power of the distinguished root of unity prescribed by the trace of `y`. -/
private theorem orbit_eq_trace {A k E : Type*} [CommRing A] [Field k] [Field E] [Finite E]
    [Algebra (ZMod p) E] (τ : A →+* B) (ρ : A →+* k) (e : E →+* k)
    (hs : ∀ b, ‖τ b‖ < 1 → ρ b = 0) {x : A} {y : E} (hxy : ρ x = e y)
    (hx : ‖τ x‖ ≤ 1) (hm : τ x ^ (p ^ Module.finrank (ZMod p) E) = τ x) :
    orbitValue φ hπ (Module.finrank (ZMod p) E) (τ x) =
      value φ hπ 1 ^ (Algebra.trace (ZMod p) E y).val := by
  obtain ⟨r, hr, h⟩ := orbit_exponent φ hπ hφ hn _ hx hm
  have hd := hs ((∑ j ∈ Finset.range (Module.finrank (ZMod p) E), x ^ (p ^ j)) - (r : A))
    (by simpa only [map_sub, map_sum, map_pow, map_natCast] using h)
  simp only [map_sub, map_sum, map_pow, map_natCast, hxy, sub_eq_zero] at hd
  have he : Algebra.trace (ZMod p) E y = (r : ZMod p) := by
    apply (algebraMap (ZMod p) E).injective
    apply e.injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, ZMod.card,
      map_sum, map_natCast, map_natCast]
    simpa only [map_pow] using hd
  rw [he, ZMod.val_natCast, ← hr]
  have ho := (primitive_value_one φ hπ hφ hn).eq_orderOf
  exact (pow_mod_orderOf (value φ hπ 1) r).symm.trans (by rw [← ho])

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Orbit

section Blocks

open Filter Topology PowerSeries

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

variable {p : ℕ} {R B : Type*} [CommRing R] [NormedField B]

private def Slope (p T : ℕ) (F : PowerSeries R) := ∀ n, (p : R) ^ (n / T) ∣ coeff n F

private lemma add_bound {s t : ℕ} (hs : 0 < s) (ht : 0 < t) (a b : ℕ) :
    (a + b) / (s + t) ≤ a / s + b / t := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), mul_add]
  exact Nat.add_lt_add ((Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_of_le (Nat.le_add_right _ _)))
    ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_of_le (Nat.le_add_left _ _)))

private lemma Slope.mul {s t : ℕ} {F G : PowerSeries R} (h : Slope p s F) (h' : Slope p t G)
    (hs : 0 < s) (ht : 0 < t) : Slope p (s + t) (F * G) := by
  intro n
  rw [coeff_mul]
  refine Finset.dvd_sum fun k hk => ?_
  rw [← Finset.mem_antidiagonal.mp hk]
  refine (pow_dvd_pow _ (add_bound hs ht k.1 k.2)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (h _) (h' _)

private lemma Slope.expand {s t : ℕ} {F : PowerSeries R} (h : Slope p s F) (ht : t ≠ 0) :
    Slope p (t * s) (PowerSeries.expand t ht F) := by
  intro n
  rw [coeff_expand, ← Nat.div_div_eq_div_mul]
  split_ifs
  · exact h _
  · exact dvd_zero _

variable [hp : Fact p.Prime] [Algebra ℤ_[p] R] {π : R} (hπ : π ^ (p - 1) = -(p : R))

/- One block of `f` consecutive factors, with `a` the lift of a ground-field scalar. -/
private def block (f : ℕ) (a : R) : PowerSeries R :=
  ∏ i ∈ Finset.range f,
    expand (p ^ i) (pow_ne_zero _ hp.out.ne_zero) (rescale (a ^ (p ^ i)) (series hπ))

/- All ground-field scalars admit the same slope for a fixed block length. -/
private theorem block_dvd (f : ℕ) : ∃ T : ℕ, 0 < T ∧ ∀ a : R, ∀ n,
    (p : R) ^ (n / T) ∣ coeff n (block hπ f a) := by
  induction f with
  | zero =>
    refine ⟨1, Nat.one_pos, fun a n => ?_⟩
    rw [block, Finset.range_zero, Finset.prod_empty, coeff_one]
    split_ifs with h
    · simp [h]
    · exact dvd_zero _
  | succ f ih =>
    obtain ⟨T, hT, h⟩ := ih
    have he : 0 < p ^ f * (2 * p) := Nat.mul_pos (Nat.pow_pos hp.out.pos)
      (Nat.mul_pos (by decide) hp.out.pos)
    refine ⟨T + p ^ f * (2 * p), Nat.add_pos_left hT _, fun a => ?_⟩
    have h₁ : Slope p T (block hπ f a) := h a
    have h₂ : Slope p (2 * p) (rescale (a ^ (p ^ f)) (series hπ)) := by
      intro n
      rw [coeff_rescale, series, coeff_mk]
      exact dvd_mul_of_dvd_right (theta_dvd hπ n) _
    rw [block, Finset.prod_range_succ]
    exact h₁.mul (h₂.expand (pow_ne_zero _ hp.out.ne_zero)) hT he

variable (φ : R →+* B)

omit hp [Algebra ℤ_[p] R] in
private lemma sums_rescale {F : PowerSeries R} {a : R} {x y : B} (h : Sums φ F (φ a * x) y) :
    Sums φ (rescale a F) x y := by
  have he : (fun n => φ (coeff n (rescale a F)) * x ^ n) =
      fun n => φ (coeff n F) * (φ a * x) ^ n := by
    funext n
    rw [coeff_rescale, map_mul, map_pow, mul_pow]
    ring
  unfold Sums
  simp_rw [congrFun he]
  exact h

variable [CompleteSpace B] (hφ : ∀ a, ‖φ a‖ ≤ 1) (hn : ‖(p : B)‖ < 1)

include hφ hn in
private lemma sums_block (f : ℕ) (a : R) {x : B} (hx : ‖x‖ ≤ 1) :
    Sums φ (block hπ f a) x (orbitValue φ hπ f (φ a * x)) := by
  induction f with
  | zero => simp only [block, orbitValue, Finset.range_zero, Finset.prod_empty]; exact Sums.one φ x
  | succ f ih =>
    rw [block, orbitValue, Finset.prod_range_succ, Finset.prod_range_succ]
    refine ih.mul ?_
    rw [mul_pow, ← map_pow]
    refine Sums.expand _ (sums_rescale φ (sums_series φ hπ hφ hn ?_))
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (hφ _)

omit [CompleteSpace B] in
private lemma group_orbits (m f : ℕ) {a x : B} (ha : a ^ (p ^ f) = a) :
    (∏ t : Fin m, orbitValue φ hπ f (a * x ^ ((p ^ f) ^ t.val))) =
      orbitValue φ hπ (f * m) (a * x) := by
  have hpow (t : ℕ) : a ^ (p ^ (f * t)) = a := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ha]
  rw [← Finset.prod_range (fun t => orbitValue φ hπ f (a * x ^ ((p ^ f) ^ t)))]
  induction m with
  | zero => simp [orbitValue]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.mul_succ]
    unfold orbitValue
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul (a * x), mul_pow a x, hpow, ← pow_mul p]

include hφ hn in
/- The product of the partial sums of the block series along a `p^f`-power orbit tends to
the product of the splitting function along the full `p`-power orbit. -/
private theorem block_limit (m f : ℕ) (a : R) (ha : φ a ^ (p ^ f) = φ a) {x : B} (hx : ‖x‖ ≤ 1) :
    Tendsto (fun n => ∏ t : Fin m, ∑ k : Fin n,
      φ (coeff k.val (block hπ f a)) * (x ^ ((p ^ f) ^ t.val)) ^ k.val)
      atTop (𝓝 (orbitValue φ hπ (f * m) (φ a * x))) := by
  rw [← group_orbits hπ φ m f ha]
  refine tendsto_finsetProd _ fun t _ => ?_
  have hl := (sums_block hπ φ hφ hn f a (x := x ^ ((p ^ f) ^ t.val))
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)).2.tendsto_sum_nat
  simpa only [Finset.sum_range] using hl

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Blocks

section Lifts

open PowerSeries

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

universe u
variable {A k : Type*} [CommRing A] [IsDomain A] [Field k] (ρ : A →+* k)

private lemma primitive_map {N : ℕ} {z : A} (hz : IsPrimitiveRoot z N) (hn : (N : k) ≠ 0) :
    IsPrimitiveRoot (ρ z) N := by
  refine ⟨by rw [← map_pow, hz.pow_eq_one, map_one], fun m hm => hz.dvd_of_pow_eq_one m ?_⟩
  by_contra h
  have hd := map_dvd ρ (sub_one_dvd_natCast_of_pow_eq_one (ζ := z ^ m)
    (n := N) (by rw [pow_right_comm, hz.pow_eq_one, one_pow]) h)
  rw [map_sub, map_one, map_pow, hm, sub_self, map_natCast, zero_dvd_iff] at hd
  exact hn hd

private lemma root_inj {N : ℕ} [NeZero N] {z : A} (hz : IsPrimitiveRoot z N) (hn : (N : k) ≠ 0)
    {x y : A} (hx : x ^ N = 1) (hy : y ^ N = 1) (he : ρ x = ρ y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := hz.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := hz.eq_pow_of_pow_eq_one hy
  rw [map_pow, map_pow] at he
  rw [(primitive_map ρ hz hn).pow_inj hi hj he]

/- An embedding of a finite field into a field of the same characteristic lifts multiplicatively
on units through any reduction map whose domain has the requisite roots of unity. -/
private theorem lift_units {E : Type*} [Field E] [Finite E] (e : E →+* k)
    (hroot : ∃ z : A, IsPrimitiveRoot z (Nat.card Eˣ)) :
    ∃ g : Eˣ →* A, ∀ x, ρ (g x) = e x := by
  let N := Nat.card Eˣ
  have hn : (N : k) ≠ 0 := by
    have hc : (Nat.card E : E) = 0 := by
      rw [← nsmul_one]
      exact card_nsmul_eq_zero'
    have hc' : (Nat.card E : k) = 0 := by rw [← map_natCast e, hc, map_zero]
    rw [show N = _ from Nat.card_units E, Nat.cast_sub (show 1 ≤ Nat.card E from Nat.card_pos),
      hc', Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  let : NeZero N := ⟨Nat.card_pos.ne'⟩
  obtain ⟨z, hz⟩ := hroot
  have hρ := primitive_map ρ hz hn
  have h (x : Eˣ) : ∃ a : A, a ^ N = 1 ∧ ρ a = e x := by
    have he : e (x : E) ^ N = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, show x ^ N = 1 from pow_card_eq_one']
      exact map_one e
    obtain ⟨j, _, hj⟩ := hρ.eq_pow_of_pow_eq_one he
    exact ⟨z ^ j, by rw [pow_right_comm, hz.pow_eq_one, one_pow], by rwa [map_pow]⟩
  choose g hg he using h
  refine ⟨⟨⟨g, root_inj ρ hz hn (hg 1) (one_pow N) ?_⟩, fun x y =>
    root_inj ρ hz hn (hg _) (by rw [mul_pow, hg, hg, one_mul]) ?_⟩, he⟩
  · rw [he, Units.val_one, map_one, map_one]
  · rw [map_mul, he, he, he, Units.val_mul, map_mul]

/- The lift of a scalar can be chosen fixed under the cardinality power map. -/
private theorem lift_field {E : Type*} [Field E] [Finite E] (e : E →+* k)
    (hroot : ∃ z : A, IsPrimitiveRoot z (Nat.card Eˣ)) :
    ∃ g : E → A, ∀ x, ρ (g x) = e x ∧ g x ^ Nat.card E = g x := by
  classical
  obtain ⟨g, hg⟩ := lift_units ρ e hroot
  refine ⟨fun x => if h : x = 0 then 0 else g (Units.mk0 x h), fun x => ?_⟩
  dsimp only
  split_ifs with h
  · simp [h, zero_pow (Nat.card_pos (α := E)).ne']
  · refine ⟨hg _, ?_⟩
    have he : Nat.card E = Nat.card Eˣ + 1 := by
      rw [Nat.card_units, Nat.sub_add_cancel Nat.card_pos]
    rw [he, pow_succ, ← map_pow, pow_card_eq_one', map_one, one_mul]

variable {B : Type*} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] [CharZero B]
  {p : ℕ} [hp : Fact p.Prime] {F : Type u} [Field F] [Finite F]
  {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℤ_[p] R]
  (τ : A →+* B) (hs : ∀ b, ‖τ b‖ < 1 → ρ b = 0) (hτ : ∀ b, ‖τ b‖ ≤ 1)
  (hn : ‖(p : B)‖ < 1) (i : R →+* A) {π : R} (hπ : π ^ (p - 1) = -(p : R))
  (w : F → R) (hw : ∀ a, i (w a) ^ Nat.card F = i (w a))

open Filter Topology

include hs hτ hn hw in
omit [IsDomain A] [Finite F] in
private lemma lifted_limit {E : Type*} [Field E] [Finite E] [Algebra F E] [Algebra (ZMod p) E]
    (e : E →+* k) (he : ∀ a, ρ (i (w a)) = e (algebraMap F E a))
    (g : Eˣ →* A) (hg : ∀ x, ρ (g x) = e (x : E))
    {ζ : R} (hζ : IsPrimitiveRoot ζ p) (hz : τ (i ζ) = value (τ.comp i) hπ 1)
    {f : ℕ} (hf : Nat.card F = p ^ f) (a : F) (x : Eˣ) :
    Tendsto (fun n => ∏ t : Fin (Module.finrank F E), ∑ j : Fin n,
      τ (i (coeff j.val (block hπ f (w a)))) * (τ (g x) ^ (Nat.card F ^ t.val)) ^ j.val)
      atTop (𝓝 (τ (i (AddChar.traceChar E hζ (algebraMap F E a * (x : E)))))) := by
  let φ := τ.comp i
  have hφ : ∀ b, ‖φ b‖ ≤ 1 := fun b => hτ _
  have ha : φ (w a) ^ (p ^ f) = φ (w a) := by
    rw [← hf, RingHom.comp_apply, ← map_pow, hw]
  have hcard : Nat.card E = p ^ Module.finrank (ZMod p) E := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hrank : f * Module.finrank F E = Module.finrank (ZMod p) E := by
    apply (Nat.pow_right_inj hp.out.one_lt).mp
    rw [pow_mul, ← hf, ← hcard, Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hx : g x ^ Nat.card E = g x := by
    have h : Nat.card E = Nat.card Eˣ + 1 := by
      rw [Nat.card_units, Nat.sub_add_cancel Nat.card_pos]
    rw [h, pow_succ, ← map_pow, pow_card_eq_one', map_one, one_mul]
  have ha' : i (w a) ^ Nat.card E = i (w a) := by
    rw [Module.natCard_eq_pow_finrank (K := F)]
    generalize Module.finrank F E = r
    induction r with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, hw]
  have ht := orbit_eq_trace φ hπ hφ hn τ ρ e hs
    (x := i (w a) * g x) (y := algebraMap F E a * (x : E))
    (by rw [map_mul, he, hg, map_mul]) (hτ _)
    (by rw [← hcard, ← map_pow, mul_pow, ha', hx])
  have hl := block_limit hπ φ hφ hn (Module.finrank F E) f (w a) ha (hτ (g x))
  rw [hrank, show φ (w a) * τ (g x) = τ (i (w a) * g x) from (map_mul τ _ _).symm, ht] at hl
  rw [hf, AddChar.traceChar_apply, map_pow, map_pow, hz]
  exact hl

include hs hτ hn hw in
/- Multiplicative lifts of the ground field, enough roots of unity in `A`, and the distinguished
root in `R` supply all characters and the coefficients needed in the univariate reduction. -/
private theorem exists_splits [CharP F p] [IsAlgClosed k] (L : Tower F)
    (hτi : Function.Injective τ) (hi : Function.Injective i)
    (e : F →+* k) (he : ∀ a, ρ (i (w a)) = e a)
    (hroot : ∀ m, ∃ z : A, IsPrimitiveRoot z (Nat.card (L.E m)ˣ))
    {ζ : R} (hz : τ (i ζ) = value (τ.comp i) hπ 1) :
    ∃ (χ : ∀ m, (L.E m)ˣ →* B) (ψ : ∀ m, AddChar (L.E m) R) (T : ℕ) (b : F → ℕ → R),
      (∀ m, Function.Injective (χ m)) ∧ (∀ m, (ψ m).IsPrimitive) ∧ 0 < T ∧
      (∀ a n, (p : R) ^ (n / T) ∣ b a n) ∧ Splits L (τ.comp i) χ ψ b := by
  let : Algebra F k := e.toAlgebra
  let : ∀ m, Finite (L.E m) := fun _ => Module.finite_of_finite F
  let : ∀ m, CharP (L.E m) p := fun _ => charP_of_injective_ringHom (algebraMap F _).injective p
  let : ∀ m, Algebra (ZMod p) (L.E m) := fun _ => ZMod.algebra _ p
  let emb (m : ℕ) : L.E m →ₐ[F] k := IsAlgClosed.lift
  choose g hg using fun m => lift_units ρ (emb m).toRingHom (hroot m)
  let χ (m : ℕ) := τ.toMonoidHom.comp (g m)
  have hχ (m : ℕ) : Function.Injective (χ m) := by
    intro x y h
    apply Units.ext
    apply (emb m).toRingHom.injective
    rw [← hg m x, ← hg m y, hτi (show τ (g m x) = τ (g m y) from h)]
  have hζ : IsPrimitiveRoot ζ p := by
    apply IsPrimitiveRoot.of_map_of_injective (f := τ.comp i) _ (hτi.comp hi)
    rw [RingHom.comp_apply, hz]
    exact primitive_value_one _ hπ (fun a => hτ _) hn
  let := ZMod.algebra F p
  let f := Module.finrank (ZMod p) F
  have hf : Nat.card F = p ^ f := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  obtain ⟨T, hT, hb⟩ := block_dvd hπ f
  refine ⟨χ, fun m => AddChar.traceChar (L.E m) hζ, T,
    fun a n => coeff n (block hπ f (w a)), hχ, fun _ => AddChar.isPrimitive_traceChar hζ,
    hT, fun a => hb _, fun m hm a x => ?_⟩
  have ht := lifted_limit ρ τ hs hτ hn i hπ w hw (emb m).toRingHom
    (fun a => (he a).trans ((emb m).commutes a).symm) (g m) (hg m) hζ hz hf a x
  rw [L.rank m hm] at ht
  exact ht

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Lifts

section Coefficients

open Filter Topology IsLocalRing

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

universe u
variable {p : ℕ} [hp : Fact p.Prime]

private lemma mem_integers (a : ℂ_[p]) : a ∈ 𝓞_ℂ_[p] ↔ ‖a‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm,
    Valuation.norm_def]
  simp

private lemma integer_bound (a : 𝓞_ℂ_[p]) : ‖(𝓞_ℂ_[p]).subtype a‖ ≤ 1 :=
  (mem_integers _).mp a.property

private lemma norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

private lemma residue_zero (x : 𝓞_ℂ_[p]) (hx : ‖(𝓞_ℂ_[p]).subtype x‖ < 1) :
    residue 𝓞_ℂ_[p] x = 0 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have h : ‖(𝓞_ℂ_[p]).subtype (x * y)‖ < 1 := by
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (integer_bound y)).trans_lt hx
  rw [hy, map_one, norm_one] at h
  exact lt_irrefl _ h

private lemma char_residue : CharP (ResidueField 𝓞_ℂ_[p]) p := by
  apply (CharP.charP_iff_prime_eq_zero hp.out).mpr
  rw [← map_natCast (residue 𝓞_ℂ_[p])]
  exact residue_zero _ (by rw [map_natCast]; exact norm_p_lt)

private lemma parameter : ∃ π : 𝓞_ℂ_[p], π ^ (p - 1) = -(p : 𝓞_ℂ_[p]) := by
  have h : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : ℂ_[p])) h
  have he : x ∈ 𝓞_ℂ_[p] := by
    rw [mem_integers]
    refine le_of_pow_le_pow_left₀ h.ne' zero_le_one ?_
    rw [← norm_pow, hx, norm_neg, one_pow]
    exact norm_p_lt.le
  refine ⟨⟨x, he⟩, (𝓞_ℂ_[p]).subtype_injective ?_⟩
  rw [map_pow, map_neg, map_natCast]
  exact hx

private lemma primitive (n : ℕ) (hn : 0 < n) : ∃ z : 𝓞_ℂ_[p], IsPrimitiveRoot z n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] n
  have he : z ∈ 𝓞_ℂ_[p] := by
    rw [mem_integers]
    refine le_of_pow_le_pow_left₀ hn.ne' zero_le_one ?_
    rw [← norm_pow, hz.pow_eq_one, norm_one, one_pow]
  refine ⟨⟨z, he⟩, IsPrimitiveRoot.of_map_of_injective (f := (𝓞_ℂ_[p]).subtype) ?_
    (𝓞_ℂ_[p]).subtype_injective⟩
  exact hz

/-- The inclusion of `ℤ_[p]` into the integers `𝓞_ℂ_[p]` of the `p`-adic complex numbers. -/
def inclusion (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* 𝓞_ℂ_[p] :=
  ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict 𝓞_ℂ_[p] fun x => by
    rw [mem_integers, RingHom.comp_apply, norm_algebraMap']
    exact x.property

private lemma inclusion_isometry : Isometry (inclusion p) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro x
  change ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ = ‖x‖
  rw [norm_algebraMap', PadicInt.norm_def]

section Finite

variable {S : Type*} [CommRing S] [Algebra ℤ_[p] S] [Module.Finite ℤ_[p] S]
  [Module.IsTorsionFree ℤ_[p] S]

private lemma compact [TopologicalSpace S] [IsTopologicalRing S]
    (hc : Continuous (algebraMap ℤ_[p] S)) : CompactSpace S := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] S
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[p] S)
  refine Function.Surjective.compactSpace ?_ b.equivFun.symm.surjective
  have he : ⇑b.equivFun.symm = fun x => ∑ j, algebraMap ℤ_[p] S (x j) * b j := by
    funext x
    simp only [Module.Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [he]
  exact continuous_finsetSum _ fun j _ => (hc.comp (continuous_apply j)).mul continuous_const

private lemma retract (h : ¬(p : S) ∣ 1) : ∃ L : S →ₗ[ℤ_[p]] ℤ_[p], L 1 = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] S
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[p] S)
  have hu : ∃ j, IsUnit (b.repr 1 j) := by
    by_contra! hn
    apply h
    rw [← b.sum_repr (1 : S)]
    refine Finset.dvd_sum fun j _ => ?_
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp (hn j))
    rw [Algebra.smul_def]
    refine dvd_mul_of_dvd_left ?_ _
    simpa only [map_natCast] using map_dvd (algebraMap ℤ_[p] S) hd
  obtain ⟨j, hj⟩ := hu
  obtain ⟨u, hu⟩ := hj.exists_left_inv
  exact ⟨u • b.coord j, hu⟩

end Finite

private lemma value_in_range {S : Type*} [CommRing S] [Algebra ℤ_[p] S]
    [TopologicalSpace S] [CompactSpace S] (φ : S →+* ℂ_[p]) (hc : Continuous φ)
    (hφ : ∀ a, ‖φ a‖ ≤ 1) {π : S} (hπ : π ^ (p - 1) = -(p : S)) :
    ∃ ζ : S, φ ζ = value φ hπ 1 := by
  have hl := (sums_series φ hπ hφ norm_p_lt (x := 1) (by simp)).2.tendsto_sum_nat
  refine (isCompact_range hc).isClosed.mem_of_tendsto hl (Eventually.of_forall fun n => ?_)
  exact ⟨∑ j ∈ Finset.range n, PowerSeries.coeff j (series hπ), by simp [map_sum]⟩

private lemma integral_fixed {A : Type*} [CommRing A] [IsDomain A] [Algebra ℤ_[p] A]
    {x : A} {n : ℕ} (hn : 1 < n) (hx : x ^ n = x) : IsIntegral ℤ_[p] x := by
  by_cases h : x = 0
  · rw [h]; exact isIntegral_zero
  apply IsIntegral.of_pow (Nat.sub_pos_of_lt hn)
  have he : x ^ (n - 1) = 1 := by
    apply mul_right_cancel₀ h
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hx, one_mul]
  rw [he]
  exact isIntegral_one

private lemma compact_adjoin {F : Type u} [Field F] [Finite F]
    (w : F → 𝓞_ℂ_[p]) (hw : ∀ a, w a ^ Nat.card F = w a)
    {π : 𝓞_ℂ_[p]} (hπ : π ^ (p - 1) = -(p : 𝓞_ℂ_[p])) :
    let _ := (inclusion p).toAlgebra
    ∃ S : Subalgebra ℤ_[p] 𝓞_ℂ_[p], CompactSpace S ∧ π ∈ S ∧ (∀ a, w a ∈ S) ∧
      ∃ P : S →ₗ[ℤ_[p]] ℤ_[p], P 1 = 1 := by
  classical
  let := (inclusion p).toAlgebra
  let T := insert π (Set.range w)
  let S := Algebra.adjoin ℤ_[p] T
  have hfin : Module.Finite ℤ_[p] S := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_range w).insert π) ?_
    rintro x (rfl | ⟨a, rfl⟩)
    · apply IsIntegral.of_pow (Nat.sub_pos_of_lt hp.out.one_lt)
      rw [hπ]
      exact (isIntegral_natCast _).neg
    · exact integral_fixed Finite.one_lt_card (hw a)
  have htf : Module.IsTorsionFree ℤ_[p] S := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    intro a b hab
    exact inclusion_isometry.injective (congrArg S.val hab)
  have hc : Continuous (algebraMap ℤ_[p] S) := by
    exact inclusion_isometry.continuous.subtype_mk (fun a => S.algebraMap_mem a)
  have hn : ¬(p : S) ∣ 1 := by
    rintro ⟨y, hy⟩
    let φ := (𝓞_ℂ_[p]).subtype.comp S.val.toRingHom
    have he := congrArg φ hy
    rw [map_one, map_mul, map_natCast] at he
    have h : ‖(1 : ℂ_[p])‖ < 1 := by
      rw [he, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (integer_bound (S.val y))).trans_lt norm_p_lt
    simp at h
  exact ⟨S, compact hc, Algebra.subset_adjoin (Set.mem_insert _ _),
    fun a => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self a)), retract hn⟩

/-- A splitting function for the extensions of `F`, its coefficients in a compact `S ⊆ 𝓞_ℂ_[p]`. -/
theorem dwork_input {F : Type u} [Field F] [Finite F] [CharP F p] (L : Tower F) :
    let _ := (inclusion p).toAlgebra
    ∃ S : Subalgebra ℤ_[p] 𝓞_ℂ_[p], CompactSpace S ∧
      ∃ (P : S →ₗ[ℤ_[p]] ℤ_[p]) (φ : S →+* ℂ_[p]) (χ : ∀ m, (L.E m)ˣ →* ℂ_[p])
        (ψ : ∀ m, AddChar (L.E m) S) (T : ℕ) (b : F → ℕ → S),
        P 1 = 1 ∧ Function.Injective φ ∧ Continuous φ ∧ (∀ m, Function.Injective (χ m)) ∧
        (∀ m, (ψ m).IsPrimitive) ∧ 0 < T ∧ (∀ a n, (p : S) ^ (n / T) ∣ b a n) ∧
        Splits L φ χ ψ b := by
  let := (inclusion p).toAlgebra
  let k := AlgebraicClosure (ResidueField 𝓞_ℂ_[p])
  let ρ := (algebraMap (ResidueField 𝓞_ℂ_[p]) k).comp (residue 𝓞_ℂ_[p])
  let τ := (𝓞_ℂ_[p]).subtype
  have hs (x) (hx : ‖τ x‖ < 1) : ρ x = 0 := by
    rw [RingHom.comp_apply, residue_zero x hx, map_zero]
  have : CharP (ResidueField 𝓞_ℂ_[p]) p := char_residue
  have : CharP k p := charP_of_injective_ringHom (algebraMap (ResidueField 𝓞_ℂ_[p]) k).injective p
  let := ZMod.algebra F p
  let := ZMod.algebra k p
  let e : F →+* k := (IsAlgClosed.lift : F →ₐ[ZMod p] k).toRingHom
  obtain ⟨w, hw⟩ := lift_field ρ e (primitive _ Nat.card_pos)
  obtain ⟨π, hπ⟩ := parameter (p := p)
  obtain ⟨S, hc, hmem, hwmem, P, hP⟩ := compact_adjoin w (fun a => (hw a).2) hπ
  let π' : S := ⟨π, hmem⟩
  let i := S.val.toRingHom
  let φ := τ.comp i
  have hi : Function.Injective i := Subtype.val_injective
  have ht : Function.Injective τ := (𝓞_ℂ_[p]).subtype_injective
  have hφ : Continuous φ := continuous_subtype_val.comp continuous_subtype_val
  have hπ' : π' ^ (p - 1) = -(p : S) := by
    apply hi
    rw [map_pow, map_neg, map_natCast]
    exact hπ
  obtain ⟨ζ, hz⟩ := value_in_range φ hφ (fun x => integer_bound (i x)) hπ'
  have : ∀ m, Finite (L.E m) := fun _ => Module.finite_of_finite F
  obtain ⟨χ, ψ, T, b, h⟩ := exists_splits ρ τ hs integer_bound norm_p_lt i hπ'
    (fun a => ⟨w a, hwmem a⟩) (fun a => (hw a).2) L ht hi e (fun a => (hw a).1)
    (fun m => primitive _ Nat.card_pos) (ζ := ζ) hz
  exact ⟨S, hc, P, φ, χ, ψ, T, b, hP, ht.comp hi, hφ, h⟩

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Splitting

end Coefficients
