/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.NumberTheory.Divisors
public import MathlibExt.NumberTheory.TriangularRepresentationWindow
import Mathlib.Data.Nat.Cast.Field
import Mathlib.RingTheory.PowerSeries.Log
import MathlibExt.Combinatorics.Enumerative.ColoredCompositionPartialBell
import MathlibExt.Combinatorics.Enumerative.CompositionFirstPart
import MathlibExt.NumberTheory.GlaisherDivisorsInfiniteProductsGlaisherDivisorsSeriesDivisorRecurrences

/-!
# Triangular representation numbers as sums over compositions

Glaisher's recurrence identifies the logarithmic derivative of the triangular theta series.
After integration, substitution into the rescaled exponential gives every integer power of the
series. Splitting off the first part of a composition computes the coefficients of the substitution.
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Logarithmic coefficients of the triangular theta series.** For a natural number $n$, let
$b_n$ be the rational number
$b_n = \sum_{d \mid n,\ n/d \text{ odd}} 1/d - \sum_{d \mid n,\ n/d \text{ even}} 1/d$, where $d$
runs over the positive divisors of $n$; for $n = 0$ the sums are taken to be empty, so $b_0 = 0$.

With $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$, the expansion
$\log \psi(q) = \sum_{m \ge 1} \log(1 - q^{2m}) - \sum_{m \ge 1} \log(1 - q^{2m-1})$
shows that $b_n$ is the coefficient of $q^n$ in $\log \psi(q)$. We use the correction recorded
on the ATLAS page for these coefficients: test the parity of $n/d$ rather than $d$. Testing
$d$ gives $b_2 = 1/2$ instead of $-1/2$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 and its proof (not read; unverified). -/
@[expose] public def triangularLogCoeff (n : ℕ) : ℚ :=
  ∑ d ∈ n.divisors, if Odd (n / d) then (1 : ℚ) / d else -((1 : ℚ) / d)

/-- **Logarithmic coefficients times their index.** For every natural number $n$, the logarithmic
coefficient $b_n$ of the triangular theta series satisfies
$n \, b_n = d_F(n)$, where $d_F(n) = \sum_{d \mid n} (-1)^{d-1} d$ is Glaisher's divisor function
($b_0 = d_F(0) = 0$). -/
public theorem triangularLogCoeff_mul (n : ℕ) :
    triangularLogCoeff n * n =
      ((∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) : ℤ) : ℚ) := by
  rw [triangularLogCoeff, Finset.sum_mul, ← Nat.sum_div_divisors n
    (fun d ↦ (-1 : ℤ) ^ (d - 1) * (d : ℤ)), Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h := Nat.dvd_of_mem_divisors hd
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hp := Nat.div_pos (Nat.le_of_dvd hn h) (Nat.pos_of_mem_divisors hd)
  have hs : (-1 : ℤ) ^ (n / d - 1) = if Odd (n / d) then 1 else -1 := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp only [ha, Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.odd_add_one, Nat.not_odd_iff_even]
    split
    · exact Even.neg_one_pow ‹_›
    · exact (Nat.not_even_iff_odd.mp ‹_›).neg_one_pow
  rw [Int.cast_mul, hs, Int.cast_natCast, Nat.cast_div_charZero h]
  split <;> simp [div_eq_mul_inv, mul_comm]

/-- **Triangular theta coefficients count triangular indices.** For every natural number $n$, the
coefficient of $q^n$ in the triangular theta series $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$ is
the number of natural numbers $k$ with $k(k+1)/2 = n$. -/
public theorem coeff_triangularThetaSeries_ncard (n : ℕ) :
    coeff n triangularThetaSeries = (Set.ncard {k : ℕ | k * (k + 1) / 2 = n} : ℤ) := by
  let s := (Finset.range (n + 1)).filter fun k ↦ k * (k + 1) / 2 = n
  have he : {k : ℕ | k * (k + 1) / 2 = n} = (s : Set ℕ) := by
    ext k
    simp only [s, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun hk ↦ ⟨?_, hk⟩, And.right⟩
    have : 2 * k ≤ k * (k + 1) := by nlinarith [Nat.le_mul_self k]
    omega
  rw [he, Set.ncard_coe_finset, triangularThetaSeries, coeff_mk]

private lemma triangularTheta_derivative :
    derivative (map (Int.castRingHom ℚ) triangularThetaSeries) =
      derivative (mk triangularLogCoeff) * map (Int.castRingHom ℚ) triangularThetaSeries := by
  ext n
  have h := (glaisher_divisors_series_divisor_recurrences (n + 1)).2.2.2.2.2.2.1
  simp only [← coeff_triangularThetaSeries_ncard] at h
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range] at h
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_derivative, coeff_mk, ← Nat.cast_succ, triangularLogCoeff_mul,
    coeff_map, Int.coe_castRingHom]
  rw [mul_comm]
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Nat.add_comm 1,
    Nat.add_sub_add_right, Nat.add_sub_cancel] using congrArg (Int.cast : ℤ → ℚ) h

private lemma triangularTheta_eq_exp :
    map (Int.castRingHom ℚ) triangularThetaSeries = (exp ℚ).subst (mk triangularLogCoeff) := by
  let F := map (Int.castRingHom ℚ) triangularThetaSeries
  have hF : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_triangularThetaSeries_small.1,
      map_one]
  have hs : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have h1 : subst (F - 1) (1 : ℚ⟦X⟧) = 1 := by rw [← coe_substAlgHom hs, map_one]
  have hX : subst (F - 1) (1 + X : ℚ⟦X⟧) = F := by
    rw [subst_add hs, h1, subst_X hs, add_sub_cancel]
  have hlog : logOf F = mk triangularLogCoeff := by
    have : HasUniqueDiv ℚ := .of_module_rat ℚ
    apply derivative.ext
    · have hi : subst (F - 1) (derivative (log ℚ)) * F = 1 := by
        calc
          _ = subst (F - 1) (derivative (log ℚ) * (1 + X)) := by rw [subst_mul hs, hX]
          _ = 1 := by rw [derivative_log_mul_one_add_X, h1]
      have hd : derivative F = derivative (mk triangularLogCoeff) * F := triangularTheta_derivative
      rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero, hd,
        mul_comm (derivative (mk triangularLogCoeff)), ← mul_assoc, hi, one_mul]
    · rw [constantCoeff_logOf hF, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp [triangularLogCoeff]
  rw [← hlog, logOf_eq, ← subst_comp_subst_apply HasSubst.log hs, subst_exp_log, hX]

private lemma triangularTheta_zpow (k : ℤ) :
    map (Int.castRingHom ℚ) (↑(isUnit_triangularThetaSeries.unit ^ k) : ℤ⟦X⟧) =
      (rescale (k : ℚ) (exp ℚ)).subst (mk triangularLogCoeff) := by
  have hs : HasSubst (mk triangularLogCoeff) :=
    HasSubst.of_constantCoeff_zero' (by simp [triangularLogCoeff])
  have hadd (a : ℚ) :
      (rescale a (exp ℚ)).subst (mk triangularLogCoeff) *
        map (Int.castRingHom ℚ) triangularThetaSeries =
        (rescale (a + 1) (exp ℚ)).subst (mk triangularLogCoeff) := by
    rw [triangularTheta_eq_exp, ← subst_mul hs, ← exp_mul_exp_eq_exp_add, rescale_one]
    rfl
  induction k using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, map_one, Int.cast_zero, rescale_zero_apply, constantCoeff_exp,
      map_one, ← coe_substAlgHom hs, map_one]
  | succ i ih =>
    rw [zpow_add, zpow_one, Units.val_mul, map_mul, ih, IsUnit.unit_spec, hadd, Int.cast_add,
      Int.cast_one]
  | pred i ih =>
    apply (isUnit_triangularThetaSeries.map (map (Int.castRingHom ℚ))).mul_right_cancel
    rw [hadd, Int.cast_sub, Int.cast_one, sub_add_cancel, ← ih, ← map_mul]
    congr 1
    conv_rhs => rw [← sub_add_cancel (- (i : ℤ)) 1, zpow_add_one, Units.val_mul, IsUnit.unit_spec]

-- Shift the outer series once for each part, and convolve with the positive-degree
-- coefficients of the inner series. The empty composition contributes the constant term.
private lemma coeff_subst_triangularLog (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f.subst (mk triangularLogCoeff)) =
      ∑ c : Composition n, coeff c.blocks.length f * (c.blocks.map triangularLogCoeff).prod := by
  have h0 : constantCoeff (mk triangularLogCoeff) = 0 := by simp [triangularLogCoeff]
  have hs := HasSubst.of_constantCoeff_zero' h0
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero h0,
        Composition.sum_univ_zero
          (fun l ↦ coeff l.length f * (l.map triangularLogCoeff).prod)]
      simp
    | succ n =>
      let g := mk fun j ↦ coeff (j + 1) f
      have he : f.subst (mk triangularLogCoeff) =
          X * (mk (fun j ↦ triangularLogCoeff (j + 1)) * g.subst (mk triangularLogCoeff)) +
            C (constantCoeff f) := by
        conv_lhs => rw [eq_X_mul_shift_add_const f, subst_add hs, subst_mul hs, subst_X hs, subst_C]
        have hb := eq_X_mul_shift_add_const (mk triangularLogCoeff)
        simp only [coeff_mk, h0, map_zero, add_zero] at hb
        rw [← mul_assoc, ← hb]
        rfl
      rw [he, map_add, coeff_C, ite_eq_right (Nat.succ_ne_zero _), add_zero, coeff_succ_X_mul,
        coeff_mul, Composition.sum_univ_succ n
          (fun l ↦ coeff l.length f * (l.map triangularLogCoeff).prod)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h := Finset.mem_antidiagonal.mp hp
      rw [coeff_mk, ih p.2 (by omega) g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [g, coeff_mk, List.length_cons, List.map_cons, List.prod_cons]
      ac_rfl

/-- **Composition formula for triangular representation numbers.** For an integer $k$, let $t_k(n)$
be the coefficient of $q^n$ in $\psi(q)^k$, where $\psi(q) = \sum_{m \ge 0} q^{m(m+1)/2}$. For
$m \ge 1$ let
$b_m = \sum_{d \mid m,\ m/d \text{ odd}} 1/d - \sum_{d \mid m,\ m/d \text{ even}} 1/d$, the
coefficient of $q^m$ in $\log \psi(q)$. Then for every integer $k$ and natural number $n$,

$$t_k(n) = \sum_{(w_1, \dots, w_l)} \frac{k^l}{l!}\, b_{w_1} \cdots b_{w_l},$$

where the sum runs over all compositions $(w_1, \dots, w_l)$ of $n$, that is, all tuples of positive
integers with sum $n$, of every length $l$ (for $n = 0$, only the empty composition).

This is the corrected formula recorded on the ATLAS page, not a transcription of Theorem 2.
The correction replaces the parity test on $d$ by one on $m/d$ in $b_m$; without it the
formula fails, giving $t_1(2) = 1$ although $t_1(2) = 0$.

Source: Alegri and Christopher, *On Formulas, Recurrences, and Congruences for
Representations of Integers as Sums of Squares and Triangular Numbers*, INTEGERS
26 (2026), Article A93, Theorem 2 (`integers-2026-A93-thm-2`) (not read; unverified). -/
public theorem sumOfTriangularRepCount_eq_sum_compositions (k : ℤ) (n : ℕ) :
    (sumOfTriangularRepCount k n : ℚ) =
      ∑ c : Composition n, (k : ℚ) ^ c.length / (c.length.factorial : ℚ) *
        (c.blocks.map triangularLogCoeff).prod := by
  have h := congrArg (coeff n) (triangularTheta_zpow k)
  rw [coeff_map, coeff_subst_triangularLog] at h
  simpa [sumOfTriangularRepCount, coeff_rescale, coeff_exp, div_eq_mul_inv, Composition.length]
    using h

end MetaMathlibExt
