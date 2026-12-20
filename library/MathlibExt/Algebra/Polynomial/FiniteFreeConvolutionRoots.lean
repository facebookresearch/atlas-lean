/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import MathlibExt.Algebra.Polynomial.FiniteFreeAdditiveConvolution
public import MathlibExt.Algebra.Polynomial.RealRooted

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Roots of finite free additive convolution

The upper-half-plane proof replaces one slot of a polarized polynomial at a time.
For the transform bound, harmonic-mean pinching preserves the logarithmic derivative
at the largest transform root and reduces the remaining term to one lower degree.

## References

* Adam W. Marcus, Daniel A. Spielman, and Nikhil Srivastava, *Finite free convolutions of
  polynomials*, Probability Theory and Related Fields 182 (2022), Theorems 1.3 and 4.3 in
  [arXiv:1504.00350v2](https://arxiv.org/abs/1504.00350v2).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Polynomial

section Algebra

variable {K : Type*} [Field K] [CharZero K]

private lemma cast_factorial_ne_zero (n : ℕ) : (n.factorial : K) ≠ 0 := by
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- **Differential form of finite free additive convolution.** Over a characteristic-zero field,
for `p` of degree at most `d` and arbitrary `q`, the convolution at degree `d` is the sum over
`0 ≤ i ≤ d` of the `i`th derivative of `p` multiplied by `(d - i)! / d!` times the coefficient
of `X ^ (d - i)` in `q`. The zeroth derivative is `p` itself. -/
public theorem finiteFreeAdditiveConvolution_eq_sum_derivative {d : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ d) (q : K[X]) :
    finiteFreeAdditiveConvolution d p q =
      ∑ i ∈ Finset.range (d + 1),
        C (((d - i).factorial : K) / (d.factorial : K) * q.coeff (d - i)) *
          derivative^[i] p := by
  classical
  ext m
  simp only [finiteFreeAdditiveConvolution, finsetSum_coeff, coeff_C_mul,
    coeff_iterate_derivative, nsmul_eq_mul]
  by_cases hm : m ≤ d
  · rw [Finset.sum_eq_single (d - m)]
    · rw [Nat.sub_sub_self hm, coeff_X_pow_self, mul_one]
      rw [← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Prod.swap_prod_mk]
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset ?_ ?_)
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        have hi'' : i ≤ d - m := by omega
        have hfac := congrArg (fun a : ℕ ↦ (a : K))
          (Nat.factorial_mul_descFactorial (n := m + i) (k := i) (by omega))
        simp only [Nat.add_sub_cancel, Nat.cast_mul] at hfac
        rw [show d - (d - m - i) = m + i by omega, ← hfac]
        have hfm : (m.factorial : K) ≠ 0 := cast_factorial_ne_zero _
        have hfd : (d.factorial : K) ≠ 0 := cast_factorial_ne_zero _
        field_simp
      · exact Finset.range_mono (by omega)
      · intro i _ hi
        have hi' : d - m < i := by simpa using hi
        rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + i), mul_zero, mul_zero]
    · intro j hj hjne
      have hj' := Finset.mem_range.mp hj
      rw [coeff_X_pow, ite_eq_right (by omega : m ≠ d - j), mul_zero]
    · simp [Nat.sub_le d m]
  · have hmd : d < m := by omega
    apply Eq.trans (Finset.sum_eq_zero fun j _ ↦ by
      rw [coeff_X_pow, ite_eq_right (by omega : m ≠ d - j), mul_zero])
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m + i), mul_zero, mul_zero]

private lemma convolution_comm (n : ℕ) (p q : K[X]) :
    finiteFreeAdditiveConvolution n p q = finiteFreeAdditiveConvolution n q p := by
  unfold finiteFreeAdditiveConvolution
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun ij _ ↦ by dsimp; ring

omit [CharZero K] in
private lemma natDegree_convolution_le (n : ℕ) (p q : K[X]) :
    (finiteFreeAdditiveConvolution n p q).natDegree ≤ n := by
  unfold finiteFreeAdditiveConvolution
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

private lemma monic_convolution {n : ℕ} {p q : K[X]}
    (hp : p.Monic) (hq : q.Monic) (hpd : p.natDegree = n) (hqd : q.natDegree = n) :
    (finiteFreeAdditiveConvolution n p q).Monic ∧
      (finiteFreeAdditiveConvolution n p q).natDegree = n := by
  have hc : (finiteFreeAdditiveConvolution n p q).coeff n = 1 := by
    classical
    unfold finiteFreeAdditiveConvolution
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 0]
    · have hp' : p.coeff n = 1 := by rw [← hpd, coeff_natDegree]; exact hp
      have hq' : q.coeff n = 1 := by rw [← hqd, coeff_natDegree]; exact hq
      simp [hp', hq', Nat.factorial_ne_zero]
    · intro k hk hk0
      have hk' := Finset.mem_range.mp hk
      exact ite_eq_right (by omega)
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n (natDegree_convolution_le n p q) hc,
    le_antisymm (natDegree_convolution_le n p q) (le_natDegree_of_ne_zero (hc ▸ one_ne_zero))⟩

-- One step of polarization: replace one of `n+1` identical slots by `w`.
private noncomputable def splitSlot (n : ℕ) (w : K) (p : K[X]) : K[X] :=
  p + C ((n + 1 : K)⁻¹) * (p.derivative * C w - p.derivative * X)

private lemma natDegree_splitSlot_le {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n + 1) (w : K) :
    (splitSlot n w p).natDegree ≤ n := by
  by_contra! h
  obtain ⟨j, hj⟩ : ∃ j, (splitSlot n w p).natDegree = j + 1 :=
    ⟨(splitSlot n w p).natDegree - 1, by omega⟩
  have hk : (splitSlot n w p).coeff (j + 1) ≠ 0 := by
    rw [← hj, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h)
  apply hk
  simp only [splitSlot, coeff_add, coeff_C_mul, coeff_sub, coeff_mul_C, coeff_mul_X,
    coeff_derivative]
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j + 1 + 1 by omega)]
  by_cases hj : j = n
  · subst j
    have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j + 1 by omega)]
    simp

omit [CharZero K] in
private lemma iterate_derivative_add' (i : ℕ) (p q : K[X]) :
    derivative^[i] (p + q) = derivative^[i] p + derivative^[i] q := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

omit [CharZero K] in
private lemma iterate_derivative_comm (i : ℕ) (p : K[X]) :
    derivative^[i] p.derivative = derivative (derivative^[i] p) :=
  (Function.iterate_succ_apply _ _ _).symm.trans (Function.iterate_succ_apply' _ _ _)

private lemma iterate_splitSlot (n i : ℕ) (w z : K) (p : K[X]) :
    (derivative^[i] (splitSlot n w p)).eval z =
      (((n + 1 : K) - (i : K)) * (derivative^[i] p).eval z +
        (w - z) * (derivative^[i + 1] p).eval z) / (n + 1 : K) := by
  have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [splitSlot, iterate_derivative_add', iterate_derivative_C_mul,
    iterate_derivative_sub, mul_comm p.derivative (C w),
    iterate_derivative_derivative_mul_X, ← Function.iterate_succ_apply _ i p,
    eval_add, eval_sub, eval_mul, eval_C, eval_X, nsmul_eq_mul, eval_natCast]
  field_simp
  ring

private lemma eval_convolution_mul_X_sub_C {n : ℕ} {p q : K[X]}
    (hp : p.natDegree ≤ n + 1) (hq : q.natDegree ≤ n) (z a : K) :
    (finiteFreeAdditiveConvolution (n + 1) p (q * (X - C a))).eval z =
      (finiteFreeAdditiveConvolution n (splitSlot n (z - a) p) q).eval z := by
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative hp,
    finiteFreeAdditiveConvolution_eq_sum_derivative (natDegree_splitSlot_le hp _)]
  simp only [eval_finsetSum, eval_mul, eval_C, iterate_splitSlot, sub_sub_cancel_left]
  let f (i : ℕ) : K := (((n + 1 - i).factorial : K) / ((n + 1).factorial : K)) *
    (if i ≤ n then q.coeff (n - i) else 0) * (derivative^[i] p).eval z
  let g (i : ℕ) : K := (((n + 1 - i).factorial : K) / ((n + 1).factorial : K)) *
    (q.coeff (n + 1 - i) * a) * (derivative^[i] p).eval z
  refine Eq.trans (b := Finset.sum (Finset.range (n + 2)) (fun k ↦ f k - g k)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hil : i ≤ n
    · rw [show n + 1 - i = (n - i) + 1 by omega, coeff_mul_X_sub_C]
      simp [f, g, hil, show n + 1 - i = (n - i) + 1 by omega]
      ring
    · have h : i = n + 1 := by omega
      subst i
      simp [f, g, hil, mul_sub, mul_comm, mul_left_comm, mul_assoc]
  · rw [Finset.sum_sub_distrib, Finset.sum_range_succ f, Finset.sum_range_succ' g]
    have hf : f (n + 1) = 0 := by simp [f]
    have hg : g 0 = 0 := by
      simp [g, coeff_eq_zero_of_natDegree_lt (show q.natDegree < n + 1 by omega)]
    rw [hf, hg, add_zero, add_zero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hidx : n + 1 - i = (n - i) + 1 := by omega
    have hidx' : n + 1 - (i + 1) = n - i := by omega
    have hcast : ((n - i : ℕ) : K) + 1 = (n : K) + 1 - (i : K) := by
      rw [Nat.cast_sub hil]
      ring
    simp only [f, g, ite_eq_left hil, hidx, hidx', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [hcast]
    have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp [cast_factorial_ne_zero]
    ring

private lemma eval_convolution_zero {p : K[X]} (hp : p.natDegree ≤ 0) (z w : K) :
    (finiteFreeAdditiveConvolution 0 p 1).eval z = p.eval w := by
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative hp]
  have he : p.eval z = p.eval w := by rw [eq_C_of_natDegree_le_zero hp]; simp
  simpa using he

private lemma eval_convolution_power {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) (z a : K) :
    (finiteFreeAdditiveConvolution n p ((X - C a) ^ n)).eval z = p.eval (z - a) := by
  induction n generalizing p with
  | zero => simpa only [pow_zero] using eval_convolution_zero hp z (z - a)
  | succ n ih =>
    rw [pow_succ, eval_convolution_mul_X_sub_C hp
      (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])]
    rw [ih (natDegree_splitSlot_le hp _)]
    simp [splitSlot]

private lemma convolution_drop_degree {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    finiteFreeAdditiveConvolution (n + 1) p q =
      finiteFreeAdditiveConvolution n p (C ((n + 1 : K)⁻¹) * q.derivative) := by
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative (by omega : p.natDegree ≤ n + 1),
    finiteFreeAdditiveConvolution_eq_sum_derivative hp, Finset.sum_range_succ]
  rw [iterate_derivative_eq_zero (by omega : p.natDegree < n + 1), mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : (n + 1 : K) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  congr 2
  rw [show n + 1 - i = (n - i) + 1 by omega, coeff_C_mul, coeff_derivative]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [cast_factorial_ne_zero]

private lemma convolution_add_left {n : ℕ} {p r : K[X]} (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (q : K[X]) :
    finiteFreeAdditiveConvolution n (p + r) q =
      finiteFreeAdditiveConvolution n p q + finiteFreeAdditiveConvolution n r q := by
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative
      ((natDegree_add_le p r).trans (max_le hp hr)),
    finiteFreeAdditiveConvolution_eq_sum_derivative hp,
    finiteFreeAdditiveConvolution_eq_sum_derivative hr]
  simp only [iterate_derivative_add', mul_add, Finset.sum_add_distrib]

private lemma convolution_C_mul_left {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) (c : K)
    (q : K[X]) : finiteFreeAdditiveConvolution n (C c * p) q =
      C c * finiteFreeAdditiveConvolution n p q := by
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative ((natDegree_C_mul_le _ _).trans hp),
    finiteFreeAdditiveConvolution_eq_sum_derivative hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iterate_derivative_C_mul, mul_left_comm]

private lemma convolution_sub_C_mul_derivative_left {n : ℕ} {p : K[X]}
    (hp : p.natDegree ≤ n) (q : K[X]) (c : K) :
    finiteFreeAdditiveConvolution n (p - C c * p.derivative) q =
      finiteFreeAdditiveConvolution n p q -
        C c * (finiteFreeAdditiveConvolution n p q).derivative := by
  have hd := (natDegree_C_mul_le c p.derivative).trans
    ((natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hp))
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative ((natDegree_sub_le _ _).trans (max_le hp hd))]
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative hp, derivative_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  simp only [iterate_derivative_sub, iterate_derivative_C_mul, derivative_mul, derivative_C,
    zero_mul, zero_add, mul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_derivative_comm, mul_left_comm]

end Algebra

private lemma multiset_sum_eq_indexed {α β : Type*} [AddCommMonoid β]
    (s : Multiset α) (f : α → β) :
    (s.map f).sum = ∑ j : Fin s.toList.length, f (s.toList.get j) := by
  calc
    (s.map f).sum = (s.toList.map f).sum := by
      conv_lhs => rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
    _ = ∑ j : Fin s.toList.length, f (s.toList.get j) := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map s.toList f).symm

-- Suppose `p` has no root in the open upper half-plane and `deg p ≤ n + 1`.
-- If `z.im > 0` and `p′(z) ≠ 0`, then `z - (n + 1) * p(z) / p′(z)` has nonpositive
-- imaginary part. This gives the contradiction when the slot value `w` is in the upper half-plane.
private lemma upper_splitSlot {n : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ n + 1)
    (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    ∀ z : ℂ, 0 < z.im → (splitSlot n w p).eval z ≠ 0 := by
  intro z hz he
  have hcn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let N : ℂ := ((n + 1 : ℕ) : ℂ)
  have hpz := hp z hz
  have hp0 : p ≠ 0 := by rintro rfl; exact hpz (by simp)
  have he' : p.eval z + N⁻¹ * (p.derivative.eval z * w - p.derivative.eval z * z) = 0 := by
    simpa [splitSlot, N, Nat.cast_add] using he
  have hm := congrArg (N * ·) he'
  rw [mul_add, ← mul_assoc N, mul_inv_cancel₀ hcn, one_mul, mul_zero] at hm
  have hdz : p.derivative.eval z * (z - w) = N * p.eval z := by
    linear_combination -hm
  have hzw : z - w ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at hdz
    exact (mul_ne_zero hcn hpz) hdz.symm
  let I := Fin p.roots.toList.length
  let r (i : I) : ℂ := p.roots.toList.get i
  let v (i : I) : ℂ := (z - r i)⁻¹
  let S : ℂ := ∑ j : I, v j
  have hS : S = N / (z - w) := by
    have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
    rw [multiset_sum_eq_indexed] at hlog
    change p.derivative.eval z / p.eval z = ∑ j : I, 1 / (z - r j) at hlog
    simp only [one_div] at hlog
    rw [show S = p.derivative.eval z / p.eval z from hlog.symm]
    exact (div_eq_div_iff hpz hzw).2 hdz
  have hpoint (i : I) : z.im * Complex.normSq (v i) ≤ -(v i).im := by
    have hr : r i ∈ p.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    have hr' : (r i).im ≤ 0 := le_of_not_gt fun hp' ↦ hp _ hp' ((mem_roots hp0).mp hr)
    have hh : z.im ≤ (z - r i).im := by rw [Complex.sub_im]; linarith
    change z.im * Complex.normSq ((z - r i)⁻¹) ≤ -((z - r i)⁻¹).im
    rw [Complex.normSq_inv, Complex.inv_im, neg_div, neg_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hh (Complex.normSq_nonneg _)
  have him : S.im = ∑ j : I, (v j).im := by
    exact map_sum Complex.imLm _ _
  have hcard : (Fintype.card I : ℝ) ≤ (n : ℝ) + 1 := by
    have h' : Fintype.card I ≤ n + 1 := by
      simpa [I, Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots] using hd
    exact_mod_cast h'
  have hnorm : Complex.normSq S ≤ (Fintype.card I : ℝ) * ∑ j : I, Complex.normSq (v j) := by
    have htriangle : ‖S‖ ≤ ∑ j : I, ‖v j‖ := norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1 : ℝ)) (fun j ↦ ‖v j‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one] at hcs
    simp only [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) htriangle 2).trans hcs
  have hsum : z.im * Complex.normSq S ≤ ((n : ℝ) + 1) * (-S.im) := by
    have hs : 0 ≤ -S.im := by
      rw [him, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun i _ ↦
        (mul_nonneg hz.le (Complex.normSq_nonneg _)).trans (hpoint i)
    calc
      _ ≤ z.im * ((Fintype.card I : ℝ) * ∑ j : I, Complex.normSq (v j)) :=
        mul_le_mul_of_nonneg_left hnorm hz.le
      _ = (Fintype.card I : ℝ) * ∑ j : I, z.im * Complex.normSq (v j) := by
        rw [← Finset.mul_sum]; ring
      _ ≤ (Fintype.card I : ℝ) * (-S.im) := by
        rw [him, ← Finset.sum_neg_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpoint i) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hs
  rw [hS, Complex.normSq_div, Complex.div_im, Complex.normSq_natCast] at hsum
  have hb : 0 < Complex.normSq (z - w) := Complex.normSq_pos.mpr hzw
  simp only [N, Nat.cast_add, Nat.cast_one, Complex.add_im, Complex.add_re, Complex.natCast_im,
    Complex.natCast_re, Complex.one_im, Complex.one_re, add_zero, zero_mul, zero_div, zero_sub,
    neg_neg, Complex.sub_im] at hsum
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hb] at hsum
  have hpos : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  have hle : z.im ≤ z.im - w.im := by
    exact le_of_mul_le_mul_right (show z.im * (((n : ℝ) + 1) * ((n : ℝ) + 1)) ≤
      (z.im - w.im) * (((n : ℝ) + 1) * ((n : ℝ) + 1)) from calc
        _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (z.im - w.im)) := hsum
        _ = _ := by ring) hpos
  linarith

private lemma eval_convolution_product_nonzero (s : Multiset ℂ) (p : ℂ[X])
    (hd : p.natDegree ≤ s.card) (hp : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0)
    (hs : ∀ a ∈ s, a.im = 0) {z : ℂ} (hz : 0 < z.im) :
    (finiteFreeAdditiveConvolution s.card p (s.map fun a ↦ X - C a).prod).eval z ≠ 0 := by
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    simpa only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero,
      eval_convolution_zero hd z z] using hp z hz
  | cons a s ih =>
    simp only [Multiset.card_cons] at hd
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [mul_comm (X - C a), eval_convolution_mul_X_sub_C hd
      (natDegree_multiset_prod_X_sub_C_eq_card s).le]
    apply ih _ (natDegree_splitSlot_le hd _)
    · apply upper_splitSlot hd hp
      rw [Complex.sub_im, hs a (by simp), sub_zero]
      exact hz
    · exact fun b hb ↦ hs b (by simp [hb])

private lemma star_fixed_of_monic_realRooted {p : ℂ[X]} (hp : p.Monic) (hr : p.IsRealRooted) :
    p.map (starRingEnd ℂ) = p := by
  have hfact := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
  calc
    p.map (starRingEnd ℂ) = ((p.roots.map fun z ↦ X - C z).prod).map (starRingEnd ℂ) :=
      congrArg (map (starRingEnd ℂ)) hfact
    _ = (p.roots.map fun z ↦ X - C ((starRingEnd ℂ) z)).prod := by
      simp only [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_apply,
        Polynomial.map_sub, map_X, map_C]
    _ = (p.roots.map fun z ↦ X - C z).prod := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ ?_)
      congr 2
      apply Complex.ext
      · simp
      · simp [hr z hz]
    _ = p := hfact.symm

private lemma map_star_convolution (n : ℕ) (p q : ℂ[X]) :
    (finiteFreeAdditiveConvolution n p q).map (starRingEnd ℂ) =
      finiteFreeAdditiveConvolution n (p.map (starRingEnd ℂ)) (q.map (starRingEnd ℂ)) := by
  simp only [finiteFreeAdditiveConvolution, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, coeff_map, map_sum, map_mul,
    map_div₀, map_natCast]

/-- **Walsh real-rootedness (monic form).** The symmetric finite free additive convolution of
monic real-rooted polynomials of the same degree is real-rooted. The roots may be repeated.
This is the real-rootedness assertion of
[MSS22, Theorem 1.3](https://arxiv.org/abs/1504.00350v2). -/
public theorem IsRealRooted.finiteFreeAdditiveConvolution {n : ℕ} {p q : ℂ[X]}
    (hp : p.IsRealRooted) (hq : q.IsRealRooted) (hpm : p.Monic) (hqm : q.Monic)
    (hpd : p.natDegree = n) (hqd : q.natDegree = n) :
    (finiteFreeAdditiveConvolution n p q).IsRealRooted := by
  apply isRealRooted_of_map_star_eq_self_of_roots_im_nonpos _
    (monic_convolution hpm hqm hpd hqd).1.ne_zero
  · rw [map_star_convolution, star_fixed_of_monic_realRooted hpm hp,
      star_fixed_of_monic_realRooted hqm hq]
  · intro z hz
    by_contra! hzi
    have hd : q.roots.card = n := ((IsAlgClosed.splits q).natDegree_eq_card_roots).symm.trans hqd
    have hne := eval_convolution_product_nonzero q.roots p (by omega)
      (fun w hw hzero ↦ (ne_of_gt hw) (hp w ((mem_roots hpm.ne_zero).mpr hzero))) hq hzi
    rw [hd, ← (IsAlgClosed.splits q).eq_prod_roots_of_monic hqm] at hne
    exact hne ((mem_roots (monic_convolution hpm hqm hpd hqd).1.ne_zero).mp hz)

/-- The finite free root transform `p ↦ p - α p'`. -/
public noncomputable def finiteFreeRootTransform (α : ℝ) (p : ℂ[X]) : ℂ[X] :=
  p - C (α : ℂ) * p.derivative

/-- The real logarithmic derivative of a real-rooted polynomial, expressed as a sum over
its roots with multiplicity. -/
private noncomputable def rootBarrier (p : ℂ[X]) (x : ℝ) : ℝ :=
  (p.roots.map fun r ↦ (x - r.re)⁻¹).sum

/-- The derivative divided by the degree, so it is monic when `p` is monic and nonconstant. -/
private noncomputable def finiteFreeNormalizedDerivative (p : ℂ[X]) : ℂ[X] :=
  C ((p.natDegree : ℂ)⁻¹) * p.derivative

variable {p : ℂ[X]} {α x : ℝ}

private theorem degree_C_mul_derivative_lt (hp : p ≠ 0) (a : ℂ) :
    (C a * p.derivative).degree < p.degree := by
  by_cases ha : a = 0
  · simpa [ha] using (bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hp) : ⊥ < p.degree)
  · rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha)]
    exact degree_derivative_lt hp

/-- The root transform preserves the degree. -/
private theorem natDegree_finiteFreeRootTransform (p : ℂ[X]) (α : ℝ) :
    (finiteFreeRootTransform α p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp, finiteFreeRootTransform]
  · exact natDegree_eq_of_degree_eq
      (degree_sub_eq_left_of_degree_lt (degree_C_mul_derivative_lt hp (α : ℂ)))

/-- The root transform preserves monicity. -/
private theorem monic_finiteFreeRootTransform (hp : p.Monic) (α : ℝ) :
    (finiteFreeRootTransform α p).Monic := by
  unfold Monic finiteFreeRootTransform
  rw [leadingCoeff_sub_of_degree_lt (degree_C_mul_derivative_lt hp.ne_zero (α : ℂ))]
  exact hp.leadingCoeff

private theorem sum_map_pos_of_ne_zero {ι : Type*} {s : Multiset ι} {f : ι → ℝ}
    (hs : s ≠ 0) (hf : ∀ i ∈ s, 0 < f i) : 0 < (s.map f).sum := by
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hs
  have hf' : ∀ y ∈ s.map f, 0 ≤ y := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hy
    exact (hf j hj).le
  exact (hf i hi).trans_le (Multiset.single_le_sum hf' (f i) (Multiset.mem_map.mpr ⟨i, hi, rfl⟩))

private theorem eval_derivative_eq_eval_mul_inv_sum {z : ℂ} (hz : p.eval z ≠ 0) :
    p.derivative.eval z = p.eval z * (p.roots.map fun r ↦ (z - r)⁻¹).sum := by
  simpa only [one_div] using (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hz

/-- The root transform with a real parameter preserves real-rootedness. -/
private theorem isRealRooted_finiteFreeRootTransform (hp : p.Monic) (hr : p.IsRealRooted)
    (α : ℝ) : (finiteFreeRootTransform α p).IsRealRooted := by
  intro z hz
  by_contra hzi
  have hz0 : p.eval z ≠ 0 := fun he ↦ hzi (hr z ((mem_roots hp.ne_zero).mpr he))
  have heval : (finiteFreeRootTransform α p).eval z = 0 :=
    (mem_roots (monic_finiteFreeRootTransform hp α).ne_zero).mp hz
  simp only [finiteFreeRootTransform, eval_sub, eval_mul, eval_C,
    eval_derivative_eq_eval_mul_inv_sum hz0] at heval
  have heq : (α : ℂ) * (p.roots.map fun r ↦ (z - r)⁻¹).sum = 1 := by
    apply mul_left_cancel₀ hz0
    linear_combination -heval
  let w : ℂ → ℝ := fun r ↦ (Complex.normSq (z - r))⁻¹
  have hw : ∀ r ∈ p.roots, 0 < w r := by
    intro r hrp
    apply inv_pos.mpr (Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_))
    intro h
    exact hzi (h.symm ▸ hr r hrp)
  have hroots : p.roots ≠ 0 := by
    intro h
    simp [h] at heq
  have hsum : ((p.roots.map fun r ↦ (z - r)⁻¹).sum).im =
      -z.im * (p.roots.map w).sum := by
    calc
      _ = (p.roots.map fun r ↦ ((z - r)⁻¹).im).sum := by
        simpa only [Complex.coe_imAddGroupHom, Multiset.map_map, Function.comp_apply] using
          map_multiset_sum Complex.imAddGroupHom (p.roots.map fun r ↦ (z - r)⁻¹)
      _ = (p.roots.map fun r ↦ -z.im * w r).sum := by
        congr 1
        exact Multiset.map_congr rfl fun r h ↦ by
          rw [Complex.inv_im, Complex.sub_im, hr r h, sub_zero, div_eq_mul_inv]
      _ = _ := Multiset.sum_map_mul_left
  have ha : α ≠ 0 := by
    intro ha
    simp [ha] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.one_im, hsum] at him
  exact (mul_ne_zero ha (mul_ne_zero (neg_ne_zero.mpr hzi)
    (sum_map_pos_of_ne_zero hroots hw).ne')) him

private theorem rootBarrier_term_pos {r : ℂ} (hx : p.maxRealRoot < x) (hr : r ∈ p.roots) :
    0 < (x - r.re)⁻¹ := inv_pos.mpr (sub_pos.mpr ((root_re_le_maxRealRoot hr).trans_lt hx))

/-- To the right of all roots of a nonconstant polynomial the barrier is positive. -/
private theorem rootBarrier_pos (hd : 0 < p.natDegree) (hx : p.maxRealRoot < x) :
    0 < p.rootBarrier x :=
  sum_map_pos_of_ne_zero (roots_ne_zero_of_natDegree_pos hd) (fun _ hr ↦ rootBarrier_term_pos hx hr)

/-- To the right of the largest root the barrier is strictly decreasing. -/
private theorem rootBarrier_strictAntiOn (hd : 0 < p.natDegree) :
    StrictAntiOn p.rootBarrier (Set.Ioi p.maxRealRoot) := by
  intro x hx y _ hxy
  apply Multiset.sum_lt_sum_of_nonempty (roots_ne_zero_of_natDegree_pos hd)
  intro r hr
  exact inv_strictAnti₀ (sub_pos.mpr ((root_re_le_maxRealRoot hr).trans_lt hx))
    (sub_lt_sub_right hxy r.re)

/-- To the right of the largest root the barrier is continuous. -/
private theorem continuousOn_rootBarrier (p : ℂ[X]) :
    ContinuousOn p.rootBarrier (Set.Ioi p.maxRealRoot) := by
  let S := Set.Ioi p.maxRealRoot
  have haux (s : Multiset ℂ) (hs : ∀ r ∈ s, r.re ≤ p.maxRealRoot) :
      ContinuousOn (fun x ↦ (s.map fun r ↦ (x - r.re)⁻¹).sum) S := by
    induction s using Multiset.induction_on with
    | empty => simpa only [Multiset.map_zero, Multiset.sum_zero] using
        (continuousOn_const : ContinuousOn (fun _ ↦ (0 : ℝ)) S)
    | cons r s ih =>
      have hc : ContinuousOn (fun x : ℝ ↦ (x - r.re)⁻¹) S := by
        apply (continuous_id.sub continuous_const).continuousOn.inv₀
        intro x hx
        exact (sub_pos.mpr ((hs r (Multiset.mem_cons_self _ _)).trans_lt hx)).ne'
      simpa only [Multiset.map_cons, Multiset.sum_cons] using
        hc.fun_add (ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)))
  exact haux p.roots (fun _ hr ↦ root_re_le_maxRealRoot hr)

private theorem eval_ne_zero_to_right (hp : p ≠ 0) (hx : p.maxRealRoot < x) :
    p.eval (x : ℂ) ≠ 0 := by
  intro he
  exact hx.not_ge (root_re_le_maxRealRoot ((mem_roots hp).mpr he))

private theorem sum_map_ofReal {ι : Type*} (s : Multiset ι) (f : ι → ℝ) :
    ((s.map f).sum : ℂ) = (s.map fun i ↦ (f i : ℂ)).sum := by
  simpa only [Complex.ofRealHom_eq_coe, Multiset.map_map, Function.comp_apply] using
    map_multiset_sum Complex.ofRealHom (s.map f)

private theorem sub_root_eq_ofReal (hr : p.IsRealRooted) {r : ℂ} (hm : r ∈ p.roots) :
    (x : ℂ) - r = ((x - r.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [hr r hm]

private theorem inv_sum_eq_rootBarrier (hr : p.IsRealRooted) :
    (p.roots.map fun r ↦ ((x : ℂ) - r)⁻¹).sum = (p.rootBarrier x : ℂ) := by
  rw [rootBarrier, sum_map_ofReal]
  congr 1
  exact Multiset.map_congr rfl fun r hm ↦ by rw [sub_root_eq_ofReal hr hm, Complex.ofReal_inv]

/-- To the right of the largest root, the barrier is the logarithmic derivative. -/
private theorem eval_derivative_eq_eval_mul_rootBarrier (hp : p ≠ 0) (hr : p.IsRealRooted)
    (hx : p.maxRealRoot < x) :
    p.derivative.eval (x : ℂ) = p.eval (x : ℂ) * (p.rootBarrier x : ℂ) := by
  rw [eval_derivative_eq_eval_mul_inv_sum (eval_ne_zero_to_right hp hx), inv_sum_eq_rootBarrier hr]

/-- To the right of the roots, the root transform is `p(x)` times `1 - α Φₚ(x)`. -/
private theorem eval_finiteFreeRootTransform_eq_mul (hp : p ≠ 0) (hr : p.IsRealRooted)
    (hx : p.maxRealRoot < x) (α : ℝ) :
    (finiteFreeRootTransform α p).eval (x : ℂ) =
      p.eval (x : ℂ) * (1 - (α : ℂ) * (p.rootBarrier x : ℂ)) := by
  simp only [finiteFreeRootTransform, eval_sub, eval_mul, eval_C,
    eval_derivative_eq_eval_mul_rootBarrier hp hr hx]
  ring

/-- To the right of the roots, a point is a transform root exactly when its barrier is `1/α`. -/
private theorem mem_roots_finiteFreeRootTransform_iff (hp : p.Monic) (hr : p.IsRealRooted)
    (hα : 0 < α) (hx : p.maxRealRoot < x) :
    (x : ℂ) ∈ (finiteFreeRootTransform α p).roots ↔ p.rootBarrier x = α⁻¹ := by
  rw [mem_roots (monic_finiteFreeRootTransform hp α).ne_zero, IsRoot,
    eval_finiteFreeRootTransform_eq_mul hp.ne_zero hr hx, mul_eq_zero,
    or_iff_right (eval_ne_zero_to_right hp.ne_zero hx), sub_eq_zero,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj]
  constructor
  · intro he
    exact mul_left_cancel₀ hα.ne' (he.symm.trans (mul_inv_cancel₀ hα.ne').symm)
  · rintro h
    rw [h, mul_inv_cancel₀ hα.ne']

private theorem exists_rootBarrier_eq_inv (hd : 0 < p.natDegree) (hα : 0 < α) :
    ∃ y ∈ Set.Icc (p.maxRealRoot + α) (p.maxRealRoot + (p.natDegree : ℝ) * α),
      p.rootBarrier y = α⁻¹ := by
  let a := p.maxRealRoot + α
  let b := p.maxRealRoot + (p.natDegree : ℝ) * α
  have ha : p.maxRealRoot < a := lt_add_of_pos_right _ hα
  have hn : 0 < (p.natDegree : ℝ) := by exact_mod_cast hd
  have hn₁ : 1 ≤ (p.natDegree : ℝ) := by exact_mod_cast hd
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hα.le]
  obtain ⟨r, hr, hrr⟩ := exists_root_re_eq_maxRealRoot (roots_ne_zero_of_natDegree_pos hd)
  have hlow : α⁻¹ ≤ p.rootBarrier a := by
    have hmem : α⁻¹ ∈ p.roots.map (fun r ↦ (a - r.re)⁻¹) :=
      Multiset.mem_map.mpr ⟨r, hr, by simp [a, hrr]⟩
    change α⁻¹ ≤ (p.roots.map (fun r ↦ (a - r.re)⁻¹)).sum
    refine Multiset.single_le_sum ?_ _ hmem
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
    exact (rootBarrier_term_pos ha hw).le
  have hupp : p.rootBarrier b ≤ α⁻¹ := by
    calc
      p.rootBarrier b ≤ (p.roots.map fun _ ↦ ((p.natDegree : ℝ) * α)⁻¹).sum := by
        apply Multiset.sum_map_le_sum_map
        intro w hw
        apply inv_anti₀ (mul_pos hn hα)
        dsimp [b]
        linarith [root_re_le_maxRealRoot hw]
      _ = α⁻¹ := by
        change (p.roots.map (Function.const ℂ (((p.natDegree : ℝ) * α)⁻¹))).sum = α⁻¹
        rw [Multiset.map_const, Multiset.sum_replicate,
          ← (IsAlgClosed.splits p).natDegree_eq_card_roots, nsmul_eq_mul]
        field_simp [hn.ne', hα.ne']
  have hcont : ContinuousOn p.rootBarrier (Set.Icc a b) :=
    (continuousOn_rootBarrier p).mono (fun _ hy ↦ ha.trans_le hy.1)
  exact intermediate_value_Icc' hab hcont ⟨hupp, hlow⟩

/-- A point to the right of all the old roots with barrier `1/α` is the largest transform root. -/
private theorem maxRealRoot_transform_eq_of_rootBarrier (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hα : 0 < α) (hx : p.maxRealRoot < x)
    (hφ : p.rootBarrier x = α⁻¹) : (finiteFreeRootTransform α p).maxRealRoot = x := by
  have hroot := (mem_roots_finiteFreeRootTransform_iff hp hr hα hx).mpr hφ
  have hxle : x ≤ (finiteFreeRootTransform α p).maxRealRoot := root_re_le_maxRealRoot hroot
  apply le_antisymm _ hxle
  by_contra! hlt
  have htroot := coe_maxRealRoot_mem_roots (isRealRooted_finiteFreeRootTransform hp hr α)
    (by rw [natDegree_finiteFreeRootTransform]; exact hd)
  have ht := hx.trans hlt
  have htφ := (mem_roots_finiteFreeRootTransform_iff hp hr hα ht).mp htroot
  have hltφ := rootBarrier_strictAntiOn hd hx ht hlt
  rw [hφ, htφ] at hltφ
  exact (lt_irrefl _ hltφ)

/-- The largest transform root lies in the usual interval for the barrier equation. -/
private theorem maxRealRoot_transform_mem_Icc (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hα : 0 < α) :
    (finiteFreeRootTransform α p).maxRealRoot ∈
      Set.Icc (p.maxRealRoot + α) (p.maxRealRoot + (p.natDegree : ℝ) * α) := by
  obtain ⟨y, hy, hφ⟩ := exists_rootBarrier_eq_inv hd hα
  have hxy : p.maxRealRoot < y := (lt_add_of_pos_right _ hα).trans_le hy.1
  rwa [maxRealRoot_transform_eq_of_rootBarrier hp hr hd hα hxy hφ]

/-- For positive `α`, the largest root of the transform lies strictly right of every old root. -/
private theorem maxRealRoot_lt_transform (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hα : 0 < α) :
    p.maxRealRoot < (finiteFreeRootTransform α p).maxRealRoot :=
  (lt_add_of_pos_right _ hα).trans_le (maxRealRoot_transform_mem_Icc hp hr hd hα).1

/-- For a monic real-rooted polynomial of positive degree and `α > 0`, the largest root
of `p - α * p′` is at most the largest root of `p` plus its degree times `α`. -/
private theorem maxRealRoot_transform_le (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hα : 0 < α) :
    (finiteFreeRootTransform α p).maxRealRoot ≤ p.maxRealRoot + (p.natDegree : ℝ) * α :=
  (maxRealRoot_transform_mem_Icc hp hr hd hα).2

/-- For a monic real-rooted polynomial `p` of positive degree and `α > 0`, the logarithmic
derivative of `p` equals `1/α` at the largest root of `p - α * p′`. -/
private theorem rootBarrier_maxRealRoot_transform (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hα : 0 < α) :
    p.rootBarrier (finiteFreeRootTransform α p).maxRealRoot = α⁻¹ := by
  apply (mem_roots_finiteFreeRootTransform_iff hp hr hα (maxRealRoot_lt_transform hp hr hd hα)).mp
  apply coe_maxRealRoot_mem_roots (isRealRooted_finiteFreeRootTransform hp hr α)
  rwa [natDegree_finiteFreeRootTransform]

private theorem degreeCast_inv_ne_zero (hd : 0 < p.natDegree) : (p.natDegree : ℂ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast hd.ne'

/-- Normalization does not change the derivative's degree. -/
private theorem natDegree_finiteFreeNormalizedDerivative (p : ℂ[X]) :
    p.finiteFreeNormalizedDerivative.natDegree = p.natDegree - 1 := by
  by_cases hd : 0 < p.natDegree
  · rw [finiteFreeNormalizedDerivative, natDegree_C_mul (degreeCast_inv_ne_zero hd),
      natDegree_derivative]
  · have hd' : p.natDegree = 0 := by omega
    simp [finiteFreeNormalizedDerivative, hd']

/-- The normalized derivative of a monic nonconstant polynomial is monic. -/
private theorem monic_finiteFreeNormalizedDerivative (hp : p.Monic) (hd : 0 < p.natDegree) :
    p.finiteFreeNormalizedDerivative.Monic := by
  have h : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold finiteFreeNormalizedDerivative Monic
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative, hp.leadingCoeff, one_mul,
    inv_mul_cancel₀ h]

private theorem roots_finiteFreeNormalizedDerivative (hd : 0 < p.natDegree) :
    p.finiteFreeNormalizedDerivative.roots = p.derivative.roots :=
  roots_C_mul _ (degreeCast_inv_ne_zero hd)

private theorem derivative_root_im_eq_zero_and_re_le (hr : p.IsRealRooted) (hd : 0 < p.natDegree)
    {r : ℂ} (hm : r ∈ p.derivative.roots) : r.im = 0 ∧ r.re ≤ p.maxRealRoot := by
  let S : Set ℂ := {z | z.im = 0 ∧ z.re ≤ p.maxRealRoot}
  have hc : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    obtain ⟨hui, hur⟩ := hu
    obtain ⟨hvi, hvr⟩ := hv
    change (a • u + b • v).im = 0 ∧ (a • u + b • v).re ≤ p.maxRealRoot
    simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    refine ⟨by simp [hui, hvi], ?_⟩
    calc
      a * u.re + b * v.re ≤ a * p.maxRealRoot + b * p.maxRealRoot :=
        add_le_add (mul_le_mul_of_nonneg_left hur ha) (mul_le_mul_of_nonneg_left hvr hb)
      _ = p.maxRealRoot := by rw [← add_mul, hab, one_mul]
  have hs : p.rootSet ℂ ⊆ S := by
    intro z hz
    rw [mem_rootSet, coe_aeval_eq_eval] at hz
    have hz' := (mem_roots hz.1).mpr hz.2
    exact ⟨hr z hz', root_re_le_maxRealRoot hz'⟩
  have hr' : r ∈ p.derivative.rootSet ℂ := by
    have hn : p.derivative ≠ 0 := by
      intro h
      simp [h] at hm
    rw [mem_rootSet, coe_aeval_eq_eval]
    exact ⟨hn, (mem_roots hn).mp hm⟩
  exact (convexHull_min hs hc)
    (rootSet_derivative_subset_convexHull_rootSet (natDegree_pos_iff_degree_pos.mp hd) hr')

/-- The normalized derivative of a real-rooted polynomial is real-rooted. -/
private theorem isRealRooted_finiteFreeNormalizedDerivative (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) : p.finiteFreeNormalizedDerivative.IsRealRooted := by
  intro r hm
  rw [roots_finiteFreeNormalizedDerivative hd] at hm
  exact (derivative_root_im_eq_zero_and_re_le hr hd hm).1

/-- For degree at least two, differentiation cannot increase the largest root. -/
private theorem maxRealRoot_finiteFreeNormalizedDerivative_le (hr : p.IsRealRooted)
    (hd : 2 ≤ p.natDegree) : p.finiteFreeNormalizedDerivative.maxRealRoot ≤ p.maxRealRoot := by
  have hd₀ : 0 < p.natDegree := by omega
  have hq : 0 < p.finiteFreeNormalizedDerivative.natDegree := by
    rw [natDegree_finiteFreeNormalizedDerivative]
    omega
  obtain ⟨r, hrq, hrr⟩ := exists_root_re_eq_maxRealRoot (roots_ne_zero_of_natDegree_pos hq)
  rw [roots_finiteFreeNormalizedDerivative hd₀] at hrq
  rw [← hrr]
  exact (derivative_root_im_eq_zero_and_re_le hr hd₀ hrq).2

private theorem hasDerivAt_inv_sum (s : Multiset ℂ) {z : ℂ} (hz : ∀ r ∈ s, z ≠ r) :
    HasDerivAt (fun y ↦ (s.map fun r ↦ (y - r)⁻¹).sum)
      (-(s.map fun r ↦ ((z - r)⁻¹) ^ 2).sum) z := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.map_zero, Multiset.sum_zero, neg_zero] using hasDerivAt_const z (0 : ℂ)
  | cons r s ih =>
    have hne : z - r ≠ 0 := sub_ne_zero.mpr (hz r (Multiset.mem_cons_self _ _))
    have ht : HasDerivAt (fun y ↦ (y - r)⁻¹) (-((z - r)⁻¹) ^ 2) z := by
      simpa only [neg_one_mul, div_eq_mul_inv, inv_pow, one_mul] using
        ((hasDerivAt_id' z).sub_const r).fun_inv hne
    simpa only [Multiset.map_cons, Multiset.sum_cons, neg_add] using
      ht.fun_add (ih (fun w hw ↦ hz w (Multiset.mem_cons_of_mem hw)))

/-- The derivative barrier is `Φₚ(x) - Σ (x - r)⁻² / Φₚ(x)` to the right of the roots. -/
private theorem rootBarrier_finiteFreeNormalizedDerivative (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 0 < p.natDegree) (hx : p.maxRealRoot < x) :
    p.finiteFreeNormalizedDerivative.rootBarrier x =
      p.rootBarrier x - (p.roots.map fun r ↦ ((x - r.re)⁻¹) ^ 2).sum / p.rootBarrier x := by
  let z : ℂ := (x : ℂ)
  let A : ℂ := (p.rootBarrier x : ℂ)
  let S : ℂ := ((p.roots.map fun r ↦ ((x - r.re)⁻¹) ^ 2).sum : ℂ)
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (rootBarrier_pos hd hx).ne'
  have hz : p.eval z ≠ 0 := eval_ne_zero_to_right hp.ne_zero hx
  have hz' (r : ℂ) (hrp : r ∈ p.roots) : z ≠ r := by
    intro he
    exact hz (he.symm ▸ (mem_roots hp.ne_zero).mp hrp)
  have hr' : p.derivative.IsRealRooted := by
    intro r hm
    apply isRealRooted_finiteFreeNormalizedDerivative hr hd
    rwa [roots_finiteFreeNormalizedDerivative hd]
  have hinv : (p.roots.map fun r ↦ (z - r)⁻¹).sum = A := inv_sum_eq_rootBarrier hr
  have hsquare : (p.roots.map fun r ↦ ((z - r)⁻¹) ^ 2).sum = S := by
    dsimp [S]
    rw [sum_map_ofReal]
    congr 1
    exact Multiset.map_congr rfl fun r hm ↦ by
      simp only [z, sub_root_eq_ofReal hr hm, Complex.ofReal_pow, Complex.ofReal_inv]
  have hprod := (p.hasDerivAt z).fun_mul (hasDerivAt_inv_sum p.roots hz')
  have hnear : (fun y ↦ p.derivative.eval y) =ᶠ[𝓝 z]
      (fun y ↦ p.eval y * (p.roots.map fun r ↦ (y - r)⁻¹).sum) := by
    have hne : ∀ᶠ y in 𝓝 z, p.eval y ≠ 0 :=
      (p.hasDerivAt z).continuousAt.eventually (isOpen_ne.mem_nhds hz)
    filter_upwards [hne] with y hy
    exact eval_derivative_eq_eval_mul_inv_sum hy
  have hcalc := (p.derivative.hasDerivAt z).unique (hprod.congr_of_eventuallyEq hnear)
  rw [hinv, hsquare] at hcalc
  have hd₁ : p.derivative.eval z = p.eval z * A :=
    eval_derivative_eq_eval_mul_rootBarrier hp.ne_zero hr hx
  have hd₁nz : p.derivative.eval z ≠ 0 := by
    rw [hd₁]
    exact mul_ne_zero hz hA
  have hd₂ := eval_derivative_eq_eval_mul_inv_sum hd₁nz
  rw [inv_sum_eq_rootBarrier hr'] at hd₂
  rw [rootBarrier, roots_finiteFreeNormalizedDerivative hd, ← rootBarrier]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, Complex.ofReal_div]
  change (p.derivative.rootBarrier x : ℂ) = A - S / A
  apply mul_left_cancel₀ hd₁nz
  rw [← hd₂, hcalc, hd₁]
  field_simp [hA]
  ring

private theorem weighted_sum_sq_le {ι : Type*} (s : Multiset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hB : 0 < (s.map b).sum) :
    (s.map fun i ↦ a i * b i).sum ^ 2 ≤
      (s.map b).sum * (s.map fun i ↦ a i ^ 2 * b i).sum := by
  let B := (s.map b).sum
  let C := (s.map fun i ↦ a i * b i).sum
  let D := (s.map fun i ↦ a i ^ 2 * b i).sum
  let f := fun i ↦ b i * (B * a i - C) ^ 2
  have hf : 0 ≤ (s.map f).sum := by
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hy
    exact mul_nonneg (hb i hi) (sq_nonneg _)
  have hexpand : (s.map f).sum = B * (B * D - C ^ 2) := by
    calc
      _ = (s.map fun i ↦ (B ^ 2 * (a i ^ 2 * b i) + -(2 * B * C) * (a i * b i)) +
          C ^ 2 * b i).sum := by
        congr 1
        exact Multiset.map_congr rfl fun i _ ↦ by dsimp only [f]; ring
      _ = _ := by
        simp only [Multiset.sum_map_add, Multiset.sum_map_mul_left]
        change B ^ 2 * D + -(2 * B * C) * C + C ^ 2 * B = _
        ring
  change C ^ 2 ≤ B * D
  apply sub_nonneg.mp
  apply (mul_le_mul_iff_of_pos_left hB).mp
  rw [mul_zero, ← hexpand]
  exact hf

private theorem maxRealRoot_lt_shifted_transform (hp : p.Monic) (hr : p.IsRealRooted)
    (hd : 2 ≤ p.natDegree) (hα : 0 < α) :
    p.maxRealRoot < (finiteFreeRootTransform α p).maxRealRoot - α := by
  have hd₀ : 0 < p.natDegree := by omega
  let t := (finiteFreeRootTransform α p).maxRealRoot
  have ht : p.maxRealRoot < t := maxRealRoot_lt_transform hp hr hd₀ hα
  have hφ : p.rootBarrier t = α⁻¹ := rootBarrier_maxRealRoot_transform hp hr hd₀ hα
  obtain ⟨r, hmem, hrr⟩ := exists_root_re_eq_maxRealRoot (roots_ne_zero_of_natDegree_pos hd₀)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : 2 ≤ p.roots.card := by rwa [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hs₀ : s ≠ 0 := by
    intro h
    simp [hs, h] at hcard
  have hspos : 0 < (s.map fun r ↦ (t - r.re)⁻¹).sum := by
    apply sum_map_pos_of_ne_zero hs₀
    intro w hw
    apply rootBarrier_term_pos ht
    rw [hs]
    exact Multiset.mem_cons_of_mem hw
  have hinv : (t - p.maxRealRoot)⁻¹ < α⁻¹ := by
    rw [← hφ, rootBarrier, hs, Multiset.map_cons, Multiset.sum_cons, hrr]
    linarith
  have hgap := (inv_lt_inv₀ (sub_pos.mpr ht) hα).mp hinv
  linarith

/-- The normalized derivative's largest transform root is at least `α` to the left of the
original polynomial's largest transform root. -/
private theorem maxRealRoot_transform_normalizedDerivative_add_le (hp : p.Monic)
    (hr : p.IsRealRooted) (hd : 2 ≤ p.natDegree) (hα : 0 < α) :
    (finiteFreeRootTransform α p.finiteFreeNormalizedDerivative).maxRealRoot + α ≤
      (finiteFreeRootTransform α p).maxRealRoot := by
  have hd₀ : 0 < p.natDegree := by omega
  let q := p.finiteFreeNormalizedDerivative
  let t := (finiteFreeRootTransform α p).maxRealRoot
  let x := t - α
  have ht : p.maxRealRoot < t := maxRealRoot_lt_transform hp hr hd₀ hα
  have hx : p.maxRealRoot < x := maxRealRoot_lt_shifted_transform hp hr hd hα
  let a : ℂ → ℝ := fun r ↦ (x - r.re)⁻¹
  let b : ℂ → ℝ := fun r ↦ (t - r.re)⁻¹
  let A := p.rootBarrier x
  let B := p.rootBarrier t
  let M := (p.roots.map fun r ↦ a r * b r).sum
  let D := (p.roots.map fun r ↦ a r ^ 2 * b r).sum
  let S := (p.roots.map fun r ↦ a r ^ 2).sum
  have hB : B = α⁻¹ := rootBarrier_maxRealRoot_transform hp hr hd₀ hα
  have hαB : α * B = 1 := by rw [hB, mul_inv_cancel₀ hα.ne']
  have hApos : 0 < A := rootBarrier_pos hd₀ hx
  have hBpos : 0 < B := rootBarrier_pos hd₀ ht
  have hpoint (r : ℂ) (hm : r ∈ p.roots) : a r = b r + α * (a r * b r) := by
    have hxr : 0 < x - r.re := sub_pos.mpr ((root_re_le_maxRealRoot hm).trans_lt hx)
    have htr : 0 < t - r.re := sub_pos.mpr ((root_re_le_maxRealRoot hm).trans_lt ht)
    dsimp only [a, b]
    field_simp [hxr.ne', htr.ne']
    dsimp only [x]
    ring
  have hA : A = B + α * M := by
    change (p.roots.map a).sum = (p.roots.map b).sum + α * M
    dsimp only [M]
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
    congr 1
    exact Multiset.map_congr rfl hpoint
  have hS : S = M + α * D := by
    dsimp only [S, M, D]
    rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
    congr 1
    exact Multiset.map_congr rfl fun r hm ↦ calc
      a r ^ 2 = a r * a r := sq _
      _ = a r * (b r + α * (a r * b r)) := congrArg (a r * ·) (hpoint r hm)
      _ = _ := by ring
  have hCS : M ^ 2 ≤ B * D :=
    weighted_sum_sq_le p.roots a b (fun _ h ↦ (rootBarrier_term_pos ht h).le) hBpos
  have hD : α * M ^ 2 ≤ D := by
    simpa only [← mul_assoc, hαB, one_mul] using mul_le_mul_of_nonneg_left hCS hα.le
  have hbound : (A - B) * A ≤ S := by
    calc
      (A - B) * A = M + α * (α * M ^ 2) := by
        rw [hA]
        calc
          _ = (α * B) * M + α * (α * M ^ 2) := by ring
          _ = _ := by rw [hαB, one_mul]
      _ ≤ M + α * D := add_le_add le_rfl (mul_le_mul_of_nonneg_left hD hα.le)
      _ = S := hS.symm
  have hφq : q.rootBarrier x ≤ α⁻¹ := by
    rw [rootBarrier_finiteFreeNormalizedDerivative hp hr hd₀ hx, ← hB]
    change A - S / A ≤ B
    exact sub_le_comm.mp ((le_div_iff₀ hApos).mpr hbound)
  have hqx : q.maxRealRoot < x := (maxRealRoot_finiteFreeNormalizedDerivative_le hr hd).trans_lt hx
  have hdq : 0 < q.natDegree := by
    change 0 < p.finiteFreeNormalizedDerivative.natDegree
    rw [natDegree_finiteFreeNormalizedDerivative]
    omega
  have hqbound : (finiteFreeRootTransform α q).maxRealRoot ≤ x := by
    by_contra! hlt
    have hless := rootBarrier_strictAntiOn hdq hqx (hqx.trans hlt) hlt
    rw [rootBarrier_maxRealRoot_transform (monic_finiteFreeNormalizedDerivative hp hd₀)
      (isRealRooted_finiteFreeNormalizedDerivative hr hd₀) hdq hα] at hless
    exact hφq.not_gt hless
  exact le_sub_iff_add_le.mp hqbound

/-- The product of the root factors with the given gaps from `t`, on a finite support. -/
private noncomputable def gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) : ℂ[X] :=
  ∏ i ∈ s, (X - C ((t - a i : ℝ) : ℂ))

/-- The monic polynomial whose roots are `t - a i`, with multiplicity. -/
private noncomputable def gapPolynomial {n : ℕ} (t : ℝ) (a : Fin n → ℝ) : ℂ[X] :=
  gapPolynomialOn t Finset.univ a

private theorem monic_gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) :
    (gapPolynomialOn t s a).Monic :=
  monic_prod_X_sub_C _ _

private theorem natDegree_gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) :
    (gapPolynomialOn t s a).natDegree = s.card := by
  rw [gapPolynomialOn, natDegree_prod_of_monic s _ (fun _ _ ↦ monic_X_sub_C _)]
  simp only [natDegree_X_sub_C]
  simp

private theorem monic_gapPolynomial {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    (gapPolynomial t a).Monic := monic_gapPolynomialOn _ _ _

private theorem natDegree_gapPolynomial {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    (gapPolynomial t a).natDegree = n := by
  simp [gapPolynomial, natDegree_gapPolynomialOn]

private theorem roots_gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) :
    (gapPolynomialOn t s a).roots = s.val.map (fun i ↦ ((t - a i : ℝ) : ℂ)) := by
  have h := (monic_gapPolynomialOn t s a).ne_zero
  rw [gapPolynomialOn] at h ⊢
  rw [roots_prod _ _ h]
  simp_rw [roots_X_sub_C]
  rw [Multiset.bind_singleton]

private theorem isRealRooted_gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) :
    (gapPolynomialOn t s a).IsRealRooted := by
  intro z hz
  rw [roots_gapPolynomialOn] at hz
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
  exact Complex.ofReal_im _

private theorem maxRealRoot_gapPolynomialOn_lt {ι : Type*} {t : ℝ} {s : Finset ι} {a : ι → ℝ}
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) :
    (gapPolynomialOn t s a).maxRealRoot < t := by
  have hdeg : 0 < (gapPolynomialOn t s a).natDegree := by
    rw [natDegree_gapPolynomialOn]
    exact Finset.card_pos.mpr hs
  obtain ⟨z, hz, hmax⟩ :=
    exists_root_re_eq_maxRealRoot (roots_ne_zero_of_natDegree_pos hdeg)
  rw [← hmax]
  rw [roots_gapPolynomialOn] at hz
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
  rw [Complex.ofReal_re]
  exact sub_lt_self t (ha i hi)

private theorem isRealRooted_gapPolynomial {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    (gapPolynomial t a).IsRealRooted :=
  isRealRooted_gapPolynomialOn t Finset.univ a

private theorem maxRealRoot_gapPolynomial_lt {n : ℕ} {t : ℝ} {a : Fin n → ℝ} (hn : 0 < n)
    (ha : ∀ i, 0 < a i) : (gapPolynomial t a).maxRealRoot < t :=
  maxRealRoot_gapPolynomialOn_lt ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ ha i)

/-- The root reciprocal sum of a gap product, counting every occurrence. -/
private theorem sum_inv_roots_gapPolynomialOn {ι : Type*} (t : ℝ) (s : Finset ι) (a : ι → ℝ) :
    ((gapPolynomialOn t s a).roots.map (fun z ↦ (t - z.re)⁻¹)).sum =
      ∑ k ∈ s, (a k)⁻¹ := by
  rw [roots_gapPolynomialOn, Multiset.map_map]
  simp

private theorem sum_inv_roots_gapPolynomial {n : ℕ} (t : ℝ) (a : Fin n → ℝ) :
    ((gapPolynomial t a).roots.map (fun z ↦ (t - z.re)⁻¹)).sum = ∑ k, (a k)⁻¹ :=
  sum_inv_roots_gapPolynomialOn t Finset.univ a

private theorem gapPolynomial_const {n : ℕ} (t g : ℝ) :
    gapPolynomial t (fun _ : Fin n ↦ g) = (X - C ((t - g : ℝ) : ℂ)) ^ n := by
  simp [gapPolynomial, gapPolynomialOn]

/-- Coefficients depend continuously on the gap coordinates. -/
private theorem continuous_gapPolynomialOn_coeff {ι : Type*} (t : ℝ) (s : Finset ι) (m : ℕ) :
    Continuous (fun a : ι → ℝ ↦ (gapPolynomialOn t s a).coeff m) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [gapPolynomialOn, Finset.prod_empty]
    exact continuous_const
  | @insert i s hi ih =>
    simp only [gapPolynomialOn, Finset.prod_insert hi, coeff_mul, coeff_sub, coeff_X, coeff_C]
    refine continuous_finsetSum _ (fun j _ ↦ ?_)
    have h : Continuous (fun a : ι → ℝ ↦ ((t - a i : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_apply i))
    have hj : Continuous (fun a : ι → ℝ ↦ (gapPolynomialOn t s a).coeff j.2) := ih j.2
    change Continuous (fun a : ι → ℝ ↦
      ((if 1 = j.1 then (1 : ℂ) else 0) - (if j.1 = 0 then ((t - a i : ℝ) : ℂ) else 0)) *
        (gapPolynomialOn t s a).coeff j.2)
    have hz : Continuous (fun a : ι → ℝ ↦
        if j.1 = 0 then ((t - a i : ℝ) : ℂ) else 0) := by
      by_cases hzero : j.1 = 0
      · simpa only [ite_eq_left hzero] using h
      · simp only [ite_eq_right hzero]
        exact continuous_const
    exact (continuous_const.sub hz).mul hj

private theorem continuous_gapPolynomial_coeff {n : ℕ} (t : ℝ) (m : ℕ) :
    Continuous (fun a : Fin n → ℝ ↦ (gapPolynomial t a).coeff m) :=
  continuous_gapPolynomialOn_coeff t Finset.univ m

private theorem exists_gapPolynomial_of_multiset (t : ℝ) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, z.im = 0 ∧ z.re < t) :
    ∃ a : Fin s.card → ℝ, (∀ i, 0 < a i) ∧
      (s.map (fun z ↦ X - C z)).prod = gapPolynomial t a := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero]
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, gapPolynomial, gapPolynomialOn,
      Fin.prod_univ_zero]
  | cons z s ih =>
    obtain ⟨a, ha, hprod⟩ := ih (fun w hw ↦ hs w (by simp [hw]))
    have hz := hs z (by simp)
    have hroot : ((t - (t - z.re) : ℝ) : ℂ) = z := by
      rw [show t - (t - z.re) = z.re by ring]
      apply Complex.ext <;> simp [hz.1]
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    refine ⟨Fin.cases (t - z.re) a, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using sub_pos.mpr hz.2
      · simpa using ha j
    · rw [hprod]
      change (X - C z) * (∏ i : Fin s.card, (X - C ((t - a i : ℝ) : ℂ))) =
        ∏ i : Fin (s.card + 1), (X - C ((t - Fin.cases (t - z.re) a i : ℝ) : ℂ))
      rw [Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, hroot]

/-- Monic real-rooted polynomials below `t` admit a positive gap representation. -/
private theorem exists_gapPolynomial {n : ℕ} {p : ℂ[X]} {t : ℝ} (hp : p.Monic)
    (hr : p.IsRealRooted) (hd : p.natDegree = n) (ht : p.maxRealRoot < t) :
    ∃ a : Fin n → ℝ, (∀ i, 0 < a i) ∧ p = gapPolynomial t a := by
  have hcard := ((IsAlgClosed.splits p).natDegree_eq_card_roots).symm.trans hd
  have h := exists_gapPolynomial_of_multiset t p.roots
    (fun z hz ↦ ⟨hr z hz, (root_re_le_maxRealRoot hz).trans_lt ht⟩)
  rw [hcard, ← (IsAlgClosed.splits p).eq_prod_roots_of_monic hp] at h
  exact h

/-- The harmonic mean of the two gaps being pinched. -/
private noncomputable def harmonicGap (a b : ℝ) : ℝ := 2 * a * b / (a + b)

private theorem harmonicGap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < harmonicGap a b := by
  unfold harmonicGap
  positivity

private theorem harmonicGap_eq_swap (a b : ℝ) : harmonicGap a b = harmonicGap b a := by
  unfold harmonicGap
  rw [add_comm a b]
  ring

private theorem harmonicGap_le_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    a ≤ harmonicGap a b ∧ harmonicGap a b ≤ b := by
  unfold harmonicGap
  constructor
  · apply (le_div_iff₀ (add_pos ha hb)).mpr
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hab)]
  · apply (div_le_iff₀ (add_pos ha hb)).mpr
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hab)]

private theorem harmonicGap_mem_Icc {l r a b : ℝ} (hl : 0 < l)
    (ha : a ∈ Set.Icc l r) (hb : b ∈ Set.Icc l r) : harmonicGap a b ∈ Set.Icc l r := by
  obtain hab | hba := le_total a b
  · obtain ⟨h₁, h₂⟩ := harmonicGap_le_pair (hl.trans_le ha.1) (hl.trans_le hb.1) hab
    exact ⟨ha.1.trans h₁, h₂.trans hb.2⟩
  · rw [harmonicGap_eq_swap]
    obtain ⟨h₁, h₂⟩ := harmonicGap_le_pair (hl.trans_le hb.1) (hl.trans_le ha.1) hba
    exact ⟨hb.1.trans h₁, h₂.trans ha.2⟩

private theorem harmonicGap_slack_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < a + b - 2 * harmonicGap a b := by
  have h : a + b - 2 * harmonicGap a b = (a - b) ^ 2 / (a + b) := by
    unfold harmonicGap
    field_simp
    ring
  rw [h]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (add_pos ha hb)

private theorem inv_harmonicGap_add_inv_harmonicGap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (harmonicGap a b)⁻¹ + (harmonicGap a b)⁻¹ = a⁻¹ + b⁻¹ := by
  have hab : 0 < a + b := add_pos ha hb
  unfold harmonicGap
  field_simp
  ring

private theorem inv_half_harmonicGap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (harmonicGap a b / 2)⁻¹ = a⁻¹ + b⁻¹ := by
  have hab : 0 < a + b := add_pos ha hb
  unfold harmonicGap
  field_simp
  ring

/-- Replace the two gaps at `i` and `j` by their harmonic mean. -/
private noncomputable def pinchGaps {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i j : ι) : ι → ℝ :=
  Function.update (Function.update a i (harmonicGap (a i) (a j))) j (harmonicGap (a i) (a j))

/-- Replace the gap at `j` by half the harmonic mean; use on a support with `i` erased. -/
private noncomputable def dropGaps {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i j : ι) : ι → ℝ :=
  Function.update a j (harmonicGap (a i) (a j) / 2)

section Pinch

variable {ι : Type*} [DecidableEq ι] {i j : ι} {s : Finset ι} {a : ι → ℝ}

@[simp] private theorem pinchGaps_left (hij : i ≠ j) :
    pinchGaps a i j i = harmonicGap (a i) (a j) := by simp [pinchGaps, hij]

@[simp] private theorem pinchGaps_right :
    pinchGaps a i j j = harmonicGap (a i) (a j) := by simp [pinchGaps]

private theorem pinchGaps_other {k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    pinchGaps a i j k = a k := by simp [pinchGaps, hki, hkj]

@[simp] private theorem dropGaps_right :
    dropGaps a i j j = harmonicGap (a i) (a j) / 2 := by simp [dropGaps]

private theorem dropGaps_other {k : ι} (hkj : k ≠ j) : dropGaps a i j k = a k := by
  simp [dropGaps, hkj]

private theorem pinchGaps_mem_Icc {l r : ℝ} (hl : 0 < l) (hi : i ∈ s) (hj : j ∈ s)
    (ha : ∀ k ∈ s, a k ∈ Set.Icc l r) : ∀ k ∈ s, pinchGaps a i j k ∈ Set.Icc l r := by
  intro k hk
  have h := harmonicGap_mem_Icc hl (ha i hi) (ha j hj)
  rcases eq_or_ne k j with rfl | hkj
  · simpa only [pinchGaps_right] using h
  rcases eq_or_ne k i with rfl | hki
  · simpa only [pinchGaps_left hkj] using h
  rw [pinchGaps_other hki hkj]
  exact ha k hk

private theorem dropGaps_pos (hi : i ∈ s) (hj : j ∈ s) (ha : ∀ k ∈ s, 0 < a k) :
    ∀ k ∈ s.erase i, 0 < dropGaps a i j k := by
  intro k hk
  rcases eq_or_ne k j with rfl | hkj
  · rw [dropGaps_right]
    exact div_pos (harmonicGap_pos (ha _ hi) (ha _ hj)) (by norm_num)
  · rw [dropGaps_other hkj]
    exact ha k (Finset.mem_of_mem_erase hk)

private theorem prod_pair_erase {M : Type*} [CommMonoid M] (f : ι → M) (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) :
    ∏ k ∈ s, f k = (f i * f j) * ∏ k ∈ (s.erase i).erase j, f k := by
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [← Finset.mul_prod_erase s f hi, ← Finset.mul_prod_erase (s.erase i) f hj', mul_assoc]

private theorem sum_pair_erase (f : ι → ℝ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∑ k ∈ s, f k = (f i + f j) + ∑ k ∈ (s.erase i).erase j, f k := by
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase (s.erase i) f hj', add_assoc]

private theorem sum_pinchGaps_lt (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) (haij : a i ≠ a j) :
    (∑ k ∈ s, pinchGaps a i j k) < ∑ k ∈ s, a k := by
  rw [sum_pair_erase _ hi hj hij, sum_pair_erase a hi hj hij, pinchGaps_left hij, pinchGaps_right]
  have hrest : ∑ k ∈ (s.erase i).erase j, pinchGaps a i j k =
      ∑ k ∈ (s.erase i).erase j, a k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact pinchGaps_other (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      (Finset.mem_erase.mp hk).1
  rw [hrest]
  linarith only [harmonicGap_slack_pos hai haj haij]

private theorem sum_inv_pinchGaps (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    (∑ k ∈ s, (pinchGaps a i j k)⁻¹) = ∑ k ∈ s, (a k)⁻¹ := by
  rw [sum_pair_erase _ hi hj hij, sum_pair_erase (fun k ↦ (a k)⁻¹) hi hj hij,
    pinchGaps_left hij, pinchGaps_right, inv_harmonicGap_add_inv_harmonicGap hai haj]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [pinchGaps_other (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
    (Finset.mem_erase.mp hk).1]

private theorem sum_inv_dropGaps (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    (∑ k ∈ s.erase i, (dropGaps a i j k)⁻¹) = ∑ k ∈ s, (a k)⁻¹ := by
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [← Finset.add_sum_erase (s.erase i) (fun k ↦ (dropGaps a i j k)⁻¹) hj',
    sum_pair_erase _ hi hj hij, dropGaps_right, inv_half_harmonicGap hai haj]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ congrArg (fun x : ℝ ↦ x⁻¹)
    (dropGaps_other (Finset.mem_erase.mp hk).1)

private noncomputable def gapC : ℝ →+* ℂ[X] := C.comp Complex.ofRealHom

private noncomputable def gapFactor (t a : ℝ) : ℂ[X] := X - C ((t - a : ℝ) : ℂ)

private theorem gapFactor_eq (t a : ℝ) : gapFactor t a = X - gapC t + gapC a := by
  change X - gapC (t - a) = X - gapC t + gapC a
  rw [map_sub]
  ring

private theorem gapFactor_pair (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let u := harmonicGap a b
    let c := a + b - 2 * u
    gapFactor t a * gapFactor t b =
      gapFactor t u * gapFactor t u + gapC c * gapFactor t (u / 2) := by
  let u := harmonicGap a b
  let c := a + b - 2 * u
  change gapFactor t a * gapFactor t b =
    gapFactor t u * gapFactor t u + gapC c * gapFactor t (u / 2)
  have hm : a * b = (a + b) * (u / 2) := by
    have hab : 0 < a + b := add_pos ha hb
    dsimp [u, harmonicGap]
    field_simp
  have h₀ : a * b - u * u = c * (u / 2) := by
    dsimp only [c]
    nlinarith only [hm]
  have hconstant := congrArg gapC h₀
  simp only [map_sub, map_mul] at hconstant
  have hlinear := congrArg gapC (show a + b - (u + u) = c by dsimp [c]; ring)
  simp only [map_sub, map_add] at hlinear
  simp only [gapFactor_eq]
  let y : ℂ[X] := X - gapC t
  change (y + gapC a) * (y + gapC b) =
    (y + gapC u) * (y + gapC u) + gapC c * (y + gapC (u / 2))
  calc
    _ = (y + gapC u) * (y + gapC u) +
        ((gapC a + gapC b - (gapC u + gapC u)) * y + (gapC a * gapC b - gapC u * gapC u)) := by
      ring
    _ = _ := by rw [hlinear, hconstant]; ring

/-- A gap product is the sum of its pinched product and a positive multiple (for unequal
positive gaps) of the reduced product. The constant multiplier is the decrease in gap sum. -/
private theorem gapPolynomialOn_pinch (t : ℝ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    gapPolynomialOn t s a = gapPolynomialOn t s (pinchGaps a i j) +
      C ((a i + a j - 2 * harmonicGap (a i) (a j) : ℝ) : ℂ) *
        gapPolynomialOn t (s.erase i) (dropGaps a i j) := by
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  change (∏ k ∈ s, gapFactor t (a k)) = (∏ k ∈ s, gapFactor t (pinchGaps a i j k)) +
    gapC (a i + a j - 2 * harmonicGap (a i) (a j)) * ∏ k ∈ s.erase i, gapFactor t (dropGaps a i j k)
  rw [prod_pair_erase _ hi hj hij, prod_pair_erase _ hi hj hij, pinchGaps_left hij, pinchGaps_right,
    ← Finset.mul_prod_erase (s.erase i) (fun k ↦ gapFactor t (dropGaps a i j k)) hj',
    dropGaps_right]
  have hp : ∏ k ∈ (s.erase i).erase j, gapFactor t (pinchGaps a i j k) =
      ∏ k ∈ (s.erase i).erase j, gapFactor t (a k) := by
    refine Finset.prod_congr rfl (fun k hk ↦ ?_)
    rw [pinchGaps_other (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      (Finset.mem_erase.mp hk).1]
  have hd : ∏ k ∈ (s.erase i).erase j, gapFactor t (dropGaps a i j k) =
      ∏ k ∈ (s.erase i).erase j, gapFactor t (a k) := by
    exact Finset.prod_congr rfl fun k hk ↦ congrArg (gapFactor t)
      (dropGaps_other (Finset.mem_erase.mp hk).1)
  rw [hp, hd, gapFactor_pair t hai haj]
  ring

private theorem gapPolynomial_pinch {n : ℕ} {a : Fin n → ℝ} {i j : Fin n} (t : ℝ) (hij : i ≠ j)
    (hai : 0 < a i) (haj : 0 < a j) :
    gapPolynomial t a = gapPolynomial t (pinchGaps a i j) +
      C ((a i + a j - 2 * harmonicGap (a i) (a j) : ℝ) : ℂ) *
        gapPolynomialOn t (Finset.univ.erase i) (dropGaps a i j) :=
  gapPolynomialOn_pinch t (Finset.mem_univ i) (Finset.mem_univ j) hij hai haj

end Pinch

/-- Every positive gap in a family is at least the reciprocal of the full reciprocal sum. -/
private theorem inv_sum_inv_le_gap {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (hb : 0 < b)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, (a i)⁻¹ = b) (i : Fin n) : b⁻¹ ≤ a i := by
  have hi : (a i)⁻¹ ≤ b := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ inv_nonneg.mpr (ha j).le) (Finset.mem_univ i)
  rw [← inv_inv (a i)]
  exact (inv_le_inv₀ hb (inv_pos.mpr (ha i))).mpr hi

/-- Among gap polynomials in a closed positive box with fixed reciprocal sum and `F ≤ 0`,
a minimizer of the gap sum exists if the feasible set is nonempty and applying `F` to the gap
polynomial is continuous in the gap coordinates. -/
private theorem exists_gapPolynomial_minimizer {n : ℕ} {l r b t : ℝ} (hl : 0 < l)
    {F : ℂ[X] → ℝ} (hF : Continuous (fun a : Fin n → ℝ ↦ F (gapPolynomial t a)))
    {a₀ : Fin n → ℝ} (ha₀ : ∀ i, a₀ i ∈ Set.Icc l r) (hb₀ : ∑ i, (a₀ i)⁻¹ = b)
    (hF₀ : F (gapPolynomial t a₀) ≤ 0) :
    ∃ a : Fin n → ℝ, (∀ i, a i ∈ Set.Icc l r) ∧ (∑ i, (a i)⁻¹ = b) ∧
      F (gapPolynomial t a) ≤ 0 ∧
        ∀ a' : Fin n → ℝ, (∀ i, a' i ∈ Set.Icc l r) → (∑ i, (a' i)⁻¹ = b) →
          F (gapPolynomial t a') ≤ 0 → (∑ i, a i) ≤ ∑ i, a' i := by
  let B : Set (Fin n → ℝ) := Set.Icc (fun _ ↦ l) (fun _ ↦ r)
  -- Replacing each gap by its maximum with `l` removes reciprocal poles off the box.
  let clipped (a : Fin n → ℝ) : ℝ := ∑ i, (max l (a i))⁻¹
  have hclip : Continuous clipped := by
    refine continuous_finsetSum _ (fun i _ ↦ ?_)
    exact (continuous_const.max (continuous_apply i)).inv₀
      (fun a ↦ (hl.trans_le (le_max_left l (a i))).ne')
  let S := B ∩ (clipped ⁻¹' ({b} : Set ℝ) ∩ (fun a ↦ F (gapPolynomial t a)) ⁻¹' Set.Iic 0)
  have hS : IsCompact S :=
    isCompact_Icc.inter_right ((isClosed_singleton.preimage hclip).inter (isClosed_Iic.preimage hF))
  have hbox (a : Fin n → ℝ) : a ∈ B ↔ ∀ i, a i ∈ Set.Icc l r := by
    change ((∀ i, l ≤ a i) ∧ (∀ i, a i ≤ r)) ↔ ∀ i, l ≤ a i ∧ a i ≤ r
    exact forall_and.symm
  have hclip_eq (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc l r) :
      clipped a = ∑ i, (a i)⁻¹ :=
    Finset.sum_congr rfl (fun i _ ↦ by rw [max_eq_right (ha i).1])
  have hmem (a : Fin n → ℝ) : a ∈ S ↔
      (∀ i, a i ∈ Set.Icc l r) ∧ (∑ i, (a i)⁻¹ = b) ∧ F (gapPolynomial t a) ≤ 0 := by
    change (a ∈ B ∧ clipped a = b ∧ F (gapPolynomial t a) ≤ 0) ↔ _
    rw [hbox]
    constructor
    · rintro ⟨ha, hb, hf⟩
      exact ⟨ha, (hclip_eq a ha).symm.trans hb, hf⟩
    · rintro ⟨ha, hb, hf⟩
      exact ⟨ha, (hclip_eq a ha).trans hb, hf⟩
  have hsum : Continuous (fun a : Fin n → ℝ ↦ ∑ i, a i) :=
    continuous_finsetSum _ (fun i _ ↦ continuous_apply i)
  obtain ⟨a, ha, hmin⟩ :=
    hS.exists_isMinOn ⟨a₀, (hmem a₀).mpr ⟨ha₀, hb₀, hF₀⟩⟩ hsum.continuousOn
  obtain ⟨hboxa, hba, hFa⟩ := (hmem a).mp ha
  exact ⟨a, hboxa, hba, hFa, fun a' ha' hb' hf' ↦ hmin ((hmem a').mpr ⟨ha', hb', hf'⟩)⟩

private lemma continuous_coeff_convolution {ι : Type*} [TopologicalSpace ι] {f : ι → ℂ[X]}
    (hf : ∀ i, Continuous fun x ↦ (f x).coeff i) (n k : ℕ) (q : ℂ[X]) :
    Continuous fun x ↦ (finiteFreeAdditiveConvolution n (f x) q).coeff k := by
  simp only [finiteFreeAdditiveConvolution, finsetSum_coeff, coeff_C_mul_X_pow]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  by_cases hj : k = n - j
  · simp only [ite_eq_left hj]
    exact continuous_finsetSum _ fun ij _ ↦
      (continuous_const.mul (hf (n - ij.1))).mul continuous_const
  · simp only [ite_eq_right hj]
    exact continuous_const

private lemma continuous_re_eval_U_convolution {ι : Type*} [TopologicalSpace ι] {f : ι → ℂ[X]}
    (hf : ∀ i, Continuous fun x ↦ (f x).coeff i) (n : ℕ) (q : ℂ[X]) (a z : ℂ) :
    Continuous fun x ↦ ((finiteFreeAdditiveConvolution n (f x) q -
      C a * (finiteFreeAdditiveConvolution n (f x) q).derivative).eval z).re := by
  let r (x : ι) := finiteFreeAdditiveConvolution n (f x) q
  have hr (x : ι) := natDegree_convolution_le n (f x) q
  have hrd (x : ι) : (r x).derivative.natDegree < n + 1 :=
    ((natDegree_derivative_le (r x)).trans (Nat.sub_le _ _)).trans_lt (Nat.lt_succ_of_le (hr x))
  have hev (u : ι) : (r u).eval z = ∑ k ∈ Finset.range (n + 1), (r u).coeff k * z ^ k :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (hr u)) z
  have hder (u : ι) : (r u).derivative.eval z =
      ∑ k ∈ Finset.range (n + 1), ((r u).coeff (k + 1) * (k + 1)) * z ^ k := by
    rw [eval_eq_sum_range' (hrd u) z]
    simp only [coeff_derivative]
  have h₁ : Continuous fun u ↦ (r u).eval z := by
    simp_rw [hev]
    exact continuous_finsetSum _ fun k _ ↦
      (continuous_coeff_convolution hf n k q).mul continuous_const
  have h₂ : Continuous fun u ↦ (r u).derivative.eval z := by
    simp_rw [hder]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_coeff_convolution hf n (k + 1) q).mul continuous_const).mul continuous_const
  simpa only [Function.comp_def, Pi.sub_apply, Pi.mul_apply, r, eval_sub, eval_mul, eval_C] using
    Complex.continuous_re.comp (h₁.sub (continuous_const.mul (f := fun _ : ι ↦ a) h₂))

private lemma power_mem_root_iff {n : ℕ} (hn : 0 < n) (a : ℂ) (z : ℂ) :
    z ∈ ((X - C a) ^ n).roots ↔ z = a := by
  rw [mem_roots (pow_ne_zero n (X_sub_C_ne_zero a))]
  change ((X - C a) ^ n).eval z = 0 ↔ z = a
  simp [hn.ne', sub_eq_zero]

private lemma transform_power_max {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    (finiteFreeRootTransform α ((X - C (a : ℂ)) ^ n)).maxRealRoot = a + n * α := by
  let p : ℂ[X] := (X - C (a : ℂ)) ^ n
  have pd : p.natDegree = n := by simp [p, natDegree_pow]
  have pm : p.Monic := (monic_X_sub_C _).pow _
  have hr (z : ℂ) (hz : z ∈ p.roots) : z = (a : ℂ) := (power_mem_root_iff hn _ _).mp hz
  have pr : p.IsRealRooted := fun z hz ↦ by rw [hr z hz, Complex.ofReal_im]
  have hmax : p.maxRealRoot = a := by
    obtain ⟨z, hz, he⟩ := exists_root_re_eq_maxRealRoot (p := p)
      (roots_ne_zero_of_natDegree_pos (by simpa only [pd] using hn))
    rw [hr z hz, Complex.ofReal_re] at he
    exact he.symm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply maxRealRoot_transform_eq_of_rootBarrier pm pr (by simpa only [pd] using hn) hα
  · rw [hmax]
    linarith [mul_pos hn' hα]
  · have hcard : p.roots.card = n :=
      ((IsAlgClosed.splits p).natDegree_eq_card_roots).symm.trans pd
    unfold rootBarrier
    rw [Multiset.map_congr rfl (fun z hz ↦ show (a + (n : ℝ) * α - z.re)⁻¹ =
        ((n : ℝ) * α)⁻¹ by rw [hr z hz, Complex.ofReal_re, add_sub_cancel_left])]
    rw [multiset_sum_eq_indexed]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Multiset.length_toList,
      hcard, nsmul_eq_mul]
    field_simp

private lemma eval_transform_convolution_power_pos {n : ℕ} {α x a : ℝ}
    {p : ℂ[X]} (pm : p.Monic) (pr : p.IsRealRooted) (pd : p.natDegree = n)
    (hx : (finiteFreeRootTransform α p).maxRealRoot + a < x) :
    0 < ((finiteFreeRootTransform α
      (finiteFreeAdditiveConvolution n p ((X - C (a : ℂ)) ^ n))).eval (x : ℂ)).re := by
  change 0 < ((finiteFreeAdditiveConvolution n p ((X - C (a : ℂ)) ^ n) - C (α : ℂ) *
    (finiteFreeAdditiveConvolution n p ((X - C (a : ℂ)) ^ n)).derivative).eval (x : ℂ)).re
  rw [← convolution_sub_C_mul_derivative_left pd.le]
  change 0 < ((finiteFreeAdditiveConvolution n (finiteFreeRootTransform α p)
    ((X - C (a : ℂ)) ^ n)).eval (x : ℂ)).re
  rw [eval_convolution_power (by rw [natDegree_finiteFreeRootTransform, pd])]
  rw [← Complex.ofReal_sub]
  exact eval_re_pos_of_maxRealRoot_lt (monic_finiteFreeRootTransform pm α)
    (isRealRooted_finiteFreeRootTransform pm pr α) (by linarith)

private lemma maxRealRoot_le_of_upper_pos {p : ℂ[X]} (pm : p.Monic) (pr : p.IsRealRooted)
    (pd : 0 < p.natDegree) {T : ℝ} (h : ∀ x : ℝ, T < x → 0 < (p.eval (x : ℂ)).re) :
    p.maxRealRoot ≤ T := by
  by_contra! hx
  have hzero := (mem_roots pm.ne_zero).mp (coe_maxRealRoot_mem_roots pr pd)
  have hpos := h _ hx
  rw [hzero, Complex.zero_re] at hpos
  exact (lt_irrefl _ hpos)

-- It suffices to prove strict positivity strictly past the proposed upper bound.
private theorem eval_transform_convolution_pos {α : ℝ} (hα : 0 < α) (n : ℕ) :
    0 < n → ∀ {p q : ℂ[X]}, p.Monic → q.Monic → p.IsRealRooted → q.IsRealRooted →
      p.natDegree = n → q.natDegree = n → ∀ {x : ℝ},
      (finiteFreeRootTransform α p).maxRealRoot + (finiteFreeRootTransform α q).maxRealRoot <
        x + n * α →
      0 < ((finiteFreeRootTransform α (finiteFreeAdditiveConvolution n p q)).eval (x : ℂ)).re := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn p q pm qm pr qr pd qd x hx
    let t := (finiteFreeRootTransform α p).maxRealRoot
    let F (r : ℂ[X]) :=
      ((finiteFreeRootTransform α (finiteFreeAdditiveConvolution n r q)).eval (x : ℂ)).re
    change 0 < F p
    by_contra! hFp
    obtain ⟨a₀, ha₀, hpa₀⟩ := exists_gapPolynomial pm pr pd
      (maxRealRoot_lt_transform pm pr (by simpa only [pd] using hn) hα)
    have hb₀ : ∑ i, (a₀ i)⁻¹ = α⁻¹ := by
      have hbar : p.rootBarrier t = α⁻¹ :=
        rootBarrier_maxRealRoot_transform pm pr (by simpa only [pd] using hn) hα
      rw [hpa₀, rootBarrier, sum_inv_roots_gapPolynomial] at hbar
      exact hbar
    let M := ∑ i, a₀ i
    have hbox₀ (i : Fin n) : a₀ i ∈ Set.Icc α M :=
      ⟨by simpa using inv_sum_inv_le_gap (inv_pos.mpr hα) ha₀ hb₀ i,
        Finset.single_le_sum (fun j _ ↦ (ha₀ j).le) (Finset.mem_univ i)⟩
    have hFc : Continuous (fun a : Fin n → ℝ ↦ F (gapPolynomial t a)) :=
      continuous_re_eval_U_convolution (continuous_gapPolynomial_coeff t) n q (α : ℂ) (x : ℂ)
    obtain ⟨a, ha, hba, hFa, hmin⟩ :=
      exists_gapPolynomial_minimizer hα hFc hbox₀ hb₀ (hpa₀ ▸ hFp)
    have hap (i : Fin n) : 0 < a i := hα.trans_le (ha i).1
    have hta : (finiteFreeRootTransform α (gapPolynomial t a)).maxRealRoot = t := by
      apply maxRealRoot_transform_eq_of_rootBarrier (monic_gapPolynomial t a)
        (isRealRooted_gapPolynomial t a) (by rwa [natDegree_gapPolynomial]) hα
        (maxRealRoot_gapPolynomial_lt hn hap)
      exact (sum_inv_roots_gapPolynomial t a).trans hba
    by_cases hdistinct : ∃ i j : Fin n, a i ≠ a j
    · obtain ⟨i, j, hijGap⟩ := hdistinct
      have hij : i ≠ j := fun h ↦ hijGap (congrArg a h)
      have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      have hj : j ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      let s : Finset (Fin n) := Finset.univ.erase i
      have hjs : j ∈ s := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hsc : s.card = n - 1 := by simp [s, Finset.card_erase_of_mem hi]
      have hn' : 0 < n - 1 := by
        rw [← hsc]
        exact Finset.card_pos.mpr ⟨j, hjs⟩
      let a' := pinchGaps a i j
      let r := gapPolynomialOn t s (dropGaps a i j)
      let c := a i + a j - 2 * harmonicGap (a i) (a j)
      have hc : 0 < c := harmonicGap_slack_pos (hap i) (hap j) hijGap
      have hra : gapPolynomial t a = gapPolynomial t a' + C (c : ℂ) * r :=
        gapPolynomial_pinch t hij (hap i) (hap j)
      have hrm : r.Monic := monic_gapPolynomialOn _ _ _
      have hrr : r.IsRealRooted := isRealRooted_gapPolynomialOn _ _ _
      have hrd : r.natDegree = n - 1 := (natDegree_gapPolynomialOn _ _ _).trans hsc
      have hrb : r.rootBarrier t = α⁻¹ := by
        change (gapPolynomialOn t s (dropGaps a i j)).rootBarrier t = α⁻¹
        rw [rootBarrier, sum_inv_roots_gapPolynomialOn]
        exact (sum_inv_dropGaps hi hj hij (hap i) (hap j)).trans hba
      have htr : (finiteFreeRootTransform α r).maxRealRoot = t :=
        maxRealRoot_transform_eq_of_rootBarrier hrm hrr (by simpa only [hrd] using hn') hα
          (maxRealRoot_gapPolynomialOn_lt ⟨j, hjs⟩
            (dropGaps_pos hi hj fun k _ ↦ hap k)) hrb
      let q' := q.finiteFreeNormalizedDerivative
      have hq0 : 0 < q.natDegree := qd ▸ hn
      have hq2 : 2 ≤ q.natDegree := by omega
      have hqd' : q'.natDegree = n - 1 := by
        simp only [q', natDegree_finiteFreeNormalizedDerivative, qd]
      have hq' : (finiteFreeRootTransform α q').maxRealRoot + α ≤
          (finiteFreeRootTransform α q).maxRealRoot :=
        maxRealRoot_transform_normalizedDerivative_add_le qm qr hq2 hα
      have hx' : (finiteFreeRootTransform α r).maxRealRoot +
          (finiteFreeRootTransform α q').maxRealRoot < x + (↑(n - 1) : ℝ) * α := by
        rw [htr]
        have hcast : (↑(n - 1) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast (show n - 1 + 1 = n by omega)
        change t + _ < _ at hx
        rw [← hcast, add_mul, one_mul] at hx
        linarith only [hx, hq']
      have hdrop : finiteFreeAdditiveConvolution n r q =
          finiteFreeAdditiveConvolution (n - 1) r q' := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [convolution_drop_degree hrd.le]
        have hcast : (↑(n - 1) : ℂ) + 1 = (n : ℂ) := by
          exact_mod_cast (show n - 1 + 1 = n by omega)
        simp only [hcast, q', finiteFreeNormalizedDerivative, qd]
      have hFr : 0 < F r := by
        dsimp [F]
        rw [hdrop]
        exact ih (n - 1) (by omega) hn' hrm (monic_finiteFreeNormalizedDerivative qm hq0)
          hrr (isRealRooted_finiteFreeNormalizedDerivative qr hq0) hrd hqd' hx'
      have hFsum : F (gapPolynomial t a) = F (gapPolynomial t a') + c * F r := by
        have hrd' : (C (c : ℂ) * r).natDegree ≤ n :=
          (natDegree_C_mul_le _ _).trans (hrd.le.trans (Nat.sub_le _ _))
        have hpa' := (natDegree_gapPolynomial t a').le
        dsimp [F]
        conv_lhs => rw [hra, convolution_add_left hpa' hrd', convolution_C_mul_left
          (hrd.le.trans (Nat.sub_le _ _))]
        simp only [finiteFreeRootTransform, derivative_add, derivative_C_mul, eval_add, eval_sub,
          eval_mul, eval_C, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        ring
      have hFa' : F (gapPolynomial t a') ≤ 0 := by
        linarith [mul_pos hc hFr]
      have hbox (k : Fin n) : a' k ∈ Set.Icc α M :=
        pinchGaps_mem_Icc hα hi hj (fun l _ ↦ ha l) k (Finset.mem_univ k)
      have hsum := hmin a' hbox
        ((sum_inv_pinchGaps hi hj hij (hap i) (hap j)).trans hba) hFa'
      exact (not_lt_of_ge hsum) (sum_pinchGaps_lt hi hj hij (hap i) (hap j) hijGap)
    · have hsame (i j : Fin n) : a i = a j := by
        by_contra hab
        exact hdistinct ⟨i, j, hab⟩
      let i₀ : Fin n := ⟨0, hn⟩
      have hea : a = fun _ ↦ a i₀ := by
        funext i
        exact hsame i i₀
      have hep := (congrArg (gapPolynomial t) hea).trans (gapPolynomial_const t (a i₀))
      rw [hep, transform_power_max hn hα] at hta
      have hpos := eval_transform_convolution_power_pos qm qr qd
        (a := t - a i₀) (x := x) (α := α) (by change t + _ < _ at hx; linarith)
      apply (not_lt_of_ge hFa)
      dsimp [F]
      rw [hep, convolution_comm]
      exact hpos

/-- **Largest transformed root of finite free additive convolution.** For monic real-rooted
complex polynomials `p` and `q` of the same positive degree `n` and for `α > 0`, the largest root
of `Uα (p ⊞ₙ q)` plus `n * α` is at most the sum of the largest roots of `Uα p` and `Uα q`,
where `Uα p = p - α p'`. This is the inequality in
[MSS22, Theorem 4.3](https://arxiv.org/abs/1504.00350v2). -/
public theorem maxRealRoot_finiteFreeRootTransform_finiteFreeAdditiveConvolution_le
    {n : ℕ} {α : ℝ} {p q : ℂ[X]} (hn : 0 < n) (hα : 0 < α)
    (pr : p.IsRealRooted) (qr : q.IsRealRooted) (pm : p.Monic) (qm : q.Monic)
    (pd : p.natDegree = n) (qd : q.natDegree = n) :
    (finiteFreeRootTransform α (finiteFreeAdditiveConvolution n p q)).maxRealRoot + n * α ≤
      (finiteFreeRootTransform α p).maxRealRoot + (finiteFreeRootTransform α q).maxRealRoot := by
  have ⟨hm, hd⟩ := monic_convolution pm qm pd qd
  have hp := pr.finiteFreeAdditiveConvolution qr pm qm pd qd
  have hdeg : 0 < (finiteFreeRootTransform α (finiteFreeAdditiveConvolution n p q)).natDegree := by
    rwa [natDegree_finiteFreeRootTransform, hd]
  have h := maxRealRoot_le_of_upper_pos (monic_finiteFreeRootTransform hm α)
    (isRealRooted_finiteFreeRootTransform hm hp α) hdeg
    (T := (finiteFreeRootTransform α p).maxRealRoot +
      (finiteFreeRootTransform α q).maxRealRoot - n * α)
    (fun x hx ↦ eval_transform_convolution_pos hα n hn pm qm pr qr pd qd (by linarith))
  linarith

/-- **Largest root of finite free additive convolution.** For monic real-rooted polynomials
of a common positive degree, the largest convolution root is at most the sum of the two
largest input roots. This is the bound in
[MSS22, Theorem 1.3](https://arxiv.org/abs/1504.00350v2). -/
public theorem maxRealRoot_finiteFreeAdditiveConvolution_le {n : ℕ} {p q : ℂ[X]}
    (hn : 0 < n) (pr : p.IsRealRooted) (qr : q.IsRealRooted) (pm : p.Monic) (qm : q.Monic)
    (pd : p.natDegree = n) (qd : q.natDegree = n) :
    (finiteFreeAdditiveConvolution n p q).maxRealRoot ≤ p.maxRealRoot + q.maxRealRoot := by
  by_contra! hx
  let δ : ℝ := (finiteFreeAdditiveConvolution n p q).maxRealRoot - (p.maxRealRoot + q.maxRealRoot)
  have hδ : 0 < δ := sub_pos.mpr hx
  let α := δ / (2 * (n : ℝ))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hα : 0 < α := div_pos hδ (by positivity)
  have hαδ : (n : ℝ) * α = δ / 2 := by
    dsimp [α]
    field_simp
  have ⟨hm, hd⟩ := monic_convolution pm qm pd qd
  have h₁ := maxRealRoot_lt_transform hm (pr.finiteFreeAdditiveConvolution qr pm qm pd qd)
    (by simpa only [hd] using hn) hα
  have h₂ := maxRealRoot_finiteFreeRootTransform_finiteFreeAdditiveConvolution_le hn hα
    pr qr pm qm pd qd
  have hp := maxRealRoot_transform_le pm pr (by simpa only [pd] using hn) hα
  have hq := maxRealRoot_transform_le qm qr (by simpa only [qd] using hn) hα
  rw [pd] at hp
  rw [qd] at hq
  linarith only [h₁, h₂, hp, hq, hαδ, hδ, show δ =
    (finiteFreeAdditiveConvolution n p q).maxRealRoot - (p.maxRealRoot + q.maxRealRoot) from rfl]

end Polynomial

end
