/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Jets of a trace of an inverse phase

In prime characteristic `p`, consider a nonzero point `x` where the sum of the
`p^i` powers of `a x + b / x` for `0 ≤ i ≤ m` equals `t`. Substitution of
`x + x² u` in the cleared trace polynomial uses a truncated geometric series
when `u^M = 0`. The coefficient of `U^j` in the formal jet has degree at most
`2j` in `X`.
-/

namespace MetaMathlibExt.Kloosterman

open Finset Polynomial

noncomputable section

variable {F : Type*} [Field F] {p m : ℕ}

/-- A polynomial over a field with parameters `p, m`. In prime characteristic `p`,
it clears the denominator `X^(p^m)` in the sum of the first `m + 1` Frobenius
powers of `a X + b / X`. -/
public def tracePoly (p m : ℕ) (a b : F) : F[X] :=
  ∑ i ∈ range (m + 1), (C (a ^ p ^ i) * X ^ (p ^ m + p ^ i) +
    C (b ^ p ^ i) * X ^ (p ^ m - p ^ i))

/-- For prime `p` and `a ≠ 0`, the last term with positive phase exponent
determines the degree of `tracePoly p m a b` over any field. -/
public theorem natDegree_tracePoly [Fact p.Prime] {a b : F} (ha : a ≠ 0) :
    (tracePoly p m a b).natDegree = 2 * p ^ m := by
  have hp := (Fact.out : p.Prime)
  have hpos := pow_pos hp.pos m
  rw [tracePoly, sum_range_succ, add_comm, add_assoc]
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ (pow_ne_zero _ ha),
    two_mul]
  rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero _ ha)]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  refine max_lt ?_ ?_
  · simp [hpos]
  · apply lt_of_le_of_lt (b := 2 * p ^ m - 1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hlt := Nat.pow_lt_pow_right hp.one_lt (mem_range.mp hi)
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      omega
    · apply (natDegree_C_mul_le _ _).trans
      rw [natDegree_X_pow]
      omega

private theorem eval_tracePoly [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (ι : F →+* R) (a b : F) (x y : R) (hxy : x * y = 1) :
    eval₂ ι x (tracePoly p m a b) =
      x ^ p ^ m * ∑ i ∈ range (m + 1), (ι a * x + ι b * y) ^ p ^ i := by
  rw [tracePoly, eval₂_finsetSum, Finset.mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_of_lt_succ (mem_range.mp hi))
  have he : x ^ p ^ m * y ^ p ^ i = x ^ (p ^ m - p ^ i) := by
    calc
      _ = x ^ (p ^ m - p ^ i + p ^ i) * y ^ p ^ i := by rw [Nat.sub_add_cancel hi']
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, hxy, one_pow, mul_one]
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [map_pow, add_pow_char_pow,
    mul_pow, pow_add, ← he]
  ring

-- The outer variable is U. The bound is stable under multiplication with
-- addition of the two constant offsets.
private def Bounded (d : ℕ) (g : F[X][X]) : Prop :=
  ∀ j, (g.coeff j).natDegree ≤ d + 2 * j

variable {f g : F[X][X]} {d e : ℕ}

private theorem Bounded.mul (hf : Bounded d f) (hg : Bounded e g) :
    Bounded (d + e) (f * g) := by
  intro j
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  rintro ⟨r, s⟩ hrs
  have : r + s = j := by simpa using hrs
  exact natDegree_mul_le.trans ((Nat.add_le_add (hf r) (hg s)).trans (by omega))

private theorem Bounded.add (hf : Bounded d f) (hg : Bounded d g) : Bounded d (f + g) := by
  intro j
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (hf j) (hg j))

private theorem Bounded.sub (hf : Bounded d f) (hg : Bounded d g) : Bounded d (f - g) := by
  intro j
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hf j) (hg j))

private theorem Bounded.const {q : F[X]} (h : q.natDegree ≤ d) : Bounded d (C q) := by
  intro j
  rw [coeff_C]
  split
  · exact h.trans (Nat.le_add_right ..)
  · simp

private theorem Bounded.linear {q : F[X]} (h : q.natDegree ≤ 2) : Bounded 0 (C q * X) := by
  intro j
  rw [coeff_C_mul_X]
  split
  · subst j
    exact h
  · simp

private theorem Bounded.pow (hf : Bounded 0 f) (n : ℕ) : Bounded 0 (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← C_1]
    exact Bounded.const (by simp)
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf

private theorem Bounded.sum {ι : Type*} {s : Finset ι} {w : ι → F[X][X]}
    (h : ∀ i ∈ s, Bounded d (w i)) : Bounded d (∑ i ∈ s, w i) := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦ h i hi j

private def invJet (F : Type*) [Field F] (M : ℕ) : F[X][X] :=
  ∑ i ∈ range M, (C (-X) * X) ^ i

/-- The trace jet over a field uses the first `M` terms of the geometric series for
the reciprocal of `1 + X U` and exponents `p^i` for `0 ≤ i ≤ m`. For positive `p` its
constant term in `U` is `t`. -/
public def traceJet (p m M : ℕ) (a b t : F) : F[X][X] :=
  C (C t) + ∑ i ∈ range (m + 1),
    (C (C a * X ^ 2) * X - C (C b) * X * invJet F M) ^ p ^ i

private theorem bounded_traceJet (a b t : F) (M : ℕ) : Bounded 0 (traceJet p m M a b t) := by
  apply Bounded.add (Bounded.const (by simp))
  apply Bounded.sum
  intro i _
  apply Bounded.pow
  apply Bounded.sub
  · exact Bounded.linear ((natDegree_C_mul_le _ _).trans (by simp))
  · refine Bounded.mul (d := 0) (e := 0) (Bounded.linear (by simp)) ?_
    exact Bounded.sum fun j _ ↦ (Bounded.linear (by simp)).pow j

/-- For natural indices `s, r, c, j` the coefficient of Uʲ in the product of
`X^(s+r) (1 + X U)^s` with the `c`-th power of the trace jet has degree at most
`s + r + 2*j`, for arbitrary field coefficients and truncation parameters. -/
public theorem natDegree_traceJet_term (p m M : ℕ) (a b t : F) (s r c j : ℕ) :
    ((C (X ^ (s + r)) * (1 + C X * X) ^ s * (traceJet p m M a b t) ^ c).coeff j).natDegree ≤
      s + r + 2 * j := by
  have h₁ : Bounded 0 (1 : F[X][X]) := by
    rw [← C_1]
    exact Bounded.const (by simp)
  have h₂ : Bounded 0 (1 + C (X : F[X]) * X) := h₁.add (Bounded.linear (by simp))
  exact ((Bounded.const (natDegree_X_pow (R := F) (s + r)).le).mul (h₂.pow s)).mul
    ((bounded_traceJet a b t M).pow c) j

/-- In characteristic `p` prime, let a nonzero field element `x` give trace sum `t`
for `a*x + b/x` through the `p^m` power. Under a map to a commutative ring of the
same characteristic, substituting `x + x²u` with `u^M = 0` gives the specialized jet
times the cleared denominator. -/
public theorem eval_traceJet [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
    (ι : F →+* R) (a b t x : F) (M : ℕ) (u : R)
    (hu : u ^ M = 0) (hx : x ≠ 0) (ht : ∑ i ∈ range (m + 1), (a * x + b * x⁻¹) ^ p ^ i = t) :
    eval₂ ι (ι x + (ι x)^2 * u) (tracePoly p m a b) =
      (ι x + (ι x)^2 * u) ^ p ^ m * eval₂ (eval₂RingHom ι (ι x)) u (traceJet p m M a b t) := by
  let v := ∑ j ∈ range M, (-ι x * u)^j
  have hv : (1 + ι x * u) * v = 1 := by
    have he := mul_geom_sum (-ι x * u) M
    rw [mul_pow, hu, mul_zero] at he
    dsimp [v]
    linear_combination -he
  have hxy : (ι x + (ι x)^2 * u) * (ι x⁻¹ - u * v) = 1 := by
    have hi : ι x * ι x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    linear_combination (1 + ι x * u) * hi - ι x * u * hv
  rw [eval_tracePoly ι a b _ _ hxy]
  congr 1
  have he : eval₂ (eval₂RingHom ι (ι x)) u (invJet F M) = v := by
    simp only [invJet, v, eval₂_finsetSum, eval₂_pow, eval₂_mul, eval₂_C, coe_eval₂RingHom,
      eval₂_neg, eval₂_X]
  rw [traceJet, eval₂_add, eval₂_C, eval₂_finsetSum, ← ht]
  simp only [coe_eval₂RingHom, eval₂_C, map_sum, map_pow, map_add, map_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [eval₂_pow, eval₂_sub, eval₂_mul, he, eval₂_C, eval₂_X, coe_eval₂RingHom]
  rw [← add_pow_char_pow]
  congr 1
  ring

end

end MetaMathlibExt.Kloosterman
