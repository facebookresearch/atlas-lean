/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Truncated Laguerre polynomials

The monic orthogonal polynomials of the weight `x^α e^{-x}` on an interval `[0, t]`, for natural
`α`, as functions of the end point `t`.

## Main definitions

* `laguerreT`, `normSqT`, `endVal` : the polynomials, their squared norms and their values at `t`.
* `endDensity` : the weighted sum of the squares of the normalised polynomials at `t`.
* `halfMoment`, `theta` : the integrals of the polynomials against `x^b e^{-x/2}`, for
  `α = 2b + 1`, and a combination of them with the values at `t`.

## Main results

* `hasDerivAt_normSqT`, `hasDerivAt_endVal`, `hasDerivAt_halfMoment`, `hasDerivAt_theta` :
  derivatives with respect to `t`.
* `normSqT_ratio`, `theta_sq` : algebraic relations between these functions.
* `tendsto_normSqT`, `tendsto_endVal_div_pow`, `tendsto_halfMoment_theta` : limits as `t → ∞`.
-/

@[expose] public section

open Polynomial MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The integral `∫₀ᵗ f(x) ω(x) dx` of a real polynomial `f` against a continuous weight `ω`, as a
linear map in `f`. -/
def polyInt (ω : C(ℝ, ℝ)) (t : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0:ℝ)..t, f.eval x * ω x
  map_add' f g := by
    simp only [eval_add, add_mul]
    exact intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  map_smul' c f := by
    simp [mul_assoc, intervalIntegral.integral_const_mul]

/-- For a continuous weight `ω` and a real polynomial `f`, the value of `polyInt ω t` at `f` is
`∫₀ᵗ f(x) ω(x) dx`. -/
lemma polyInt_apply (ω : C(ℝ, ℝ)) (t : ℝ) (f : ℝ[X]) :
    polyInt ω t f = ∫ x in (0:ℝ)..t, f.eval x * ω x := rfl

/-- For a continuous weight `ω`, a real number `c` and a real polynomial `f`,
`∫₀ᵗ c f(x) ω(x) dx = c ∫₀ᵗ f(x) ω(x) dx`, that is `polyInt ω t (C c * f) = c * polyInt ω t f`. -/
lemma polyInt_C_mul (ω : C(ℝ, ℝ)) (t c : ℝ) (f : ℝ[X]) :
    polyInt ω t (C c * f) = c * polyInt ω t f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- For a real number `c` and a real polynomial `f`, the degree of `c f` is at most the degree of
`f`. -/
lemma degree_C_mul_le' (c : ℝ) (f : ℝ[X]) : (C c * f).degree ≤ f.degree := by
  rw [← smul_eq_C_mul]; exact degree_smul_le c f

/-- `CoeffDeriv P D t` says that every coefficient of the family `s ↦ P s` of real polynomials has
at `s = t` a derivative equal to the corresponding coefficient of `D`. -/
private def CoeffDeriv (P : ℝ → ℝ[X]) (D : ℝ[X]) (t : ℝ) : Prop :=
  ∀ k, HasDerivAt (fun s => (P s).coeff k) (D.coeff k) t

private lemma CoeffDeriv.const (p : ℝ[X]) (t : ℝ) : CoeffDeriv (fun _ => p) 0 t := fun k => by
  simpa using hasDerivAt_const t (p.coeff k)

private lemma CoeffDeriv.sub {P R : ℝ → ℝ[X]} {D E : ℝ[X]} {t : ℝ} (hP : CoeffDeriv P D t)
    (hR : CoeffDeriv R E t) :
    CoeffDeriv (fun s => P s - R s) (D - E) t := fun k => by
  simpa using (hP k).fun_sub (hR k)

private lemma CoeffDeriv.sum {ι : Type*} (S : Finset ι) {P : ι → ℝ → ℝ[X]} {D : ι → ℝ[X]} {t : ℝ}
    (h : ∀ i ∈ S, CoeffDeriv (P i) (D i) t) :
    CoeffDeriv (fun s => ∑ i ∈ S, P i s) (∑ i ∈ S, D i) t := fun k => by
  simpa [finsetSum_coeff] using HasDerivAt.fun_sum (fun i hi => h i hi k)

private lemma CoeffDeriv.C_mul {c : ℝ → ℝ} {c' : ℝ} {P : ℝ → ℝ[X]} {D : ℝ[X]} {t : ℝ}
    (hc : HasDerivAt c c' t) (hP : CoeffDeriv P D t) :
    CoeffDeriv (fun s => C (c s) * P s) (C c' * P t + C (c t) * D) t := fun k => by
  simpa using hc.fun_mul (hP k)

private lemma CoeffDeriv.mul {P R : ℝ → ℝ[X]} {D E : ℝ[X]} {t : ℝ} (hP : CoeffDeriv P D t)
    (hR : CoeffDeriv R E t) :
    CoeffDeriv (fun s => P s * R s) (D * R t + P t * E) t := fun k => by
  simp only [coeff_add, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hP i.1).fun_mul (hR i.2))

private lemma CoeffDeriv.degree_lt {P : ℝ → ℝ[X]} {D : ℝ[X]} {t : ℝ} {N : ℕ}
    (hP : CoeffDeriv P D t) (hN : ∀ s, (P s).degree < N) : D.degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have h0 : ∀ s, (P s).coeff k = 0 := fun s => (degree_lt_iff_coeff_zero _ _).1 (hN s) k hk
  have := hP k
  simp only [h0] at this
  exact this.unique (hasDerivAt_const t (0:ℝ))

/-- For a continuous weight `ω` and a fixed real polynomial `f`, the function `s ↦ ∫₀ˢ f(x) ω(x) dx`
has at every real `t` the derivative `f(t) ω(t)`. -/
lemma hasDerivAt_polyInt (ω : C(ℝ, ℝ)) (t : ℝ) (f : ℝ[X]) :
    HasDerivAt (fun s => polyInt ω s f) (f.eval t * ω t) t := by
  simp only [polyInt_apply]
  have hc : Continuous fun x => f.eval x * ω x := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- A real polynomial `f` of degree less than `N` equals `∑_{k<N} f_k X^k`, where `f_k` is its
coefficient of degree `k`. -/
lemma as_sum_of_degree_lt {f : ℝ[X]} {N : ℕ} (h : f.degree < N) :
    f = ∑ k ∈ Finset.range N, C (f.coeff k) * X ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | h0
  · have : f = 0 := by simpa using h
    simp [this]
  · by_cases hf : f = 0
    · simp [hf]
    · exact as_sum_range_C_mul_X_pow' f ((natDegree_lt_iff_degree_lt hf).2 h)

/-- If every coefficient of `s ↦ P s` has at `t` a derivative equal to the corresponding coefficient
of `D`, and every `P s` has degree less than `N`, then `s ↦ ∫₀ˢ P_s(x) ω(x) dx` has at `t` the
derivative `∫₀ᵗ D(x) ω(x) dx + P_t(t) ω(t)`. -/
private lemma CoeffDeriv.hasDerivAt_polyInt {P : ℝ → ℝ[X]} {D : ℝ[X]} {t : ℝ} {N : ℕ} (ω : C(ℝ, ℝ))
    (hP : CoeffDeriv P D t) (hN : ∀ s, (P s).degree < N) :
    HasDerivAt (fun s => polyInt ω s (P s)) (polyInt ω t D + (P t).eval t * ω t) t := by
  have h1 : ∀ s, polyInt ω s (P s) = ∑ k ∈ Finset.range N, (P s).coeff k * polyInt ω s (X ^ k) := by
    intro s
    conv_lhs => rw [as_sum_of_degree_lt (hN s)]
    simp [map_sum, polyInt_C_mul]
  have h2 : polyInt ω t D = ∑ k ∈ Finset.range N, D.coeff k * polyInt ω t (X ^ k) := by
    conv_lhs => rw [as_sum_of_degree_lt (hP.degree_lt hN)]
    simp [map_sum, polyInt_C_mul]
  have h3 : (P t).eval t * ω t
      = ∑ k ∈ Finset.range N, (P t).coeff k * ((X ^ k : ℝ[X]).eval t * ω t) := by
    conv_lhs => rw [as_sum_of_degree_lt (hN t)]
    simp [eval_finsetSum, Finset.sum_mul, mul_assoc]
  simp only [h1]
  rw [h2, h3, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hP k).fun_mul (TracyWidom.hasDerivAt_polyInt ω t (X ^ k))

-- Derivative of the value of a moving polynomial at the moving point.
private lemma CoeffDeriv.hasDerivAt_eval {P : ℝ → ℝ[X]} {D : ℝ[X]} {t : ℝ} {N : ℕ}
    (hP : CoeffDeriv P D t) (hN : ∀ s, (P s).degree < N) :
    HasDerivAt (fun s => (P s).eval s) (D.eval t + (derivative (P t)).eval t) t := by
  have h1 : ∀ s, (P s).eval s = ∑ k ∈ Finset.range N, (P s).coeff k * (X ^ k : ℝ[X]).eval s := by
    intro s
    conv_lhs => rw [as_sum_of_degree_lt (hN s)]
    simp [eval_finsetSum]
  have h2 : D.eval t = ∑ k ∈ Finset.range N, D.coeff k * (X ^ k : ℝ[X]).eval t := by
    conv_lhs => rw [as_sum_of_degree_lt (hP.degree_lt hN)]
    simp [eval_finsetSum]
  have h3 : (derivative (P t)).eval t
      = ∑ k ∈ Finset.range N, (P t).coeff k * (derivative (X ^ k : ℝ[X])).eval t := by
    conv_lhs => rw [as_sum_of_degree_lt (hN t)]
    simp only [derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul, eval_mul, eval_C]
  simp only [h1]
  rw [h2, h3, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hP k).fun_mul ((X ^ k : ℝ[X]).hasDerivAt t)

section OP

variable (α : ℕ)

/-- The weight `x ↦ x^α e^{-x}`, as a continuous function on `ℝ`. -/
def laguerreWeight : C(ℝ, ℝ) := ⟨fun x => x ^ α * Real.exp (-x), by fun_prop⟩

private lemma laguerreWeight_apply (x : ℝ) : laguerreWeight α x = x ^ α * Real.exp (-x) := rfl

/-- For `x > 0`, the weight `laguerreWeight α x = x^α e^{-x}` is positive. -/
lemma laguerreWeight_pos {x : ℝ} (hx : 0 < x) : 0 < laguerreWeight α x := by
  rw [laguerreWeight_apply]; positivity

/-- The truncated Laguerre polynomials: `laguerreT α t j` is `X^j` minus its projections on
`laguerreT α t i` for `i < j`, for the form `(f, g) ↦ ∫₀ᵗ f(x) g(x) x^α e^{-x} dx`. For `t > 0` they
are the monic orthogonal polynomials of the weight `x^α e^{-x}` on `[0, t]`. -/
def laguerreT (t : ℝ) (j : ℕ) : ℝ[X] :=
  X ^ j - ∑ i : Fin j, C (polyInt (laguerreWeight α) t (X ^ j * laguerreT t i)
    / polyInt (laguerreWeight α) t (laguerreT t i * laguerreT t i)) * laguerreT t i
termination_by j
decreasing_by exact i.2

private lemma laguerreT_eq (t : ℝ) (j : ℕ) : laguerreT α t j = X ^ j - ∑ i ∈ Finset.range j,
    C (polyInt (laguerreWeight α) t (X ^ j * laguerreT α t i) / polyInt (laguerreWeight α) t
        (laguerreT α t i * laguerreT α t i)) * laguerreT α t i := by
  rw [laguerreT, Finset.sum_range]

/-- The integral `h_j(t) = ∫₀ᵗ p_j(x)² x^α e^{-x} dx`, where `p_j = laguerreT α t j` is the
truncated Laguerre polynomial of degree `j`. -/
def normSqT (j : ℕ) (t : ℝ) : ℝ := polyInt (laguerreWeight α) t (laguerreT α t j * laguerreT α t j)

private lemma laguerreT_sub_degree (t : ℝ) (j : ℕ) : (laguerreT α t j - X ^ j).degree <
    (j : WithBot ℕ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [laguerreT_eq, sub_sub_cancel_left, degree_neg]
    refine mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 ?_)
    have hij := Finset.mem_range.1 hi
    refine (degree_C_mul_le' _ _).trans_lt ?_
    have h1 : (laguerreT α t i).degree ≤ (i : WithBot ℕ) := by
      have : laguerreT α t i = (laguerreT α t i - X ^ i) + X ^ i := by ring
      rw [this]
      refine (degree_add_le _ _).trans (max_le (ih i hij).le (degree_X_pow_le i))
    exact h1.trans_lt (by exact_mod_cast hij)

/-- For every real `t`, the polynomial `laguerreT α t j` has degree at most `j`. -/
lemma laguerreT_degree_le (t : ℝ) (j : ℕ) : (laguerreT α t j).degree ≤ (j : WithBot ℕ) := by
  have : laguerreT α t j = (laguerreT α t j - X ^ j) + X ^ j := by ring
  rw [this]
  exact (degree_add_le _ _).trans (max_le (laguerreT_sub_degree α t j).le (degree_X_pow_le j))

private lemma laguerreT_coeff_self (t : ℝ) (j : ℕ) : (laguerreT α t j).coeff j = 1 := by
  have h := (degree_lt_iff_coeff_zero _ _).1 (laguerreT_sub_degree α t j) j le_rfl
  simp only [coeff_sub, coeff_X_pow, ite_true] at h
  linarith

private lemma laguerreT_monic (t : ℝ) (j : ℕ) : (laguerreT α t j).Monic :=
  monic_of_degree_le j (laguerreT_degree_le α t j) (laguerreT_coeff_self α t j)

private lemma laguerreT_natDegree (t : ℝ) (j : ℕ) : (laguerreT α t j).natDegree = j :=
  natDegree_eq_of_degree_eq_some (le_antisymm (laguerreT_degree_le α t j)
    (le_degree_of_ne_zero (by rw [laguerreT_coeff_self]; exact one_ne_zero)))

private lemma laguerreT_degree_lt (t : ℝ) (j : ℕ) : (laguerreT α t j).degree < (j + 1 : ℕ) :=
  (laguerreT_degree_le α t j).trans_lt (by exact_mod_cast Nat.lt_succ_self j)

private lemma laguerreT_ne_zero (t : ℝ) (j : ℕ) : laguerreT α t j ≠ 0 :=
    (laguerreT_monic α t j).ne_zero

private lemma polyInt_sq_pos {t : ℝ} (ht : 0 < t) {f : ℝ[X]} (hf : f ≠ 0) :
    0 < polyInt (laguerreWeight α) t (f * f) := by
  rw [polyInt_apply]
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo (0:ℝ) t, f.eval c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (eq_zero_of_infinite_isRoot f ((Ioo_infinite ht).mono fun x hx => hcon x hx))
  refine intervalIntegral.integral_pos ht (by fun_prop) (fun x hx => ?_) ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  · rw [eval_mul]
    exact mul_nonneg (mul_self_nonneg _) (laguerreWeight_pos α hx.1).le
  · rw [eval_mul]
    exact mul_pos (mul_self_pos.2 hfc) (laguerreWeight_pos α hc.1)

/-- For `t > 0`, the squared norm `normSqT α j t = ∫₀ᵗ p_j(x)² x^α e^{-x} dx`, where
`p_j = laguerreT α t j`, is positive. -/
lemma normSqT_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < normSqT α j t :=
    polyInt_sq_pos α ht (laguerreT_ne_zero α t j)

private lemma laguerreT_orth_aux {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∀ i < j, polyInt (laguerreWeight α) t (laguerreT α t j * laguerreT α t i) = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hi
    rw [laguerreT_eq, sub_mul, Finset.sum_mul, map_sub, map_sum, sub_eq_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
    · rw [mul_assoc, polyInt_C_mul]
      exact (div_mul_cancel₀ _ (normSqT_pos α ht i).ne').symm
    · intro k hk hki
      rw [mul_assoc, polyInt_C_mul]
      rcases lt_or_gt_of_ne hki with h | h
      · rw [mul_comm (laguerreT α t k) (laguerreT α t i), ih i hi k h, mul_zero]
      · rw [ih k (Finset.mem_range.1 hk) i h, mul_zero]

private lemma polyInt_mul_eq_zero {t : ℝ} {g : ℝ[X]} {j : ℕ}
    (h : ∀ i < j, polyInt (laguerreWeight α) t (g * laguerreT α t i) = 0) :
    ∀ f : ℝ[X], f.degree < (j : WithBot ℕ) → polyInt (laguerreWeight α) t (g * f) = 0 := by
  induction j with
  | zero =>
    intro f hf
    have : f = 0 := by simpa using hf
    simp [this]
  | succ j ih =>
    intro f hf
    have h1 : (f - C (f.coeff j) * laguerreT α t j).degree < (j : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero] at hf ⊢
      intro k hk
      rcases hk.eq_or_lt with rfl | hk
      · simp [laguerreT_coeff_self]
      · have h2 := (degree_lt_iff_coeff_zero _ _).1 (laguerreT_degree_lt α t j) k hk
        simp [hf k hk, h2]
    have h3 := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self j))) _ h1
    have h4 : g * f = g * (f - C (f.coeff j) * laguerreT α t j) + C (f.coeff j) *
        (g * laguerreT α t j) := by ring
    rw [h4, map_add, h3, polyInt_C_mul, h j (Nat.lt_succ_self j)]
    simp

private lemma laguerreT_orth {t : ℝ} (ht : 0 < t) {j : ℕ} {f : ℝ[X]}
    (hf : f.degree < (j : WithBot ℕ)) :
    polyInt (laguerreWeight α) t (laguerreT α t j * f) = 0 :=
        polyInt_mul_eq_zero α (laguerreT_orth_aux α ht j) f hf

/-- Let `t > 0` and let `f` be a real polynomial of degree less than `j`. Then
`f = ∑_{i<j} (c_i / h_i) p_i`, where `p_i = laguerreT α t i`, `h_i = normSqT α i t` and
`c_i = ∫₀ᵗ f(x) p_i(x) x^α e^{-x} dx`. -/
lemma laguerreT_expand {t : ℝ} (ht : 0 < t) {j : ℕ} {f : ℝ[X]} (hf : f.degree < (j : WithBot ℕ)) :
    f = ∑ i ∈ Finset.range j, C (polyInt (laguerreWeight α) t (f * laguerreT α t i) / normSqT α i t)
        * laguerreT α t i := by
  set g := f - ∑ i ∈ Finset.range j,
    C (polyInt (laguerreWeight α) t (f * laguerreT α t i) / normSqT α i t) * laguerreT α t i with hg
  have hgd : g.degree < (j : WithBot ℕ) := by
    refine mem_degreeLT.1 (Submodule.sub_mem _ (mem_degreeLT.2 hf)
      (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 ?_))
    refine (degree_C_mul_le' _ _).trans_lt ((laguerreT_degree_le α t i).trans_lt ?_)
    exact_mod_cast Finset.mem_range.1 hi
  have h1 : ∀ i < j, polyInt (laguerreWeight α) t (g * laguerreT α t i) = 0 := by
    intro i hi
    rw [hg, sub_mul, Finset.sum_mul, map_sub, map_sum, sub_eq_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi)]
    · rw [mul_assoc, polyInt_C_mul]
      exact (div_mul_cancel₀ _ (normSqT_pos α ht i).ne').symm
    · intro k hk hki
      rw [mul_assoc, polyInt_C_mul]
      rcases lt_or_gt_of_ne hki with h | h
      · rw [mul_comm (laguerreT α t k) (laguerreT α t i), laguerreT_orth_aux α ht i k h, mul_zero]
      · rw [laguerreT_orth_aux α ht k i h, mul_zero]
  have h2 : g = 0 := by
    by_contra hne
    exact (polyInt_sq_pos α ht hne).ne' (polyInt_mul_eq_zero α h1 g hgd)
  exact sub_eq_zero.1 h2

private lemma normSqT_eq (j : ℕ) (t : ℝ) :
    normSqT α j t = polyInt (laguerreWeight α) t (laguerreT α t j * laguerreT α t j) := rfl

private lemma laguerreT_mul_degree (t : ℝ) (i j : ℕ) :
    (laguerreT α t i * laguerreT α t j).degree < ((i + j + 1 : ℕ) : WithBot ℕ) := by
  refine (degree_mul_le _ _).trans_lt ?_
  refine (add_le_add (laguerreT_degree_le α t i) (laguerreT_degree_le α t j)).trans_lt ?_
  exact_mod_cast Nat.lt_succ_self (i + j)

private lemma coeffDeriv_laguerreT_exists {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∃ D : ℝ[X], CoeffDeriv (fun s => laguerreT α s j) D t ∧ D.degree < (j : WithBot ℕ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    choose! D hD hDd using ih
    have h1 : ∃ E : ℝ[X], CoeffDeriv (fun s => laguerreT α s j) E t := by
      have hterm : ∀ i ∈ Finset.range j, ∃ E : ℝ[X], CoeffDeriv (fun s =>
          C (polyInt (laguerreWeight α) s (X ^ j * laguerreT α s i) / polyInt (laguerreWeight α) s
              (laguerreT α s i * laguerreT α s i)) * laguerreT α s i)
          E t := by
        intro i hi
        have hi' := Finset.mem_range.1 hi
        have a1 := ((CoeffDeriv.const (X ^ j) t).mul (hD i hi')).hasDerivAt_polyInt (N := j + i + 1)
            (laguerreWeight α)
          (fun s => by
            refine (degree_mul_le _ _).trans_lt ?_
            refine (add_le_add (degree_X_pow_le j) (laguerreT_degree_le α s i)).trans_lt ?_
            exact_mod_cast Nat.lt_succ_self (j + i))
        have a2 := ((hD i hi').mul (hD i hi')).hasDerivAt_polyInt (laguerreWeight α)
          (fun s => laguerreT_mul_degree α s i i)
        exact ⟨_, CoeffDeriv.C_mul (a1.fun_div a2 (normSqT_pos α ht i).ne') (hD i hi')⟩
      choose! E hE using hterm
      refine ⟨0 - ∑ i ∈ Finset.range j, E i, ?_⟩
      simp only [laguerreT_eq α _ j]
      exact (CoeffDeriv.const (X ^ j) t).sub (CoeffDeriv.sum _ hE)
    obtain ⟨E, hE⟩ := h1
    refine ⟨E, hE, ?_⟩
    have h2 := (hE.sub (CoeffDeriv.const (X ^ j) t)).degree_lt (N := j)
        (fun s => laguerreT_sub_degree α s j)
    simpa using h2

/-- The polynomial `∑_{i<j} (p_i(t) / h_i) p_i`, where `p_i = laguerreT α t i` and
`h_i = normSqT α i t`: the Christoffel–Darboux kernel of the truncated Laguerre polynomials with one
argument fixed at the end point `t`. -/
def endKernel (t : ℝ) (j : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range j, C ((laguerreT α t i).eval t / normSqT α i t) * laguerreT α t i

private lemma coeffDeriv_laguerreT {t : ℝ} (ht : 0 < t) (j : ℕ) :
    CoeffDeriv (fun s => laguerreT α s j) (C (-(laguerreWeight α t * (laguerreT α t j).eval t)) *
        endKernel α t j) t := by
  obtain ⟨D, hD, hDd⟩ := coeffDeriv_laguerreT_exists α ht j
  have h1 : ∀ i < j, polyInt (laguerreWeight α) t (D * laguerreT α t i)
      = -(laguerreWeight α t * (laguerreT α t j).eval t) * (laguerreT α t i).eval t := by
    intro i hi
    obtain ⟨E, hE, hEd⟩ := coeffDeriv_laguerreT_exists α ht i
    have h2 := (hD.mul hE).hasDerivAt_polyInt (laguerreWeight α)
        (fun s => laguerreT_mul_degree α s j i)
    have h3 : (fun s => polyInt (laguerreWeight α) s (laguerreT α s j * laguerreT α s i)) =ᶠ[𝓝 t]
        fun _ => 0 := by
      filter_upwards [lt_mem_nhds ht] with s hs using laguerreT_orth_aux α hs j i hi
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const t (0:ℝ))
    rw [map_add, laguerreT_orth α ht (hEd.trans (by exact_mod_cast hi)), eval_mul] at h4
    linarith
  have h5 : D = C (-(laguerreWeight α t * (laguerreT α t j).eval t)) * endKernel α t j := by
    conv_lhs => rw [laguerreT_expand α ht hDd]
    rw [endKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h1 i (Finset.mem_range.1 hi), ← mul_assoc, ← C_mul, mul_div_assoc]
  rwa [h5] at hD

private lemma endKernel_degree (t : ℝ) (j : ℕ) : (endKernel α t j).degree < (j : WithBot ℕ) := by
  refine mem_degreeLT.1 (Submodule.sum_mem _ fun i hi => mem_degreeLT.2 ?_)
  refine (degree_C_mul_le' _ _).trans_lt ((laguerreT_degree_le α t i).trans_lt ?_)
  exact_mod_cast Finset.mem_range.1 hi

/-- For `t > 0`, the derivative of `h_j = normSqT α j` at `t` is `t^α e^{-t} p_j(t)²`, where
`p_j = laguerreT α t j`. -/
lemma hasDerivAt_normSqT {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (normSqT α j) (laguerreWeight α t * (laguerreT α t j).eval t ^ 2) t := by
  have hD := coeffDeriv_laguerreT α ht j
  have h2 := (hD.mul hD).hasDerivAt_polyInt (laguerreWeight α)
      (fun s => laguerreT_mul_degree α s j j)
  have hdeg : (C (-(laguerreWeight α t * (laguerreT α t j).eval t)) * endKernel α t j).degree <
      (j : WithBot ℕ) :=
    (degree_C_mul_le' _ _).trans_lt (endKernel_degree α t j)
  rw [map_add, laguerreT_orth α ht hdeg, mul_comm _ (laguerreT α t j), laguerreT_orth α ht hdeg,
      eval_mul] at h2
  change HasDerivAt (fun s => polyInt (laguerreWeight α) s (laguerreT α s j * laguerreT α s j)) _ t
  convert h2 using 1
  ring

-- Integration by parts for the weight.
private lemma polyInt_ibp (t : ℝ) (f : ℝ[X]) :
    polyInt (laguerreWeight α) t (C (α + 1 : ℝ) * f + X * derivative f - X * f) = t * f.eval t *
        laguerreWeight α t := by
  rw [polyInt_apply]
  have h : ∀ x ∈ uIcc (0:ℝ) t, HasDerivAt (fun x => x * f.eval x * laguerreWeight α x)
      ((C (α + 1 : ℝ) * f + X * derivative f - X * f).eval x * laguerreWeight α x) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).fun_mul (f.hasDerivAt x)).fun_mul
      ((hasDerivAt_pow α x).fun_mul ((hasDerivAt_neg x).exp))
    refine h1.congr_deriv ?_
    simp only [laguerreWeight_apply, eval_add, eval_sub, eval_mul, eval_C, eval_X, id]
    rcases α with _ | a
    · simp; ring
    · push_cast
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- If a real polynomial `f` has degree less than `j`, then `X f` has degree less than `j + 1`. -/
lemma degree_X_mul_lt {f : ℝ[X]} {j : ℕ} (hf : f.degree < (j : WithBot ℕ)) :
    (X * f).degree < ((j + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [coeff_X_mul]
  exact hf k (by omega)

private lemma coeff_X_mul_derivative (f : ℝ[X]) (k : ℕ) :
    (X * derivative f).coeff k = k * f.coeff k := by
  rcases k with _ | k
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- If a real polynomial `f` has degree less than `j`, then `X f'` has degree less than `j`, where
`f'` is the derivative of `f`. -/
lemma degree_X_mul_derivative_lt {f : ℝ[X]} {j : ℕ} (hf : f.degree < (j : WithBot ℕ)) :
    (X * derivative f).degree < (j : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  intro k hk
  rw [coeff_X_mul_derivative, hf k hk, mul_zero]

private lemma laguerreT_coeff_gt (t : ℝ) {j k : ℕ} (h : j < k) : (laguerreT α t j).coeff k = 0 :=
  (degree_lt_iff_coeff_zero _ _).1 (laguerreT_degree_lt α t j) k h

private lemma X_mul_laguerreT_sub_degree (t : ℝ) (j : ℕ) :
    (X * laguerreT α t j - laguerreT α t (j + 1)).degree < ((j + 1 : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul]
  rcases (show j ≤ k by omega).eq_or_lt with rfl | h
  · rw [laguerreT_coeff_self, laguerreT_coeff_self, sub_self]
  · rw [laguerreT_coeff_gt α t h, laguerreT_coeff_gt α t (by omega), sub_self]

private lemma X_mul_derivative_laguerreT_sub_degree (t : ℝ) (j : ℕ) :
    (X * derivative (laguerreT α t j) - C (j : ℝ) * laguerreT α t j).degree < (j : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_sub, coeff_X_mul_derivative, coeff_C_mul]
  rcases hk.eq_or_lt with rfl | h
  · ring
  · rw [laguerreT_coeff_gt α t h]; ring

private lemma polyInt_laguerreT_X_laguerreT_succ {t : ℝ} (ht : 0 < t) (j : ℕ) :
    polyInt (laguerreWeight α) t (laguerreT α t (j + 1) * (X * laguerreT α t j))
        = normSqT α (j + 1) t := by
  have h : laguerreT α t (j + 1) * (X * laguerreT α t j)
      = laguerreT α t (j + 1) * laguerreT α t (j + 1)
      + laguerreT α t (j + 1) * (X * laguerreT α t j - laguerreT α t (j + 1)) := by ring
  rw [h, map_add, laguerreT_orth α ht (X_mul_laguerreT_sub_degree α t j), add_zero, normSqT_eq]

private lemma polyInt_laguerreT_X_laguerreT_lower {t : ℝ} (ht : 0 < t) {i j : ℕ} (hij : i + 1 < j) :
    polyInt (laguerreWeight α) t (laguerreT α t j * (X * laguerreT α t i)) = 0 := by
  refine laguerreT_orth α ht ?_
  refine (degree_X_mul_lt (laguerreT_degree_lt α t i)).trans_le ?_
  exact_mod_cast hij

/-- The coefficient `(1 / h_j) ∫₀ᵗ x p_j(x)² x^α e^{-x} dx`, where `p_j = laguerreT α t j` and
`h_j = normSqT α j t`: the diagonal coefficient of the three-term recurrence of the truncated
Laguerre polynomials. -/
def diagCoeff (j : ℕ) (t : ℝ) : ℝ :=
  polyInt (laguerreWeight α) t (laguerreT α t j * (X * laguerreT α t j)) / normSqT α j t

private lemma laguerreT_three_term_zero {t : ℝ} (ht : 0 < t) :
    X * laguerreT α t 0 = laguerreT α t 1 + C (diagCoeff α 0 t) * laguerreT α t 0 := by
  have h := laguerreT_expand α ht (X_mul_laguerreT_sub_degree α t 0)
  rw [Finset.sum_range_one, sub_mul, map_sub, laguerreT_orth_aux α ht 1 0 one_pos, sub_zero,
    mul_comm (X * laguerreT α t 0)] at h
  rw [diagCoeff, ← h]; ring

private lemma laguerreT_three_term {t : ℝ} (ht : 0 < t) (j : ℕ) :
    X * laguerreT α t (j + 1)
        = laguerreT α t (j + 2) + C (diagCoeff α (j + 1) t) * laguerreT α t (j + 1)
      + C (normSqT α (j + 1) t / normSqT α j t) * laguerreT α t j := by
  have h := laguerreT_expand α ht (X_mul_laguerreT_sub_degree α t (j + 1))
  have hc : ∀ i < j + 2, polyInt (laguerreWeight α) t
      ((X * laguerreT α t (j + 1) - laguerreT α t (j + 1 + 1)) * laguerreT α t i)
      = polyInt (laguerreWeight α) t (laguerreT α t (j + 1) * (X * laguerreT α t i)) := by
    intro i hi
    rw [sub_mul, map_sub, laguerreT_orth_aux α ht _ i hi, sub_zero]
    congr 1; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero, hc j (by omega),
    hc (j + 1) (by omega), polyInt_laguerreT_X_laguerreT_succ α ht, zero_add] at h
  · rw [diagCoeff]
    linear_combination h
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hc i (by omega), polyInt_laguerreT_X_laguerreT_lower α ht (by omega)]
    simp

private lemma polyInt_X_derivative_laguerreT {t : ℝ} (ht : 0 < t) {i j : ℕ} (hij : i < j) :
    polyInt (laguerreWeight α) t (X * derivative (laguerreT α t j) * laguerreT α t i)
      = t * (laguerreT α t j).eval t * (laguerreT α t i).eval t * laguerreWeight α t
        + polyInt (laguerreWeight α) t (laguerreT α t j * (X * laguerreT α t i)) := by
  have h := polyInt_ibp α t (laguerreT α t j * laguerreT α t i)
  have h0 := laguerreT_orth_aux α ht j i hij
  have h1 : polyInt (laguerreWeight α) t (laguerreT α t j * (X * derivative (laguerreT α t i)))
      = 0 := by
    refine laguerreT_orth α ht ((degree_X_mul_derivative_lt (laguerreT_degree_lt α t i)).trans_le
        ?_)
    exact_mod_cast hij
  have h2 : C (α + 1 : ℝ) * (laguerreT α t j * laguerreT α t i)
      + X * derivative (laguerreT α t j * laguerreT α t i)
      - X * (laguerreT α t j * laguerreT α t i) = C (α + 1 : ℝ) *
          (laguerreT α t j * laguerreT α t i)
      + X * derivative (laguerreT α t j) * laguerreT α t i + laguerreT α t j *
          (X * derivative (laguerreT α t i))
      - laguerreT α t j * (X * laguerreT α t i) := by
    rw [derivative_mul]; ring
  rw [h2, map_sub, map_add, map_add, polyInt_C_mul, h0, h1, eval_mul] at h
  linarith

private lemma laguerreT_structure {t : ℝ} (ht : 0 < t) (j : ℕ) :
    X * derivative (laguerreT α t (j + 1)) = C (j + 1 : ℝ) * laguerreT α t (j + 1)
      + C (t * (laguerreT α t (j + 1)).eval t * laguerreWeight α t) * endKernel α t (j + 1)
      + C (normSqT α (j + 1) t / normSqT α j t) * laguerreT α t j := by
  have h := laguerreT_expand α ht (X_mul_derivative_laguerreT_sub_degree α t (j + 1))
  have hc : ∀ i < j + 1, polyInt (laguerreWeight α) t ((X * derivative (laguerreT α t (j + 1))
      - C ((j + 1 : ℕ) : ℝ) * laguerreT α t (j + 1)) * laguerreT α t i)
      = t * (laguerreT α t (j + 1)).eval t * (laguerreT α t i).eval t * laguerreWeight α t
        + polyInt (laguerreWeight α) t (laguerreT α t (j + 1) * (X * laguerreT α t i)) := by
    intro i hi
    rw [sub_mul, map_sub, polyInt_X_derivative_laguerreT α ht hi,
        mul_assoc (C _) (laguerreT α t (j + 1)), polyInt_C_mul,
      laguerreT_orth_aux α ht _ i hi]
    ring
  have hs : ∑ i ∈ Finset.range (j + 1),
      C (polyInt (laguerreWeight α) t ((X * derivative (laguerreT α t (j + 1))
        - C ((j + 1 : ℕ) : ℝ) * laguerreT α t (j + 1)) * laguerreT α t i) / normSqT α i t)
          * laguerreT α t i
      = C (t * (laguerreT α t (j + 1)).eval t * laguerreWeight α t) * endKernel α t (j + 1)
      + C (normSqT α (j + 1) t / normSqT α j t) * laguerreT α t j := by
    rw [endKernel, Finset.sum_range_succ, Finset.sum_range_succ, hc j (by omega),
      polyInt_laguerreT_X_laguerreT_succ α ht, mul_add, Finset.mul_sum, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hc i (by omega), polyInt_laguerreT_X_laguerreT_lower α ht (by omega), add_zero, ←
          mul_assoc, ← C_mul]
      congr 2; ring
    · rw [← mul_assoc, ← C_mul, ← add_mul, ← C_add]
      congr 2; ring
  rw [hs] at h
  push_cast at h
  linear_combination h

/-- For `t > 0`, the coefficient `diagCoeff α j t` equals
`2j + 1 + α - t^{α+1} e^{-t} p_j(t)² / h_j`, where `p_j = laguerreT α t j` and
`h_j = normSqT α j t`. -/
lemma diagCoeff_eq {t : ℝ} (ht : 0 < t) (j : ℕ) :
    diagCoeff α j t = 2 * j + 1 + α - t * laguerreWeight α t * (laguerreT α t j).eval t ^ 2 /
        normSqT α j t := by
  have h := polyInt_ibp α t (laguerreT α t j * laguerreT α t j)
  have h0 : polyInt (laguerreWeight α) t (laguerreT α t j *
      (X * derivative (laguerreT α t j) - C (j : ℝ) * laguerreT α t j)) = 0 :=
    laguerreT_orth α ht (X_mul_derivative_laguerreT_sub_degree α t j)
  have h2 : C (α + 1 : ℝ) * (laguerreT α t j * laguerreT α t j)
      + X * derivative (laguerreT α t j * laguerreT α t j)
      - X * (laguerreT α t j * laguerreT α t j) = C (α + 1 + 2 * j : ℝ) *
          (laguerreT α t j * laguerreT α t j)
      + C 2 * (laguerreT α t j * (X * derivative (laguerreT α t j) - C (j : ℝ) * laguerreT α t j))
      - laguerreT α t j * (X * laguerreT α t j) := by
    rw [derivative_mul]
    simp only [C_add, C_mul, map_one, map_ofNat]
    ring
  rw [h2, map_sub, map_add, polyInt_C_mul, polyInt_C_mul, h0, ← normSqT_eq, eval_mul] at h
  rw [diagCoeff, eq_sub_iff_add_eq, ← add_div, div_eq_iff (normSqT_pos α ht j).ne']
  linarith

/-- The value `p_j(t)` of the truncated Laguerre polynomial `p_j = laguerreT α t j` at the end point
`t`. -/
def endVal (j : ℕ) (t : ℝ) : ℝ := (laguerreT α t j).eval t

/-- The value of the polynomial `laguerreT α t j` at `t` is `endVal α j t`. -/
lemma endVal_def (j : ℕ) (t : ℝ) : (laguerreT α t j).eval t = endVal α j t := rfl

/-- The sum `∑_{i<j} t^α e^{-t} p_i(t)² / h_i`, where `p_i = laguerreT α t i` and
`h_i = normSqT α i t`. -/
def endDensity (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, laguerreWeight α t * endVal α i t ^ 2 / normSqT α i t

/-- For every real `t`, the end-point value `endVal α 0 t` is `1`. -/
lemma endVal_zero (t : ℝ) : endVal α 0 t = 1 := by
  have : laguerreT α t 0 = 1 := by rw [laguerreT_eq]; simp
  rw [endVal, this, eval_one]

/-- For `t > 0`, `endVal α 1 t = t - diagCoeff α 0 t`. -/
lemma endVal_one {t : ℝ} (ht : 0 < t) : endVal α 1 t = t - diagCoeff α 0 t := by
  have h := congrArg (eval t) (laguerreT_three_term_zero α ht)
  have h0 := endVal_zero α t
  rw [endVal] at h0
  simp only [eval_add, eval_mul, eval_X, eval_C, h0] at h
  rw [endVal]; linarith

/-- For `t > 0`, the end-point values `E_i = endVal α i t` satisfy the three-term recurrence
`E_{j+2} = (t - a_{j+1}) E_{j+1} - (h_{j+1} / h_j) E_j`, where `a_i = diagCoeff α i t` and
`h_i = normSqT α i t`. -/
lemma endVal_succ {t : ℝ} (ht : 0 < t) (j : ℕ) :
    endVal α (j + 2) t = (t - diagCoeff α (j + 1) t) * endVal α (j + 1) t - normSqT α (j + 1) t /
        normSqT α j t * endVal α j t := by
  have h := congrArg (eval t) (laguerreT_three_term α ht j)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h
  simp only [endVal]; linarith

/-- For every real `t`, the product of the weight `t^α e^{-t}` and the value at `t` of the
polynomial `endKernel α t j` is `endDensity α j t`. -/
lemma eval_endKernel (t : ℝ) (j : ℕ) :
    laguerreWeight α t * (endKernel α t j).eval t = endDensity α j t := by
  simp only [endKernel, endDensity, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, endVal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For `t > 0`, the end-point values `E_j = endVal α j` satisfy
`t E_{j+1}'(t) = (j + 1) E_{j+1}(t) + (h_{j+1}(t) / h_j(t)) E_j(t)`, where `h_j = normSqT α j`. -/
lemma hasDerivAt_endVal {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (endVal α (j + 1))
      (((j + 1) * endVal α (j + 1) t + normSqT α (j + 1) t / normSqT α j t * endVal α j t)
          / t) t := by
  have h := (coeffDeriv_laguerreT α ht (j + 1)).hasDerivAt_eval
      (fun s => laguerreT_degree_lt α s (j + 1))
  have h2 := congrArg (eval t) (laguerreT_structure α ht j)
  simp only [eval_add, eval_mul, eval_X, eval_C] at h2
  refine h.congr_deriv ?_
  simp only [endVal]
  rw [eq_div_iff ht.ne', eval_mul, eval_C]
  linear_combination h2

-- The sub-leading coefficient.
private lemma laguerreT_coeff_sub {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (laguerreT α t (j + 1)).coeff j = -((j + 1) * (j + 1 + α)) + t * endDensity α (j + 1) t := by
  induction j with
  | zero =>
    have h := congrArg (fun p : ℝ[X] => p.coeff 0) (laguerreT_three_term_zero α ht)
    simp only [coeff_add, coeff_C_mul, laguerreT_coeff_self, coeff_X_mul_zero] at h
    rw [diagCoeff_eq α ht] at h
    rw [endDensity, zero_add, Finset.sum_range_one, endVal]
    push_cast at h ⊢
    linear_combination -h
  | succ j ih =>
    have h := congrArg (fun p : ℝ[X] => p.coeff (j + 1)) (laguerreT_three_term α ht j)
    simp only [coeff_add, coeff_C_mul, laguerreT_coeff_self, coeff_X_mul,
      laguerreT_coeff_gt α t (Nat.lt_succ_self j)] at h
    rw [ih, diagCoeff_eq α ht] at h
    rw [endDensity, Finset.sum_range_succ, ← endDensity, endVal]
    push_cast at h ⊢
    linear_combination -h

/-- For `t > 0`, the functions `h_j = normSqT α j`, `ρ_j = endDensity α j` and `E_j = endVal α j`
satisfy `h_{j+1} / h_j = (j + 1)(j + 1 + α) - t ρ_{j+1} - t^{α+1} e^{-t} E_{j+1} E_j / h_j` at `t`.
-/
lemma normSqT_ratio {t : ℝ} (ht : 0 < t) (j : ℕ) :
    normSqT α (j + 1) t / normSqT α j t = (j + 1) * (j + 1 + α) - t * endDensity α (j + 1) t
      - t * laguerreWeight α t * endVal α (j + 1) t * endVal α j t / normSqT α j t := by
  have h := congrArg (fun p : ℝ[X] => p.coeff j) (laguerreT_structure α ht j)
  have hk : (endKernel α t (j + 1)).coeff j = endVal α j t / normSqT α j t := by
    rw [endKernel, finsetSum_coeff, Finset.sum_eq_single_of_mem j
        (Finset.mem_range.2 (Nat.lt_succ_self j))]
    · rw [coeff_C_mul, laguerreT_coeff_self, mul_one, endVal]
    · intro i hi hij
      rw [coeff_C_mul, laguerreT_coeff_gt α t (by have := Finset.mem_range.1 hi; omega), mul_zero]
  simp only [coeff_add, coeff_C_mul, coeff_X_mul_derivative, laguerreT_coeff_self, hk,
    laguerreT_coeff_sub α ht] at h
  simp only [endVal] at h ⊢
  linear_combination -h

private lemma polyInt_pos_of_nonneg {t : ℝ} (ht : 0 < t) {f : ℝ[X]} (hf : f ≠ 0)
    (h0 : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ f.eval x) : 0 < polyInt (laguerreWeight α) t f := by
  rw [polyInt_apply]
  obtain ⟨c, hc, hfc⟩ : ∃ c ∈ Ioo (0:ℝ) t, f.eval c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (eq_zero_of_infinite_isRoot f ((Ioo_infinite ht).mono fun x hx => hcon x hx))
  refine intervalIntegral.integral_pos ht (by fun_prop) (fun x hx => ?_) ⟨c, ⟨hc.1.le, hc.2.le⟩, ?_⟩
  · exact mul_nonneg (h0 x ⟨hx.1.le, hx.2⟩) (laguerreWeight_pos α hx.1).le
  · exact mul_pos (lt_of_le_of_ne (h0 c ⟨hc.1.le, hc.2.le⟩) hfc.symm) (laguerreWeight_pos α hc.1)

/-- For `t > 0`, the truncated Laguerre polynomials are positive at the end point `t`. -/
lemma endVal_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < endVal α j t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [endVal_zero]; exact one_pos
  by_contra hcon
  push Not at hcon
  have hdeg : 0 < (laguerreT α t j).degree := by
    rw [← natDegree_pos_iff_degree_pos, laguerreT_natDegree]; exact hj
  have hlc : 0 ≤ (laguerreT α t j).leadingCoeff := by
    rw [(laguerreT_monic α t j).leadingCoeff]; norm_num
  have htop : Tendsto (fun x => (laguerreT α t j).eval x) atTop atTop :=
    (laguerreT α t j).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc
  obtain ⟨T, hT0, hTt⟩ := ((htop.eventually_ge_atTop 0).and (eventually_ge_atTop t)).exists
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hTt (laguerreT α t j).continuous.continuousOn
      ⟨hcon, hT0⟩
  set R := laguerreT α t j /ₘ (X - C z) with hR
  have hfac : (X - C z) * R = laguerreT α t j := mul_divByMonic_eq_iff_isRoot.2 hz0
  have hR0 : R ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact laguerreT_ne_zero α t j hfac.symm
  have hRd : R.degree < (j : WithBot ℕ) := by
    have h1 := degree_divByMonic_lt (laguerreT α t j) (q := X - C z) (laguerreT_ne_zero α t j)
      (by rw [degree_X_sub_C]; exact one_pos)
    exact h1.trans_le (laguerreT_degree_le α t j)
  have h1 := laguerreT_orth α ht hRd
  have h2 : 0 < polyInt (laguerreWeight α) t ((C z - X) * (R * R)) := by
    refine polyInt_pos_of_nonneg α ht (mul_ne_zero ?_ (mul_ne_zero hR0 hR0)) fun x hx => ?_
    · rw [← neg_sub]; exact neg_ne_zero.2 (X_sub_C_ne_zero z)
    · simp only [eval_mul, eval_sub, eval_C, eval_X]
      exact mul_nonneg (by linarith [hx.2, hz.1]) (mul_self_nonneg _)
  have h3 : (C z - X) * (R * R) = -(laguerreT α t j * R) := by rw [← hfac]; ring
  rw [h3, map_neg, h1] at h2
  simp at h2

end OP

section Half

variable (b : ℕ)

/-- The weight `x ↦ x^b e^{-x/2}`, as a continuous function on `ℝ`; `laguerreWeight (2 * b + 1)` is
`x` times its square. -/
def halfWeight : C(ℝ, ℝ) := ⟨fun x => x ^ b * Real.exp (-x / 2), by fun_prop⟩

/-- The value of the weight `halfWeight b` at a real number `x` is `x^b e^{-x/2}`. -/
lemma halfWeight_apply (x : ℝ) : halfWeight b x = x ^ b * Real.exp (-x / 2) := rfl

/-- For `x > 0`, the weight `halfWeight b x = x^b e^{-x/2}` is positive. -/
lemma halfWeight_pos {x : ℝ} (hx : 0 < x) : 0 < halfWeight b x := by
  rw [halfWeight_apply]; positivity

/-- For every real `x`, `x^{2b+1} e^{-x} = x (x^b e^{-x/2})²`, that is
`laguerreWeight (2 * b + 1) x = x * halfWeight b x ^ 2`. -/
lemma laguerreWeight_eq (x : ℝ) : laguerreWeight (2 * b + 1) x = x * halfWeight b x ^ 2 := by
  rw [laguerreWeight_apply, halfWeight_apply, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
  have : (2 : ℕ) * (-x / 2) = -x := by push_cast; ring
  rw [this, pow_succ]; ring

/-- For `t > 0`, the weight `w = halfWeight b`, that is `w(x) = x^b e^{-x/2}`, has at `t` the
derivative `(b / t - 1 / 2) w(t)`. -/
lemma hasDerivAt_halfWeight {t : ℝ} (ht : 0 < t) :
    HasDerivAt (halfWeight b) ((b / t - 1 / 2) * halfWeight b t) t := by
  have h1 := (hasDerivAt_pow b t).fun_mul (((hasDerivAt_neg t).div_const 2).exp)
  refine h1.congr_deriv ?_
  rw [halfWeight_apply]
  rcases b with _ | a
  · simp; ring
  · push_cast
    field_simp
    simp [pow_succ]
    ring

/-- Let `f` be a real polynomial and let `w = halfWeight b`, that is `w(x) = x^b e^{-x/2}`. The
function `x ↦ x f(x) w(x)` has at every real `x` the derivative
`((b + 1) f(x) + x f'(x) - x f(x) / 2) w(x)`. -/
lemma hasDerivAt_ibp_halfWeight (x : ℝ) (f : ℝ[X]) :
    HasDerivAt (fun x => x * f.eval x * halfWeight b x)
    ((C (b + 1 : ℝ) * f + X * derivative f - C (1 / 2 : ℝ) * (X * f)).eval x
        * halfWeight b x) x := by
  have h1 := ((hasDerivAt_id x).fun_mul (f.hasDerivAt x)).fun_mul
    ((hasDerivAt_pow b x).fun_mul (((hasDerivAt_neg x).div_const 2).exp))
  refine h1.congr_deriv ?_
  simp only [halfWeight_apply, eval_add, eval_sub, eval_mul, eval_C, eval_X, id]
  rcases b with _ | a
  · simp; ring
  · push_cast
    ring

private lemma polyInt_ibp_halfWeight (t : ℝ) (f : ℝ[X]) :
    polyInt (halfWeight b) t (C (b + 1 : ℝ) * f + X * derivative f - C (1 / 2 : ℝ) * (X * f))
      = t * f.eval t * halfWeight b t := by
  rw [polyInt_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_ibp_halfWeight b x f) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- The integral `Ψ_j(t) = ∫₀ᵗ p_j(x) x^b e^{-x/2} dx`, where `p_j = laguerreT (2 * b + 1) t j`. -/
def halfMoment (j : ℕ) (t : ℝ) : ℝ := polyInt (halfWeight b) t (laguerreT (2 * b + 1) t j)

/-- The integral `∫₀ᵗ p_j(x) x^b e^{-x/2} dx`, where `p_j = laguerreT (2 * b + 1) t j`, is
`halfMoment b j t`. -/
lemma halfMoment_def (j : ℕ) (t : ℝ) : polyInt (halfWeight b) t (laguerreT (2 * b + 1) t j) =
    halfMoment b j t := rfl

/-- The sum `∑_{i<j} p_i(t) Ψ_i(t) / h_i(t)`, where `p_i = laguerreT (2 * b + 1) t i`,
`h_i = normSqT (2 * b + 1) i` and `Ψ_i = halfMoment b i`. -/
def kernelMoment (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, endVal (2 * b + 1) i t / normSqT (2 * b + 1) i t * halfMoment b i t

/-- The function `θ_j(t) = 1 - t · t^b e^{-t/2} · ∑_{i<j} p_i(t) Ψ_i(t) / h_i(t)`, where the sum is
`kernelMoment b j t`. -/
def theta (j : ℕ) (t : ℝ) : ℝ := 1 - t * halfWeight b t * kernelMoment b j t

/-- The integral `∫₀ᵗ k(x) x^b e^{-x/2} dx`, where `k` is the polynomial
`endKernel (2 * b + 1) t j`, is `kernelMoment b j t`. -/
lemma polyInt_endKernel (j : ℕ) (t : ℝ) : polyInt (halfWeight b) t (endKernel (2 * b + 1) t j) =
    kernelMoment b j t := by
  rw [endKernel, map_sum, kernelMoment]
  exact Finset.sum_congr rfl fun i _ => by rw [polyInt_C_mul, halfMoment, endVal]

/-- For `t > 0`, the derivative of `Ψ_j = halfMoment b j` at `t` is `t^b e^{-t/2} E_j(t) θ_j(t)`,
where `E_j = endVal (2 * b + 1) j` and `θ_j = theta b j`. -/
lemma hasDerivAt_halfMoment {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (halfMoment b j) (halfWeight b t * endVal (2 * b + 1) j t * theta b j t) t := by
  have h := (coeffDeriv_laguerreT (2 * b + 1) ht j).hasDerivAt_polyInt (halfWeight b)
    (fun s => laguerreT_degree_lt (2 * b + 1) s j)
  refine h.congr_deriv ?_
  rw [polyInt_C_mul, polyInt_endKernel, laguerreWeight_eq, theta, endVal]
  ring

private lemma halfMoment_one {t : ℝ} (ht : 0 < t) :
    halfMoment b 1 t = t * laguerreWeight (2 * b + 1) t / normSqT (2 * b + 1) 0 t * halfMoment b 0 t
        - 2 * (t * halfWeight b t) := by
  have h0 : laguerreT (2 * b + 1) t 0 = 1 := by rw [laguerreT_eq]; simp
  have h := polyInt_ibp_halfWeight b t (laguerreT (2 * b + 1) t 0)
  rw [laguerreT_three_term_zero (2 * b + 1) ht, map_sub, map_add, polyInt_C_mul, polyInt_C_mul,
      map_add,
    polyInt_C_mul, diagCoeff_eq (2 * b + 1) ht] at h
  have h1 : polyInt (halfWeight b) t (X * derivative (laguerreT (2 * b + 1) t 0)) = 0 := by
    rw [h0]; simp
  have h2 : (laguerreT (2 * b + 1) t 0).eval t = 1 := by rw [h0, eval_one]
  rw [h1, h2] at h
  simp only [halfMoment_def] at h
  push_cast at h
  linear_combination -2 * h

private lemma halfMoment_succ {t : ℝ} (ht : 0 < t) (j : ℕ) :
    halfMoment b (j + 2) t
        = normSqT (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) j t * halfMoment b j t
      + t * laguerreWeight (2 * b + 1) t * endVal (2 * b + 1) (j + 1) t ^ 2
          / normSqT (2 * b + 1) (j + 1) t
        * halfMoment b (j + 1) t
      - 2 * (t * halfWeight b t * endVal (2 * b + 1) (j + 1) t * theta b (j + 1) t) := by
  have h := polyInt_ibp_halfWeight b t (laguerreT (2 * b + 1) t (j + 1))
  rw [laguerreT_three_term (2 * b + 1) ht j, laguerreT_structure (2 * b + 1) ht j] at h
  simp only [LinearMap.map_sub, LinearMap.map_add, polyInt_C_mul, polyInt_endKernel] at h
  rw [diagCoeff_eq (2 * b + 1) ht] at h
  simp only [halfMoment_def, endVal_def] at h
  rw [theta]
  have hw := laguerreWeight_eq b t
  push_cast at h
  linear_combination -2 * h + 2 * t * endVal (2 * b + 1) (j + 1) t * kernelMoment b (j + 1) t * hw

private lemma kernelMoment_one (t : ℝ) :
    kernelMoment b 1 t = halfMoment b 0 t / normSqT (2 * b + 1) 0 t := by
  rw [kernelMoment, Finset.sum_range_one, endVal_zero]; ring

private lemma kernelMoment_succ (j : ℕ) (t : ℝ) :
    kernelMoment b (j + 1) t = kernelMoment b j t
      + endVal (2 * b + 1) j t / normSqT (2 * b + 1) j t * halfMoment b j t := by
  rw [kernelMoment, Finset.sum_range_succ, ← kernelMoment]

private lemma theta_succ (j : ℕ) (t : ℝ) : theta b (j + 1) t
    = theta b j t - t * halfWeight b t * (endVal (2 * b + 1) j t / normSqT (2 * b + 1) j t *
        halfMoment b j t) := by
  rw [theta, theta, kernelMoment_succ]; ring

/-- For `t > 0`, `θ_{j+1}(t)² = 1 + Ψ_{j+1}(t) Ψ_j(t) / h_j(t)`, where `θ_j = theta b j`,
`Ψ_j = halfMoment b j` and `h_j = normSqT (2 * b + 1) j`. -/
lemma theta_sq {t : ℝ} (ht : 0 < t) (j : ℕ) :
    theta b (j + 1) t ^ 2
        = 1 + halfMoment b (j + 1) t * halfMoment b j t / normSqT (2 * b + 1) j t := by
  induction j with
  | zero =>
    have h0 := (normSqT_pos (2 * b + 1) ht 0).ne'
    rw [theta, zero_add, kernelMoment_one, halfMoment_one b ht, laguerreWeight_eq]
    field_simp
    ring
  | succ j ih =>
    have h0 := (normSqT_pos (2 * b + 1) ht j).ne'
    have h1 := (normSqT_pos (2 * b + 1) ht (j + 1)).ne'
    rw [theta_succ, halfMoment_succ b ht, laguerreWeight_eq]
    have h2 : (theta b (j + 1) t - t * halfWeight b t *
        (endVal (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) (j + 1) t
        * halfMoment b (j + 1) t)) ^ 2
            = theta b (j + 1) t ^ 2 - 2 * t * halfWeight b t * theta b (j + 1) t
        * (endVal (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) (j + 1) t * halfMoment b (j + 1) t)
        + (t * halfWeight b t * (endVal (2 * b + 1) (j + 1) t / normSqT (2 * b + 1) (j + 1) t
        * halfMoment b (j + 1) t)) ^ 2 := by ring
    rw [h2, ih]
    field_simp
    ring

/-- For `t > 0`, the derivative of `θ_{j+1} = theta b (j + 1)` at `t` is
`t^b e^{-t/2} (E_{j+1}(t) Ψ_j(t) + E_j(t) Ψ_{j+1}(t)) / (2 h_j(t))`, where
`E_i = endVal (2 * b + 1) i`, `Ψ_i = halfMoment b i` and `h_j = normSqT (2 * b + 1) j`. -/
lemma hasDerivAt_theta {t : ℝ} (ht : 0 < t) (j : ℕ) :
    HasDerivAt (theta b (j + 1)) (halfWeight b t / (2 * normSqT (2 * b + 1) j t)
      * (endVal (2 * b + 1) (j + 1) t * halfMoment b j t
          + endVal (2 * b + 1) j t * halfMoment b (j + 1) t)) t := by
  have hw := hasDerivAt_halfWeight b ht
  have htw := (hasDerivAt_id t).fun_mul hw
  induction j with
  | zero =>
    have h0 := (normSqT_pos (2 * b + 1) ht 0).ne'
    have hP := hasDerivAt_halfMoment b ht 0
    have hH := hasDerivAt_normSqT (2 * b + 1) ht 0
    have h1 := (hasDerivAt_const t (1:ℝ)).fun_sub (htw.fun_mul (hP.fun_div hH h0))
    have hfun : theta b (0 + 1) = fun x => 1 - id x * halfWeight b x
        * (halfMoment b 0 x / normSqT (2 * b + 1) 0 x) := by
      funext x; rw [theta, zero_add, kernelMoment_one]; rfl
    rw [hfun]
    refine h1.congr_deriv ?_
    simp only [endVal_def, id]
    rw [zero_add, halfMoment_one b ht, endVal_one (2 * b + 1) ht, diagCoeff_eq (2 * b + 1) ht,
        endVal_def, endVal_zero, laguerreWeight_eq]
    have hth : theta b 0 t = 1 := by simp [theta, kernelMoment]
    rw [hth]
    push_cast
    field_simp
    ring
  | succ j ih =>
    have h0 := (normSqT_pos (2 * b + 1) ht j).ne'
    have h1 := (normSqT_pos (2 * b + 1) ht (j + 1)).ne'
    have hP := hasDerivAt_halfMoment b ht (j + 1)
    have hH := hasDerivAt_normSqT (2 * b + 1) ht (j + 1)
    have hE := hasDerivAt_endVal (2 * b + 1) ht j
    have h2 := ih.fun_sub (htw.fun_mul ((hE.fun_div hH h1).fun_mul hP))
    have hfun : theta b (j + 1 + 1) = fun x => theta b (j + 1) x - id x * halfWeight b x
        * (endVal (2 * b + 1) (j + 1) x / normSqT (2 * b + 1) (j + 1) x
            * halfMoment b (j + 1) x) := by
      funext x; rw [theta_succ]; rfl
    rw [hfun]
    refine h2.congr_deriv ?_
    simp only [endVal_def, id]
    rw [halfMoment_succ b ht, endVal_succ (2 * b + 1) ht, diagCoeff_eq (2 * b + 1) ht, endVal_def,
        laguerreWeight_eq]
    push_cast
    field_simp
    ring

end Half

section AtTop

variable (α : ℕ)

private lemma tendsto_pow_mul_laguerreWeight (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * laguerreWeight α t) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + α)
  refine h.congr fun t => ?_
  rw [laguerreWeight_apply, pow_add]; ring

private lemma diagCoeff_pos {t : ℝ} (ht : 0 < t) (j : ℕ) : 0 < diagCoeff α j t := by
  refine div_pos ?_ (normSqT_pos α ht j)
  refine polyInt_pos_of_nonneg α ht (mul_ne_zero (laguerreT_ne_zero α t j)
    (mul_ne_zero X_ne_zero (laguerreT_ne_zero α t j))) fun x hx => ?_
  simp only [eval_mul, eval_X]
  nlinarith [mul_nonneg hx.1 (mul_self_nonneg ((laguerreT α t j).eval x))]

private lemma endVal_le_pow {t : ℝ} (ht : 0 < t) (j : ℕ) : endVal α j t ≤ t ^ j := by
  have hstep : ∀ i, endVal α (i + 1) t ≤ t * endVal α i t := by
    intro i
    rcases i with _ | i
    · rw [zero_add, endVal_one α ht, endVal_zero]
      linarith [diagCoeff_pos α ht 0]
    · rw [endVal_succ α ht]
      have h1 := mul_pos (diagCoeff_pos α ht (i + 1)) (endVal_pos α ht (i + 1))
      have h2 := mul_pos (div_pos (normSqT_pos α ht (i + 1)) (normSqT_pos α ht i))
          (endVal_pos α ht i)
      nlinarith
  induction j with
  | zero => rw [endVal_zero, pow_zero]
  | succ j ih =>
    calc endVal α (j + 1) t ≤ t * endVal α j t := hstep j
      _ ≤ t * t ^ j := by gcongr
      _ = t ^ (j + 1) := by ring

private lemma normSqT_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (j : ℕ) :
    normSqT α j s ≤ normSqT α j t := by
  have hmono : MonotoneOn (normSqT α j) (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_normSqT α (hs.trans_le hx) j).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hasDerivAt_normSqT α (hs.trans hx) j).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hasDerivAt_normSqT α (hs.trans hx) j).deriv]
      exact mul_nonneg (laguerreWeight_pos α (hs.trans hx)).le (sq_nonneg _)
  exact hmono self_mem_Ici hst hst

-- Every one-point term is super-polynomially small.
private lemma tendsto_pow_mul_term (k i j l : ℕ) :
    Tendsto (fun t : ℝ => t ^ k
        * (laguerreWeight α t * endVal α i t * endVal α j t / normSqT α l t)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_laguerreWeight α (k + i + j)).div_const (normSqT α l 1)
  rw [zero_div] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 := endVal_pos α ht i
    have h2 := endVal_pos α ht j
    have h3 := normSqT_pos α ht l
    have h4 := laguerreWeight_pos α ht
    positivity
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (0:ℝ) < t := by linarith
    have h1 := endVal_pos α ht0 i
    have h2 := endVal_pos α ht0 j
    have h3 := normSqT_pos α one_pos l
    have h4 := laguerreWeight_pos α ht0
    rw [← mul_div_assoc]
    refine div_le_div₀ (by positivity) ?_ h3 (normSqT_mono α one_pos ht l)
    have h5 := endVal_le_pow α ht0 i
    have h6 := endVal_le_pow α ht0 j
    calc t ^ k * (laguerreWeight α t * endVal α i t * endVal α j t)
        ≤ t ^ k * (laguerreWeight α t * t ^ i * t ^ j) := by gcongr
      _ = t ^ (k + i + j) * laguerreWeight α t := by ring

/-- The function `ρ_j = endDensity α j` satisfies `t ρ_j(t) → 0` as `t → ∞`. -/
lemma tendsto_t_mul_endDensity (j : ℕ) : Tendsto (fun t => t * endDensity α j t) atTop (𝓝 0) := by
  have h : ∀ i ∈ Finset.range j, Tendsto (fun t : ℝ => t ^ 1 *
      (laguerreWeight α t * endVal α i t * endVal α i t
      / normSqT α i t)) atTop (𝓝 0) := fun i _ => tendsto_pow_mul_term α 1 i i i
  have h2 := tendsto_finsetSum _ h
  rw [Finset.sum_const_zero] at h2
  refine h2.congr fun t => ?_
  rw [endDensity, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The squared norms `h_j = normSqT α j` satisfy `h_{j+1}(t) / h_j(t) → (j + 1)(j + 1 + α)` as
`t → ∞`. -/
lemma tendsto_normSqT_ratio (j : ℕ) :
    Tendsto (fun t => normSqT α (j + 1) t / normSqT α j t) atTop (𝓝 ((j + 1) * (j + 1 + α))) := by
  have h1 := (tendsto_t_mul_endDensity α (j + 1)).const_sub ((j + 1) * (j + 1 + α) : ℝ)
  have h2 := h1.sub (tendsto_pow_mul_term α 1 (j + 1) j j)
  rw [sub_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [normSqT_ratio α ht]; ring

private lemma tendsto_normSqT_zero : Tendsto (normSqT α 0) atTop (𝓝 (α.factorial : ℝ)) := by
  have h0 : ∀ t, laguerreT α t 0 = 1 := fun t => by rw [laguerreT_eq]; simp
  have hG : (α.factorial : ℝ) = ∫ x in Ioi (0:ℝ), Real.exp (-x) * x ^ α := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ α) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := (α + 1 : ℝ)) (by positivity)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp
  rw [hG]
  refine (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr fun t => ?_
  rw [normSqT_eq, h0, polyInt_apply]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [laguerreWeight_apply, mul_comm]

/-- The squared norm `h_j = normSqT α j` satisfies `h_j(t) → j! (j + α)!` as `t → ∞`. -/
lemma tendsto_normSqT (j : ℕ) : Tendsto (normSqT α j) atTop
    (𝓝 ((j.factorial : ℝ) * ((j + α).factorial : ℝ))) := by
  induction j with
  | zero => simpa using tendsto_normSqT_zero α
  | succ j ih =>
    have h := (tendsto_normSqT_ratio α j).mul ih
    have hval : ((j + 1) * (j + 1 + α) : ℝ) * ((j.factorial : ℝ) * ((j + α).factorial : ℝ))
        = ((j + 1).factorial : ℝ) * ((j + 1 + α).factorial : ℝ) := by
      rw [show j + 1 + α = (j + α) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ (normSqT_pos α ht j).ne'

private lemma tendsto_diagCoeff_div (j : ℕ) :
    Tendsto (fun t => diagCoeff α j t / t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (2 * j + 1 + α : ℝ) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := h1.sub (tendsto_pow_mul_term α 0 j j j)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [diagCoeff_eq α ht, endVal_def]
  field_simp

/-- The end-point values `E_j = endVal α j` satisfy `E_{j+1}(t) / (t E_j(t)) → 1` as `t → ∞`. -/
lemma tendsto_endVal_ratio (j : ℕ) :
    Tendsto (fun t => endVal α (j + 1) t / (t * endVal α j t)) atTop (𝓝 1) := by
  induction j with
  | zero =>
    have h := (tendsto_diagCoeff_div α 0).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [zero_add, endVal_one α ht, endVal_zero]
    field_simp
  | succ j ih =>
    have h1 := (tendsto_diagCoeff_div α (j + 1)).const_sub 1
    have h3 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    have h2 := ((tendsto_normSqT_ratio α j).mul (ih.inv₀ one_ne_zero)).mul h3
    have h4 := h1.sub h2
    rw [sub_zero, mul_zero, sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hE1 := (endVal_pos α ht (j + 1)).ne'
    have hE0 := (endVal_pos α ht j).ne'
    have hh0 := (normSqT_pos α ht j).ne'
    rw [endVal_succ α ht]
    field_simp

/-- The end-point value `E_j = endVal α j` satisfies `E_j(t) / t^j → 1` as `t → ∞`. -/
lemma tendsto_endVal_div_pow (j : ℕ) : Tendsto (fun t => endVal α j t / t ^ j) atTop (𝓝 1) := by
  induction j with
  | zero => simp [endVal_zero]
  | succ j ih =>
    have h := (tendsto_endVal_ratio α j).mul ih
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hE0 := (endVal_pos α ht j).ne'
    rw [pow_succ]
    field_simp

end AtTop

section HalfAtTop

variable (b : ℕ)

private lemma tendsto_pow_mul_halfWeight (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * halfWeight b t) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + b : ℕ) : ℝ) (1 / 2) (by norm_num)
  refine h.congr fun t => ?_
  rw [halfWeight_apply, Real.rpow_natCast, pow_add, show -(1 / 2) * t = -t / 2 by ring]; ring

private lemma tendsto_pow_mul_halfWeight_endVal (k j : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * halfWeight b t * endVal (2 * b + 1) j t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_pow_mul_halfWeight b (k + j))
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h1 := endVal_pos (2 * b + 1) ht j
    have h4 := halfWeight_pos b ht
    positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h4 := halfWeight_pos b ht
    calc t ^ k * halfWeight b t * endVal (2 * b + 1) j t ≤ t ^ k * halfWeight b t * t ^ j := by
          gcongr; exact endVal_le_pow (2 * b + 1) ht j
      _ = t ^ (k + j) * halfWeight b t := by ring

/-- The numbers `L_0 = 2^{b+1} b!`, `L_1 = 0` and `L_{j+2} = (j + 1)(j + 2b + 2) L_j`. By
`tendsto_halfMoment_theta`, `L_j` is the limit of `halfMoment b j t` as `t → ∞`. -/
def halfMomentLim : ℕ → ℝ
  | 0 => 2 ^ (b + 1) * (b.factorial : ℝ)
  | 1 => 0
  | (j + 2) => (j + 1) * (j + 1 + (2 * b + 1 : ℕ)) * halfMomentLim j

/-- The numbers `L_j = halfMomentLim b j` vanish for odd `j`: `L_{2i+1} = 0` for every natural
number `i`. -/
lemma halfMomentLim_odd (i : ℕ) : halfMomentLim b (2 * i + 1) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, halfMomentLim, ih, mul_zero]

/-- The numbers `L_j = halfMomentLim b j` satisfy `L_{2i} i! = 2^{b+1} (2i)! (b + i)!` for every
natural number `i`. -/
lemma halfMomentLim_even (i : ℕ) : halfMomentLim b (2 * i) * (i.factorial : ℝ)
    = 2 ^ (b + 1) * ((2 * i).factorial : ℝ) * ((b + i).factorial : ℝ) := by
  induction i with
  | zero => simp [halfMomentLim]
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, halfMomentLim, show b + (i + 1) = (b + i) + 1 by ring,
      Nat.factorial_succ i, Nat.factorial_succ (b + i), Nat.factorial_succ (2 * i + 1),
      Nat.factorial_succ (2 * i)]
    push_cast
    linear_combination (2 * (i:ℝ) + 1) * (2 * i + 1 + (2 * b + 1)) * (i + 1) * ih

private lemma tendsto_halfMoment_zero : Tendsto (halfMoment b 0) atTop (𝓝 (halfMomentLim b 0)) := by
  have h0 : ∀ t, laguerreT (2 * b + 1) t 0 = 1 := fun t => by rw [laguerreT_eq]; simp
  have hint : IntegrableOn (fun x : ℝ => x ^ b * Real.exp (-x / 2)) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (b : ℝ)) (p := 1) (b := 1 / 2)
      (by have : (0:ℝ) ≤ b := by positivity
          linarith) one_pos (by norm_num)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one]
    congr 2; ring
  have hval : halfMomentLim b 0 = ∫ x in Ioi (0:ℝ), x ^ b * Real.exp (-x / 2) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (b + 1 : ℝ)) (r := 1 / 2) (by positivity)
      (by norm_num)
    rw [Real.Gamma_nat_eq_factorial] at h
    rw [halfMomentLim]
    have h1 : ((1:ℝ) / (1 / 2)) ^ (b + 1 : ℝ) = 2 ^ (b + 1) := by
      rw [show ((b:ℝ) + 1) = ((b + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; norm_num
    rw [h1] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
    congr 2; ring
  rw [hval]
  refine (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr fun t => ?_
  rw [halfMoment, h0, polyInt_apply]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [halfWeight_apply]

/-- As `t → ∞`, `Ψ_j(t) → L_j`, `Ψ_{j+1}(t) → L_{j+1}`, `θ_j(t) → 1` and `θ_{j+1}(t) → 1`, where
`Ψ_i = halfMoment b i`, `L_i = halfMomentLim b i` and `θ_i = theta b i`. -/
lemma tendsto_halfMoment_theta (j : ℕ) : Tendsto (halfMoment b j) atTop (𝓝 (halfMomentLim b j)) ∧
    Tendsto (halfMoment b (j + 1)) atTop (𝓝 (halfMomentLim b (j + 1))) ∧
    Tendsto (theta b j) atTop (𝓝 1) ∧ Tendsto (theta b (j + 1)) atTop (𝓝 1) := by
  have hstep : ∀ i, Tendsto (halfMoment b i) atTop (𝓝 (halfMomentLim b i))
      → Tendsto (theta b i) atTop (𝓝 1) →
      Tendsto (theta b (i + 1)) atTop (𝓝 1) := by
    intro i h1 h2
    have h3 := (tendsto_pow_mul_halfWeight_endVal b 1 i).mul
      (((tendsto_normSqT (2 * b + 1) i).inv₀ (by positivity)).mul h1)
    have h4 := h2.sub h3
    rw [zero_mul, sub_zero] at h4
    refine h4.congr fun t => ?_
    rw [theta_succ]; ring
  induction j with
  | zero =>
    have h0 := tendsto_halfMoment_zero b
    have ht0 : Tendsto (theta b 0) atTop (𝓝 1) := by
      have : theta b 0 = fun _ => 1 := by funext t; simp [theta, kernelMoment]
      rw [this]; exact tendsto_const_nhds
    refine ⟨h0, ?_, ht0, hstep 0 h0 ht0⟩
    have h1 := ((tendsto_pow_mul_term (2 * b + 1) 1 0 0 0).mul h0).sub
      ((tendsto_pow_mul_halfWeight b 1).const_mul 2)
    simp only [zero_mul, mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [zero_add, halfMoment_one b ht, endVal_zero]; ring
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h2, ?_, h4, hstep _ h2 h4⟩
    have h5 := (((tendsto_normSqT_ratio (2 * b + 1) j).mul h1).add
      ((tendsto_pow_mul_term (2 * b + 1) 1 (j + 1) (j + 1) (j + 1)).mul h2)).sub
      (((tendsto_pow_mul_halfWeight_endVal b 1 (j + 1)).mul h4).const_mul 2)
    simp only [zero_mul, mul_zero, sub_zero, add_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [halfMoment_succ b ht]; ring

end HalfAtTop

end

end MathlibExt.Probability.TracyWidom
