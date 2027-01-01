/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SecantConjecture.PolynomialWronskian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Constant-coefficient differential operators on tuples of polynomials

For `q f : ℂ[X]`, `derivAct q f` is the polynomial `q(∂) f`, where `∂` is the derivation of
`ℂ[X]`. For a list `s` of complex numbers, `oneSubProd s = ∏ b ∈ s, (1 - b X)`; these are exactly
the polynomials with constant term `1`, and `oneSubProd s` is invertible modulo each power of `X`,
with an inverse of the same form (`exists_oneSubProd_inverse`).

If the tuple `f` corresponds to the pair of matrices `(M, L)`, the value at `0` of the Wronskian
of a tuple `g` with `∏ j, (1 - a j ∂) (g i) = f i` is, up to the constant factor of `f`, the
determinant of `M + ∑ j, a j (1 - a j L)⁻¹` (`CalogeroMoserPair.wronskian_inverse`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

variable {p n : ℕ}

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- The product of the polynomials `1 - b X`, for `b` in `s`. -/
@[expose] public def oneSubProd (s : List ℂ) : ℂ[X] := (s.map fun b => 1 - C b * X).prod

/-- Adding `b` to the list multiplies the product by `1 - b X`. -/
public lemma oneSubProd_cons (b : ℂ) (s : List ℂ) :
    oneSubProd (b :: s) = (1 - C b * X) * oneSubProd s := by simp [oneSubProd]

/-- The product `oneSubProd s` has the value `1` at `0`. -/
public lemma oneSubProd_eval_zero (s : List ℂ) : (oneSubProd s).eval 0 = 1 := by
  induction s with
  | nil => simp [oneSubProd]
  | cons b s ih => rw [oneSubProd_cons, eval_mul, ih]; simp

/-- A polynomial with value `1` at `0` is a product of polynomials `1 - b X`. -/
lemma exists_eq_oneSubProd (q : ℂ[X]) (hq : q.eval 0 = 1) : ∃ s, q = oneSubProd s := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  by_cases hd : q.natDegree = 0
  · refine ⟨[], ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd] at hq ⊢
    simp only [eval_C] at hq
    simp [oneSubProd, hq]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (by
      intro h; exact hd (natDegree_eq_of_degree_eq_some h))
    have hr0 : r ≠ 0 := by rintro rfl; rw [IsRoot, hq] at hr; exact one_ne_zero hr
    obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hr
    have hq'0 : q' ≠ 0 := by rintro rfl; rw [mul_zero] at hq'; rw [hq'] at hq; simp at hq
    have h1 : q = (1 - C r⁻¹ * X) * (C (-r) * q') := by
      rw [hq']
      have : C r⁻¹ * C r = (1 : ℂ[X]) := by rw [← C_mul, inv_mul_cancel₀ hr0, C_1]
      rw [map_neg]
      linear_combination (-(X * q')) * this
    have h2 : (C (-r) * q').eval 0 = 1 := by
      have := hq; rw [h1, eval_mul] at this; simpa using this
    have h3 : (C (-r) * q').natDegree < n := by
      rw [natDegree_C_mul (neg_ne_zero.mpr hr0), ← hn, hq',
        natDegree_mul (X_sub_C_ne_zero r) hq'0, natDegree_X_sub_C]
      omega
    obtain ⟨s, hs⟩ := ih _ h3 _ h2 rfl
    exact ⟨r⁻¹ :: s, by rw [oneSubProd_cons, ← hs]; exact h1⟩

/-- The polynomial `q(∂) f`, where `∂` is the derivation of `ℂ[X]`. -/
@[expose] public def derivAct (q : ℂ[X]) (f : ℂ[X]) : ℂ[X] :=
  aeval (derivative : ℂ[X] →ₗ[ℂ] ℂ[X]) q f

/-- The product `q * r` acts as `r` followed by `q`. -/
public lemma derivAct_mul (q r f : ℂ[X]) : derivAct (q * r) f = derivAct q (derivAct r f) := by
  rw [derivAct, map_mul, mul_apply_eq_comp]; rfl

/-- The polynomial `1` acts as the identity. -/
public lemma derivAct_one (f : ℂ[X]) : derivAct 1 f = f := by simp [derivAct]

/-- The difference `q - r` acts as the difference of the actions of `q` and `r`. -/
public lemma derivAct_sub (q r f : ℂ[X]) :
    derivAct (q - r) f = derivAct q f - derivAct r f := by simp [derivAct]

/-- The polynomial `X ^ k` acts as the `k`-th derivative. -/
public lemma derivAct_X_pow (k : ℕ) (f : ℂ[X]) : derivAct (X ^ k) f = derivative^[k] f := by
  rw [derivAct, map_pow, aeval_X, pow_apply_eq_iterate]

/-- The polynomial `1 - b X` sends `f` to `f - b f'`. -/
public lemma derivAct_one_sub (b : ℂ) (f : ℂ[X]) :
    derivAct (1 - C b * X) f = f - C b * derivative f := by
  simp only [derivAct, map_sub, map_one, map_mul, aeval_C, aeval_X, LinearMap.sub_apply,
    one_apply_eq_self, mul_apply_eq_comp, Module.algebraMap_end_apply]
  rw [smul_eq_C_mul]

lemma CalogeroMoserPair.list (hp : 0 < p) {f : Fin p → ℂ[X]} {M L : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (hc : c ≠ 0) (h : CalogeroMoserPair f M L c) {N : ℕ} (hN : L ^ N = 0) (s : List ℂ) :
    CalogeroMoserPair (fun i => derivAct (oneSubProd s) (f i))
      (M - (s.map fun b => b • truncGeom N L b).sum) L c := by
  induction s with
  | nil =>
    have : (fun i => derivAct (oneSubProd []) (f i)) = f := by
        ext1 i; simp [oneSubProd, derivAct_one]
    rw [this]; simpa using h
  | cons b s ih =>
    have h1 := ih.step hp hc (truncGeom_mul hN b)
    have h2 : oneSubDeriv b (fun i => derivAct (oneSubProd s) (f i)) = fun i =>
        derivAct (oneSubProd (b :: s)) (f i) := by
      ext1 i; rw [oneSubProd_cons, derivAct_mul, derivAct_one_sub]; rfl
    rw [h2] at h1
    have h3 : M - (s.map fun b => b • truncGeom N L b).sum - b • truncGeom N L b =
        M - ((b :: s).map fun b => b • truncGeom N L b).sum := by
      rw [List.map_cons, List.sum_cons]; abel
    rwa [h3] at h1

/-- The polynomial whose value at `L` is `truncGeom N L b`. -/
def truncGeomPoly (N : ℕ) (b : ℂ) : ℂ[X] := ∑ k ∈ Finset.range N, (C b * X) ^ k

lemma aeval_truncGeomPoly (N : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) :
    aeval L (truncGeomPoly N b) = truncGeom N L b := by
  simp only [truncGeomPoly, truncGeom, map_sum, map_pow, map_mul, aeval_C, aeval_X,
    Algebra.smul_def]

/-- The sum over `b` in `s` of the truncated power series `b / (1 - b X)`. -/
def logDerivPoly (N : ℕ) (s : List ℂ) : ℂ[X] := (s.map fun b => C b * truncGeomPoly N b).sum

lemma aeval_logDerivPoly (N : ℕ) (L : Matrix (Fin n) (Fin n) ℂ) (s : List ℂ) :
    aeval L (logDerivPoly N s) = (s.map fun b => b • truncGeom N L b).sum := by
  rw [logDerivPoly, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp, map_mul, aeval_C, aeval_truncGeomPoly, Algebra.smul_def]

/-- `-logDerivPoly N s` is the logarithmic derivative of `oneSubProd s` modulo `X ^ N`. -/
lemma exists_logDerivPoly (N : ℕ) (s : List ℂ) :
    ∃ r, derivative (oneSubProd s) = -(logDerivPoly N s) * oneSubProd s + r * X ^ N := by
  induction s with
  | nil => exact ⟨0, by simp [oneSubProd, logDerivPoly]⟩
  | cons b s ih =>
    obtain ⟨r, hr⟩ := ih
    have h1 : truncGeomPoly N b * (1 - C b * X) = 1 - (C b * X) ^ N := by
      rw [truncGeomPoly, geom_sum_mul_neg]
    refine ⟨(1 - C b * X) * r - C b * C b ^ N * oneSubProd s, ?_⟩
    have h2 : logDerivPoly N (b :: s) = C b * truncGeomPoly N b + logDerivPoly N s := by
        simp [logDerivPoly]
    rw [oneSubProd_cons, derivative_mul, hr, h2]
    have h3 : derivative (1 - C b * X) = -C b := by simp
    rw [h3]
    rw [mul_pow] at h1
    linear_combination (C b * oneSubProd s) * h1

/-- Modulo `X ^ (K + 1)`, `oneSubProd s` has an inverse of the form `oneSubProd t`. -/
public lemma exists_oneSubProd_inverse (s : List ℂ) (K : ℕ) :
    ∃ t v, oneSubProd t * oneSubProd s + v * X ^ (K + 1) = 1 := by
  have h1 : IsCoprime (oneSubProd s) (X ^ (K + 1)) := by
    apply IsCoprime.pow_right
    obtain ⟨w, hw⟩ : X ∣ oneSubProd s - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, oneSubProd_eval_zero]; simp
    exact ⟨1, -w, by linear_combination hw⟩
  obtain ⟨u, v, huv⟩ := h1
  have h2 : u.eval 0 = 1 := by
    have := congrArg (eval 0) huv
    simpa [oneSubProd_eval_zero] using this
  obtain ⟨t, rfl⟩ := exists_eq_oneSubProd u h2
  exact ⟨t, v, huv⟩

/-- The value at `0` of `Wr g`, if `∏ j, (1 - a j ∂) (g i) = f i`, `p > 0` and `c ≠ 0`. -/
public theorem CalogeroMoserPair.wronskian_inverse (hp : 0 < p) {f : Fin p → ℂ[X]}
    {M L : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0) (h : CalogeroMoserPair f M L c) {q : ℕ}
    (a : Fin q → ℂ) (g : Fin p → ℂ[X]) (hg : ∀ i, derivAct (oneSubProd (List.ofFn a)) (g i) = f i) :
    (Wr g).eval 0 = c * (M + ∑ j, a j • (1 - a j • L)⁻¹).det := by
  obtain ⟨N, hN⟩ := h.nil
  set K := N + ∑ i, (g i).natDegree with hK
  obtain ⟨t, v, htv⟩ := exists_oneSubProd_inverse (List.ofFn a) K
  have hgt : (fun i => derivAct (oneSubProd t) (f i)) = g := by
    ext1 i
    have h1 : derivAct (v * X ^ (K + 1)) (g i) = 0 := by
      rw [derivAct_mul, derivAct_X_pow, iterate_derivative_eq_zero]
      · simp [derivAct]
      · have := Finset.single_le_sum (f := fun i => (g i).natDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
    have h2 : oneSubProd t * oneSubProd (List.ofFn a) = 1 - v * X ^ (K + 1) := by rw [← htv]; ring
    rw [← hg i, ← derivAct_mul, h2, derivAct_sub, h1, derivAct_one, sub_zero]
  have h1 := (h.list hp hc hN t).wronskian_eq
  rw [hgt] at h1
  rw [h1, eval_mul, eval_C, detXAdd_eval, zero_smul, zero_add]
  congr 2
  rw [sub_eq_add_neg]
  congr 1
  have hinv : ∀ j, (1 - a j • L)⁻¹ = truncGeom N L (a j) := fun j =>
    Matrix.inv_eq_right_inv (truncGeom_mul hN (a j))
  simp only [hinv]
  have hS : ∑ j, a j • truncGeom N L (a j) = aeval L (logDerivPoly N (List.ofFn a)) := by
    rw [aeval_logDerivPoly, List.map_ofFn, List.sum_ofFn]; rfl
  rw [hS, ← aeval_logDerivPoly]
  obtain ⟨r₁, hr₁⟩ := exists_logDerivPoly N t
  obtain ⟨r₂, hr₂⟩ := exists_logDerivPoly N (List.ofFn a)
  have hXN : aeval L (X ^ N : ℂ[X]) = 0 := by rw [map_pow, aeval_X, hN]
  have hd := congrArg derivative htv
  rw [derivative_add, derivative_mul, hr₁, hr₂, derivative_mul, derivative_X_pow, derivative_one,
    Nat.add_sub_cancel] at hd
  have hXK : (X ^ K : ℂ[X]) = X ^ N * X ^ (∑ i, (g i).natDegree) := by rw [hK, pow_add]
  have key : ∃ w, logDerivPoly N t + logDerivPoly N (List.ofFn a) = w * X ^ N := by
    refine ⟨r₁ * oneSubProd (List.ofFn a) + oneSubProd t * r₂ +
        (derivative v * X + v * C (((K + 1 : ℕ)) : ℂ) +
      v * X * (logDerivPoly N t + logDerivPoly N (List.ofFn a))) * X ^ (∑ i, (g i).natDegree), ?_⟩
    rw [pow_succ] at htv hd
    rw [hXK] at htv hd
    linear_combination (-(logDerivPoly N t + logDerivPoly N (List.ofFn a))) * htv - hd
  obtain ⟨w, hw⟩ := key
  have h5 := congrArg (aeval L) hw
  rw [map_add, map_mul, hXN, mul_zero] at h5
  exact (neg_eq_of_add_eq_zero_right h5)

end SecantConjecture
