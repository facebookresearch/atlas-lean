/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.Mutation
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Basis.Defs

/-! # The mutation generator on monomials

For positive mutation parameters, the Wright–Fisher generator with two-way mutation
annihilates constants and sends each monomial `x ^ n` with `n ≥ 1` to an explicit
combination of `x ^ (n - 1)` and `x ^ n`. It therefore restricts to a linear
endomorphism of the real polynomials of degree at most `N` for every `N`, whose matrix
in the ordered monomial basis is upper triangular with explicit diagonal entries.

Reference: R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees",
in N. H. Bingham and C. M. Goldie (eds.), _Probability and Mathematical Genetics:
Papers in Honour of Sir John Kingman_, London Mathematical Society Lecture Note Series
378, Cambridge University Press (2010), 358–379,
`https://doi.org/10.1017/CBO9781139107174.017`: Section 2, (2.6), and Section 1, (1.1),
(1.2) and (1.4). Section and equation numbers as in arXiv:1003.4650v1,
`https://arxiv.org/abs/1003.4650`.
-/

@[expose] public section

namespace Domains.Biology.MutationGeneratorMonomials

open MathlibExt.Biology.PopulationGenetics.Diffusion

/-- Coefficient of `x ^ (k - 1)` in `L x ^ k`: `k * (k - 1 + θ₁) / 2`. -/
private noncomputable def genCoeff (θ₁ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1 + θ₁) / 2

/-- Diagonal rate `λ k = k * (k - 1 + θ₁ + θ₂) / 2`. -/
private noncomputable def genRate (θ₁ θ₂ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1 + (θ₁ + θ₂)) / 2

/-- The coefficient `genCoeff θ₁ k` of `x ^ (k - 1)` vanishes at `k = 0`. -/
private theorem genCoeff_zero (θ₁ : ℝ) : genCoeff θ₁ 0 = 0 := by
  simp [genCoeff]

/-- The diagonal rate vanishes at `k = 0`. -/
private theorem genRate_zero (θ₁ θ₂ : ℝ) : genRate θ₁ θ₂ 0 = 0 := by
  simp [genRate]

/-- The generator annihilates constant functions. -/
private theorem mutationGenerator_const (θ₁ θ₂ x : ℝ) :
    mutationGenerator θ₁ θ₂ (fun _ => 1) x = 0 := by
  simp [mutationGenerator, deriv_const]

/-- The generator on monomials `x ^ n` for `n ≥ 1`. -/
private theorem mutationGenerator_pow (θ₁ θ₂ : ℝ) (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    mutationGenerator θ₁ θ₂ (fun y => y ^ n) x =
      genCoeff θ₁ n * x ^ (n - 1) - genRate θ₁ θ₂ n * x ^ n := by
  rcases n with _ | _ | k
  · omega
  · simp only [zero_add]
    have hfun : (fun y : ℝ => y ^ 1) = id := funext fun y => pow_one y
    rw [hfun, mutationGenerator_id]
    simp only [genCoeff, genRate, Nat.cast_one, show (1 : ℕ) - 1 = 0 by decide, pow_zero,
      pow_one]
    ring
  · have hD : deriv (fun y : ℝ => y ^ (k + 1 + 1)) =
        fun y => ((k + 1 + 1 : ℕ) : ℝ) * y ^ (k + 1 + 1 - 1) :=
      funext fun y => (hasDerivAt_pow _ y).deriv
    rw [mutationGenerator, hD,
      ((hasDerivAt_pow (k + 1 + 1 - 1) x).const_mul (((k + 1 + 1 : ℕ) : ℝ))).deriv]
    have e1 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [e1]
    have e2 : k + 1 - 1 = k := by omega
    rw [e2]
    simp only [genCoeff, genRate]
    push_cast
    have p1 : x ^ (k + 1) = x ^ k * x := pow_succ x k
    have p2 : x ^ (k + 1 + 1) = x ^ (k + 1) * x := pow_succ x (k + 1)
    rw [p2, p1]
    ring

/-- The generator is additive in the test function. -/
private theorem mutationGenerator_add (θ₁ θ₂ : ℝ) (f g : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : Differentiable ℝ (deriv f)) (hg' : Differentiable ℝ (deriv g)) (x : ℝ) :
    mutationGenerator θ₁ θ₂ (fun y => f y + g y) x =
      mutationGenerator θ₁ θ₂ f x + mutationGenerator θ₁ θ₂ g x := by
  have h1 : deriv (fun y => f y + g y) = fun y => deriv f y + deriv g y :=
    funext fun y => deriv_add (hf y) (hg y)
  have h2 : deriv (deriv (fun y => f y + g y)) x = deriv (deriv f) x + deriv (deriv g) x := by
    rw [h1]; exact deriv_add (hf' x) (hg' x)
  have h1x : deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
    deriv_add (hf x) (hg x)
  simp only [mutationGenerator, h1x, h2]
  ring

/-- The generator is homogeneous in the test function. -/
private theorem mutationGenerator_smul (θ₁ θ₂ : ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    mutationGenerator θ₁ θ₂ (fun y => c • f y) x = c • mutationGenerator θ₁ θ₂ f x := by
  simp only [smul_eq_mul]
  have h1 : deriv (fun y => c * f y) = fun y => c * deriv f y :=
    deriv_const_mul_field' c
  have h2 : deriv (deriv (fun y => c * f y)) x = c * deriv (deriv f) x := by
    rw [h1]; exact deriv_const_mul_field c
  have h1x : deriv (fun y => c * f y) x = c * deriv f x := deriv_const_mul_field c
  simp only [mutationGenerator, h1x, h2]
  ring

/-- The generator applied to the evaluation function of a low-degree polynomial. -/
private noncomputable def genEvalLin (θ₁ θ₂ : ℝ) (N : ℕ) (x : ℝ) :
    Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ] ℝ where
  toFun := fun p => mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x
  map_add' := fun p q => by
    change mutationGenerator θ₁ θ₂ (fun y => (p + q).val.eval y) x =
      mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x +
        mutationGenerator θ₁ θ₂ (fun y => q.val.eval y) x
    have heq : (fun y => (p + q).val.eval y) = (fun y => p.val.eval y + q.val.eval y) := by
      funext y; simp only [Submodule.coe_add, Polynomial.eval_add]
    have hdp : Differentiable ℝ (deriv fun y => p.val.eval y) := by
      have hfun : (deriv fun y => p.val.eval y) = fun y => p.val.derivative.eval y :=
        funext fun y => Polynomial.deriv p.val
      rw [hfun]; exact Polynomial.differentiable _
    have hdq : Differentiable ℝ (deriv fun y => q.val.eval y) := by
      have hfun : (deriv fun y => q.val.eval y) = fun y => q.val.derivative.eval y :=
        funext fun y => Polynomial.deriv q.val
      rw [hfun]; exact Polynomial.differentiable _
    rw [heq]
    exact mutationGenerator_add θ₁ θ₂ _ _ (Polynomial.differentiable _)
      (Polynomial.differentiable _) hdp hdq x
  map_smul' := fun c p => by
    change mutationGenerator θ₁ θ₂ (fun y => (c • p).val.eval y) x =
      c • mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x
    have heq : (fun y => (c • p).val.eval y) = (fun y => c • p.val.eval y) := by
      funext y; simp only [Submodule.coe_smul]
      rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]
    rw [heq]
    exact mutationGenerator_smul θ₁ θ₂ c _ x

/-- Evaluating the image polynomial agrees with the generator on monomials. -/
private theorem basis_eval_eq (θ₁ θ₂ x : ℝ) (k : ℕ) :
    (Polynomial.monomial (k - 1) (genCoeff θ₁ k) -
      Polynomial.monomial k (genRate θ₁ θ₂ k)).eval x =
      mutationGenerator θ₁ θ₂ (fun y => y ^ k) x := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have hL : (Polynomial.monomial ((0 : ℕ) - 1) (genCoeff θ₁ 0) -
        Polynomial.monomial 0 (genRate θ₁ θ₂ 0)).eval x = 0 := by
      simp [genCoeff, genRate]
    have hR : (fun y : ℝ => y ^ (0 : ℕ)) = (fun _ => 1) := by simp
    rw [hL, hR]
    exact (mutationGenerator_const θ₁ θ₂ x).symm
  · have hk : 1 ≤ k := hpos
    rw [mutationGenerator_pow θ₁ θ₂ k hk x]
    simp only [Polynomial.eval_sub, Polynomial.eval_monomial]

/-- The generator restricts to low-degree polynomials, triangular in the monomial basis. -/
private theorem matrix_part (θ₁ θ₂ : ℝ) (N : ℕ) :
    ∃ A : Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (N + 1),
      (∀ (p : Polynomial.degreeLT ℝ (N + 1)) (x : ℝ),
        (A p).val.eval x = mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x) ∧
      let M := LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ (N + 1))
        (Polynomial.degreeLT.basis ℝ (N + 1)) A
      M.IsUpperTriangular ∧ ∀ i : Fin (N + 1), M i i = -genRate θ₁ θ₂ i.val := by
  have hmem : ∀ j : Fin (N + 1),
      (Polynomial.monomial (j.val - 1) (genCoeff θ₁ j.val) -
        Polynomial.monomial j.val (genRate θ₁ θ₂ j.val) : Polynomial ℝ) ∈
        Polynomial.degreeLT ℝ (N + 1) := by
    intro j
    rw [Polynomial.mem_degreeLT]
    have hj2 := j.2
    have hj : j.val ≤ N := by omega
    refine lt_of_le_of_lt
      (Polynomial.degree_sub_le_of_le (Polynomial.degree_monomial_le _ _)
        (Polynomial.degree_monomial_le _ _)) ?_
    rw [max_lt_iff]
    constructor
    · exact Nat.cast_lt.2 (by omega)
    · exact Nat.cast_lt.2 (by omega)
  set A : Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ] Polynomial.degreeLT ℝ (N + 1) :=
    Module.Basis.constr (Polynomial.degreeLT.basis ℝ (N + 1)) ℝ
      (fun j =>
        ⟨Polynomial.monomial (j.val - 1) (genCoeff θ₁ j.val) -
          Polynomial.monomial j.val (genRate θ₁ θ₂ j.val), hmem j⟩) with hA
  refine ⟨A, ?_, ?_⟩
  · intro p x
    have hmaps : ((Polynomial.aeval x).toLinearMap).comp
        ((Polynomial.degreeLT ℝ (N + 1)).subtype.comp A) =
        genEvalLin θ₁ θ₂ N x :=
      Module.Basis.ext (Polynomial.degreeLT.basis ℝ (N + 1)) (fun j => by
        change (Polynomial.aeval x) (A (Polynomial.degreeLT.basis ℝ (N + 1) j)).val =
          mutationGenerator θ₁ θ₂
            (fun y => (Polynomial.degreeLT.basis ℝ (N + 1) j).val.eval y) x
        rw [Polynomial.coe_aeval_eq_eval]
        rw [hA]
        simp only [Module.Basis.constr_basis]
        rw [Polynomial.degreeLT.basis_val]
        have hfun : (fun y : ℝ =>
            ((Polynomial.X : Polynomial ℝ) ^ (↑j : ℕ)).eval y) = (fun y => y ^ (↑j : ℕ)) := by
          funext y; simp [Polynomial.eval_pow, Polynomial.eval_X]
        rw [hfun]
        change (Polynomial.monomial (↑j - 1) (genCoeff θ₁ ↑j) -
          Polynomial.monomial ↑j (genRate θ₁ θ₂ ↑j)).eval x =
          mutationGenerator θ₁ θ₂ (fun y => y ^ (↑j : ℕ)) x
        exact basis_eval_eq θ₁ θ₂ x ↑j)
    have h : (Polynomial.aeval x) (A p).val =
        mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x :=
      congrArg (fun F => F p) hmaps
    rw [Polynomial.coe_aeval_eq_eval] at h
    exact h
  · refine ⟨?_, ?_⟩
    · intro i j h
      have h' : (↑j : ℕ) < ↑i := h
      simp only [LinearMap.toMatrix_apply, hA, Module.Basis.constr_basis,
        Polynomial.degreeLT.basis_repr]
      change (Polynomial.monomial (↑j - 1) (genCoeff θ₁ ↑j) -
        Polynomial.monomial ↑j (genRate θ₁ θ₂ ↑j)).coeff ↑i = 0
      rw [Polynomial.coeff_sub]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      have n1 : ¬ ((↑j : ℕ) - 1 = ↑i) := by omega
      have n2 : ¬ ((↑j : ℕ) = ↑i) := by omega
      rw [ite_eq_right (Ne.symm n1), ite_eq_right (Ne.symm n2)]
      simp
    · intro i
      simp only [LinearMap.toMatrix_apply, hA, Module.Basis.constr_basis,
        Polynomial.degreeLT.basis_repr]
      change (Polynomial.monomial (↑i - 1) (genCoeff θ₁ ↑i) -
        Polynomial.monomial ↑i (genRate θ₁ θ₂ ↑i)).coeff ↑i =
        -genRate θ₁ θ₂ ↑i
      rw [Polynomial.coeff_sub]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hi : (↑i : ℕ) = 0
      · simp only [hi, genCoeff_zero, genRate_zero]
        simp
      · have n1 : ¬ ((↑i : ℕ) - 1 = ↑i) := by omega
        rw [ite_eq_right (Ne.symm n1)]
        simp

/-- For positive mutation parameters, the Wright–Fisher generator annihilates constants
and sends `x^n` to `n * (n - 1 + θ₁) / 2 * x^(n-1) - rate n * x^n`, where
`rate n = n * (n - 1 + θ₁ + θ₂) / 2` and `rate 0 = 0`. For every `N`, it restricts to a
linear endomorphism of the real polynomials of degree at most `N`, represented here by
`Polynomial.degreeLT ℝ (N + 1)`. In the ordered basis `1, x, …, x^N`, its matrix is
upper triangular with diagonal entries `-rate n`. The evaluation identity identifies this
endomorphism with the existing analytic generator at every real point.

Source: R. C. Griffiths and D. Spanò, "Diffusion processes and coalescent trees",
in Probability and Mathematical Genetics, LMS Lecture Note Series 378 (2010), 358–379,
https://doi.org/10.1017/CBO9781139107174.017, Sections 1–2, equations (1.1), (1.2),
(1.4) and (2.6), numbered as in https://arxiv.org/abs/1003.4650v1.
Here `θ₁` is mutation towards the allele, following (2.6) and the stationary-density
convention; the parameters are interchanged in the source's displayed (1.1). -/
public theorem mutationGenerator_monomials (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    let rate : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + (θ₁ + θ₂)) / 2
    (∀ x : ℝ, mutationGenerator θ₁ θ₂ (fun _ => 1) x = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      mutationGenerator θ₁ θ₂ (fun y => y ^ n) x =
        (n : ℝ) * ((n : ℝ) - 1 + θ₁) / 2 * x ^ (n - 1) - rate n * x ^ n) ∧
    rate 0 = 0 ∧
    (∀ N : ℕ, ∃ A : Polynomial.degreeLT ℝ (N + 1) →ₗ[ℝ]
        Polynomial.degreeLT ℝ (N + 1),
      (∀ (p : Polynomial.degreeLT ℝ (N + 1)) (x : ℝ),
        (A p).val.eval x = mutationGenerator θ₁ θ₂ (fun y => p.val.eval y) x) ∧
      let M := LinearMap.toMatrix (Polynomial.degreeLT.basis ℝ (N + 1))
        (Polynomial.degreeLT.basis ℝ (N + 1)) A
      M.IsUpperTriangular ∧ ∀ i : Fin (N + 1), M i i = -rate i.val)
    := by
  have _pos1 : 0 < θ₁ := hθ₁
  have _pos2 : 0 < θ₂ := hθ₂
  refine ⟨fun x => mutationGenerator_const θ₁ θ₂ x, ?_, genRate_zero θ₁ θ₂, ?_⟩
  · intro n hn x
    exact mutationGenerator_pow θ₁ θ₂ n hn x
  · intro N
    exact matrix_part θ₁ θ₂ N

end Domains.Biology.MutationGeneratorMonomials
