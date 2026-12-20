/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import MathlibExt.Probability.Statistics.SteinLemma
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open ProbabilityTheory MeasureTheory Polynomial Finset Complex
open scoped Nat

private noncomputable abbrev γ := gaussianReal 0 1
private noncomputable def moment (m : ℕ) : ℝ := ∫ x : ℝ,x^m ∂γ

private lemma intpow (m : ℕ) : Integrable (fun x : ℝ => x^m) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (m:ENNReal)
    (by finiteness)).integrable_norm_pow'
  exact (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^m) γ)).mp
    (by simpa only [id_eq,Real.norm_eq_abs,abs_pow] using h)

private lemma twoMore (m : ℕ) : moment (m+2)=(m+1:ℕ)*moment m := by
  have h := (integrable_and_integral_sub_mul_gaussianReal 0 1
    (fun x => hasDerivAt_pow (m+1) x) (by
      simpa only [Nat.add_sub_cancel] using (intpow m).const_mul ((m+1:ℕ):ℝ))).2
  convert h using 1
  · apply integral_congr_ae; filter_upwards with x; simp [pow_succ]; ring
  · simp [moment,integral_const_mul]

/-- **Hermite polynomials are moments of a real shift by imaginary Gaussian noise.**
For a real number $z$ and a standard normal $G$, the expectation of $(z+\mathrm iG)^n$
is the real number $H_n(z)$, where $H_n$ is the probabilists' Hermite polynomial. The
integral is a finite binomial sum: each even noise power $2k$ contributes the sign
$(-1)^k$ and Gaussian moment $(2k-1)!!$, with the moment of order zero equal to one.
Every odd noise power has zero contribution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.12(a–b), p. 371, which asks for the imaginary Gaussian
moment representation and explicit formulas for the probabilists’ Hermite polynomials. The
integral identity and its expansion using Gaussian moments are proved here. -/
theorem imaginary_gaussian_hermite (n : ℕ) (z : ℝ) :
    let M := fun m : ℕ => ∫ x : ℝ, x ^ m ∂gaussianReal 0 1
    (∀ k : ℕ, M (2*k) = ((2*k-1)‼ : ℕ) ∧ M (2*k+1) = 0) ∧
      (∫ x : ℝ, ((z : ℂ) + I * x) ^ n ∂gaussianReal 0 1) = (aeval z (hermite n) : ℝ) ∧
      (aeval z (hermite n) : ℝ) = ∑ j ∈ range (n+1), if Even (n-j) then
        (n.choose j : ℝ) * z ^ j * (-1) ^ ((n-j)/2) * M (n-j) else 0 := by
  intro M
  have moments k : moment (2*k)=((2*k-1)‼:ℕ) ∧ moment (2*k+1)=0 := by
    induction k with
    | zero => norm_num [moment,integral_id_gaussianReal]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by ring,twoMore,ih.1,show 2*k+2-1=2*k+1 by omega,
        Nat.doubleFactorial_add_one,show 2*k+2+1=(2*k+1)+2 by omega,twoMore,ih.2]; push_cast; simp
  let c j := ((hermite n).coeff j : ℤ)
  have coeff j (hj : j≤n) : (c j:ℝ)=if Even (n-j) then
      (n.choose j:ℝ)*(-1)^((n-j)/2)*moment (n-j) else 0 := by
    dsimp only [c]; rcases Nat.even_or_odd (n-j) with ev|od
    · obtain ⟨k,hk⟩ := ev; have h : n-j=2*k := by omega
      have par : Even (n+j) := ⟨k+j,by omega⟩
      rw [Polynomial.coeff_hermite_of_even_add par,h,(moments k).1]; simp; ring
    · have par : Odd (n+j) := by obtain ⟨k,h⟩ := od; exact ⟨k+j,by omega⟩
      simp [Polynomial.coeff_hermite_of_odd_add par,(Nat.not_even_iff_odd.mpr od)]
  have cM j (hj : j≤n) : (c j:ℂ)=(n.choose j:ℂ)*I^(n-j)*(moment (n-j):ℂ) := by
    have t := congrArg (fun a : ℝ => (a:ℂ)) (coeff j hj)
    rcases Nat.even_or_odd (n-j) with ev|od
    · obtain ⟨k,hk⟩ := ev; have h : n-j=2*k := by omega
      simpa [h,pow_mul,Complex.I_sq] using t
    · obtain ⟨k,hk⟩ := od; have h : n-j=2*k+1 := by omega
      simpa [h,(moments k).2] using t
  have eval : (aeval z (hermite n):ℝ)=∑ j ∈ range (n+1),(c j:ℝ)*z^j := by
    simp [c,aeval_eq_sum_range,natDegree_hermite,zsmul_eq_mul]
  refine ⟨moments,?_,?_⟩
  · let a j : ℂ := n.choose j*(z:ℂ)^j*I^(n-j)
    have bin (x : ℝ) : ((z:ℂ)+I*x)^n=∑ j ∈ range (n+1),a j*((x^(n-j):ℝ):ℂ) := by
      rw [add_pow]; apply sum_congr rfl; intro j _; dsimp only [a]; push_cast; rw [mul_pow]; ring
    simp_rw [bin]; rw [integral_finsetSum _ (fun j _ => (intpow (n-j)).ofReal.const_mul _),eval]
    push_cast; apply sum_congr rfl; intro j hj; rw [integral_const_mul]
    simp_rw [← Complex.ofReal_pow]; rw [integral_complex_ofReal,Complex.ofReal_pow]
    change a j*(moment (n-j):ℂ)=(c j:ℂ)*(z:ℂ)^j
    rw [cM j (by simpa using mem_range.mp hj)]; dsimp only [a]; ring
  · rw [eval]; apply sum_congr rfl; intro j hj; rw [coeff j (by simpa using mem_range.mp hj)]
    split_ifs
    · change _ = _ * moment (n-j); ring
    · ring

end MathlibExt.Complexity
