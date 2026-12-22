/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.SteinLemma
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal
noncomputable section
private abbrev μ := gaussianReal 0 1
private def H (k : ℕ) : ℝ[X] := (hermite k).map (Int.castRingHom ℝ)
private lemma dH (k : ℕ) : (H (k+1)).derivative = C (k+1:ℝ)*H k := by
  have D (j : ℕ) : derivative (hermite (j+1))=(j+1:ℤ[X])*hermite j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hermite_succ (j+1),derivative_sub,derivative_mul,ih,derivative_mul,hermite_succ j]
      simp; ring
  dsimp only [H]; rw [derivative_map,D]; simp
private lemma raiseH k : H (k+1)=X*H k-(H k).derivative := by simp [H,derivative_map]
private lemma polyInt (P : ℝ[X]) : Integrable (fun x => P.eval x) μ := by
  induction P using Polynomial.induction_on' with
  | add p q ih jh =>
    convert ih.add jh using 1
    funext x; exact eval_add
  | monomial n a =>
    have I : Integrable (fun x : ℝ => x^n) μ := by
      apply (integrable_norm_iff (by fun_prop)).mp
      simpa only [id_eq,norm_pow] using
        (memLp_id_gaussianReal' (μ := 0) (v := 1) (n:ℝ≥0∞) (by simp)).integrable_norm_pow'
    simpa only [eval_monomial] using I.const_mul a
private lemma ibp (P : ℝ[X]) : (∫ x,x*P.eval x ∂μ)=∫ x,P.derivative.eval x ∂μ := by
  simpa using (integrable_and_integral_sub_mul_gaussianReal 0 1 (fun x => P.hasDerivAt x)
    (polyInt P.derivative)).2
private lemma pairing (j : ℕ) (P : ℝ[X]) :
    (∫ x,(H (j+1)).eval x*P.eval x ∂μ)=∫ x,(H j).eval x*P.derivative.eval x ∂μ := by
  let Q := H j
  have I (A B : ℝ[X]) : Integrable (fun x => A.eval x*B.eval x) μ := by
    simpa only [eval_mul] using polyInt (A*B)
  have E := ibp (Q*P)
  simp only [derivative_mul,eval_add,eval_mul] at E
  rw [integral_add (I _ _) (I _ _)] at E; rw [raiseH]
  change (∫ x,(X*Q-Q.derivative).eval x*P.eval x ∂μ)=_
  simp only [eval_sub,eval_mul,eval_X,sub_mul]
  have M : Integrable (fun x => x*Q.eval x*P.eval x) μ := by
    convert I (X*Q) P using 1; funext x; simp
  rw [integral_sub M (I _ _)]; simp_rw [mul_assoc] at *; linarith only [E]
private lemma orth (j k : ℕ) :
    (∫ x,(H j).eval x*(H k).eval x ∂μ)=if j=k then (j.factorial:ℝ) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp [H]
    | succ k => simp_rw [mul_comm ((H 0).eval _)]; rw [pairing]; simp [H]
  | succ j ih =>
    rw [pairing]; cases k with
    | zero => simp [H]
    | succ k =>
      rw [dH]; simp only [eval_mul,eval_C]; simp_rw [mul_left_comm ((H j).eval _) ((k:ℝ)+1)]
      rw [integral_const_mul,ih]; split_ifs <;> simp_all [Nat.factorial_succ]
private lemma noisy (r c : ℝ) (var : r ^ 2 + c ^ 2 = 1) (k : ℕ) (x : ℝ) :
    (∫ z,(H k).eval (r*x+c*z) ∂μ)=r^k*(H k).eval x := by
  let L := C (r*x)+C c*X
  have lin z : L.eval z=r*x+c*z := by simp [L]
  have int j : Integrable (fun z => (H j).eval (r*x+c*z)) μ := by
    simpa only [eval_comp,lin] using polyInt ((H j).comp L)
  have zint j : Integrable (fun z => z*(H j).eval (r*x+c*z)) μ := by
    convert polyInt (X*(H j).comp L) using 1; funext z; simp [eval_comp,lin]
  induction k using Nat.twoStepInduction with
  | zero => simp [H]
  | one =>
    have z : Integrable (fun x : ℝ => x) μ := by simpa using polyInt X
    have m : (∫ a : ℝ,c*a ∂μ)=0 := by
      rw [integral_const_mul]; simp [μ,integral_id_gaussianReal]
    simp [H,integral_add (integrable_const _) (z.const_mul c),m]
  | more j ih ih' =>
    have stein := ibp ((H (j+1)).comp L)
    rw [derivative_comp,dH] at stein
    have derL : L.derivative=C c := by simp [L,derivative_mul]
    simp only [eval_comp,eval_mul,eval_C,lin,derL] at stein
    rw [integral_const_mul,integral_const_mul,ih] at stein
    rw [raiseH (j+1),dH]; simp only [eval_sub,eval_mul,eval_X,eval_C]
    simp_rw [add_mul (r*x) (c*_ ),mul_assoc c]
    have aint : Integrable (fun z => r*x*(H (j+1)).eval (r*x+c*z)+
        c*(z*(H (j+1)).eval (r*x+c*z))) μ := by
      convert ((int (j+1)).const_mul (r*x)).add ((zint (j+1)).const_mul c) using 1
    rw [integral_sub aint ((int j).const_mul ((j:ℝ)+1)),
      integral_add ((int (j+1)).const_mul (r*x)) ((zint (j+1)).const_mul c),
      integral_const_mul,integral_const_mul,integral_const_mul,ih,ih',stein]
    rw [pow_succ r (j+1),pow_succ r j]; linear_combination (j+1:ℝ)*r^j*(H j).eval x*var

/-- **Correlated Gaussian Hermite tests pair only at equal degrees.**
Let $h_k$ be the degree-$k$ probabilists' Hermite polynomial divided by $\sqrt{k!}$.
Take independent standard normal inputs $x,z$ and set $y=rx+\sqrt{1-r^2}\,z$, with
$-1\le r\le1$. Averaging $h_k(y)$ at a fixed $x$ gives $r^kh_k(x)$. Pairing it with
$h_j(x)$ and averaging again gives zero if the degrees differ and $r^j$ if they agree.
The same expectation results when the noise is applied to the other test instead.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 11.31, p. 338, with the normalized polynomials of Definition
11.29, for the two pairings. The pointwise identity, that averaging $h_k(y)$ at a fixed $x$ gives
$r^kh_k(x)$, is derived here. The independent innovation and iterated-integral representation
of the joint expectation are used here. -/
theorem correlated_hermite_tests (r : Set.Icc (-1 : ℝ) 1) (j k : ℕ) :
    let h := fun (i : ℕ) (x : ℝ) => (aeval x (hermite i)) / sqrt (i.factorial : ℝ)
    let U := fun (f : ℝ → ℝ) (x : ℝ) => ∫ z, f (r*x+sqrt (1-(r:ℝ)^2)*z) ∂gaussianReal 0 1
    (∀ x, U (h k) x=(r:ℝ)^k*h k x) ∧
      (∫ x, h j x*U (h k) x ∂gaussianReal 0 1) = (if j=k then (r:ℝ)^j else 0) ∧
      (∫ x, U (h j) x*h k x ∂gaussianReal 0 1) = (if j=k then (r:ℝ)^j else 0) := by
  intro h U
  have var : (r:ℝ)^2+sqrt (1-(r:ℝ)^2)^2=1 := by
    rw [sq_sqrt]; · ring
    nlinarith only [mul_nonneg (show 0≤1+(r:ℝ) by linarith [r.property.1])
      (sub_nonneg.mpr r.property.2)]
  have val i x : aeval x (hermite i)=(H i).eval x := by simp [H,eval_map,aeval_def]
  have eig i x : U (h i) x=(r:ℝ)^i*h i x := by
    dsimp only [U,h]; simp_rw [val]; rw [integral_div,noisy _ _ var]; ring
  have pair : (∫ x,h j x*h k x ∂μ)=if j=k then 1 else 0 := by
    dsimp only [h]; simp_rw [val,div_mul_div_comm]; rw [integral_div,orth]; split_ifs with e
    · subst k; rw [← sq,sq_sqrt (by positivity),div_self (by positivity)]
    · simp
  refine ⟨eig k,?_,?_⟩
  · simp_rw [eig,mul_left_comm (h j _) ((r:ℝ)^k)]
    rw [integral_const_mul,pair]; split_ifs <;> simp_all
  · simp_rw [eig,mul_assoc]; rw [integral_const_mul,pair]; split_ifs <;> simp_all

end
end MathlibExt.Complexity
