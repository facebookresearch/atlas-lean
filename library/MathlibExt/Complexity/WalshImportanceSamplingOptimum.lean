/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Importance-sampling variance identity for every Walsh coefficient at once.**
On the $N$-point cube $\{-1,1\}^n$, with $N = 2^n$, let $f$ be a nowhere-zero real function and
$L=\sum_x|f(x)|$. Then $q_x=|f(x)|/L$ is a strictly positive probability vector. For every
strictly positive probability vector $p$ and every frequency $S$, the one-draw estimator
$f(x)\chi_S(x)/(Np_x)$, with $x$ drawn from $p$, has mean $\widehat f(S)$, and its variance equals
$(L/N)^2-\widehat f(S)^2$ plus $N^{-2}\sum_x(|f(x)|-Lp_x)^2/p_x$. The variance equals
$(L/N)^2-\widehat f(S)^2$ exactly when $p = q$.

Sources: the optimal importance law, its minimum variance and the variance formula are in
A. B. Owen, [*Monte Carlo theory, methods and examples*](https://artowen.su.domains/mc/Ch-var-is.pdf)
(2013), Chapter 9, §9.1 (Theorem 9.1, p. 5, and the optimality argument on p. 6), which
attributes the optimal law to Kahn and Marshall (1953); this theorem applies them to the
estimators of all Walsh coefficients at once (the law does not depend on $S$ because
$|f\chi_S|=|f|$). R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Proposition 3.30, p. 80, estimates a coefficient of a sign table using uniform labeled samples. -/
theorem walsh_importance_sampling_optimum {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, f x ≠ 0) :
    let N := (2:ℝ)^n
    let L := ∑ x, |f x|
    let q := fun x => |f x|/L
    let Y := fun (p : BoolCube n → ℝ) S x => f x*cubeChi n S x/(N*p x)
    (∀ x, 0 < q x) ∧ (∑ x,q x)=1 ∧ ∀ (p : BoolCube n → ℝ), (∀ x, 0 < p x) → (∑ x,p x)=1 →
      ∀ S, let c := boolFourierCoeff n f S
           let V := ∑ x,p x*(Y p S x-c)^2
           (∑ x,p x*Y p S x)=c ∧ V = (L/N)^2-c^2 + (∑ x,(|f x|-L*p x)^2/p x)/N^2 ∧
             (V = (L/N)^2-c^2 ↔ p=q) := by
  classical
  intro N L q Y
  have np : 0 < N := by dsimp [N]; positivity
  have lp : 0 < L := sum_pos (fun x _ => abs_pos.mpr (hf x)) univ_nonempty
  refine ⟨fun x => div_pos (abs_pos.mpr (hf x)) lp, ?_, ?_⟩
  · dsimp [q]; rw [←sum_div]; exact div_self lp.ne'
  · intro p hp mass S c V
    have μ : (∑ x,p x*Y p S x)=c := by
      dsimp only [c]; rw [boolFourierCoeff_eq_sum_div_two_pow,sum_div]; apply sum_congr rfl
      intro x _; dsimp [Y,N]; field_simp [(hp x).ne']
    let Q := ∑ x,f x^2/p x
    have moment : (∑ x,p x*(Y p S x)^2)=Q/N^2 := by
      dsimp only [Q]; rw [sum_div]; apply sum_congr rfl; intro x _
      dsimp [Y]; rw [div_pow,mul_pow, sq (cubeChi ..),cubeChi_mul_self,mul_one]
      field_simp [(hp x).ne',np.ne']
    have centered : V = Q/N^2-c^2 := by
      have ex x : p x*(Y p S x-c)^2 = p x*(Y p S x)^2-(p x*Y p S x)*(2*c)+p x*c^2 := by ring
      dsimp only [V]; simp_rw [ex,sum_add_distrib,sum_sub_distrib,←sum_mul,mass,moment,μ]; ring
    let d x := (|f x|-L*p x)^2/p x
    have nn x : 0 ≤ d x := div_nonneg (sq_nonneg _) (hp x).le
    have tot : (∑ x,d x)=Q-L^2 := by
      have ex x : d x=f x^2/p x-|f x| *(2*L)+p x*L^2 := by
        dsimp [d]; rw [sub_sq,sq_abs]; field_simp [(hp x).ne']
      simp_rw [ex,sum_add_distrib,sum_sub_distrib,←sum_mul,mass]; change Q-L*(2*L)+1*L^2=_; ring
    have eq : V = (L/N)^2-c^2+(∑ x,d x)/N^2 := by rw [centered,tot]; ring
    refine ⟨μ,eq,?_⟩; rw [eq,add_eq_left,div_eq_zero_iff]
    simp only [pow_ne_zero 2 np.ne',or_false]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => nn x]; constructor
    · intro van; funext x; have h := van x (mem_univ _); dsimp only [d] at h
      have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((div_eq_zero_iff.mp h).resolve_right (hp x).ne'))
      dsimp only [q]; apply (eq_div_iff lp.ne').mpr; linarith only [h0]
    · rintro rfl x _; dsimp [d,q]; field_simp [lp.ne',abs_ne_zero.mpr (hf x)]
      ring

end BooleanCube
