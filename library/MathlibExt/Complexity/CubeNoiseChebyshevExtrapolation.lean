/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Polynomial Polynomial.Chebyshev
open scoped BigOperators

/-- **Restricted noise observations have a sharp Chebyshev extrapolation factor.**
Fix the all-positive input of the $n$-dimensional cube. Among real scores whose response
there to every noise rate in $[-r,r]$ has absolute value at most one, for $0<r\le1$, the
largest absolute value of the unnoised score there is $T_n(1/r)$. A cube score realizes
the entire extremizing response $t\mapsto T_n(t/r)$, not just the value at one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, describes the multipliers of the cube noise
operator. The sharp extrapolation factor from noisy point evaluations on the interval [−r,r] to
the unnoised value, attained by a cube score realizing the Chebyshev polynomial, is proved here. -/
theorem cube_noise_chebyshev_extrapolation (n : ℕ) (r : ℝ) (hr : 0 < r) (cap : r ≤ 1) :
    let z : BoolCube n := fun _ => true
    let ok := fun f : BoolCube n → ℝ => ∀ t : ℝ, |t|≤r → |boolNoiseOp t f z|≤1
    (∃ f : BoolCube n → ℝ, ∀ t, boolNoiseOp t f z = (T ℝ n).eval (t/r)) ∧
      IsGreatest {v : ℝ | ∃ f,ok f ∧ |f z|=v} ((T ℝ n).eval (1/r)) := by
  classical
  intro z ok
  have curve (f : BoolCube n → ℝ) t : boolNoiseOp t f z=∑ S,t^S.card*boolFourierCoeff n f S := by
    rw [boolNoiseOp_eq_sum]; simp [z,cubeChi]
  have clean (f : BoolCube n → ℝ) : boolNoiseOp 1 f z=f z := by
    simp [boolNoiseOp_eq_sum,sum_boolFourierCoeff_mul_cubeChi]
  let H := T ℝ (n:ℤ)
  have deg : H.natDegree≤n := by simp [H]
  have small k (hk : k<n+1) : ∃ S : Finset (Fin n), S.card=k := by
    exact exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using Nat.le_of_lt_succ hk)
      |>.imp (fun S h => h.2)
  choose label lab using small
  let b := fun j : Fin (n+1) => H.coeff j/r^j.val
  let c := fun S : Finset (Fin n) => ∑ j : Fin (n+1),if S=label j.val j.isLt then b j else 0
  let f := fun x => ∑ S,c S*cubeChi n S x
  have witness t : boolNoiseOp t f z=H.eval (t/r) := by
    rw [curve]
    simp_rw [show ∀ S,boolFourierCoeff n f S=c S from boolFourierCoeff_sum_mul_cubeChi c]
    dsimp only [c]; simp_rw [mul_sum]; rw [sum_comm]
    simp_rw [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,lab]
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le deg),←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl; intro j _
    dsimp only [b]; rw [div_pow]; ring
  have ratio : 1≤1/r := (one_le_div hr).mpr cap
  have extBound (P : ℝ[X]) (d : P.natDegree≤n) (h : ∀ t∈Set.Icc (-1:ℝ) 1,|P.eval t|≤1) :
      |P.eval (1/r)|≤H.eval (1/r) := by
    have upper (Q : ℝ[X]) (de : Q.natDegree≤n) (hyp : ∀ t∈Set.Icc (-1:ℝ) 1,|Q.eval t|≤1) :
        Q.eval (1/r)≤H.eval (1/r) := by
      simpa using eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) ratio
        (degree_le_of_natDegree_le de) hyp
    have a := upper P d h; have m := upper (-P) (by simpa using d) (by simpa using h)
    rw [eval_neg] at m; exact abs_le.mpr ⟨by linarith,a⟩
  refine ⟨⟨f,witness⟩,⟨⟨f,?_,?_⟩,?_⟩⟩
  · intro t ht; rw [witness]; apply abs_eval_T_real_le_one; rw [abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr ht
  · rw [←clean f,witness,abs_of_nonneg]; exact (one_le_eval_T_real _ ratio).trans' zero_le_one
  · rintro _ ⟨g,bounded,rfl⟩
    let P : ℝ[X] := ∑ S : Finset (Fin n),C (r^S.card*boolFourierCoeff n g S)*X^S.card
    have ev t : P.eval t=boolNoiseOp (r*t) g z := by
      rw [curve]; simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_pow]
      apply sum_congr rfl; intro S _; ring
    have d : P.natDegree≤n := by
      apply natDegree_sum_le_of_forall_le; intro S _
      exact (natDegree_C_mul_X_pow_le ..).trans (by simpa using S.card_le_univ)
    have e := extBound P d (fun t ht => by
      rw [ev]; apply bounded; rw [abs_mul,abs_of_pos hr]
      simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ht) hr.le)
    rwa [ev,mul_one_div_cancel hr.ne',clean] at e

end BooleanCube
