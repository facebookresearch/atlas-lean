/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.Analysis.Calculus.IteratedDeriv.Rolle

/-!
# The real Lagrange interpolation error bound

Copied from an earlier formalization
`FormalizedPapers/Analysis/DickeSeelmannVeselic2022/HermiteUncertainty/Main.lean`.
See Dicke, Seelmann, and Veselić,
*Uncertainty principle for Hermite functions and null-controllability with sensor sets of
decaying density* ([arXiv:2201.11703](https://arxiv.org/abs/2201.11703)).
-/

public section

open Polynomial
open scoped BigOperators ContDiff

namespace Lagrange

private lemma iteratedDeriv_polynomial_eval (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => p.eval x) =
      fun x : ℝ => (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hp : deriv (fun x : ℝ => p.eval x) = fun x : ℝ => p.derivative.eval x := by
      funext x
      exact p.deriv
    rw [hp]
    rw [ih, Function.iterate_succ_apply]

private lemma polynomial_eval_contDiff (p : ℝ[X]) :
    ContDiff ℝ ∞ (fun x : ℝ => p.eval x) := by
  change ContDiff ℝ ∞ (fun x : ℝ => p.aeval x)
  exact p.contDiff_aeval ∞

private lemma iterated_rolle_finset (n : ℕ) (s : Finset ℝ) (hs : s.card = n + 1)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ x ∈ s, f x = 0)
    (a b : ℝ) (hab : ∀ x ∈ s, x ∈ Set.Icc a b) :
    ∃ y ∈ Set.Icc a b, iteratedDeriv n f y = 0 := by
  let x : Fin (n + 1) → ℝ := fun i => (s.orderIsoOfFin hs i : ℝ)
  have hx : StrictMono x := (s.orderIsoOfFin hs).strictMono
  obtain ⟨y, hy, hy0⟩ := exists_iteratedDeriv_eq_zero_of_zeros n f x hx
    (fun i => hz _ (s.orderIsoOfFin hs i).property)
    (fun k _ => (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)).continuousOn)
  exact ⟨y, ⟨(hab _ (s.orderIsoOfFin hs 0).property).1.trans hy.1,
    hy.2.trans (hab _ (s.orderIsoOfFin hs (Fin.last n)).property).2⟩, hy0⟩

private lemma iterate_derivative_monic_degree (p : ℝ[X]) (n : ℕ)
    (hp : p.Monic) (hd : p.natDegree = n) : derivative^[n] p = (n.factorial : ℝ[X]) := by
  have hdeg : (p - X ^ n).degree < (n : WithBot ℕ) := by
    have he : p.degree = (X ^ n : ℝ[X]).degree := by
      rw [p.degree_eq_natDegree hp.ne_zero, hd]
      simp
    have h := degree_sub_lt_left he hp.ne_zero (by simpa using hp.leadingCoeff)
    rw [p.degree_eq_natDegree hp.ne_zero, hd] at h
    exact h
  have hzero := iterate_derivative_eq_zero_of_degree_lt hdeg
  rw [iterate_derivative_sub] at hzero
  have hx : derivative^[n] (X ^ n : ℝ[X]) = (n.factorial : ℝ[X]) := by
    simpa using iterate_derivative_X_sub_pow_self (R := ℝ) n 0
  rw [hx, sub_eq_zero] at hzero
  exact hzero

/-- Let `f : ℝ → ℝ` be globally smooth (`ContDiff ℝ ∞ f`). Suppose every interpolation node
in `s` and the evaluation point `x` lie in `[a, b]`, and the derivative of order `s.card` is
bounded in absolute value by a nonnegative constant `C` on `[a, b]`. Then the absolute
Lagrange interpolation error at `x` is at most `C / s.card!` times the product of the distances
from `x` to the nodes in `s`. -/
theorem abs_sub_interpolate_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (s : Finset ℝ) (x a b C : ℝ)
    (hs : ∀ z ∈ s, z ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hC : 0 ≤ C)
    (hb : ∀ z ∈ Set.Icc a b, |iteratedDeriv s.card f z| ≤ C) :
    |f x - (Lagrange.interpolate s id f).eval x| ≤
      C / (s.card.factorial : ℝ) * ∏ z ∈ s, |x - z| := by
  classical
  by_cases hxs : x ∈ s
  · have he : (Lagrange.interpolate s id f).eval x = f x :=
      Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hxs
    rw [he]
    simp only [sub_self, abs_zero]
    positivity
  let P := Lagrange.interpolate s id f
  let V := Lagrange.nodal s (id : ℝ → ℝ)
  have hV : V.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i hi he => hxs (he ▸ hi))
  let c := (f x - P.eval x) / V.eval x
  let g : ℝ → ℝ := fun z => f z - P.eval z - c * V.eval z
  have hg : ContDiff ℝ ∞ g :=
    (hf.sub (polynomial_eval_contDiff P)).sub (contDiff_const.mul (polynomial_eval_contDiff V))
  have hgzero : ∀ z ∈ insert x s, g z = 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · dsimp [g, c]
      rw [div_mul_cancel₀ _ hV]
      ring
    · dsimp [g, P, V]
      have he : (Lagrange.interpolate s id f).eval z = f z :=
        Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hz
      have he' : (Lagrange.nodal s id).eval z = 0 :=
        Lagrange.eval_nodal_at_node (v := id) hz
      rw [he, he']
      simp
  obtain ⟨y, hy, hy0⟩ := iterated_rolle_finset s.card (insert x s)
    (Finset.card_insert_of_notMem hxs) g hg hgzero a b
    (fun z hz => (Finset.mem_insert.mp hz).elim (fun he => he ▸ hx) (hs z))
  have hP : derivative^[s.card] P = 0 :=
    iterate_derivative_eq_zero_of_degree_lt (Lagrange.degree_interpolate_lt f Function.injective_id.injOn)
  have hVi : derivative^[s.card] V = (s.card.factorial : ℝ[X]) :=
    iterate_derivative_monic_degree V s.card Lagrange.nodal_monic Lagrange.natDegree_nodal
  have hf' : ContDiffAt ℝ (s.card : WithTop ℕ∞) f y := hf.contDiffAt.of_le (by simp)
  have hP' : ContDiffAt ℝ (s.card : WithTop ℕ∞) (fun z => P.eval z) y :=
    (polynomial_eval_contDiff P).contDiffAt.of_le (by simp)
  have hV' : ContDiffAt ℝ (s.card : WithTop ℕ∞) (fun z => V.eval z) y :=
    (polynomial_eval_contDiff V).contDiffAt.of_le (by simp)
  change iteratedDeriv s.card ((f - fun z => P.eval z) - fun z => c * V.eval z) y = 0 at hy0
  rw [iteratedDeriv_sub (f := f - fun z => P.eval z) (g := fun z => c * V.eval z)
      (hf'.sub hP') ((contDiffAt_const (c := c)).mul hV'),
    iteratedDeriv_sub hf' hP', iteratedDeriv_const_mul c hV',
    iteratedDeriv_polynomial_eval, iteratedDeriv_polynomial_eval, hP, hVi] at hy0
  simp only [Polynomial.eval_zero, Polynomial.eval_natCast, sub_zero] at hy0
  have hcf : |c| * (s.card.factorial : ℝ) ≤ C := by
    rw [← abs_of_nonneg (Nat.cast_nonneg s.card.factorial : (0 : ℝ) ≤ s.card.factorial), ← abs_mul]
    exact (congrArg abs (sub_eq_zero.mp hy0)).symm.trans_le (hb y hy)
  have hce : |c| ≤ C / (s.card.factorial : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr hcf
  have he : f x - P.eval x = c * V.eval x := (div_mul_cancel₀ _ hV).symm
  rw [he, abs_mul]
  have hprod : |V.eval x| = ∏ z ∈ s, |x - z| := by
    simp only [V, Lagrange.eval_nodal, id_eq, Finset.abs_prod]
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hce (Finset.prod_nonneg (fun _ _ => abs_nonneg _))

end Lagrange
