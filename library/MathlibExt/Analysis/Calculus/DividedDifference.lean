/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Lagrange

/-!
# The divided-difference mean value theorem

We prove the divided-difference mean value theorem: if $f$ is $C^k$ and $y_0 < \dots < y_k$, then
$f^{(k)}(\xi) = k! \sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$ for some $\xi \in [y_0, y_k]$.

The proof subtracts from $f$ its Lagrange interpolation polynomial $p$ at the nodes
(`Lagrange.interpolate`), whose $k$-th derivative is the constant $k!$ times the right-hand sum,
and applies the iterated Rolle theorem `exists_iteratedDeriv_eq_zero_of_strictMono` to $f - p$,
which vanishes at the nodes.

## Related results

* `MathlibExt/Analysis/Calculus/IteratedDeriv/Rolle.lean` proves the iterated Rolle theorem for
  smooth functions; `exists_iteratedDeriv_eq_zero_of_strictMono` here assumes only $C^n$.
* `MathlibExt/Analysis/Polynomial/InterpolationError.lean` proves the error formula of polynomial
  interpolation at a point, and `MathlibExt/Analysis/Polynomial/DividedDifferencesExplicit.lean`
  writes Mathlib's divided differences as the sum $\sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$.
-/

@[expose] public section

namespace MathlibExt.Analysis.Calculus.DividedDifference

open Polynomial

/-- **Iterated Rolle theorem.** If $f : \mathbb{R} \to \mathbb{R}$ is $C^n$ and vanishes at
$x_0 < \dots < x_n$, then $f^{(n)}(\xi) = 0$ for some $\xi \in [x_0, x_n]$. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (hfx : ∀ i, f (x i) = 0) :
    ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last n)), iteratedDeriv n f ξ = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0, ⟨le_rfl, hx.monotone (by simp)⟩, by simpa using hfx 0⟩
  | succ n ih =>
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by exact_mod_cast hf
    obtain ⟨hdiff, -, hderiv⟩ := contDiff_succ_iff_deriv.mp hf'
    have hrolle : ∀ i : Fin (n + 1),
        ∃ c ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f c = 0 := fun i =>
      exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) hdiff.continuous.continuousOn
        (by rw [hfx, hfx])
    choose z hz hz0 using hrolle
    have hzmono : StrictMono z := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      calc z i.castSucc < x i.castSucc.succ := (hz _).2
        _ = x i.succ.castSucc := congrArg x (Fin.ext rfl)
        _ < z i.succ := (hz _).1
    obtain ⟨ξ, hξ, hξ0⟩ := ih hderiv hzmono hz0
    have h0 : x (Fin.castSucc (0 : Fin (n + 1))) = x 0 := by simp
    have hl : x (Fin.last n).succ = x (Fin.last (n + 1)) := by simp
    refine ⟨ξ, ⟨?_, ?_⟩, by rwa [iteratedDeriv_succ']⟩
    · rw [← h0]
      exact (hz 0).1.le.trans hξ.1
    · rw [← hl]
      exact hξ.2.trans (hz (Fin.last n)).2.le

private lemma iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun x => p.eval x) = fun x => (derivative p).eval x from
        funext fun x => Polynomial.deriv p, ih, Function.iterate_succ_apply]

private lemma iterate_derivative_of_natDegree_le {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    derivative^[k] p = C ((k.factorial : ℝ) * p.coeff k) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.descFactorial_self, nsmul_eq_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp [hm.ne']

/-- **Divided-difference mean value theorem.** If $f$ is $k$ times continuously differentiable
and $y_0 < \dots < y_k$, then for some $\xi \in [y_0, y_k]$,
$f^{(k)}(\xi) = k! \sum_i f(y_i) / \prod_{j \ne i} (y_i - y_j)$. -/
theorem exists_iteratedDeriv_eq_factorial_mul_sum_div_prod {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) {y : Fin (k + 1) → ℝ} (hy : StrictMono y) :
    ∃ ξ ∈ Set.Icc (y 0) (y (Fin.last k)),
      iteratedDeriv k f ξ = (k.factorial : ℝ) *
        ∑ i, f (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ[X], P = Lagrange.interpolate Finset.univ y (fun i => f (y i)) :=
    ⟨_, rfl⟩
  have hinj : Set.InjOn y ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1))) :=
    hy.injective.injOn
  have hcard : (Finset.univ : Finset (Fin (k + 1))).card - 1 = k := by simp
  have hnode : ∀ i, P.eval (y i) = f (y i) := fun i => by
    rw [hP]
    exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
  have hdeg : P.natDegree ≤ k := by
    have h := Lagrange.degree_interpolate_le (fun i => f (y i)) hinj
    rw [hcard, ← hP] at h
    exact natDegree_le_of_degree_le h
  have hcoeff : P.coeff k = ∑ i, f (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
    have h := Lagrange.coeff_eq_sum hinj (Lagrange.degree_interpolate_lt (fun i => f (y i)) hinj)
    rw [hcard, ← hP] at h
    rw [h]
    simp only [hnode]
  have hpc : ContDiff ℝ k (fun x => P.eval x) := by
    simpa [coe_aeval_eq_eval] using P.contDiff_aeval (𝕜 := ℝ) k
  have hzero : ∀ i, (f - fun x => P.eval x) (y i) = 0 := fun i => by
    simp only [Pi.sub_apply, hnode, sub_self]
  obtain ⟨ξ, hξ, h0⟩ := exists_iteratedDeriv_eq_zero_of_strictMono (hf.sub hpc) hy hzero
  refine ⟨ξ, hξ, ?_⟩
  change iteratedDeriv k (f - fun x => P.eval x) ξ = 0 at h0
  rw [iteratedDeriv_sub hf.contDiffAt hpc.contDiffAt, iteratedDeriv_eval,
    iterate_derivative_of_natDegree_le hdeg, hcoeff] at h0
  simp only [eval_C] at h0
  linarith

end MathlibExt.Analysis.Calculus.DividedDifference
