/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Filter
open scoped Topology

/-- **Two KL mixture paths through a positive background have quadratic contact.**
Let $q$ be a strictly positive probability vector on a finite alphabet and $p_0,p_1$ two
probability vectors, which may have zeros. Put $u_t=(1-t)q+tp_1$ and $v_t=(1-t)q+tp_0$. Here
$p_1=p$ and $p_0=r$, and for $t\in[0,1]$ both paths are probability vectors.
The relative entropy $D(u_t\Vert v_t)$ in nats has derivative zero at $t=0$. Its second
derivative there is $\sum_x(p_1(x)-p_0(x))^2/q(x)$ and vanishes exactly when the two
perturbing laws agree. The derivatives use the real continuation of the mixing parameter
near zero, where every coordinate of both vectors is positive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>.
§2.6.1, Remark 2.2, p. 37 (not read; unverified), states under unspecified technical conditions
a formula for the first derivative at $\lambda=0$ of
$D(\bar\lambda P_1+\lambda Q_1\Vert\bar\lambda P_0+\lambda Q_0)$, where
$\bar\lambda=1-\lambda$; when both mixtures share the base law, the formula gives zero. Part I,
Exercise I.22, p. 178, is its example with a common base law and perturbing laws of finite
divergence. The second derivative and its zero set are proved here. -/
public theorem common_background_kl_curvature {X : Type*} [Fintype X] (q p r : X → ℝ)
    (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (qn : ∑ x, q x = 1) (pn : ∑ x, p x = 1) (rn : ∑ x, r x = 1) :
    let mix := fun (s : X → ℝ) t x => q x + t * (s x - q x)
    let D := fun t => ∑ x, mix p t x * (log (mix p t x) - log (mix r t x))
    let C := ∑ x, (p x - r x) ^ 2 / q x
    (∀ (s : X → ℝ), (s = p ∨ s = r) → ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ x, 0 ≤ mix s t x) ∧ (∑ x, mix s t x) = 1) ∧
      HasDerivAt D 0 0 ∧ HasDerivAt (deriv D) C 0 ∧ (C = 0 ↔ p = r) := by
  intro mix D C
  have positive (s : X → ℝ) (x : X) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < mix s t x := by
    have hc : Continuous (fun t => mix s t x) := by dsimp only [mix]; fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa [mix] using hq x)
  have md s t x : HasDerivAt (fun u => mix s u x) (s x - q x) t := by
    simpa [mix] using (((hasDerivAt_id t).mul_const (s x - q x)).const_add (q x))
  let F := fun t x => (p x - q x) * (log (mix p t x)-log (mix r t x)) + (p x - q x)-
    mix p t x * ((r x - q x) / mix r t x)
  have dD t (h : ∀ x, 0 < mix p t x ∧ 0 < mix r t x) : HasDerivAt D (∑ x, F t x) t := by
    apply HasDerivAt.fun_sum; intro x _
    have g := (md p t x).mul (((md p t x).log (h x).1.ne').sub ((md r t x).log (h x).2.ne'))
    convert g using 1; dsimp only [F, Pi.sub_apply]
    field_simp [(h x).1.ne', (h x).2.ne']; ring
  have at0 x : 0 < mix p 0 x ∧ 0 < mix r 0 x := by simpa [mix] using And.intro (hq x) (hq x)
  have F0 x : F 0 x = p x - r x := by
    dsimp [F, mix]
    simp only [zero_mul, add_zero, sub_self, mul_zero, zero_add]
    field_simp [(hq x).ne']
    ring
  have loc : deriv D =ᶠ[𝓝 0] fun t => ∑ x, F t x := by
    filter_upwards [eventually_all.mpr fun x => (positive p x).and (positive r x)] with t ht
    exact (dD t ht).deriv
  have curvature x : HasDerivAt (fun t => F t x) ((p x - r x)^2 / q x) 0 := by
    have t := ((md p 0 x).log (at0 x).1.ne').sub ((md r 0 x).log (at0 x).2.ne')
    have h := ((t.const_mul (p x - q x)).add_const (p x - q x)).sub ((md p 0 x).mul
      ((hasDerivAt_const 0 (r x - q x)).div (md r 0 x) (at0 x).2.ne'))
    convert h using 1; dsimp only [Pi.div_apply, mix]
    simp only [zero_mul, add_zero, zero_sub]; field_simp [(hq x).ne']; ring
  refine ⟨?_, ?_,
    (HasDerivAt.fun_sum fun x (_ : x ∈ univ) => curvature x).congr_of_eventuallyEq loc, ?_⟩
  · intro s h t ht; rcases h with rfl|rfl <;> constructor
    · intro x
      dsimp [mix]
      nlinarith [mul_nonneg ht.1 (hp x), mul_nonneg (sub_nonneg.mpr ht.2) (hq x).le]
    · dsimp only [mix]; rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, pn, qn]; ring
    · intro x
      dsimp [mix]
      nlinarith [mul_nonneg ht.1 (hr x), mul_nonneg (sub_nonneg.mpr ht.2) (hq x).le]
    · dsimp only [mix]; rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, rn, qn]; ring
  · simpa only [F0, sum_sub_distrib, pn, rn, sub_self] using dD 0 at0
  · constructor
    · intro e
      funext x
      have h := (sum_eq_zero_iff_of_nonneg (s := univ)
        (fun i _ => div_nonneg (sq_nonneg _) (hq i).le)).mp e x (mem_univ _)
      have := (div_eq_zero_iff.mp h).resolve_right (hq x).ne'; nlinarith [sq_nonneg (p x - r x)]
    · rintro rfl; simp [C]

end InformationTheory
