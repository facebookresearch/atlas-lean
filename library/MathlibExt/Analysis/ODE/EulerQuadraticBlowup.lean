/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import MathlibExt.Analysis.ODE.ThetaMethod

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Order.Field
import MathlibExt.Analysis.ODE.RiccatiLifespan

/-!
# A finite Euler iterate at the blowup time of a quadratic ODE

For the initial value problem $y' = y^2/3$, $y(0) = 1$, explicit Euler steps of size $1$ give
$Y_0 = 1$ and $Y_{j+1} = Y_j + Y_j^2/3$ at the grid times $x_j = j$, so $Y_2 = \frac{52}{27}$ and
$Y_3 = \frac{6916}{2187}$, both finite. The solution is $y(x) = \frac{3}{3 - x}$: it has the value
$y(2) = 3$ and tends to $+\infty$ as $x \uparrow 3$, so no solution has a value at $3$. A finite
Euler iterate at the grid time $3$ thus stands for no value of the solution.

## Main statements

* `MathlibExt.Analysis.ODE.euler_iterates_quadratic_blowup`: the Euler iterates $Y_2$ and $Y_3$,
  for steps given by `MetaMathlibExt.ODE.IsThetaStep` with the parameter $0$.
* `MathlibExt.Analysis.ODE.hasDerivAt_quadratic_blowup_solution` and
  `MathlibExt.Analysis.ODE.tendsto_quadratic_blowup_solution`: the function $\frac{3}{3 - x}$
  solves the problem for $x < 3$, with the value $3$ at $2$, and tends to $+\infty$ as
  $x \uparrow 3$.
* `MathlibExt.Analysis.ODE.eq_quadratic_blowup_solution`: every solution on $[0, a)$ with
  $a \le 3$ is that function there.
* `MathlibExt.Analysis.ODE.not_exists_quadratic_blowup_solution_Icc`: no function solves the
  problem on all of $[0, 3]$.
* `MathlibExt.Analysis.ODE.finite_euler_iterate_at_quadratic_blowup`: these statements together,
  as the claim that a finite Euler iterate need not stand for a value of the solution.

## Implementation notes

The derivatives are Mathlib's `HasDerivAt`. Uniqueness follows the route of the page's proof
note, with Mathlib's mean value theorem `exists_deriv_eq_slope`: a solution is nondecreasing, so it
stays at least $1$, and then $\frac{1}{y} + \frac{x}{3}$ has derivative zero, so it keeps its
value $1$ at $0$. That no solution reaches $3$ is the Riccati lifespan bound
`riccati_sub_lt_of_neg` of `library/MathlibExt/Analysis/ODE/RiccatiLifespan.lean`, applied to
$-y$.

## References

* [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 57–60)][lebl2026diffyqs]
-/

@[expose] public section

open Filter Set Topology

namespace MathlibExt.Analysis.ODE

/-- **Euler iterates for $y' = y^2/3$.** Let $Y_0 = 1$ and let each $Y_{j+1}$ come from $Y_j$ by
an explicit Euler step of size $1$ at the grid time $j$ for the field $f(x, y) = y^2/3$, a θ-method
step with $\theta = 0$; that is, $Y_{j+1} = Y_j + Y_j^2/3$. Then
$Y_2 = \frac{52}{27}$ and $Y_3 = \frac{6916}{2187}$.

Source: [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 57–60)][lebl2026diffyqs], which computes
$Y_2 = \frac{52}{27}$ on p. 57 and tabulates approximations at $3$ on p. 60; the exact value
of $Y_3$ is computed here. -/
theorem euler_iterates_quadratic_blowup {Y : ℕ → ℝ} (h0 : Y 0 = 1)
    (hstep : ∀ j : ℕ,
      MetaMathlibExt.ODE.IsThetaStep (fun _ y => y ^ 2 / 3) 0 j 1 (Y j) (Y (j + 1))) :
    Y 2 = 52 / 27 ∧ Y 3 = 6916 / 2187 := by
  have e : ∀ j, Y (j + 1) = Y j + Y j ^ 2 / 3 := fun j => by
    simpa using MetaMathlibExt.ODE.isThetaStep_zero_iff.1 (hstep j)
  have h2 : Y 2 = 52 / 27 := by
    rw [e 1, e 0, h0]
    norm_num
  refine ⟨h2, ?_⟩
  rw [e 2, h2]
  norm_num

/-- **The function $\frac{3}{3 - x}$ solves $y' = y^2/3$, $y(0) = 1$, for $x < 3$.** At every real
$x < 3$ the function $y(x) = \frac{3}{3 - x}$ has the derivative $y(x)^2/3$, and its values are
$y(0) = 1$ and $y(2) = 3$.

Source: [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 57–58)][lebl2026diffyqs] gives the problem and the
value $y(2) = 3$ of its solution, and leaves finding the solution as an exercise; the formula and
its derivative are derived here. -/
theorem hasDerivAt_quadratic_blowup_solution :
    (∀ x : ℝ, x < 3 → HasDerivAt (fun x : ℝ => 3 / (3 - x)) ((3 / (3 - x)) ^ 2 / 3) x) ∧
      (fun x : ℝ => 3 / (3 - x)) 0 = 1 ∧ (fun x : ℝ => 3 / (3 - x)) 2 = 3 := by
  refine ⟨fun x hx => ?_, by norm_num, by norm_num⟩
  have h3 : 3 - x ≠ 0 := by linarith
  refine ((hasDerivAt_const x (3 : ℝ)).div ((hasDerivAt_id' x).const_sub 3) h3).congr_deriv ?_
  field_simp
  ring

/-- **The solution of $y' = y^2/3$, $y(0) = 1$, blows up at $3$.** As $x$ increases to $3$, the
function $\frac{3}{3 - x}$ tends to $+\infty$.

Source: [J. Lebl, *Notes on Diffy Qs* (§1.7, p. 59)][lebl2026diffyqs], which notes the blowup of
the solution at $3$; that $\frac{3}{3 - x}$ is the solution is derived here. -/
theorem tendsto_quadratic_blowup_solution :
    Tendsto (fun x : ℝ => 3 / (3 - x)) (𝓝[<] 3) atTop := by
  have h1 : Tendsto (fun x : ℝ => 3 - x) (𝓝[<] 3) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 3 - x) (𝓝 3) (𝓝 (3 - 3)) := tendsto_const_nhds.sub tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_Iio] at hx
      simp only [mem_Ioi]
      linarith
  exact ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (by norm_num : (0 : ℝ) < 3)).congr
    fun x => by simp [div_eq_mul_inv]

/-- **Uniqueness of the solution of $y' = y^2/3$, $y(0) = 1$.** Let $a \le 3$ and let $y$ have
the derivative $y(x)^2/3$ at every $x \in [0, a)$, with $y(0) = 1$. Then $y(x) = \frac{3}{3 - x}$
for every $x \in [0, a)$.

Source: derived here, after [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 58–59)][lebl2026diffyqs],
which asks for the exact solution in an exercise. -/
theorem eq_quadratic_blowup_solution {a : ℝ} (ha : a ≤ 3) {y : ℝ → ℝ} (h0 : y 0 = 1)
    (hy : ∀ x ∈ Ico 0 a, HasDerivAt y (y x ^ 2 / 3) x) :
    ∀ x ∈ Ico 0 a, y x = 3 / (3 - x) := by
  have hsub : ∀ {x}, x ∈ Ico 0 a → Icc 0 x ⊆ Ico 0 a := fun hx t ht =>
    ⟨ht.1, lt_of_le_of_lt ht.2 hx.2⟩
  -- A solution stays at least `1`.
  have hge : ∀ x ∈ Ico 0 a, 1 ≤ y x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, h0]
    · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope y h
        (fun t ht => (hy t (hsub hx ht)).continuousAt.continuousWithinAt)
        (fun t ht =>
          (hy t (hsub hx (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
      rw [(hy c (hsub hx (Ioo_subset_Icc_self hc))).deriv, h0, sub_zero, eq_div_iff h.ne'] at hd
      nlinarith [mul_nonneg (sq_nonneg (y c)) h.le]
  -- `1 / y + x / 3` has derivative zero, so it keeps its value `1` at `0`.
  set g : ℝ → ℝ := fun t => (y t)⁻¹ + t / 3 with hg
  have hgd : ∀ t ∈ Ico 0 a, HasDerivAt g 0 t := by
    intro t ht
    have hyt : y t ≠ 0 := by linarith [hge t ht]
    have h1 : HasDerivAt (fun s => (y s)⁻¹) (-(y t ^ 2 / 3) / y t ^ 2) t := (hy t ht).inv hyt
    have h2 : HasDerivAt (fun s : ℝ => s / 3) (1 / 3) t := (hasDerivAt_id' t).div_const 3
    refine (h1.add h2).congr_deriv ?_
    field_simp
    ring
  intro x hx
  have hgx : g x = 1 := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · simp [hg, ← h, h0]
    · obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope g h
        (fun t ht => (hgd t (hsub hx ht)).continuousAt.continuousWithinAt)
        (fun t ht =>
          (hgd t (hsub hx (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
      rw [(hgd c (hsub hx (Ioo_subset_Icc_self hc))).deriv, eq_div_iff (sub_pos.mpr h).ne',
        zero_mul, eq_comm, sub_eq_zero] at hd
      rw [hd]
      simp [hg, h0]
  have hyx : y x ≠ 0 := by linarith [hge x hx]
  have h3 : 3 - x ≠ 0 := by linarith [hx.2]
  simp only [hg] at hgx
  field_simp at hgx ⊢
  linarith

/-- **No solution of $y' = y^2/3$, $y(0) = 1$, reaches the time $3$.** No function $y$ with
$y(0) = 1$ has the derivative $y(x)^2/3$ at every $x \in [0, 3]$.

Source: [J. Lebl, *Notes on Diffy Qs* (§1.7, p. 59)][lebl2026diffyqs], which observes that the
solution has no value at $3$; this form of the statement is derived here. -/
theorem not_exists_quadratic_blowup_solution_Icc :
    ¬∃ y : ℝ → ℝ, y 0 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x := by
  rintro ⟨y, h0, hy⟩
  -- `u = -y` satisfies `u' = -u ^ 2 / 3` with `u 0 = -1`, so it cannot live on `[0, 3]`.
  have h := riccati_sub_lt_of_neg (u := fun x => -y x) (v := fun x => -(y x ^ 2 / 3)) (a := 0)
    (t := 3) (d := 3) (by norm_num) (by simp [h0])
    (fun x hx => (hy x hx).continuousAt.neg.continuousWithinAt)
    (fun x hx => (hy x (Ioo_subset_Icc_self hx)).neg) (fun x _ => le_of_eq (by ring))
  simp [h0] at h

/-- **A finite Euler iterate at the blowup time of a quadratic ODE.** Let $Y_0 = 1$ and let each
$Y_{j+1}$ come from $Y_j$ by an explicit Euler step of size $1$ at the grid time $j$ for the field
$f(x, y) = y^2/3$, a θ-method step with $\theta = 0$; that is, $Y_{j+1} = Y_j + Y_j^2/3$. Then
$Y_2 = \frac{52}{27}$ and $Y_3 = \frac{6916}{2187}$. Moreover, some function $y$ with $y(0) = 1$
has the derivative $y(x)^2/3$ at every $x \in [0, 3)$; every such function has $y(2) = 3$ and
tends to $+\infty$ as $x$ increases to $3$; and no function $y$ with $y(0) = 1$ has the derivative
$y(x)^2/3$ at every $x \in [0, 3]$.

Source: [J. Lebl, *Notes on Diffy Qs* (§1.7, pp. 57–59)][lebl2026diffyqs], which computes
$Y_2 = \frac{52}{27}$ and gives the value $y(2) = 3$ of the solution on p. 57, and notes on p. 59
that the solution tends to infinity at $3$ and has no value there; the exact value of $Y_3$, the
solution's formula and uniqueness, and this form of the statement are derived here. -/
theorem finite_euler_iterate_at_quadratic_blowup {Y : ℕ → ℝ} (h0 : Y 0 = 1)
    (hstep : ∀ j : ℕ,
      MetaMathlibExt.ODE.IsThetaStep (fun _ y => y ^ 2 / 3) 0 j 1 (Y j) (Y (j + 1))) :
    Y 2 = 52 / 27 ∧ Y 3 = 6916 / 2187 ∧
      (∃ y : ℝ → ℝ, y 0 = 1 ∧ ∀ x ∈ Ico (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x) ∧
      (∀ y : ℝ → ℝ, y 0 = 1 → (∀ x ∈ Ico (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x) →
        y 2 = 3 ∧ Tendsto y (𝓝[<] 3) atTop) ∧
      ¬∃ y : ℝ → ℝ, y 0 = 1 ∧ ∀ x ∈ Icc (0 : ℝ) 3, HasDerivAt y (y x ^ 2 / 3) x := by
  obtain ⟨h2, h3⟩ := euler_iterates_quadratic_blowup h0 hstep
  obtain ⟨hd, hv0, -⟩ := hasDerivAt_quadratic_blowup_solution
  refine ⟨h2, h3, ⟨_, hv0, fun x hx => hd x hx.2⟩, fun y hy0 hy => ⟨?_, ?_⟩,
    not_exists_quadratic_blowup_solution_Icc⟩
  · rw [eq_quadratic_blowup_solution le_rfl hy0 hy 2 ⟨by norm_num, by norm_num⟩]
    norm_num
  · refine tendsto_quadratic_blowup_solution.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 3 by norm_num)] with x hx
    exact (eq_quadratic_blowup_solution le_rfl hy0 hy x ⟨hx.1.le, hx.2⟩).symm

end MathlibExt.Analysis.ODE
