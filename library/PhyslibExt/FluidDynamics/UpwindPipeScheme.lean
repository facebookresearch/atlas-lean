/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Analysis.ODE.ContinuumBalances

import PhyslibExt.FluidDynamics.FiniteVolumeInventory
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of an upwind pipe scheme

For a time step $\Delta t > 0$, a velocity $a \ge 0$, a diffusivity $D \ge 0$ and an inlet
concentration $g \ge 0$, an explicit upwind finite-volume scheme with diffusion on a pipe of equal
cells, with a zero diffusive gradient at the outlet, keeps nonnegative cell averages nonnegative
when its Courant number $\nu$ and diffusion number $\mu$ satisfy $\nu + 2\mu \le 1$. For all
data, its steps satisfy the inventory identity of a nonperiodic finite-volume scheme.

## i. Overview

* Face fluxes: `FluidDynamics.UpwindPipe.flux` (inlet, interior faces, outlet) on $n + 2$ cells of
  width $\Delta x > 0$.
* Update: `FluidDynamics.UpwindPipe.step`, $u_i + \Delta t\, b_i$ with $b$ the
  `MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance` of these fluxes.

With $\nu = a \Delta t/\Delta x$ and $\mu = D \Delta t/\Delta x^2$, every updated value is a
combination of the old values in its cell and the neighbouring cells and of $g$, with coefficients
that depend on $\nu$ and $\mu$ only; they are nonnegative when $a, D \ge 0$, $\Delta t > 0$ and
$\nu + 2\mu \le 1$. The inventory identity is
`FluidDynamics.FiniteVolumeInventory.nonperiodic_inventory_balance` with equal widths and no
sources.

Related: `MathlibExt.Analysis.Numerical.periodicUpwindDiffusionStep`,
`MathlibExt.Analysis.Numerical.periodic_upwind_diffusion_scheme_properties`,
`MathlibExt.Analysis.Numerical.finite_pipe_upwind_error`, `EarthScience.upwind_nonneg`,
`AdvectionError.upwindStep_nonneg`.

## ii. Key results

* `FluidDynamics.UpwindPipe.step_zero`, `FluidDynamics.UpwindPipe.step_succ_castSucc`,
  `FluidDynamics.UpwindPipe.step_last`: the update in the inlet cell, an interior cell and the
  outlet cell, in terms of $\nu$ and $\mu$.
* `FluidDynamics.UpwindPipe.upwind_pipe_positivity`: the nonnegative combinations, the
  preservation of nonnegative data and the inventory identity.

## iii. Table of contents

* A. Face fluxes and the explicit step
* B. The update in each cell
* C. Positivity and the inventory identity

## iv. References

* [Positivity of an upwind pipe scheme](https://github.com/facebookresearch/atlas-lean/blob/349c2bc31265865278d84425488faf534050b932/graph/roadmap/Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/upwind-scheme/finite-volume-schemes-for-transport/positivity-of-an-upwind-pipe-scheme.md)
-/

namespace FluidDynamics.UpwindPipe

open scoped BigOperators

/-! ## A. Face fluxes and the explicit step -/

/-- **Face fluxes of the upwind pipe scheme.** For a velocity $a$, a diffusivity $D$, an inlet
concentration $g$ and cell averages $u_0, \dots, u_{n+1}$ on $n + 2$ cells of width
$\Delta x > 0$: the flux through face $0$, the inlet, is $a g - D (u_0 - g)/\Delta x$; the flux
through the face between cells $j$ and $j + 1$ is $a u_j - D (u_{j+1} - u_j)/\Delta x$; and the
flux through face $n + 2$, the outlet, where the diffusive gradient is zero, is $a u_{n+1}$.

Source: derived here. -/
@[expose] public noncomputable def flux (a D : ℝ) (dx : {x : ℝ // 0 < x}) (g : ℝ) {n : ℕ}
    (u : Fin (n + 2) → ℝ) : Fin (n + 3) → ℝ :=
  Fin.cons (a * g - D * (u 0 - g) / dx)
    (Fin.snoc (fun j : Fin (n + 1) => a * u j.castSucc - D * (u j.succ - u j.castSucc) / dx)
      (a * u (Fin.last (n + 1))))

/-- **Explicit step of the upwind pipe scheme.** For a velocity $a$, a diffusivity $D$, an inlet
concentration $g$, cell averages $u_0, \dots, u_{n+1}$ on $n + 2$ cells of width $\Delta x > 0$
and a time step $\Delta t$, with no reaction, cell $i$ becomes $u_i + \Delta t\, b_i$, where $b$
is `MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance` of the face fluxes $F$ of
`FluidDynamics.UpwindPipe.flux`; that is,
$u_i^+ = u_i - \frac{\Delta t}{\Delta x}(F_{i+1} - F_i)$.

Source: derived here. -/
@[expose] public noncomputable def step (a D : ℝ) (dx : {x : ℝ // 0 < x}) (dt g : ℝ) {n : ℕ}
    (u : Fin (n + 2) → ℝ) (i : Fin (n + 2)) : ℝ :=
  u i + dt * MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance dx (flux a D dx g u) i

/-! ## B. The update in each cell -/

section Cells

variable {a D dt g : ℝ} {dx : {x : ℝ // 0 < x}} {n : ℕ} (u : Fin (n + 2) → ℝ)

/-- **Update in the inlet cell.** For the upwind pipe scheme with velocity $a$, diffusivity $D$,
inlet concentration $g$, time step $\Delta t$ and cell averages $u_0, \dots, u_{n+1}$ on $n + 2$
cells of width $\Delta x > 0$, the step (`FluidDynamics.UpwindPipe.step`) in cell $0$ is
$(1 - \nu - 2\mu) u_0 + \mu u_1 + (\nu + \mu) g$, where $\nu = a \Delta t/\Delta x$ and
$\mu = D \Delta t/\Delta x^2$.

Source: derived here. -/
public lemma step_zero :
    step a D dx dt g u 0 = (1 - a * dt / dx - 2 * (D * dt / dx ^ 2)) * u 0 +
      D * dt / dx ^ 2 * u 1 + (a * dt / dx + D * dt / dx ^ 2) * g := by
  have hin : flux a D dx g u (0 : Fin (n + 2)).castSucc = a * g - D * (u 0 - g) / dx := rfl
  have hout : flux a D dx g u (0 : Fin (n + 2)).succ = a * u 0 - D * (u 1 - u 0) / dx := by
    rw [flux, Fin.cons_succ]
    exact Fin.snoc_castSucc (i := (0 : Fin (n + 1))) ..
  have hdx : (dx : ℝ) ≠ 0 := dx.2.ne'
  rw [step, MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance_apply, hin, hout]
  field_simp
  ring

/-- **Update in an interior cell.** For the upwind pipe scheme with velocity $a$, diffusivity $D$,
inlet concentration $g$, time step $\Delta t$ and cell averages $u_0, \dots, u_{n+1}$ on $n + 2$
cells of width $\Delta x > 0$, the step (`FluidDynamics.UpwindPipe.step`) in cell $k + 1$,
for $k + 1 \le n$, is $(\nu + \mu) u_k + (1 - \nu - 2\mu) u_{k+1} + \mu u_{k+2}$, where
$\nu = a \Delta t/\Delta x$ and $\mu = D \Delta t/\Delta x^2$.

Source: derived here. -/
public lemma step_succ_castSucc (k : Fin n) :
    step a D dx dt g u k.succ.castSucc = (a * dt / dx + D * dt / dx ^ 2) * u k.castSucc.castSucc +
      (1 - a * dt / dx - 2 * (D * dt / dx ^ 2)) * u k.succ.castSucc +
      D * dt / dx ^ 2 * u k.succ.succ := by
  have hin : flux a D dx g u k.succ.castSucc.castSucc =
      a * u k.castSucc.castSucc - D * (u k.succ.castSucc - u k.castSucc.castSucc) / dx := by
    rw [← Fin.succ_castSucc, ← Fin.succ_castSucc, flux, Fin.cons_succ, Fin.snoc_castSucc]
  have hout : flux a D dx g u k.succ.castSucc.succ =
      a * u k.succ.castSucc - D * (u k.succ.succ - u k.succ.castSucc) / dx := by
    rw [flux, Fin.cons_succ, Fin.snoc_castSucc]
  have hdx : (dx : ℝ) ≠ 0 := dx.2.ne'
  rw [step, MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance_apply, hin, hout]
  field_simp
  ring

/-- **Update in the outlet cell.** For the upwind pipe scheme with velocity $a$, diffusivity $D$,
inlet concentration $g$, time step $\Delta t$ and cell averages $u_0, \dots, u_{n+1}$ on $n + 2$
cells of width $\Delta x > 0$, the step (`FluidDynamics.UpwindPipe.step`) in cell $n + 1$
is $(\nu + \mu) u_n + (1 - \nu - \mu) u_{n+1}$, where $\nu = a \Delta t/\Delta x$ and
$\mu = D \Delta t/\Delta x^2$.

Source: derived here. -/
public lemma step_last :
    step a D dx dt g u (Fin.last (n + 1)) =
      (a * dt / dx + D * dt / dx ^ 2) * u (Fin.last n).castSucc +
      (1 - a * dt / dx - D * dt / dx ^ 2) * u (Fin.last (n + 1)) := by
  have hin : flux a D dx g u (Fin.last (n + 1)).castSucc = a * u (Fin.last n).castSucc -
      D * (u (Fin.last (n + 1)) - u (Fin.last n).castSucc) / dx := by
    rw [← Fin.succ_last, ← Fin.succ_castSucc, flux, Fin.cons_succ, Fin.snoc_castSucc]
  have hout : flux a D dx g u (Fin.last (n + 1)).succ = a * u (Fin.last (n + 1)) := by
    rw [flux, Fin.cons_succ, Fin.snoc_last]
  have hdx : (dx : ℝ) ≠ 0 := dx.2.ne'
  rw [step, MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance_apply, hin, hout]
  field_simp
  ring

end Cells

/-! ## C. Positivity and the inventory identity -/

/-- **Positivity of an upwind pipe scheme.** Take $N = n + 2 \ge 2$ cells of width
$\Delta x > 0$, a time step $\Delta t > 0$, a velocity $a \ge 0$, a diffusivity $D \ge 0$ and no
reaction, with inlet concentration $g \ge 0$ and zero diffusive gradient at the outlet. The face
fluxes (`FluidDynamics.UpwindPipe.flux`) are $F_0 = a g - D (u_0 - g)/\Delta x$ at the inlet,
$F_{i+1} = a u_i - D (u_{i+1} - u_i)/\Delta x$ at the interior faces and $F_N = a u_{N-1}$ at the
outlet, and the update (`FluidDynamics.UpwindPipe.step`) is
$u_i^+ = u_i - \frac{\Delta t}{\Delta x}(F_{i+1} - F_i)$. Put $\nu = a \Delta t/\Delta x$ and
$\mu = D \Delta t/\Delta x^2$. If $\nu + 2\mu \le 1$, then for every cell $i$ there are
coefficients $c_j \ge 0$, zero unless $|j - i| \le 1$, and $c_g \ge 0$ such that
$u_i^+ = \sum_j c_j u_j + c_g g$ for all cell averages $u$, the same coefficients for all $u$; so
nonnegative $u$ give nonnegative $u^+$. For all $u$,
$\Delta x \sum_i u_i^+ - \Delta x \sum_i u_i = \Delta t (F_0 - F_N)$.

The inventory identity is `FluidDynamics.FiniteVolumeInventory.nonperiodic_inventory_balance` for
equal widths $\Delta x$ and no sources.

Source: Derived here from the [positivity of an upwind pipe scheme](https://github.com/facebookresearch/atlas-lean/blob/349c2bc31265865278d84425488faf534050b932/graph/roadmap/Analysis/numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/upwind-scheme/finite-volume-schemes-for-transport/positivity-of-an-upwind-pipe-scheme.md). -/
public theorem upwind_pipe_positivity {n : ℕ} {dt a D g : ℝ} (dx : {x : ℝ // 0 < x})
    (hdt : 0 < dt) (ha : 0 ≤ a) (hD : 0 ≤ D) (hg : 0 ≤ g) :
    let ν := a * dt / dx
    let μ := D * dt / dx ^ 2
    (ν + 2 * μ ≤ 1 →
      (∀ i : Fin (n + 2), ∃ (c : Fin (n + 2) → ℝ) (cg : ℝ), (∀ j, 0 ≤ c j) ∧ 0 ≤ cg ∧
        (∀ j, c j ≠ 0 → (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1) ∧
        ∀ u : Fin (n + 2) → ℝ, step a D dx dt g u i = ∑ j, c j * u j + cg * g) ∧
      ∀ u : Fin (n + 2) → ℝ, (∀ i, 0 ≤ u i) → ∀ i, 0 ≤ step a D dx dt g u i) ∧
    ∀ u : Fin (n + 2) → ℝ,
      (∑ i, dx * step a D dx dt g u i) - ∑ i, dx * u i =
        dt * (flux a D dx g u 0 - flux a D dx g u (Fin.last (n + 2))) := by
  intro ν μ
  have hdx : (0 : ℝ) < dx := dx.2
  have hν : 0 ≤ ν := by positivity
  have hμ : 0 ≤ μ := by positivity
  refine ⟨fun hcfl => ?_, fun u => ?_⟩
  · have h₀ : 0 ≤ 1 - ν - 2 * μ := by linarith
    have h₁ : 0 ≤ 1 - ν - μ := by linarith
    have h₂ : 0 ≤ ν + μ := by linarith
    have hsingle {k : Fin (n + 2)} {x : ℝ} (hx : 0 ≤ x) (j : Fin (n + 2)) :
        0 ≤ (Pi.single k x : Fin (n + 2) → ℝ) j :=
      (Pi.single_nonneg (α := fun _ : Fin (n + 2) => ℝ) (i := k)).2 hx j
    have comb (i : Fin (n + 2)) : ∃ (c : Fin (n + 2) → ℝ) (cg : ℝ), (∀ j, 0 ≤ c j) ∧ 0 ≤ cg ∧
        (∀ j, c j ≠ 0 → (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1) ∧
        ∀ u : Fin (n + 2) → ℝ, step a D dx dt g u i = ∑ j, c j * u j + cg * g := by
      induction i using Fin.cases with
      | zero =>
        refine ⟨Pi.single 0 (1 - ν - 2 * μ) + Pi.single 1 μ, ν + μ,
          fun j => add_nonneg (hsingle h₀ j) (hsingle hμ j), h₂,
          fun j hj => ?_, fun u => ?_⟩
        · rcases eq_or_ne j 0 with rfl | h₃
          · simp
          rcases eq_or_ne j 1 with rfl | h₄
          · simp
          simp only [Pi.add_apply, Pi.single_apply, ite_eq_right h₃, ite_eq_right h₄, add_zero]
            at hj
          exact absurd rfl hj
        · rw [step_zero u]
          simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
          ring
      | succ j =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.succ_last]
          refine ⟨Pi.single (Fin.last n).castSucc (ν + μ) +
            Pi.single (Fin.last (n + 1)) (1 - ν - μ), 0,
            fun j => add_nonneg (hsingle h₂ j) (hsingle h₁ j), le_rfl,
            fun j hj => ?_, fun u => ?_⟩
          · rcases eq_or_ne j (Fin.last n).castSucc with rfl | h₃
            · simp
              omega
            rcases eq_or_ne j (Fin.last (n + 1)) with rfl | h₄
            · simp
            simp only [Pi.add_apply, Pi.single_apply, ite_eq_right h₃, ite_eq_right h₄, add_zero]
              at hj
            exact absurd rfl hj
          · rw [step_last u]
            simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
            ring
        | cast k =>
          rw [Fin.succ_castSucc]
          refine ⟨Pi.single k.castSucc.castSucc (ν + μ) +
            Pi.single k.succ.castSucc (1 - ν - 2 * μ) + Pi.single k.succ.succ μ, 0,
            fun j => add_nonneg (add_nonneg (hsingle h₂ j) (hsingle h₀ j))
              (hsingle hμ j), le_rfl, fun j hj => ?_, fun u => ?_⟩
          · rcases eq_or_ne j k.castSucc.castSucc with rfl | h₃
            · simp
              omega
            rcases eq_or_ne j k.succ.castSucc with rfl | h₄
            · simp
            rcases eq_or_ne j k.succ.succ with rfl | h₅
            · simp
            simp only [Pi.add_apply, Pi.single_apply, ite_eq_right h₃, ite_eq_right h₄,
              ite_eq_right h₅, add_zero] at hj
            exact absurd rfl hj
          · rw [step_succ_castSucc u]
            simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
            ring
    refine ⟨comb, fun u hu i => ?_⟩
    obtain ⟨c, cg, hc, hcg, -, h⟩ := comb i
    rw [h u]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hu j)) (mul_nonneg hcg hg)
  · have h := FiniteVolumeInventory.nonperiodic_inventory_balance (fun _ => (dx : ℝ)) u
      (fun _ => 0) (flux a D dx g u) dt fun _ => hdx
    simp only [mul_zero, add_zero, Finset.sum_const_zero] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [step, MathlibExt.Analysis.ODE.ContinuumBalances.discreteBalance_apply]
    ring

end FluidDynamics.UpwindPipe
