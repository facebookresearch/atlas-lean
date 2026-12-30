/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local momentum flux of a scalar wave

The momentum density of a solution of the scalar wave equation satisfies a local conservation law.

## i. Overview

Let $u(x, t)$ be a real $C^2$ solution of $u_{tt} = c^2 \Delta_x u$ on an open region of
$\mathbb{R}^3 \times \mathbb{R}$. With $u_i = \partial_{x_i} u$, the momentum density
$p_i = u_t u_i$ and its flux
$F_{ij} = \frac12 (c^2 |\nabla_x u|^2 - u_t^2) \delta_{ij} - c^2 u_i u_j$ satisfy
$\partial_t p_i + \sum_j \partial_{x_j} F_{ij} = 0$ for each spatial index $i$. The identity holds
for every real constant $c$; the page's setting is $c > 0$.

Points of space-time are written as vectors $(y_0, y_1, y_2, y_3)$ of $\mathbb{R}^4$, with spatial
point $x = (y_0, y_1, y_2)$ and time $t = y_3$, as functions `Fin 4 → ℝ`; spatial indices run over
$0, 1, 2$. Every partial derivative is
`MathlibExt.Probability.FokkerPlanck.pderiv`, the derivative in the direction of a coordinate
vector. Being $C^2$ and the partial derivatives do not depend on the choice of a norm on
$\mathbb{R}^4$. The momentum density, the flux and the Kronecker symbol are written out in the
statements, so the module adds no definitions.

## ii. Key results

- `PhyslibExt.ClassicalMechanics.WaveEquation.momentum_conservation_of_wave`: the local law for
  every real $c$.
- `PhyslibExt.ClassicalMechanics.WaveEquation.local_momentum_conservation`: the local law for a
  solution of the wave equation with speed $c > 0$.

## iii. Table of contents

- A. The local conservation law

## iv. References

- [V. Ivrii, *Partial Differential Equations* (§14.1.1, Remark 14.1.2, (14.1.8); §14.1.2,
  Example 14.1.1, (14.1.11) and (14.1.13), p. 395)][ivrii2021pde] (not read; unverified)
-/

@[expose] public section

open MathlibExt.Probability.FokkerPlanck

namespace PhyslibExt.ClassicalMechanics.WaveEquation

/-! ## A. The local conservation law -/

/-- **Local momentum law for the scalar wave equation, for every real speed.** Write points of
space-time as $(x, t)$ with $x = (y_0, y_1, y_2) \in \mathbb{R}^3$ and $t = y_3$, so that they are
the points $(y_0, y_1, y_2, y_3)$ of $\mathbb{R}^4$. Let $\Omega$ be an open subset of
$\mathbb{R}^4$, let $c$ be a real number, and let $u$ be a real function that is twice
continuously differentiable on $\Omega$ and satisfies $u_{tt} = c^2 \Delta_x u$ at every point of
$\Omega$, where $\Delta_x u = \sum_{j} \partial_{x_j}^2 u$. Write $u_i = \partial_{x_i} u$ for a
spatial index $i \in \{0, 1, 2\}$, and let $\delta_{ij}$ be $1$ for $i = j$ and $0$ otherwise.
Then for every spatial index $i$ and every point of $\Omega$, the momentum density
$p_i = u_t u_i$ and its flux
$F_{ij} = \frac12 (c^2 |\nabla_x u|^2 - u_t^2) \delta_{ij} - c^2 u_i u_j$, with
$|\nabla_x u|^2 = \sum_k u_k^2$, satisfy
$\partial_t p_i + \sum_{j} \partial_{x_j} F_{ij} = 0$. The sums run over the spatial indices
$0, 1, 2$.

Source: derived here. -/
lemma momentum_conservation_of_wave {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (c : ℝ)
    (hwave : ∀ y ∈ Ω, pderiv 3 (pderiv 3 u) y =
      c ^ 2 * ∑ j : Fin 3, pderiv j.castSucc (pderiv j.castSucc u) y)
    (i : Fin 3) {y : Fin 4 → ℝ} (hy : y ∈ Ω) :
    pderiv 3 (fun z => pderiv 3 u z * pderiv i.castSucc u z) y +
      ∑ j : Fin 3, pderiv j.castSucc (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc u z ^ 2 - pderiv 3 u z ^ 2) *
            (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc u z * pderiv j.castSucc u z)) y = 0 := by
  have hC : ContDiffAt ℝ 2 u y := hu.contDiffAt (hΩ.mem_nhds hy)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) y :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpd : ∀ (a : Fin 4) (F : (Fin 4 → ℝ) → ℝ), pderiv a F y = fderiv ℝ F y (Pi.single a 1) :=
    fun _ _ => rfl
  -- the first partial derivatives are differentiable at `y`
  have hp : ∀ b : Fin 4, HasFDerivAt (pderiv b u) (fderiv ℝ (pderiv b u) y) y := by
    intro b
    have h : DifferentiableAt ℝ (fun z => fderiv ℝ u z (Pi.single b (1 : ℝ))) y :=
      hd.clm_apply (differentiableAt_const _)
    exact h.hasFDerivAt
  -- the second partial derivatives are symmetric
  have hsymm : ∀ a b : Fin 4, pderiv a (pderiv b u) y = pderiv b (pderiv a u) y := by
    have key : ∀ a b : Fin 4,
        pderiv a (pderiv b u) y = fderiv ℝ (fderiv ℝ u) y (Pi.single a 1) (Pi.single b 1) := by
      intro a b
      unfold pderiv
      rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
        ContinuousLinearMap.comp_zero, zero_add]
      rfl
    intro a b
    rw [key, key]
    exact hC.isSymmSndFDerivAt (by simp) _ _
  -- the time derivative of the momentum density
  have hT : pderiv 3 (fun z => pderiv 3 u z * pderiv i.castSucc u z) y =
      pderiv 3 (pderiv 3 u) y * pderiv i.castSucc u y +
        pderiv 3 u y * pderiv 3 (pderiv i.castSucc u) y := by
    have h : HasFDerivAt (fun z => pderiv 3 u z * pderiv i.castSucc u z) _ y :=
      (hp 3).fun_mul (hp i.castSucc)
    rw [hpd, h.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← hpd, ← hpd]
    ring
  -- the spatial derivatives of the flux
  have hX : ∀ j : Fin 3, pderiv j.castSucc (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc u z ^ 2 - pderiv 3 u z ^ 2) *
            (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc u z * pderiv j.castSucc u z)) y =
      (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc u y * pderiv j.castSucc (pderiv k.castSucc u) y -
          pderiv 3 u y * pderiv j.castSucc (pderiv 3 u) y) * (if i = j then 1 else 0) -
        c ^ 2 * (pderiv j.castSucc (pderiv i.castSucc u) y * pderiv j.castSucc u y +
          pderiv i.castSucc u y * pderiv j.castSucc (pderiv j.castSucc u) y) := by
    intro j
    have hsq : ∀ b : Fin 4, HasFDerivAt (fun z => pderiv b u z ^ 2)
        ((2 * pderiv b u y) • fderiv ℝ (pderiv b u) y) y := by
      intro b
      have h := (hp b).fun_mul (hp b)
      convert h using 1
      · funext z
        ring
      · rw [two_mul, add_smul]
    have h : HasFDerivAt (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc u z ^ 2 - pderiv 3 u z ^ 2) *
            (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc u z * pderiv j.castSucc u z)) _ y :=
      (((((HasFDerivAt.fun_sum fun k _ => hsq k.castSucc).const_mul (c ^ 2)).fun_sub
        (hsq 3)).const_mul (1 / 2)).mul_const _).fun_sub
        (((hp i.castSucc).fun_mul (hp j.castSucc)).const_mul (c ^ 2))
    rw [hpd, h.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    simp only [← hpd]
    simp only [Fin.sum_univ_three]
    ring
  -- cancellation: the remainder is `u_i (u_tt - c² Δ_x u)`
  rw [hT, Finset.sum_congr rfl (fun j _ => hX j)]
  have hw := hwave y hy
  simp only [Fin.sum_univ_three] at hw ⊢
  fin_cases i <;> simp at hw ⊢
  · linear_combination (pderiv 0 u y) * hw + (pderiv 3 u y) * hsymm 3 0 +
      c ^ 2 * (pderiv 1 u y) * hsymm 0 1 + c ^ 2 * (pderiv 2 u y) * hsymm 0 2
  · linear_combination (pderiv 1 u y) * hw + (pderiv 3 u y) * hsymm 3 1 +
      c ^ 2 * (pderiv 0 u y) * hsymm 1 0 + c ^ 2 * (pderiv 2 u y) * hsymm 1 2
  · linear_combination (pderiv 2 u y) * hw + (pderiv 3 u y) * hsymm 3 2 +
      c ^ 2 * (pderiv 0 u y) * hsymm 2 0 + c ^ 2 * (pderiv 1 u y) * hsymm 2 1

/-- **Local momentum flux of a scalar wave.** Write points of space-time as $(x, t)$ with
$x = (y_0, y_1, y_2) \in \mathbb{R}^3$ and $t = y_3$, so that they are the points
$(y_0, y_1, y_2, y_3)$ of $\mathbb{R}^4$. Let $\Omega$ be an open subset of $\mathbb{R}^4$, let
$c > 0$ be a constant, and let $u$ be a real function that is twice continuously differentiable on
$\Omega$ and solves the wave equation $u_{tt} = c^2 \Delta_x u$ at every point of $\Omega$, where
$\Delta_x u = \sum_{j} \partial_{x_j}^2 u$. Write $u_i = \partial_{x_i} u$ for a spatial index
$i \in \{0, 1, 2\}$, and let $\delta_{ij}$ be $1$ for $i = j$ and $0$ otherwise. For each spatial
index $i$, the momentum density $p_i = u_t u_i$ and its flux
$F_{ij} = \frac12 (c^2 |\nabla_x u|^2 - u_t^2) \delta_{ij} - c^2 u_i u_j$, with
$|\nabla_x u|^2 = \sum_k u_k^2$, satisfy the local conservation law
$\partial_t p_i + \sum_{j} \partial_{x_j} F_{ij} = 0$ at every point of $\Omega$. The sums run
over the spatial indices $0, 1, 2$. The law holds for every real $c$, not only for $c > 0$.

Source: [V. Ivrii, *Partial Differential Equations* (§14.1.1, Remark 14.1.2, (14.1.8); §14.1.2,
Example 14.1.1, (14.1.11) and (14.1.13), p. 395)][ivrii2021pde] (not read; unverified). It is
`PhyslibExt.ClassicalMechanics.WaveEquation.momentum_conservation_of_wave` for $c > 0$. -/
theorem local_momentum_conservation {Ω : Set (Fin 4 → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiffOn ℝ 2 u Ω) {c : ℝ} (_hc : 0 < c)
    (hwave : ∀ y ∈ Ω, pderiv 3 (pderiv 3 u) y =
      c ^ 2 * ∑ j : Fin 3, pderiv j.castSucc (pderiv j.castSucc u) y)
    (i : Fin 3) {y : Fin 4 → ℝ} (hy : y ∈ Ω) :
    pderiv 3 (fun z => pderiv 3 u z * pderiv i.castSucc u z) y +
      ∑ j : Fin 3, pderiv j.castSucc (fun z =>
        1 / 2 * (c ^ 2 * ∑ k : Fin 3, pderiv k.castSucc u z ^ 2 - pderiv 3 u z ^ 2) *
            (if i = j then 1 else 0) -
          c ^ 2 * (pderiv i.castSucc u z * pderiv j.castSucc u z)) y = 0 :=
  momentum_conservation_of_wave hΩ hu c hwave i hy

end PhyslibExt.ClassicalMechanics.WaveEquation
