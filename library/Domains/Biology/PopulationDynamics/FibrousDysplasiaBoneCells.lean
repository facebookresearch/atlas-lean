/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree

/-!
# Bone-cell population models of fibrous dysplasia

This module defines two compartment models of bone-cell populations, as vector fields:

* `fdField`: the fibrous dysplasia model of wild-type, mutant and phenocopying osteoprogenitors
  `P`, `P_m`, `P_p`, osteocytes `C_I` and osteoclasts `C_L`, on `ℝ⁵`, with total occupancy
  `M = P + P_m + P_p + C_I`;
* `healthyField`: the healthy bone model of `P`, `C_I` and `C_L`, on `ℝ³`, with `M = P + C_I`;

and proves `healthy_equilibrium`:

* for all parameters, the `P`, `C_I` and `C_L` equations of the fibrous dysplasia model at
  `P_m = P_p = 0` are those of the healthy model;
* if the parameters `ρ, τ_s, μ, α, δ, τ_c, γ_c` of the healthy model are positive and `ρ < α`,
  the healthy model has exactly one equilibrium with nonnegative coordinates, and that equilibrium
  is locally exponentially stable, with forward solutions from every nearby state.
-/

public section

set_option autoImplicit false

open MathlibExt.Analysis.ODE

namespace Domains.Biology.PopulationDynamics.FibrousDysplasiaBoneCells

/-- **Fibrous dysplasia bone-cell model.** Let $\rho, \rho_m, \tau_s, \tau_m, \mu, \alpha, \delta_m,
\delta, \tau_c, \gamma_c$ be real numbers. For a state $(P, P_m, P_p, C_I, C_L) \in \mathbb{R}^5$ of
wild-type, mutant and phenocopying (wild-type cells induced by mutants to behave like them)
osteoprogenitors, osteocytes and osteoclasts, with total occupancy $M = P + P_m + P_p + C_I$, the
fibrous dysplasia vector field has the five components

$$\rho P (1 - M) + \tau_s (1 - \mu M) - \alpha P - \delta_m P P_m, \qquad
\rho_m P_m (1 - M) + \tau_m (1 - \mu M), \qquad \rho_m P_p (1 - M) + \delta_m P P_m,$$

$$\alpha P - \delta C_I C_L, \qquad \tau_c M - \gamma_c C_L,$$

the right sides of the equations for $\dot P$, $\dot P_m$, $\dot P_p$, $\dot C_I$ and $\dot C_L$.
Here $\rho$ and $\rho_m$ are the proliferation rates of wild-type and mutant progenitors in a shared
niche of capacity $1$, $\tau_s$ and $\tau_m$ are their inflows from stem cells, damped by the
occupancy factor $1 - \mu M$, $\alpha$ is the rate of differentiation into osteocytes, $\delta_m$
the phenocopying rate, $\delta$ the rate at which osteoclasts resorb osteocytes, and osteoclasts are
recruited at rate $\tau_c M$ and removed at rate $\gamma_c$.

The page takes the parameters to be positive; the definition does not require it.

Source: as defined on the repository page [Osteoprogenitor dynamics with a mutant
inflow](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/bone-cell-population-models-of-fibrous-dysplasia/osteoprogenitor-dynamics-with-a-mutant-inflow.md),
which credits [M. Soloviova, J. C. Beltran Vargas, L. Fernandez de Castro, J. Belmonte-Beitia, *A
mathematical model for fibrous dysplasia: The role of the flow of mutant cells* (Section 2 (FD model
and healthy bone model))][soloviova2024mathematical] (not read; unverified). -/
def fdField (ρ ρm τs τm μ α δm δ τc γc : ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![ρ * x 0 * (1 - (x 0 + x 1 + x 2 + x 3)) + τs * (1 - μ * (x 0 + x 1 + x 2 + x 3)) -
      α * x 0 - δm * x 0 * x 1,
    ρm * x 1 * (1 - (x 0 + x 1 + x 2 + x 3)) + τm * (1 - μ * (x 0 + x 1 + x 2 + x 3)),
    ρm * x 2 * (1 - (x 0 + x 1 + x 2 + x 3)) + δm * x 0 * x 1,
    α * x 0 - δ * x 3 * x 4,
    τc * (x 0 + x 1 + x 2 + x 3) - γc * x 4]

/-- **Healthy bone-cell model.** Let $\rho, \tau_s, \mu, \alpha, \delta, \tau_c, \gamma_c$ be real
numbers. For a state $(P, C_I, C_L) \in \mathbb{R}^3$ of wild-type osteoprogenitors, osteocytes and
osteoclasts, with occupancy $M = P + C_I$, the healthy bone vector field has the three components

$$\rho P (1 - M) + \tau_s (1 - \mu M) - \alpha P, \qquad \alpha P - \delta C_I C_L, \qquad
\tau_c M - \gamma_c C_L,$$

the right sides of the equations for $\dot P$, $\dot C_I$ and $\dot C_L$. Here $\rho$ is the
proliferation rate of progenitors in a niche of capacity $1$, $\tau_s$ their inflow from stem cells,
damped by the occupancy factor $1 - \mu M$, $\alpha$ the rate of differentiation into osteocytes,
$\delta$ the rate at which osteoclasts resorb osteocytes, and osteoclasts are recruited at rate
$\tau_c M$ and removed at rate $\gamma_c$.

The page takes the parameters to be positive; the definition does not require it.

Source: as defined on the repository page [Osteoprogenitor dynamics with a mutant
inflow](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/bone-cell-population-models-of-fibrous-dysplasia/osteoprogenitor-dynamics-with-a-mutant-inflow.md),
which credits [M. Soloviova, J. C. Beltran Vargas, L. Fernandez de Castro, J. Belmonte-Beitia, *A
mathematical model for fibrous dysplasia: The role of the flow of mutant cells* (Section 2 (FD model
and healthy bone model))][soloviova2024mathematical] (not read; unverified). -/
def healthyField (ρ τs μ α δ τc γc : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![ρ * x 0 * (1 - (x 0 + x 1)) + τs * (1 - μ * (x 0 + x 1)) - α * x 0,
    α * x 0 - δ * x 1 * x 2,
    τc * (x 0 + x 1) - γc * x 2]

theorem fdField_def (ρ ρm τs τm μ α δm δ τc γc : ℝ) (x : Fin 5 → ℝ) :
    fdField ρ ρm τs τm μ α δm δ τc γc x =
      ![ρ * x 0 * (1 - (x 0 + x 1 + x 2 + x 3)) + τs * (1 - μ * (x 0 + x 1 + x 2 + x 3)) -
          α * x 0 - δm * x 0 * x 1,
        ρm * x 1 * (1 - (x 0 + x 1 + x 2 + x 3)) + τm * (1 - μ * (x 0 + x 1 + x 2 + x 3)),
        ρm * x 2 * (1 - (x 0 + x 1 + x 2 + x 3)) + δm * x 0 * x 1,
        α * x 0 - δ * x 3 * x 4,
        τc * (x 0 + x 1 + x 2 + x 3) - γc * x 4] := by
  simp only [fdField]

theorem healthyField_def (ρ τs μ α δ τc γc : ℝ) (x : Fin 3 → ℝ) :
    healthyField ρ τs μ α δ τc γc x =
      ![ρ * x 0 * (1 - (x 0 + x 1)) + τs * (1 - μ * (x 0 + x 1)) - α * x 0,
        α * x 0 - δ * x 1 * x 2,
        τc * (x 0 + x 1) - γc * x 2] := by
  simp only [healthyField]

-- The three equilibrium equations, componentwise.
private theorem healthyField_eq_zero_iff (ρ τs μ α δ τc γc : ℝ) (x : Fin 3 → ℝ) :
    healthyField ρ τs μ α δ τc γc x = 0 ↔
      ρ * x 0 * (1 - (x 0 + x 1)) + τs * (1 - μ * (x 0 + x 1)) - α * x 0 = 0 ∧
        α * x 0 - δ * x 1 * x 2 = 0 ∧ τc * (x 0 + x 1) - γc * x 2 = 0 := by
  rw [healthyField_def]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> simpa

-- Existence of a nonnegative equilibrium: the occupancy `m` of an equilibrium solves
-- `H(m) = 0`, and `H(0) < 0 ≤ H(1/μ)`.
private theorem exists_equilibrium {ρ τs μ α δ τc γc : ℝ} (hρ : 0 < ρ) (hτs : 0 < τs)
    (hμ : 0 < μ) (hα : 0 < α) (hδ : 0 < δ) (hτc : 0 < τc) (hγc : 0 < γc) (hρα : ρ < α) :
    ∃ xs : Fin 3 → ℝ, 0 ≤ xs ∧ healthyField ρ τs μ α δ τc γc xs = 0 := by
  set κ := δ * τc / γc with hκ
  have hκpos : 0 < κ := by positivity
  set H : ℝ → ℝ := fun m => κ * m ^ 2 * (α - ρ + ρ * m) - τs * (1 - μ * m) * (α + κ * m)
    with hH
  have hcont : ContinuousOn H (Set.Icc 0 (1 / μ)) := by
    apply Continuous.continuousOn
    simp only [hH]
    fun_prop
  have h0 : H 0 ≤ 0 := by
    simp only [hH]
    nlinarith
  have h1 : 0 ≤ H (1 / μ) := by
    simp only [hH]
    have hμ1 : 1 - μ * (1 / μ) = 0 := by field_simp; ring
    rw [hμ1]
    have : 0 ≤ α - ρ + ρ * (1 / μ) := by
      have : 0 ≤ ρ * (1 / μ) := by positivity
      linarith
    have : 0 ≤ κ * (1 / μ) ^ 2 * (α - ρ + ρ * (1 / μ)) := by positivity
    linarith
  obtain ⟨m, ⟨hm0, -⟩, hm⟩ :=
    intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 1 / μ) hcont ⟨h0, h1⟩
  have hD : 0 < α + κ * m := by positivity
  refine ⟨![κ * m ^ 2 / (α + κ * m), α * m / (α + κ * m), τc * m / γc], ?_, ?_⟩
  · intro i
    fin_cases i
    · change (0 : ℝ) ≤ κ * m ^ 2 / (α + κ * m)
      positivity
    · change (0 : ℝ) ≤ α * m / (α + κ * m)
      positivity
    · change (0 : ℝ) ≤ τc * m / γc
      positivity
  · have hsum : κ * m ^ 2 / (α + κ * m) + α * m / (α + κ * m) = m := by
      field_simp
      ring
    rw [healthyField_eq_zero_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · have hm' : κ * m ^ 2 * (α - ρ + ρ * m) - τs * (1 - μ * m) * (α + κ * m) = 0 := hm
      field_simp
      linear_combination (-1 : ℝ) * hm'
    · rw [hκ]
      field_simp
      ring
    · field_simp
      ring

-- An equilibrium with nonnegative populations: the relations its occupancy `m = P + C_I`
-- satisfies, with `P (α γ_c + δ τ_c m) = δ τ_c m²` and `P (α - ρ + ρ m) = τ_s (1 - μ m)`.
private theorem equilibrium_relations {ρ τs μ α δ τc γc : ℝ} {x : Fin 3 → ℝ}
    (hx : healthyField ρ τs μ α δ τc γc x = 0) :
    x 0 * (α * γc + δ * τc * (x 0 + x 1)) = δ * τc * (x 0 + x 1) ^ 2 ∧
      x 0 * (α - ρ + ρ * (x 0 + x 1)) = τs * (1 - μ * (x 0 + x 1)) ∧
      γc * x 2 = τc * (x 0 + x 1) := by
  obtain ⟨e1, e2, e3⟩ := (healthyField_eq_zero_iff ρ τs μ α δ τc γc x).1 hx
  refine ⟨?_, by linear_combination (-1 : ℝ) * e1, by linear_combination (-1 : ℝ) * e3⟩
  linear_combination γc * e2 - δ * x 1 * e3

-- For two nonnegative equilibria, a smaller occupancy forces the larger one down to it.
private theorem occupancy_le_of_le {ρ τs μ α δ τc γc : ℝ} (hρ : 0 < ρ) (hτs : 0 < τs)
    (hμ : 0 < μ) (hα : 0 < α) (hδ : 0 < δ) (hτc : 0 < τc) (hγc : 0 < γc) (hρα : ρ < α)
    {x y : Fin 3 → ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : healthyField ρ τs μ α δ τc γc x = 0)
    (hy : healthyField ρ τs μ α δ τc γc y = 0) (hle : x 0 + x 1 ≤ y 0 + y 1) :
    y 0 + y 1 ≤ x 0 + x 1 := by
  obtain ⟨a1, a2, -⟩ := equilibrium_relations hx
  obtain ⟨b1, b2, -⟩ := equilibrium_relations hy
  set m := x 0 + x 1
  set n := y 0 + y 1
  have hm : 0 ≤ m := add_nonneg (hx0 0) (hx0 1)
  have hn : 0 ≤ n := add_nonneg (hy0 0) (hy0 1)
  have hDm : 0 < α * γc + δ * τc * m := by positivity
  have hDn : 0 < α * γc + δ * τc * n := by positivity
  have hxP : x 0 = δ * τc * m ^ 2 / (α * γc + δ * τc * m) := by
    rw [eq_div_iff hDm.ne']
    exact a1
  have hyP : y 0 = δ * τc * n ^ 2 / (α * γc + δ * τc * n) := by
    rw [eq_div_iff hDn.ne']
    exact b1
  have hP : x 0 ≤ y 0 := by
    rw [hxP, hyP, div_le_div_iff₀ hDm hDn]
    have hk : 0 ≤ δ * τc := by positivity
    have : m ^ 2 * (α * γc + δ * τc * n) ≤ n ^ 2 * (α * γc + δ * τc * m) := by
      nlinarith [mul_nonneg hm hn, mul_nonneg (mul_nonneg hm hn) hk,
        mul_nonneg (sub_nonneg.2 hle) (add_nonneg hm hn), mul_pos hα hγc]
    nlinarith [mul_le_mul_of_nonneg_left this hk]
  have hfac : α - ρ + ρ * m ≤ α - ρ + ρ * n := by nlinarith
  have hfac0 : 0 ≤ α - ρ + ρ * m := by nlinarith
  have hprod : x 0 * (α - ρ + ρ * m) ≤ y 0 * (α - ρ + ρ * n) :=
    mul_le_mul hP hfac hfac0 (hy0 0)
  rw [a2, b2] at hprod
  have h : τs * μ * n ≤ τs * μ * m := by linarith
  exact le_of_mul_le_mul_left h (by positivity)

-- Uniqueness of the nonnegative equilibrium.
private theorem equilibrium_unique {ρ τs μ α δ τc γc : ℝ} (hρ : 0 < ρ) (hτs : 0 < τs)
    (hμ : 0 < μ) (hα : 0 < α) (hδ : 0 < δ) (hτc : 0 < τc) (hγc : 0 < γc) (hρα : ρ < α)
    {x y : Fin 3 → ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : healthyField ρ τs μ α δ τc γc x = 0)
    (hy : healthyField ρ τs μ α δ τc γc y = 0) : x = y := by
  have hmn : x 0 + x 1 = y 0 + y 1 := by
    rcases le_total (x 0 + x 1) (y 0 + y 1) with h | h
    · exact le_antisymm h (occupancy_le_of_le hρ hτs hμ hα hδ hτc hγc hρα hx0 hy0 hx hy h)
    · exact le_antisymm (occupancy_le_of_le hρ hτs hμ hα hδ hτc hγc hρα hy0 hx0 hy hx h) h
  obtain ⟨a1, -, a3⟩ := equilibrium_relations hx
  obtain ⟨b1, -, b3⟩ := equilibrium_relations hy
  have hm : 0 ≤ x 0 + x 1 := add_nonneg (hx0 0) (hx0 1)
  have hD : 0 < α * γc + δ * τc * (x 0 + x 1) := by positivity
  have h0 : x 0 = y 0 := by
    rw [hmn] at a1 hD
    exact mul_right_cancel₀ hD.ne' (a1.trans b1.symm)
  have h1 : x 1 = y 1 := by linarith
  have h2 : x 2 = y 2 := by
    rw [hmn] at a3
    exact mul_left_cancel₀ hγc.ne' (a3.trans b3.symm)
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

-- The Jacobian matrix of the healthy field at `x`.
private def jac (ρ τs μ α δ τc γc : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ρ * (1 - 2 * x 0 - x 1) - τs * μ - α, -(ρ * x 0 + τs * μ), 0;
    α, -(δ * x 2), -(δ * x 1);
    τc, τc, -γc]

private theorem hasFDerivAt_healthyField (ρ τs μ α δ τc γc : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (healthyField ρ τs μ α δ τc γc)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac ρ τs μ α δ τc γc x))) x := by
  rw [hasFDerivAt_pi']
  intro i
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    hasFDerivAt_apply 0 x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) x :=
    hasFDerivAt_apply 2 x
  have hc : HasFDerivAt (fun _ : Fin 3 → ℝ => (1 : ℝ)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const 1 x
  fin_cases i
  · have h := (((h0.const_mul ρ).mul (hc.sub (h0.add h1))).add
      ((hc.sub ((h0.add h1).const_mul μ)).const_mul τs)).sub (h0.const_mul α)
    have hf : (fun y => healthyField ρ τs μ α δ τc γc y ((fun i => i) ⟨0, by decide⟩)) =
        fun y => ρ * y 0 * (1 - (y 0 + y 1)) + τs * (1 - μ * (y 0 + y 1)) - α * y 0 := by
      funext y
      simp [healthyField_def]
    rw [hf]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac, dotProduct, Fin.sum_univ_three]
    ring
  · have h := (h0.const_mul α).sub ((h1.const_mul δ).mul h2)
    have hf : (fun y => healthyField ρ τs μ α δ τc γc y ((fun i => i) ⟨1, by decide⟩)) =
        fun y => α * y 0 - δ * y 1 * y 2 := by
      funext y
      simp [healthyField_def]
    rw [hf]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac, dotProduct, Fin.sum_univ_three]
    ring
  · have h := ((h0.add h1).const_mul τc).sub (h2.const_mul γc)
    have hf : (fun y => healthyField ρ τs μ α δ τc γc y ((fun i => i) ⟨2, by decide⟩)) =
        fun y => τc * (y 0 + y 1) - γc * y 2 := by
      funext y
      simp [healthyField_def]
    rw [hf]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [jac, dotProduct, Fin.sum_univ_three]
    ring

private theorem contDiff_healthyField (ρ τs μ α δ τc γc : ℝ) :
    ContDiff ℝ 1 (healthyField ρ τs μ α δ τc γc) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ 1 fun y : Fin 3 → ℝ =>
      ρ * y 0 * (1 - (y 0 + y 1)) + τs * (1 - μ * (y 0 + y 1)) - α * y 0
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 3 → ℝ => α * y 0 - δ * y 1 * y 2
    fun_prop
  · change ContDiff ℝ 1 fun y : Fin 3 → ℝ => τc * (y 0 + y 1) - γc * y 2
    fun_prop

-- The Routh–Hurwitz test for the sign pattern of the healthy Jacobian at an equilibrium.
private theorem isHurwitz_of_pos {p q d e a τ γ : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (he : 0 < e) (ha : 0 < a) (hτ : 0 < τ) (hγ : 0 < γ) (hae : e * τ < a * γ) :
    (!![-p, -q, 0; a, -d, -e; τ, τ, -γ] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  rw [Matrix.isHurwitz_iff_charpoly_coeff_fin_three]
  obtain ⟨c2, c1, c0⟩ := Matrix.charpoly_coeff_fin_three
    (!![-p, -q, 0; a, -d, -e; τ, τ, -γ] : Matrix (Fin 3) (Fin 3) ℝ)
  rw [c2, c1, c0, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_fin_const]
  have hsum : 0 < p * (p * d + q * a + p * γ) + d * (p * d + q * a + p * γ + d * γ + e * τ) +
      γ * (p * d + p * γ + d * γ + e * τ) + q * e * τ := by positivity
  have hdet : 0 < p * (d * γ + e * τ) + q * (a * γ - e * τ) := by
    have : 0 < a * γ - e * τ := by linarith
    positivity
  refine ⟨by linarith, by linarith, by nlinarith⟩

-- Item 3: a nonnegative equilibrium is positive, its Jacobian is Hurwitz, and Lyapunov's indirect
-- method applies. Local exponential stability implies uniform asymptotic stability: for the
-- autonomous system the decay bound holds with constants independent of the initial time and
-- state, so the equilibrium is uniformly stable and uniformly attractive.
private theorem equilibrium_stable {ρ τs μ α δ τc γc : ℝ} (hρ : 0 < ρ) (hτs : 0 < τs)
    (hμ : 0 < μ) (hα : 0 < α) (hδ : 0 < δ) (hτc : 0 < τc) (hγc : 0 < γc) (hρα : ρ < α)
    {xs : Fin 3 → ℝ} (hxs0 : 0 ≤ xs) (hxs : healthyField ρ τs μ α δ τc γc xs = 0) :
    IsLocallyExponentiallyStable (healthyField ρ τs μ α δ τc γc) xs ∧
      ∃ r > 0, ∀ x₀ : Fin 3 → ℝ, ‖x₀ - xs‖ < r →
        ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ IsForwardSolution (healthyField ρ τs μ α δ τc γc) x := by
  obtain ⟨a1, a2, a3⟩ := equilibrium_relations hxs
  have hP0 : 0 ≤ xs 0 := hxs0 0
  have hC0 : 0 ≤ xs 1 := hxs0 1
  have hm : 0 < xs 0 + xs 1 := by
    rcases (add_nonneg hP0 hC0).eq_or_lt with h | h
    · have hP : xs 0 = 0 := by linarith
      rw [← h, hP] at a2
      nlinarith
    · exact h
  have hL : 0 < xs 2 := by
    have : 0 < γc * xs 2 := by rw [a3]; positivity
    exact pos_of_mul_pos_right this hγc.le
  have hkey : δ * τc * (xs 0 + xs 1) * xs 1 = α * γc * xs 0 := by
    linear_combination (-1 : ℝ) * a1
  have hC : 0 < xs 1 := by
    rcases hC0.eq_or_lt with h | h
    · rw [← h] at hkey
      have hP : xs 0 = 0 := by
        have : α * γc * xs 0 = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · nlinarith [mul_pos hα hγc]
        · exact h'
      rw [hP, ← h] at hm
      norm_num at hm
    · exact h
  have hae : δ * xs 1 * τc < α * γc := by
    have hlt : α * γc * xs 0 < α * γc * (xs 0 + xs 1) := by nlinarith [mul_pos hα hγc]
    have : δ * xs 1 * τc * (xs 0 + xs 1) < α * γc * (xs 0 + xs 1) := by nlinarith
    exact lt_of_mul_lt_mul_right this hm.le
  have hJ : (jac ρ τs μ α δ τc γc xs).IsHurwitz := by
    have h := isHurwitz_of_pos (p := -(ρ * (1 - 2 * xs 0 - xs 1) - τs * μ - α))
      (q := ρ * xs 0 + τs * μ) (d := δ * xs 2) (e := δ * xs 1) (by nlinarith)
      (by positivity) (by positivity) (by positivity) hα hτc hγc hae
    convert h using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jac]
  obtain ⟨r, C, a, hr, hC', ha, hsol⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt hxs
      (hasFDerivAt_healthyField ρ τs μ α δ τc γc xs) hJ
      (contDiff_healthyField ρ τs μ α δ τc γc).contDiffAt
  refine ⟨⟨r, C, a, hr, hC', ha, fun x hx hx0 t ht => (hsol (x 0) hx0).2 x hx rfl t ht⟩,
    r, hr, fun x₀ hx₀ => ?_⟩
  obtain ⟨x, hx0, hx⟩ := (hsol x₀ hx₀).1
  exact ⟨x, hx0, hx⟩

/-- **Reduction to the healthy model and its stable equilibrium.** Let
$\rho, \rho_m, \tau_s, \tau_m, \mu, \alpha, \delta_m, \delta, \tau_c, \gamma_c$ be real numbers. Let
$F$ be the fibrous dysplasia vector field on states $(P, P_m, P_p, C_I, C_L) \in \mathbb{R}^5$ of
wild-type, mutant and phenocopying osteoprogenitors, osteocytes and osteoclasts: with
$M = P + P_m + P_p + C_I$, its components are

$$\rho P (1 - M) + \tau_s (1 - \mu M) - \alpha P - \delta_m P P_m, \qquad
\rho_m P_m (1 - M) + \tau_m (1 - \mu M), \qquad \rho_m P_p (1 - M) + \delta_m P P_m,$$

$$\alpha P - \delta C_I C_L, \qquad \tau_c M - \gamma_c C_L.$$

Let $G$ be the healthy bone vector field on states $(P, C_I, C_L) \in \mathbb{R}^3$: with
$M = P + C_I$, its components are

$$\rho P (1 - M) + \tau_s (1 - \mu M) - \alpha P, \qquad \alpha P - \delta C_I C_L, \qquad
\tau_c M - \gamma_c C_L.$$

Here $\rho, \rho_m$ are proliferation rates, $\tau_s, \tau_m$ inflows damped by $1 - \mu M$,
$\alpha$ the differentiation rate, $\delta_m$ the phenocopying rate, $\delta$ the resorption rate,
and $\tau_c, \gamma_c$ the recruitment and removal rates of osteoclasts. Distances on
$\mathbb{R}^3$ are measured in the maximum norm.

1. At every state with $P_m = P_p = 0$, the first, fourth and fifth components of $F$ are the
   components of $G$ at $(P, C_I, C_L)$.
2. If $\rho, \tau_s, \mu, \alpha, \delta, \tau_c, \gamma_c$ are positive and $\rho < \alpha$, then
   $G$ has exactly one zero $x_*$ with nonnegative coordinates.
3. Under the same assumptions, every zero $x_*$ of $G$ with nonnegative coordinates is locally
   exponentially stable for $\dot x = G(x)$: there are $r, C, \lambda > 0$ such that every
   $x : \mathbb{R} \to \mathbb{R}^3$ with derivative $G(x(t))$ at every $t \ge 0$ (two-sided,
   also at $t = 0$) and with $\|x(0) - x_*\| < r$ satisfies
   $\|x(t) - x_*\| \le C e^{-\lambda t} \|x(0) - x_*\|$ for all $t \ge 0$. Moreover there is
   $r' > 0$ such that every state within $r'$ of $x_*$ is $x(0)$ for such a function $x$.

The page's uniform asymptotic stability of the healthy equilibrium is read here as the local
exponential stability of item 3, which implies it. Item 1 does not require any condition on the
parameters.

Source: as stated on the repository page [Osteoprogenitor dynamics with a mutant
inflow](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/bone-cell-population-models-of-fibrous-dysplasia/osteoprogenitor-dynamics-with-a-mutant-inflow.md),
which credits [M. Soloviova, J. C. Beltran Vargas, L. Fernandez de Castro, J. Belmonte-Beitia, *A
mathematical model for fibrous dysplasia: The role of the flow of mutant cells* (Section 2 (FD model
and healthy bone model), Propositions 1–5, Section 4.3)][soloviova2024mathematical]
(not read; unverified). -/
theorem healthy_equilibrium (ρ ρm τs τm μ α δm δ τc γc : ℝ) :
    (∀ x : Fin 5 → ℝ, x 1 = 0 → x 2 = 0 →
      ![fdField ρ ρm τs τm μ α δm δ τc γc x 0, fdField ρ ρm τs τm μ α δm δ τc γc x 3,
          fdField ρ ρm τs τm μ α δm δ τc γc x 4] =
        healthyField ρ τs μ α δ τc γc ![x 0, x 3, x 4]) ∧
    (0 < ρ → 0 < τs → 0 < μ → 0 < α → 0 < δ → 0 < τc → 0 < γc → ρ < α →
      (∃! xs : Fin 3 → ℝ, 0 ≤ xs ∧ healthyField ρ τs μ α δ τc γc xs = 0) ∧
      ∀ xs : Fin 3 → ℝ, 0 ≤ xs → healthyField ρ τs μ α δ τc γc xs = 0 →
        IsLocallyExponentiallyStable (healthyField ρ τs μ α δ τc γc) xs ∧
          ∃ r > 0, ∀ x₀ : Fin 3 → ℝ, ‖x₀ - xs‖ < r →
            ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
              IsForwardSolution (healthyField ρ τs μ α δ τc γc) x) := by
  refine ⟨fun x h1 h2 => by funext i; fin_cases i <;> simp [fdField_def, healthyField_def, h1, h2],
    fun hρ hτs hμ hα hδ hτc hγc hρα => ⟨?_, fun xs hxs0 hxs =>
      equilibrium_stable hρ hτs hμ hα hδ hτc hγc hρα hxs0 hxs⟩⟩
  obtain ⟨xs, hxs0, hxs⟩ := exists_equilibrium hρ hτs hμ hα hδ hτc hγc hρα
  exact ⟨xs, ⟨hxs0, hxs⟩, fun y ⟨hy0, hy⟩ =>
    equilibrium_unique hρ hτs hμ hα hδ hτc hγc hρα hy0 hxs0 hy hxs⟩

end Domains.Biology.PopulationDynamics.FibrousDysplasiaBoneCells
