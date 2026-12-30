/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.HostVectorContactNetwork
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# The multigroup Bailey–Dietz model

The host and vector totals converge separately in each group. At their limiting values the
five compartments reduce to three. The basic reproduction number uses the next-generation
matrix convention of `NextGenerationMatrix.R0`. Its square is the spectral radius of the
host-to-host product, with each removal rate attached to the corresponding population.
-/

public section

open Filter Matrix Topology
open MathlibExt.Biology.Epidemiology

namespace Domains.Biology.Epidemiology.MultigroupBaileyDietz

/-- **Demographic rates of the multigroup Bailey–Dietz model.** Each group has positive host
and vector recruitment rates and death rates. The host recovery rate is nonnegative.

Source: [A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group
models for vector-borne diseases* (Section 2) (not read; unverified)][iggidr2014dynamics]. -/
structure Demography (ι : Type*) where
  /-- Host recruitment. -/
  Λh : ι → ℝ
  /-- Vector recruitment. -/
  Λv : ι → ℝ
  /-- Host mortality. -/
  μh : ι → ℝ
  /-- Vector mortality. -/
  μv : ι → ℝ
  /-- Host recovery. -/
  γ : ι → ℝ
  Λh_pos : ∀ i, 0 < Λh i
  Λv_pos : ∀ i, 0 < Λv i
  μh_pos : ∀ i, 0 < μh i
  μv_pos : ∀ i, 0 < μv i
  γ_nonneg : ∀ i, 0 ≤ γ i

variable {ι : Type*} (p : Demography ι)

/-- **Feasible states of the reduced Bailey–Dietz model.** In each group the three coordinates
are susceptible hosts, infected hosts and infected vectors. All three are nonnegative.
The first two sum to at most host recruitment divided by host mortality, and the third is
at most vector recruitment divided by vector mortality. The residual populations are
recovered hosts and susceptible vectors, respectively. -/
def feasibleStates : Set (Fin 3 → ι → ℝ) :=
  {x | 0 ≤ x ∧ x 0 + x 1 ≤ p.Λh / p.μh ∧ x 2 ≤ p.Λv / p.μv}

variable [Fintype ι]

/-- **Reduced Bailey–Dietz vector field.** With the total populations fixed at their demographic
limits, write the state as $(S_h,I_h,I_v)$ and the constant contact matrices as $L,M$. The
incidence vectors are $a=S_h(LI_v)$ and $b=(\Lambda_v/\mu_v-I_v)(MI_h)$. The three rates are
$\Lambda_h-a-\mu_h S_h$, $a-(\mu_h+\gamma)I_h$ and $b-\mu_v I_v$. Products outside matrix
applications and all divisions act componentwise on the finite group index set.

Source: [A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group
models for vector-borne diseases* (Section 2) (not read; unverified)][iggidr2014dynamics]. -/
noncomputable def reducedField (L M : Matrix ι ι ℝ) (x : Fin 3 → ι → ℝ) : Fin 3 → ι → ℝ :=
  let a := x 0 * (L *ᵥ x 2)
  let b := (p.Λv / p.μv - x 2) * (M *ᵥ x 1)
  ![p.Λh - a - p.μh * x 0, a - (p.μh + p.γ) * x 1, b - p.μv * x 2]

variable (L M : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)

/-- **Full Bailey–Dietz vector field with population-dependent contacts.** In the order
$(S_h,I_h,R_h,S_v,I_v)$ the host total is $N_h=S_h+I_h+R_h$ and the vector total is
$N_v=S_v+I_v$. Contact matrices $L,M$ are evaluated at these two vectors. With incidence
$a=S_h(LI_v)$ and $b=S_v(MI_h)$ the host rates are $\Lambda_h-a-\mu_h S_h$,
$a-(\mu_h+\gamma)I_h$ and $\gamma I_h-\mu_h R_h$. The vector rates are
$\Lambda_v-b-\mu_v S_v$ and $b-\mu_v I_v$. Products outside matrix applications act
componentwise. The formula allows arbitrary functions on the finite group populations,
including smooth contacts positive at positive totals.

Source: [A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group
models for vector-borne diseases* (Section 2) (not read; unverified)][iggidr2014dynamics]. -/
noncomputable def fullField (x : Fin 5 → ι → ℝ) : Fin 5 → ι → ℝ :=
  let h := x 0 + x 1 + x 2
  let v := x 3 + x 4
  let a := x 0 * (L h v *ᵥ x 4)
  let b := x 3 * (M h v *ᵥ x 1)
  ![p.Λh - a - p.μh * x 0, a - (p.μh + p.γ) * x 1, p.γ * x 1 - p.μh * x 2,
    p.Λv - b - p.μv * x 3, b - p.μv * x 4]

private lemma tendsto_total {N : ℝ → ℝ} {Λ μ : ℝ} (hμ : 0 < μ)
    (h : ∀ t ≥ 0, HasDerivWithinAt N (Λ - μ * N t) (Set.Ici 0) t) :
    Tendsto N atTop (𝓝 (Λ / μ)) := by
  have hcurve : IsIntegralCurveOn (fun t => N t - Λ / μ) (fun _ y => -μ * y) (Set.Ici 0) := by
    intro t ht
    refine ((h t ht).sub_const _).congr_deriv ?_
    dsimp only
    rw [neg_mul, mul_sub, mul_div_cancel₀ _ hμ.ne', neg_sub]
  have hexp : Tendsto (fun t => Real.exp (-μ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hexp.mul_const |N 0 - Λ / μ|)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa only [Real.norm_eq_abs, neg_mul] using hcurve.abs_le_exp_neg_mul ht

/-- **Limiting populations in the full Bailey–Dietz system.** Along any solution on
$[0,\infty)$, each group's host total tends to $\Lambda_h/\mu_h$ and its vector total to
$\Lambda_v/\mu_v$. This holds for any contact functions on the finite group populations;
it does not assert existence of solutions. -/
theorem populationLimits {x : ℝ → Fin 5 → ι → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => fullField p L M) (Set.Ici 0)) (i : ι) :
    Tendsto (fun t => x t 0 i + x t 1 i + x t 2 i) atTop (𝓝 (p.Λh i / p.μh i)) ∧
    Tendsto (fun t => x t 3 i + x t 4 i) atTop (𝓝 (p.Λv i / p.μv i)) := by
  have hd (t : ℝ) (ht : 0 ≤ t) (k : Fin 5) :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hx t ht) k) i
  constructor
  · refine tendsto_total (p.μh_pos i) fun t ht => ?_
    refine (((hd t ht 0).add (hd t ht 1)).add (hd t ht 2)).congr_deriv ?_
    simp [fullField]
    ring
  · refine tendsto_total (p.μv_pos i) fun t ht => ?_
    refine ((hd t ht 3).add (hd t ht 4)).congr_deriv ?_
    simp [fullField]
    ring

/-- **Reduction at the limiting host and vector populations.** For any contact functions and
any full state with both totals at their demographic limits, the rates of susceptible hosts,
infected hosts and infected vectors agree with the reduced field at those coordinates, with
both contact matrices evaluated at the limits. -/
theorem fullField_reduced (x : Fin 5 → ι → ℝ) (hh : x 0 + x 1 + x 2 = p.Λh / p.μh)
    (hv : x 3 + x 4 = p.Λv / p.μv) :
    let y := fullField p L M x
    ![y 0, y 1, y 4] = reducedField p (L (p.Λh / p.μh) (p.Λv / p.μv))
      (M (p.Λh / p.μh) (p.Λv / p.μv)) ![x 0, x 1, x 4] := by
  simp [fullField, reducedField, hh, hv, ← eq_sub_of_add_eq hv]

/-- **Disease-free equilibrium of the reduced Bailey–Dietz system.** For any constant contact
matrices the state with all hosts susceptible at their demographic limit and no infected hosts
or vectors is feasible and stationary. -/
theorem diseaseFree_equilibrium (A B : Matrix ι ι ℝ) :
    ![p.Λh / p.μh, 0, 0] ∈ feasibleStates p ∧
      reducedField p A B ![p.Λh / p.μh, 0, 0] = 0 := by
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · intro k i
    fin_cases k <;> simp [div_nonneg (p.Λh_pos i).le (p.μh_pos i).le]
  · intro i
    exact div_nonneg (p.Λv_pos i).le (p.μv_pos i).le
  · funext k i
    fin_cases k <;> simp [reducedField, mul_div_cancel₀ _ (p.μh_pos i).ne']

variable [DecidableEq ι] (A B : Matrix ι ι ℝ)

/-- **Basic reproduction number of the multigroup Bailey–Dietz model.** For finite groups with
constant contact matrices $L,M$, the new-infection matrix $F$ has zero diagonal blocks and
blocks $\mathrm{diag}(\Lambda_h/\mu_h)L$ and $\mathrm{diag}(\Lambda_v/\mu_v)M$ above and below
them. The transfer matrix $V$ is diagonal with removal rates $\mu_h+\gamma$ and $\mu_v$.
The number is the spectral radius of $FV^{-1}$, taken as zero for an empty group set.

Source: [A. Iggidr, G. Sallet and M. O. Souza, *On the dynamics of a class of multi-group
models for vector-borne diseases* (Section 3) (not read; unverified)][iggidr2014dynamics]. -/
noncomputable def basicReproductionNumber : ℝ :=
  NextGenerationMatrix.R0
    (fromBlocks 0 (diagonal (p.Λh / p.μh) * A) (diagonal (p.Λv / p.μv) * B) 0)
    (fromBlocks (diagonal (p.μh + p.γ)) 0 0 (diagonal p.μv))

private lemma inv_removals :
    (fromBlocks (diagonal (p.μh + p.γ)) 0 0 (diagonal p.μv))⁻¹ =
    fromBlocks (diagonal (p.μh + p.γ)⁻¹) 0 0 (diagonal p.μv⁻¹) := by
  have h (r : ι → ℝ) (hr : ∀ i, 0 < r i) : diagonal r⁻¹ * diagonal r = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hr i).ne'
  apply Matrix.inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp [h _ p.μv_pos, h (p.μh + p.γ) (fun i => add_pos_of_pos_of_nonneg
    (p.μh_pos i) (p.γ_nonneg i))]

/-- **One-step and two-step Bailey–Dietz spectral formulas.** For any finite group set, let
$H$ and $W$ be the contact matrices from vectors to hosts and hosts to vectors, respectively,
with each row scaled by the receiving group's limiting population divided by its removal rate.
The basic reproduction number is the spectral radius of the matrix with zero diagonal blocks,
upper block $H$ and lower block $W$. Its square is the spectral radius of $HW$. Both identities
hold without irreducibility and give zero on the empty index set. -/
theorem basicReproductionNumber_formulas :
    let H := diagonal (p.μh + p.γ)⁻¹ * (diagonal (p.Λh / p.μh) * A)
    let W := diagonal p.μv⁻¹ * (diagonal (p.Λv / p.μv) * B)
    basicReproductionNumber p A B =
        (spectralRadius ℂ ((fromBlocks 0 H W 0).map (algebraMap ℝ ℂ))).toReal ∧
      basicReproductionNumber p A B ^ 2 =
        (spectralRadius ℂ ((H * W).map (algebraMap ℝ ℂ))).toReal := by
  intro H W
  have h : basicReproductionNumber p A B =
      (spectralRadius ℂ ((fromBlocks 0 H W 0).map (algebraMap ℝ ℂ))).toReal := by
    rw [basicReproductionNumber, NextGenerationMatrix.R0, inv_removals, Matrix.map_mul,
      spectralRadius_mul_comm, ← Matrix.map_mul, fromBlocks_multiply]
    simp [H, W]
  refine ⟨h, ?_⟩
  rw [h, ← ENNReal.toReal_pow, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    spectralRadius_fromBlocks_zero₁₁_zero₂₂_sq, ← Matrix.map_mul]

end Domains.Biology.Epidemiology.MultigroupBaileyDietz
