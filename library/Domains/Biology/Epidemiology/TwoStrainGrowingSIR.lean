/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
public import MathlibExt.Analysis.ODE.LaSalle

import Domains.Biology.Epidemiology.VolterraFunction
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Competitive exclusion of strains in the density-scaled two-strain SIR model

* `Params.hasDerivAt_proportions`: in the proportions of susceptible and infected individuals,
  the model of an exponentially growing population is `Params.field`, without the death rate.
* `Params.dynamics`: the simplex `simplex` is forward invariant; strain 1 excludes strain 2 when
  `γ₂ > γ₁` and `β₂ - β₁ < γ₂ - γ₁`; the disease-free equilibrium is globally asymptotically
  stable when both susceptible thresholds are at least `λ / (λ + ω)`; and the endemic equilibrium
  of strain `i` is globally asymptotically stable when its susceptible threshold is the smallest.
-/

public section

namespace Domains.Biology.Epidemiology.TwoStrainGrowingSIR

open Set Filter Topology
open MathlibExt.Analysis.ODE
open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability (GloballyStable)
open MathlibExt.Biology.Epidemiology.SEIRVital (volterra volterra_nonneg volterra_eq_zero_iff
  hasDerivAt_volterra le_of_volterra_le sq_le_volterra)

/-- **Parameters of the density-scaled two-strain SIR model.** A population with birth rate
$\lambda$ is vaccinated at rate $\omega$; strain $i \in \{1, 2\}$ has contact rate $\beta_i$ and
removal rate $\gamma_i$. The conditions $\lambda > 0$, $\omega \ge 0$, $\beta_i > 0$ and
$\gamma_i \ge 0$ are introduced here.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Sections 2–4: model and density
formulation)][lindstrom2021stochastic] (not read; unverified). -/
structure Params where
  /-- The birth rate $\lambda$. -/
  lam : ℝ
  /-- The vaccination rate $\omega$. -/
  ω : ℝ
  /-- The contact rate $\beta_1$ of strain 1. -/
  β₁ : ℝ
  /-- The contact rate $\beta_2$ of strain 2. -/
  β₂ : ℝ
  /-- The removal rate $\gamma_1$ of strain 1. -/
  γ₁ : ℝ
  /-- The removal rate $\gamma_2$ of strain 2. -/
  γ₂ : ℝ
  /-- The birth rate is positive. -/
  lam_pos : 0 < lam
  /-- The vaccination rate is nonnegative. -/
  ω_nonneg : 0 ≤ ω
  /-- The contact rate of strain 1 is positive. -/
  β₁_pos : 0 < β₁
  /-- The contact rate of strain 2 is positive. -/
  β₂_pos : 0 < β₂
  /-- The removal rate of strain 1 is nonnegative. -/
  γ₁_nonneg : 0 ≤ γ₁
  /-- The removal rate of strain 2 is nonnegative. -/
  γ₂_nonneg : 0 ≤ γ₂

/-- **The density-scaled two-strain SIR model.** For a birth rate $\lambda > 0$, a vaccination rate
$\omega \ge 0$, contact rates $\beta_1, \beta_2 > 0$ and removal rates $\gamma_1, \gamma_2 \ge 0$,
the vector field of the proportions $x = S/N$, $y = I_1/N$ and $z = I_2/N$ of susceptible
individuals and of individuals infected by strains 1 and 2:

$$\dot x = \lambda(1 - x) - \omega x - \beta_1 x y - \beta_2 x z, \qquad
\dot y = y\,\psi_1(x), \qquad \dot z = z\,\psi_2(x),$$

with $\psi_i(x) = \beta_i x - \gamma_i - \lambda$. A state is the vector $(x, y, z)$.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Sections 2–4: model and density
formulation)][lindstrom2021stochastic] (not read; unverified). -/
def Params.field (P : Params) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.lam * (1 - p 0) - P.ω * p 0 - P.β₁ * p 0 * p 1 - P.β₂ * p 0 * p 2,
    p 1 * (P.β₁ * p 0 - P.γ₁ - P.lam),
    p 2 * (P.β₂ * p 0 - P.γ₂ - P.lam)]

/-- **The simplex of the model.** For proportions $x$ of susceptible individuals and $y$, $z$ of
individuals infected by strains 1 and 2, the states $(x, y, z)$ with $x + y + z \le 1$, $x > 0$
and $y, z \ge 0$.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Sections 2–4: model and density
formulation)][lindstrom2021stochastic] (not read; unverified). -/
def simplex : Set (Fin 3 → ℝ) :=
  {p | 0 < p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1}

/-- **The disease-free equilibrium.** For a birth rate $\lambda > 0$ and a vaccination rate
$\omega \ge 0$, the state $(\lambda/(\lambda + \omega), 0, 0)$, an equilibrium of the model.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Theorem 2 and Remark 1 (global
stability))][lindstrom2021stochastic] (not read; unverified). -/
noncomputable def Params.diseaseFree (P : Params) : Fin 3 → ℝ :=
  ![P.lam / (P.lam + P.ω), 0, 0]

/-- **Susceptible threshold of strain 1.** For a birth rate $\lambda > 0$, the contact rate
$\beta_1 > 0$ and the removal rate $\gamma_1 \ge 0$ of strain 1, the proportion
$x_1 = (\gamma_1 + \lambda)/\beta_1$ of susceptibles at which strain 1 neither grows nor declines.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Theorem 2 and Remark 1 (global
stability))][lindstrom2021stochastic] (not read; unverified). -/
noncomputable def Params.threshold₁ (P : Params) : ℝ :=
  (P.γ₁ + P.lam) / P.β₁

/-- **Susceptible threshold of strain 2.** For a birth rate $\lambda > 0$, the contact rate
$\beta_2 > 0$ and the removal rate $\gamma_2 \ge 0$ of strain 2, the proportion
$x_2 = (\gamma_2 + \lambda)/\beta_2$ of susceptibles at which strain 2 neither grows nor declines.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Theorem 2 and Remark 1 (global
stability))][lindstrom2021stochastic] (not read; unverified). -/
noncomputable def Params.threshold₂ (P : Params) : ℝ :=
  (P.γ₂ + P.lam) / P.β₂

/-- **Endemic equilibrium of strain 1.** For a birth rate $\lambda > 0$, a vaccination rate
$\omega \ge 0$, and the contact rate $\beta_1 > 0$ and removal rate $\gamma_1 \ge 0$ of strain 1,
the state $(x_1, F_1(x_1), 0)$ with $x_1 = (\gamma_1 + \lambda)/\beta_1 > 0$ and
$F_1(x) = \frac{\lambda(1 - x) - \omega x}{\beta_1 x}$.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Theorem 2 and Remark 1 (global
stability))][lindstrom2021stochastic] (not read; unverified). -/
noncomputable def Params.endemic₁ (P : Params) : Fin 3 → ℝ :=
  ![P.threshold₁, (P.lam * (1 - P.threshold₁) - P.ω * P.threshold₁) / (P.β₁ * P.threshold₁), 0]

/-- **Endemic equilibrium of strain 2.** For a birth rate $\lambda > 0$, a vaccination rate
$\omega \ge 0$, and the contact rate $\beta_2 > 0$ and removal rate $\gamma_2 \ge 0$ of strain 2,
the state $(x_2, 0, F_2(x_2))$ with $x_2 = (\gamma_2 + \lambda)/\beta_2 > 0$ and
$F_2(x) = \frac{\lambda(1 - x) - \omega x}{\beta_2 x}$.

Source: as defined on the repository page [Competitive exclusion of strains in the density-scaled
two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Theorem 2 and Remark 1 (global
stability))][lindstrom2021stochastic] (not read; unverified). -/
noncomputable def Params.endemic₂ (P : Params) : Fin 3 → ℝ :=
  ![P.threshold₂, 0, (P.lam * (1 - P.threshold₂) - P.ω * P.threshold₂) / (P.β₂ * P.threshold₂)]

theorem mem_simplex {p : Fin 3 → ℝ} :
    p ∈ simplex ↔ 0 < p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1 := by
  rw [simplex]
  rfl

namespace Params

variable (P : Params)

theorem field_apply_zero (p : Fin 3 → ℝ) :
    P.field p 0 = P.lam * (1 - p 0) - P.ω * p 0 - P.β₁ * p 0 * p 1 - P.β₂ * p 0 * p 2 := by
  simp [field]

theorem field_apply_one (p : Fin 3 → ℝ) :
    P.field p 1 = p 1 * (P.β₁ * p 0 - P.γ₁ - P.lam) := by
  simp [field]

theorem field_apply_two (p : Fin 3 → ℝ) :
    P.field p 2 = p 2 * (P.β₂ * p 0 - P.γ₂ - P.lam) := by
  simp [field]

theorem diseaseFree_eq : P.diseaseFree = ![P.lam / (P.lam + P.ω), 0, 0] := by
  rw [diseaseFree]

theorem threshold₁_eq : P.threshold₁ = (P.γ₁ + P.lam) / P.β₁ := by
  rw [threshold₁]

theorem threshold₂_eq : P.threshold₂ = (P.γ₂ + P.lam) / P.β₂ := by
  rw [threshold₂]

theorem endemic₁_eq : P.endemic₁ =
    ![P.threshold₁, (P.lam * (1 - P.threshold₁) - P.ω * P.threshold₁) / (P.β₁ * P.threshold₁),
      0] := by
  rw [endemic₁]

theorem endemic₂_eq : P.endemic₂ =
    ![P.threshold₂, 0,
      (P.lam * (1 - P.threshold₂) - P.ω * P.threshold₂) / (P.β₂ * P.threshold₂)] := by
  rw [endemic₂]

/-! ### Elementary facts -/

private theorem threshold₁_pos : 0 < P.threshold₁ :=
  div_pos (add_pos_of_nonneg_of_pos P.γ₁_nonneg P.lam_pos) P.β₁_pos

private theorem threshold₂_pos : 0 < P.threshold₂ :=
  div_pos (add_pos_of_nonneg_of_pos P.γ₂_nonneg P.lam_pos) P.β₂_pos

private theorem β₁_mul_threshold₁ : P.β₁ * P.threshold₁ = P.γ₁ + P.lam := by
  rw [threshold₁]
  field_simp [P.β₁_pos.ne']

private theorem β₂_mul_threshold₂ : P.β₂ * P.threshold₂ = P.γ₂ + P.lam := by
  rw [threshold₂]
  field_simp [P.β₂_pos.ne']

private theorem lam_add_ω_pos : 0 < P.lam + P.ω :=
  add_pos_of_pos_of_nonneg P.lam_pos P.ω_nonneg

private theorem x₀_pos : 0 < P.lam / (P.lam + P.ω) :=
  div_pos P.lam_pos P.lam_add_ω_pos

private theorem x₀_le_one : P.lam / (P.lam + P.ω) ≤ 1 :=
  (div_le_one P.lam_add_ω_pos).2 (le_add_of_nonneg_right P.ω_nonneg)

private theorem lam_add_ω_mul_x₀ : (P.lam + P.ω) * (P.lam / (P.lam + P.ω)) = P.lam := by
  field_simp [P.lam_add_ω_pos.ne']

private theorem contDiff_field : ContDiff ℝ 1 P.field := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 fun p => P.field p 0
    simp only [field_apply_zero]
    fun_prop
  · change ContDiff ℝ 1 fun p => P.field p 1
    simp only [field_apply_one]
    fun_prop
  · change ContDiff ℝ 1 fun p => P.field p 2
    simp only [field_apply_two]
    fun_prop

private theorem locallyLipschitz_field : LocallyLipschitz P.field :=
  P.contDiff_field.locallyLipschitz

/-! ### The boxes `{m ≤ x, 0 ≤ y, 0 ≤ z, x + y + z ≤ 1}` -/

-- The linear forms cutting out the boxes.
private noncomputable def boxL : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let π : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  ![-π 0, -π 1, -π 2, π 0 + π 1 + π 2]

-- The bounds of the box with lower bound `m` on `x`.
private noncomputable def boxC (m : ℝ) : Fin 4 → ℝ :=
  ![-m, 0, 0, 1]

omit P in
private theorem boxL_zero (p : Fin 3 → ℝ) : boxL 0 p = -p 0 := by
  simp [boxL]

omit P in
private theorem boxL_one (p : Fin 3 → ℝ) : boxL 1 p = -p 1 := by
  simp [boxL]

omit P in
private theorem boxL_two (p : Fin 3 → ℝ) : boxL 2 p = -p 2 := by
  simp [boxL]

omit P in
private theorem boxL_three (p : Fin 3 → ℝ) : boxL 3 p = p 0 + p 1 + p 2 := by
  simp [boxL]

omit P in
private theorem boxC_zero (m : ℝ) : boxC m 0 = -m := by
  simp [boxC]

omit P in
private theorem boxC_one (m : ℝ) : boxC m 1 = 0 := by
  simp [boxC]

omit P in
private theorem boxC_two (m : ℝ) : boxC m 2 = 0 := by
  simp [boxC]

omit P in
private theorem boxC_three (m : ℝ) : boxC m 3 = 1 := by
  simp [boxC]

-- The box with lower bound `m` on `x`.
private noncomputable abbrev box (m : ℝ) : Set (Fin 3 → ℝ) :=
  polyhedron boxL (boxC m)

omit P in
private theorem mem_box {m : ℝ} {p : Fin 3 → ℝ} :
    p ∈ box m ↔ m ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [boxL_zero, boxC_zero] at h0
    rw [boxL_one, boxC_one] at h1
    rw [boxL_two, boxC_two] at h2
    rw [boxL_three, boxC_three] at h3
    exact ⟨by linarith, by linarith, by linarith, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ k
    fin_cases k
    · change boxL 0 p ≤ boxC m 0
      rw [boxL_zero, boxC_zero]
      linarith
    · change boxL 1 p ≤ boxC m 1
      rw [boxL_one, boxC_one]
      linarith
    · change boxL 2 p ≤ boxC m 2
      rw [boxL_two, boxC_two]
      linarith
    · change boxL 3 p ≤ boxC m 3
      rw [boxL_three, boxC_three]
      exact h3

omit P in
private theorem box_subset_simplex {m : ℝ} (hm : 0 < m) : box m ⊆ simplex := by
  intro p hp
  rw [mem_box] at hp
  rw [mem_simplex]
  exact ⟨hm.trans_le hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩

omit P in
private theorem box_bounded {m : ℝ} (hm : 0 ≤ m) : Bornology.IsBounded (box m) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℝ)) (r := 1)).subset fun p hp => ?_
  rw [mem_box] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

omit P in
private theorem isCompact_box {m : ℝ} (hm : 0 ≤ m) : IsCompact (box m) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron _ _) (box_bounded hm)

-- The total rate `λ + ω + β₁ + β₂` bounding the outflow from `x`.
private noncomputable def rate : ℝ :=
  P.lam + P.ω + P.β₁ + P.β₂

private theorem rate_pos : 0 < P.rate := by
  have := P.lam_pos
  have := P.ω_nonneg
  have := P.β₁_pos
  have := P.β₂_pos
  unfold rate
  positivity

-- The field points into the box when `0 ≤ m` and `m (λ + ω + β₁ + β₂) ≤ λ`.
private theorem field_face {m : ℝ} (hm0 : 0 ≤ m) (hm : m * P.rate ≤ P.lam) :
    ∀ p ∈ box m, ∀ k, boxL k p = boxC m k → boxL k (P.field p) ≤ 0 := by
  intro p hp k hk
  rw [mem_box] at hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  have hy1 : p 1 ≤ 1 := by linarith
  have hz1 : p 2 ≤ 1 := by linarith
  have hβ₁ := P.β₁_pos
  have hβ₂ := P.β₂_pos
  have hω := P.ω_nonneg
  have hγ₁ := P.γ₁_nonneg
  have hγ₂ := P.γ₂_nonneg
  fin_cases k
  · -- the face `x = m`
    change boxL 0 p = boxC m 0 at hk
    change boxL 0 (P.field p) ≤ 0
    rw [boxL_zero, boxC_zero, neg_inj] at hk
    rw [boxL_zero, field_apply_zero, hk]
    unfold rate at hm
    nlinarith [mul_nonneg (mul_nonneg hβ₁.le hm0) (sub_nonneg.2 hy1),
      mul_nonneg (mul_nonneg hβ₂.le hm0) (sub_nonneg.2 hz1)]
  · -- the face `y = 0`
    change boxL 1 p = boxC m 1 at hk
    change boxL 1 (P.field p) ≤ 0
    rw [boxL_one, boxC_one, neg_eq_zero] at hk
    rw [boxL_one, field_apply_one, hk, zero_mul, neg_zero]
  · -- the face `z = 0`
    change boxL 2 p = boxC m 2 at hk
    change boxL 2 (P.field p) ≤ 0
    rw [boxL_two, boxC_two, neg_eq_zero] at hk
    rw [boxL_two, field_apply_two, hk, zero_mul, neg_zero]
  · -- the face `x + y + z = 1`
    change boxL 3 p = boxC m 3 at hk
    change boxL 3 (P.field p) ≤ 0
    rw [boxL_three, boxC_three] at hk
    rw [boxL_three, field_apply_zero, field_apply_one, field_apply_two]
    have hsum : 1 - p 0 - p 1 - p 2 = 0 := by linarith
    have e : P.lam * (1 - p 0) - P.ω * p 0 - P.β₁ * p 0 * p 1 - P.β₂ * p 0 * p 2 +
        p 1 * (P.β₁ * p 0 - P.γ₁ - P.lam) + p 2 * (P.β₂ * p 0 - P.γ₂ - P.lam) =
        P.lam * (1 - p 0 - p 1 - p 2) - P.ω * p 0 - P.γ₁ * p 1 - P.γ₂ * p 2 := by
      ring
    rw [e, hsum, mul_zero]
    nlinarith [mul_nonneg hω (hm0.trans h0), mul_nonneg hγ₁ h1, mul_nonneg hγ₂ h2]

private theorem isForwardInvariant_box {m : ℝ} (hm0 : 0 ≤ m) (hm : m * P.rate ≤ P.lam) :
    IsForwardInvariant P.field (box m) := by
  intro p hp
  obtain ⟨φ, h0, hφ⟩ := exists_forward_solution_polyhedron P.locallyLipschitz_field
    (box_bounded hm0) (P.field_face hm0 hm) 0 hp
  exact ⟨φ, fun t ht => (hφ t ht).2.hasDerivWithinAt, h0, fun t ht => (hφ t ht).1⟩

private theorem mem_box_of_curve {m : ℝ} (hm0 : 0 ≤ m) (hm : m * P.rate ≤ P.lam)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (h0 : γ 0 ∈ box m) {t : ℝ} (ht : 0 ≤ t) : γ t ∈ box m :=
  mapsTo_polyhedron P.locallyLipschitz_field (P.field_face hm0 hm)
    (fun s hs => (hγ s hs.1).mono Icc_subset_Ici_self) h0 ⟨ht, le_rfl⟩

-- The lower bound on `x` of the box through a state of the simplex.
private noncomputable def lowerBound (p : Fin 3 → ℝ) : ℝ :=
  min (p 0) (P.lam / P.rate)

private theorem lowerBound_pos {p : Fin 3 → ℝ} (hp : p ∈ simplex) : 0 < P.lowerBound p :=
  lt_min (mem_simplex.1 hp).1 (div_pos P.lam_pos P.rate_pos)

private theorem lowerBound_mul_rate (p : Fin 3 → ℝ) : P.lowerBound p * P.rate ≤ P.lam :=
  (le_div_iff₀ P.rate_pos).1 (min_le_right _ _)

private theorem mem_box_lowerBound {p : Fin 3 → ℝ} (hp : p ∈ simplex) :
    p ∈ box (P.lowerBound p) := by
  obtain ⟨h0, h1, h2, h3⟩ := mem_simplex.1 hp
  exact mem_box.2 ⟨min_le_left _ _, h1, h2, h3⟩

/-! ### Forward invariance of the simplex -/

private theorem isForwardInvariant_simplex : IsForwardInvariant P.field simplex := by
  intro p hp
  obtain ⟨φ, hφ, h0, hK⟩ := P.isForwardInvariant_box (P.lowerBound_pos hp).le
    (P.lowerBound_mul_rate p) p (P.mem_box_lowerBound hp)
  exact ⟨φ, hφ, h0, fun t ht => box_subset_simplex (P.lowerBound_pos hp) (hK t ht)⟩

private theorem mem_simplex_of_curve {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0)) (h0 : γ 0 ∈ simplex) {t : ℝ}
    (ht : 0 ≤ t) : γ t ∈ simplex :=
  box_subset_simplex (P.lowerBound_pos h0)
    (P.mem_box_of_curve (P.lowerBound_pos h0).le (P.lowerBound_mul_rate _) hγ
      (P.mem_box_lowerBound h0) ht)

/-! ### Competitive exclusion -/

private theorem tendsto_coord_two_zero (h₁ : P.γ₁ < P.γ₂) (h₂ : P.β₂ - P.β₁ < P.γ₂ - P.γ₁)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (h0 : γ 0 ∈ simplex) (hy0 : 0 < γ 0 1) : Tendsto (fun t => γ t 2) atTop (𝓝 0) := by
  have hK := fun t (ht : 0 ≤ t) => P.mem_simplex_of_curve hγ h0 ht
  set c := min (P.γ₂ - P.γ₁) ((P.γ₂ - P.γ₁) - (P.β₂ - P.β₁)) with hc
  have hcpos : 0 < c := lt_min (by linarith) (by linarith)
  have hgap : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (P.β₂ - P.β₁) * x - (P.γ₂ - P.γ₁) ≤ -c := by
    intro x hx0 hx1
    have hc1 : c ≤ P.γ₂ - P.γ₁ := min_le_left _ _
    have hc2 : c ≤ (P.γ₂ - P.γ₁) - (P.β₂ - P.β₁) := min_le_right _ _
    nlinarith [mul_nonneg hx0 (sub_nonneg.2 hc2), mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hc1)]
  have hy : ∀ s, 0 ≤ s → 0 < γ s 1 := fun s hs =>
    MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
      (d := fun s => γ s 1) (g := fun s => P.β₁ * γ s 0 - P.γ₁ - P.lam)
      (((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hγ.continuousOn)).sub
        continuousOn_const).sub continuousOn_const)
      (fun s hs => (hasDerivWithinAt_pi.1 (hγ s hs) 1).congr_deriv
        (by simp only [field_apply_one]; ring)) hy0 hs
  -- `z / y ≤ e^{-c t} z₀ / y₀`
  have hratio : ∀ t, 0 ≤ t → γ t 2 / γ t 1 ≤ Real.exp (-c * t) * (γ 0 2 / γ 0 1) := by
    intro t ht
    refine le_exp_mul_of_hasDerivWithinAt_Ici (u := fun s => γ s 2 / γ s 1)
      (u' := fun s => (P.field (γ s) 2 * γ s 1 - γ s 2 * P.field (γ s) 1) / γ s 1 ^ 2)
      (fun s hs => (hasDerivWithinAt_pi.1 (hγ s hs) 2).div (hasDerivWithinAt_pi.1 (hγ s hs) 1)
        (hy s hs).ne') (fun s hs => ?_) ht
    obtain ⟨hx, -, hz, hsum⟩ := mem_simplex.1 (hK s hs)
    have hy' := hy s hs
    rw [field_apply_one, field_apply_two]
    have hg := hgap (γ s 0) hx.le (by linarith)
    have key : (γ s 2 * (P.β₂ * γ s 0 - P.γ₂ - P.lam) * γ s 1 -
        γ s 2 * (γ s 1 * (P.β₁ * γ s 0 - P.γ₁ - P.lam))) / γ s 1 ^ 2 =
        γ s 2 / γ s 1 * ((P.β₂ - P.β₁) * γ s 0 - (P.γ₂ - P.γ₁)) := by
      field_simp
      ring
    rw [key]
    have hq : 0 ≤ γ s 2 / γ s 1 := div_nonneg hz hy'.le
    nlinarith [mul_le_mul_of_nonneg_left hg hq]
  -- hence `z ≤ (z₀ / y₀) e^{-c t}`
  have hbound : ∀ t, 0 ≤ t → γ t 2 ≤ γ 0 2 / γ 0 1 * Real.exp (-(c * t)) := by
    intro t ht
    obtain ⟨-, -, -, hsum⟩ := mem_simplex.1 (hK t ht)
    obtain ⟨hx, -, hz, -⟩ := mem_simplex.1 (hK t ht)
    have hyt := hy t ht
    have h := hratio t ht
    rw [div_le_iff₀ hyt] at h
    have he := Real.exp_pos (-c * t)
    have hq : 0 ≤ γ 0 2 / γ 0 1 := div_nonneg (mem_simplex.1 h0).2.2.1 hy0.le
    have hy_le : γ t 1 ≤ 1 := by linarith
    rw [neg_mul_eq_neg_mul]
    nlinarith [mul_le_mul_of_nonneg_left hy_le (mul_nonneg he.le hq)]
  have hlim : Tendsto (fun t => γ 0 2 / γ 0 1 * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hcpos))).const_mul (γ 0 2 / γ 0 1)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (mem_simplex.1 (hK t ht)).2.2.1
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact hbound t ht

/-! ### Global stability of the disease-free equilibrium -/

-- `x₀ = λ / (λ + ω)`.
private noncomputable def x₀ : ℝ :=
  P.lam / (P.lam + P.ω)

-- The Lyapunov function `x - x₀ - x₀ log (x / x₀) + y + z` of the disease-free equilibrium.
private noncomputable def lyapDF (p : Fin 3 → ℝ) : ℝ :=
  volterra P.x₀ (p 0) + p 1 + p 2

-- Its derivative at `p`.
private noncomputable def lyapDF' (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 - P.x₀ / p 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)

private theorem hasFDerivAt_lyapDF {p : Fin 3 → ℝ} (hp : 0 < p 0) :
    HasFDerivAt P.lyapDF (P.lyapDF' p) p := by
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 2 p
  have hv := (hasDerivAt_volterra P.x₀_pos.ne' hp.ne').comp_hasFDerivAt p h0
  exact (hv.add h1).add h2

private theorem lyapDF'_field {p : Fin 3 → ℝ} (hp : 0 < p 0) :
    P.lyapDF' p (P.field p) = -(P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0 +
      P.β₁ * p 1 * (P.x₀ - P.threshold₁) + P.β₂ * p 2 * (P.x₀ - P.threshold₂) := by
  simp only [lyapDF', _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, field_apply_zero, field_apply_one,
    field_apply_two, x₀, threshold₁, threshold₂]
  have := P.lam_add_ω_pos
  have := P.β₁_pos
  have := P.β₂_pos
  field_simp
  ring

private theorem lyapDF'_field_nonpos (h₁ : P.x₀ ≤ P.threshold₁) (h₂ : P.x₀ ≤ P.threshold₂)
    {p : Fin 3 → ℝ} (hp : p ∈ simplex) : P.lyapDF' p (P.field p) ≤ 0 := by
  obtain ⟨hx, hy, hz, -⟩ := mem_simplex.1 hp
  rw [P.lyapDF'_field hx]
  have := P.lam_add_ω_pos
  have t1 : -(P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (p 0 - P.x₀)]) hx.le
  have t2 : P.β₁ * p 1 * (P.x₀ - P.threshold₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.β₁_pos.le hy) (by linarith)
  have t3 : P.β₂ * p 2 * (P.x₀ - P.threshold₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.β₂_pos.le hz) (by linarith)
  linarith

private theorem eq_x₀_of_lyapDF'_eq_zero (h₁ : P.x₀ ≤ P.threshold₁) (h₂ : P.x₀ ≤ P.threshold₂)
    {p : Fin 3 → ℝ} (hp : p ∈ simplex) (h : P.lyapDF' p (P.field p) = 0) : p 0 = P.x₀ := by
  obtain ⟨hx, hy, hz, -⟩ := mem_simplex.1 hp
  rw [P.lyapDF'_field hx] at h
  have hl := P.lam_add_ω_pos
  have t2 : P.β₁ * p 1 * (P.x₀ - P.threshold₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.β₁_pos.le hy) (by linarith)
  have t3 : P.β₂ * p 2 * (P.x₀ - P.threshold₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.β₂_pos.le hz) (by linarith)
  have t1 : 0 ≤ (P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0 :=
    div_nonneg (mul_nonneg hl.le (sq_nonneg _)) hx.le
  have t1' : (P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0 = 0 := by
    have : -(P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0 = -((P.lam + P.ω) * (p 0 - P.x₀) ^ 2 / p 0) := by
      ring
    linarith
  rw [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at t1'
  rcases t1' with (h' | h') | h'
  · exact absurd h' hl.ne'
  · linarith
  · exact absurd h' hx.ne'

private theorem diseaseFree_apply : P.diseaseFree 0 = P.x₀ ∧ P.diseaseFree 1 = 0 ∧
    P.diseaseFree 2 = 0 := by
  simp [diseaseFree, x₀]

private theorem lyapDF_diseaseFree : P.lyapDF P.diseaseFree = 0 := by
  obtain ⟨h0, h1, h2⟩ := P.diseaseFree_apply
  have hv : volterra P.x₀ P.x₀ = 0 := (volterra_eq_zero_iff P.x₀_pos P.x₀_pos).2 rfl
  simp only [lyapDF, h0, h1, h2, hv]
  ring

private theorem diseaseFree_mem : P.diseaseFree ∈ simplex := by
  obtain ⟨h0, h1, h2⟩ := P.diseaseFree_apply
  rw [mem_simplex, h0, h1, h2]
  have := P.x₀_le_one
  exact ⟨P.x₀_pos, le_rfl, le_rfl, by unfold x₀; linarith⟩

private theorem field_diseaseFree : P.field P.diseaseFree = 0 := by
  obtain ⟨h0, h1, h2⟩ := P.diseaseFree_apply
  have := P.lam_add_ω_mul_x₀
  funext i
  fin_cases i
  · change P.field P.diseaseFree 0 = 0
    rw [field_apply_zero, h0, h1, h2]
    unfold x₀
    linarith
  · change P.field P.diseaseFree 1 = 0
    rw [field_apply_one, h1, zero_mul]
  · change P.field P.diseaseFree 2 = 0
    rw [field_apply_two, h2, zero_mul]

-- Small values of the Lyapunov function force states close to the disease-free equilibrium.
private theorem dist_diseaseFree_lt {ε : ℝ} (hε : 0 < ε) {p : Fin 3 → ℝ} (hp : p ∈ simplex)
    (hV : P.lyapDF p < min ε (ε ^ 2 / 2)) : dist p P.diseaseFree < ε := by
  obtain ⟨hx, hy, hz, hsum⟩ := mem_simplex.1 hp
  obtain ⟨h0, h1, h2⟩ := P.diseaseFree_apply
  have hv := volterra_nonneg (a := P.x₀) P.x₀_pos hx
  have hsq := sq_le_volterra (a := P.x₀) (M := 1) P.x₀_pos hx P.x₀_le_one (by linarith)
  have hV1 : P.lyapDF p < ε := hV.trans_le (min_le_left _ _)
  have hV2 : P.lyapDF p < ε ^ 2 / 2 := hV.trans_le (min_le_right _ _)
  unfold lyapDF at hV1 hV2
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · change dist (p 0) (P.diseaseFree 0) < ε
    rw [h0, Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  · change dist (p 1) (P.diseaseFree 1) < ε
    rw [h1, Real.dist_eq, sub_zero, abs_of_nonneg hy]
    linarith
  · change dist (p 2) (P.diseaseFree 2) < ε
    rw [h2, Real.dist_eq, sub_zero, abs_of_nonneg hz]
    linarith

private theorem lyapDF_le (h₁ : P.x₀ ≤ P.threshold₁) (h₂ : P.x₀ ≤ P.threshold₂)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (hK : ∀ t, 0 ≤ t → γ t ∈ simplex) {t : ℝ} (ht : 0 ≤ t) :
    P.lyapDF (γ t) ≤ P.lyapDF (γ 0) :=
  hγ.lyapunov_le_of_nonpos (V' := P.lyapDF') hK
    (fun _ hp => P.hasFDerivAt_lyapDF (mem_simplex.1 hp).1)
    (fun _ _ _ hp => P.lyapDF'_field_nonpos h₁ h₂ hp) ht

-- A point of a forward-invariant subset of a set where `x = a` has `ẋ = 0`.
private theorem field_zero_of_mem_largest {Z : Set (Fin 3 → ℝ)} {a : ℝ}
    (hZ : ∀ q ∈ Z, q 0 = a) {p : Fin 3 → ℝ}
    (hp : p ∈ largestForwardInvariantSubset P.field Z) : p ∈ Z ∧ P.field p 0 = 0 := by
  rw [largestForwardInvariantSubset, mem_sUnion] at hp
  obtain ⟨A, ⟨hAZ, hA⟩, hpA⟩ := hp
  obtain ⟨φ, hφ, hφ0, hφA⟩ := hA p hpA
  refine ⟨hAZ hpA, ?_⟩
  have hd : HasDerivWithinAt (fun t => φ t 0) (P.field (φ 0) 0) (Ici 0) 0 :=
    hasDerivWithinAt_pi.1 (hφ 0 le_rfl) 0
  have hconst : HasDerivWithinAt (fun t => φ t 0) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) a).congr (fun t ht => hZ _ (hAZ (hφA t ht)))
      (hZ _ (hAZ (hφA 0 le_rfl)))
  have h := UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hd hconst
  rwa [hφ0] at h

private theorem tendsto_diseaseFree (h₁ : P.x₀ ≤ P.threshold₁) (h₂ : P.x₀ ≤ P.threshold₂)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (hK : ∀ t, 0 ≤ t → γ t ∈ simplex) : Tendsto γ atTop (𝓝 P.diseaseFree) := by
  have h0 := hK 0 le_rfl
  have hm := P.lowerBound_pos h0
  have hmr := P.lowerBound_mul_rate (γ 0)
  have hbox : box (P.lowerBound (γ 0)) ⊆ simplex := box_subset_simplex hm
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_box hm.le)
    P.locallyLipschitz_field.locallyLipschitzOn
  refine tendsto_of_lasalle (V := P.lyapDF) (V' := P.lyapDF') (isCompact_box hm.le) hL
    (P.isForwardInvariant_box hm.le hmr) hγ
    (fun t ht => P.mem_box_of_curve hm.le hmr hγ (P.mem_box_lowerBound h0) ht)
    (fun p hp => P.hasFDerivAt_lyapDF (mem_simplex.1 (hbox hp)).1)
    (fun p hp => P.lyapDF'_field_nonpos h₁ h₂ (hbox hp)) fun p hp => ?_
  have hZ : ∀ q ∈ {x | x ∈ box (P.lowerBound (γ 0)) ∧ P.lyapDF' x (P.field x) = 0},
      q 0 = P.x₀ := fun q hq => P.eq_x₀_of_lyapDF'_eq_zero h₁ h₂ (hbox hq.1) hq.2
  obtain ⟨hpZ, hf⟩ := P.field_zero_of_mem_largest hZ hp
  have hp0 : p 0 = P.x₀ := hZ p hpZ
  have hpK : p ∈ box (P.lowerBound (γ 0)) := hpZ.1
  obtain ⟨hx, hy, hz, -⟩ := mem_simplex.1 (hbox hpK)
  rw [field_apply_zero, hp0] at hf
  have hl := P.lam_add_ω_mul_x₀
  have hsum : P.x₀ * (P.β₁ * p 1 + P.β₂ * p 2) = 0 := by
    unfold x₀ at hf ⊢
    linarith
  have hsum' : P.β₁ * p 1 + P.β₂ * p 2 = 0 :=
    (mul_eq_zero.1 hsum).resolve_left P.x₀_pos.ne'
  have hy0 : p 1 = 0 := by nlinarith [mul_nonneg P.β₁_pos.le hy, mul_nonneg P.β₂_pos.le hz,
    P.β₁_pos]
  have hz0 : p 2 = 0 := by nlinarith [mul_nonneg P.β₁_pos.le hy, mul_nonneg P.β₂_pos.le hz,
    P.β₂_pos]
  obtain ⟨d0, d1, d2⟩ := P.diseaseFree_apply
  rw [mem_singleton_iff]
  funext i
  fin_cases i
  · change p 0 = P.diseaseFree 0
    rw [hp0, d0]
  · change p 1 = P.diseaseFree 1
    rw [hy0, d1]
  · change p 2 = P.diseaseFree 2
    rw [hz0, d2]

private theorem globallyStable_diseaseFree (h₁ : P.x₀ ≤ P.threshold₁)
    (h₂ : P.x₀ ≤ P.threshold₂) : GloballyStable P.field simplex simplex P.diseaseFree := by
  refine ⟨fun ε hε => ?_, fun γ hγ hK _ => P.tendsto_diseaseFree h₁ h₂ hγ hK⟩
  have hη : 0 < min ε (ε ^ 2 / 2) := lt_min hε (by positivity)
  have hcont : ContinuousAt P.lyapDF P.diseaseFree :=
    (P.hasFDerivAt_lyapDF (by rw [P.diseaseFree_apply.1]; exact P.x₀_pos)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont _ hη
  refine ⟨δ, hδ, fun γ hγ hK hγ0 t ht => P.dist_diseaseFree_lt hε (hK t ht) ?_⟩
  have h := hball hγ0
  rw [P.lyapDF_diseaseFree, Real.dist_eq, sub_zero] at h
  exact (P.lyapDF_le h₁ h₂ hγ hK ht).trans_lt ((le_abs_self _).trans_lt h)

/-! ### Global stability of the endemic equilibrium of strain 1 -/

-- `y* = F₁(x₁)`, the infected proportion at the endemic equilibrium of strain 1.
private noncomputable def yStar : ℝ :=
  (P.lam * (1 - P.threshold₁) - P.ω * P.threshold₁) / (P.β₁ * P.threshold₁)

private theorem endemic₁_apply : P.endemic₁ 0 = P.threshold₁ ∧ P.endemic₁ 1 = P.yStar ∧
    P.endemic₁ 2 = 0 := by
  simp [endemic₁, yStar]

private theorem β₁_mul_threshold₁_mul_yStar :
    P.β₁ * P.threshold₁ * P.yStar = P.lam * (1 - P.threshold₁) - P.ω * P.threshold₁ := by
  have := mul_pos P.β₁_pos P.threshold₁_pos
  unfold yStar
  field_simp
  exact mul_div_cancel_left₀ _ this.ne'

private theorem yStar_pos (h : P.threshold₁ < P.x₀) : 0 < P.yStar := by
  have hl := P.lam_add_ω_pos
  have h' : P.threshold₁ * (P.lam + P.ω) < P.lam := by
    have := (lt_div_iff₀ hl).1 h
    linarith
  exact div_pos (by linarith) (mul_pos P.β₁_pos P.threshold₁_pos)

private theorem threshold₁_add_yStar_le (h : P.threshold₁ < P.x₀) :
    P.threshold₁ + P.yStar ≤ 1 := by
  have hx1 : P.threshold₁ < 1 := h.trans_le P.x₀_le_one
  have hb := mul_pos P.β₁_pos P.threshold₁_pos
  have hk := P.β₁_mul_threshold₁
  have hy : P.yStar ≤ 1 - P.threshold₁ := by
    unfold yStar
    rw [div_le_iff₀ hb]
    nlinarith [P.γ₁_nonneg, P.ω_nonneg, P.threshold₁_pos]
  linarith

private theorem endemic₁_mem (h : P.threshold₁ < P.x₀) : P.endemic₁ ∈ simplex := by
  obtain ⟨h0, h1, h2⟩ := P.endemic₁_apply
  rw [mem_simplex, h0, h1, h2]
  have := P.threshold₁_add_yStar_le h
  exact ⟨P.threshold₁_pos, (P.yStar_pos h).le, le_rfl, by linarith⟩

private theorem field_endemic₁ : P.field P.endemic₁ = 0 := by
  obtain ⟨h0, h1, h2⟩ := P.endemic₁_apply
  have hy := P.β₁_mul_threshold₁_mul_yStar
  have hk := P.β₁_mul_threshold₁
  funext i
  fin_cases i
  · change P.field P.endemic₁ 0 = 0
    rw [field_apply_zero, h0, h1, h2]
    linarith
  · change P.field P.endemic₁ 1 = 0
    rw [field_apply_one, h0, h1]
    rw [show P.β₁ * P.threshold₁ - P.γ₁ - P.lam = 0 by linarith, mul_zero]
  · change P.field P.endemic₁ 2 = 0
    rw [field_apply_two, h2, zero_mul]

-- The Lyapunov function `x₂ (x - x₁ - x₁ log (x/x₁) + y - y* - y* log (y/y*)) + x₁ z`.
private noncomputable def lyapE (p : Fin 3 → ℝ) : ℝ :=
  P.threshold₂ * (volterra P.threshold₁ (p 0) + volterra P.yStar (p 1)) + P.threshold₁ * p 2

-- Its derivative at `p`.
private noncomputable def lyapE' (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (P.threshold₂ * (1 - P.threshold₁ / p 0)) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    (P.threshold₂ * (1 - P.yStar / p 1)) • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    P.threshold₁ • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)

private theorem hasFDerivAt_lyapE (hy : 0 < P.yStar) {p : Fin 3 → ℝ} (hp0 : 0 < p 0)
    (hp1 : 0 < p 1) : HasFDerivAt P.lyapE (P.lyapE' p) p := by
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0)
      (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1)
      (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2)
      (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) p := hasFDerivAt_apply 2 p
  have hv0 := (hasDerivAt_volterra P.threshold₁_pos.ne' hp0.ne').comp_hasFDerivAt p h0
  have hv1 := (hasDerivAt_volterra hy.ne' hp1.ne').comp_hasFDerivAt p h1
  have h := ((hv0.add hv1).const_mul P.threshold₂).add (h2.const_mul P.threshold₁)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [lyapE', _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  ring

private theorem lyapE'_field {p : Fin 3 → ℝ} (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    P.lyapE' p (P.field p) = -P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 /
      (p 0 * P.threshold₁) - P.β₂ * p 0 * p 2 * (P.threshold₂ - P.threshold₁) := by
  simp only [lyapE', _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, field_apply_zero, field_apply_one, field_apply_two, yStar, threshold₁,
    threshold₂]
  have := P.β₁_pos
  have := P.β₂_pos
  have := add_pos_of_nonneg_of_pos P.γ₁_nonneg P.lam_pos
  field_simp
  ring

private theorem lyapE'_field_nonpos (h : P.threshold₁ < P.threshold₂) {p : Fin 3 → ℝ}
    (hp : p ∈ simplex) (hp1 : 0 < p 1) : P.lyapE' p (P.field p) ≤ 0 := by
  obtain ⟨hx, -, hz, -⟩ := mem_simplex.1 hp
  rw [P.lyapE'_field hx hp1]
  have t1 : 0 ≤ P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁) :=
    div_nonneg (mul_nonneg (mul_nonneg P.lam_pos.le P.threshold₂_pos.le) (sq_nonneg _))
      (mul_pos hx P.threshold₁_pos).le
  have t2 : 0 ≤ P.β₂ * p 0 * p 2 * (P.threshold₂ - P.threshold₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg P.β₂_pos.le hx.le) hz) (by linarith)
  have e : -P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁) =
      -(P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁)) := by ring
  rw [e]
  linarith

private theorem eq_of_lyapE'_eq_zero (h : P.threshold₁ < P.threshold₂) {p : Fin 3 → ℝ}
    (hp : p ∈ simplex) (hp1 : 0 < p 1) (hW : P.lyapE' p (P.field p) = 0) :
    p 0 = P.threshold₁ ∧ p 2 = 0 := by
  obtain ⟨hx, -, hz, -⟩ := mem_simplex.1 hp
  rw [P.lyapE'_field hx hp1] at hW
  have hx₁ := P.threshold₁_pos
  have t1 : 0 ≤ P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁) :=
    div_nonneg (mul_nonneg (mul_nonneg P.lam_pos.le P.threshold₂_pos.le) (sq_nonneg _))
      (mul_pos hx hx₁).le
  have t2 : 0 ≤ P.β₂ * p 0 * p 2 * (P.threshold₂ - P.threshold₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg P.β₂_pos.le hx.le) hz) (by linarith)
  have e : -P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁) =
      -(P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁)) := by ring
  rw [e] at hW
  have z1 : P.lam * P.threshold₂ * (p 0 - P.threshold₁) ^ 2 / (p 0 * P.threshold₁) = 0 := by
    linarith
  have z2 : P.β₂ * p 0 * p 2 * (P.threshold₂ - P.threshold₁) = 0 := by linarith
  rw [div_eq_zero_iff] at z1
  rcases z1 with z1 | z1
  · rcases mul_eq_zero.1 z1 with z1 | z1
    · exact absurd z1 (mul_pos P.lam_pos P.threshold₂_pos).ne'
    · refine ⟨by nlinarith [pow_eq_zero_iff (n := 2) (a := p 0 - P.threshold₁) two_ne_zero], ?_⟩
      rcases mul_eq_zero.1 z2 with z2 | z2
      · rcases mul_eq_zero.1 z2 with z2 | z2
        · exact absurd z2 (mul_pos P.β₂_pos hx).ne'
        · exact z2
      · exact absurd z2 (by linarith)
  · exact absurd z1 (mul_pos hx hx₁).ne'

private theorem lyapE_endemic₁ (h : P.threshold₁ < P.x₀) : P.lyapE P.endemic₁ = 0 := by
  obtain ⟨h0, h1, h2⟩ := P.endemic₁_apply
  simp only [lyapE, h0, h1, h2, (volterra_eq_zero_iff P.threshold₁_pos P.threshold₁_pos).2 rfl,
    (volterra_eq_zero_iff (P.yStar_pos h) (P.yStar_pos h)).2 rfl]
  ring

-- Small values of the Lyapunov function force states close to the endemic equilibrium.
private theorem dist_endemic₁_lt (h : P.threshold₁ < P.x₀) {ε : ℝ} (hε : 0 < ε)
    {p : Fin 3 → ℝ} (hp : p ∈ simplex) (hp1 : 0 < p 1)
    (hW : P.lyapE p < min (P.threshold₁ * ε) (P.threshold₂ * (ε ^ 2 / 2))) :
    dist p P.endemic₁ < ε := by
  obtain ⟨hx, hy, hz, hsum⟩ := mem_simplex.1 hp
  obtain ⟨e0, e1, e2⟩ := P.endemic₁_apply
  have hx₁ := P.threshold₁_pos
  have hx₂ := P.threshold₂_pos
  have hys := P.yStar_pos h
  have hxy := P.threshold₁_add_yStar_le h
  have hv0 := volterra_nonneg hx₁ hx
  have hv1 := volterra_nonneg hys hp1
  have hsq0 := sq_le_volterra (M := 1) hx₁ hx (by linarith) (by linarith)
  have hsq1 := sq_le_volterra (M := 1) hys hp1 (by linarith) (by linarith)
  have hW1 : P.lyapE p < P.threshold₁ * ε := hW.trans_le (min_le_left _ _)
  have hW2 : P.lyapE p < P.threshold₂ * (ε ^ 2 / 2) := hW.trans_le (min_le_right _ _)
  unfold lyapE at hW1 hW2
  have b0 : volterra P.threshold₁ (p 0) < ε ^ 2 / 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hx₂.le, mul_nonneg hx₂.le hv1, mul_nonneg hx₁.le hz]
  have b1 : volterra P.yStar (p 1) < ε ^ 2 / 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hx₂.le, mul_nonneg hx₂.le hv0, mul_nonneg hx₁.le hz]
  rw [dist_pi_lt_iff hε]
  intro i
  fin_cases i
  · change dist (p 0) (P.endemic₁ 0) < ε
    rw [e0, Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  · change dist (p 1) (P.endemic₁ 1) < ε
    rw [e1, Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  · change dist (p 2) (P.endemic₁ 2) < ε
    rw [e2, Real.dist_eq, sub_zero, abs_of_nonneg hz]
    have : P.threshold₁ * p 2 < P.threshold₁ * ε := by
      nlinarith [mul_nonneg hx₂.le (add_nonneg hv0 hv1)]
    exact lt_of_mul_lt_mul_left this hx₁.le

private theorem lyapE_le (h : P.threshold₁ < P.threshold₂) (h₀ : P.threshold₁ < P.x₀)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (hK : ∀ t, 0 ≤ t → γ t ∈ simplex) (hpos : ∀ t, 0 ≤ t → 0 < γ t 1) {t : ℝ} (ht : 0 ≤ t) :
    P.lyapE (γ t) ≤ P.lyapE (γ 0) :=
  hγ.lyapunov_le_of_nonpos (s := {p | p ∈ simplex ∧ 0 < p 1}) (V' := P.lyapE')
    (fun s hs => ⟨hK s hs, hpos s hs⟩)
    (fun _ hp => P.hasFDerivAt_lyapE (P.yStar_pos h₀) (mem_simplex.1 hp.1).1 hp.2)
    (fun _ _ _ hp => P.lyapE'_field_nonpos h hp.1 hp.2) ht

-- A lower bound on `y` on a sublevel set of the Lyapunov function.
private theorem le_coord_one (h : P.threshold₁ < P.x₀) {c : ℝ} {p : Fin 3 → ℝ}
    (hp : p ∈ simplex) (hp1 : 0 < p 1) (hW : P.lyapE p ≤ c) :
    P.yStar * Real.exp (-(c / P.threshold₂ + P.yStar) / P.yStar) ≤ p 1 := by
  obtain ⟨hx, -, hz, -⟩ := mem_simplex.1 hp
  have hx₁ := P.threshold₁_pos
  have hx₂ := P.threshold₂_pos
  have hv0 := volterra_nonneg hx₁ hx
  refine le_of_volterra_le (P.yStar_pos h) hp1 ?_
  rw [le_div_iff₀ hx₂]
  unfold lyapE at hW
  nlinarith [mul_nonneg hx₂.le hv0, mul_nonneg hx₁.le hz]

private theorem tendsto_endemic₁ (h₁ : P.threshold₁ < P.threshold₂) (h₀ : P.threshold₁ < P.x₀)
    {γ : ℝ → Fin 3 → ℝ} (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0))
    (hK : ∀ t, 0 ≤ t → γ t ∈ simplex) (hy0 : 0 < γ 0 1) :
    Tendsto γ atTop (𝓝 P.endemic₁) := by
  have h0 := hK 0 le_rfl
  have hm := P.lowerBound_pos h0
  have hmr := P.lowerBound_mul_rate (γ 0)
  have hbox : box (P.lowerBound (γ 0)) ⊆ simplex := box_subset_simplex hm
  set c := P.lyapE (γ 0)
  set e := P.yStar * Real.exp (-(c / P.threshold₂ + P.yStar) / P.yStar)
  have he : 0 < e := mul_pos (P.yStar_pos h₀) (Real.exp_pos _)
  set S := box (P.lowerBound (γ 0)) ∩ {q : Fin 3 → ℝ | e ≤ q 1}
  set K := S ∩ P.lyapE ⁻¹' Iic c
  have hS : IsClosed S :=
    (isClosed_polyhedron _ _).inter (isClosed_le continuous_const (continuous_apply 1))
  have hSpos : ∀ q ∈ S, 0 < q 0 ∧ 0 < q 1 := fun q hq =>
    ⟨(mem_simplex.1 (hbox hq.1)).1, he.trans_le hq.2⟩
  have hWcont : ContinuousOn P.lyapE S := fun q hq =>
    (P.hasFDerivAt_lyapE (P.yStar_pos h₀) (hSpos q hq).1
      (hSpos q hq).2).continuousAt.continuousWithinAt
  have hKc : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (hWcont.preimage_isClosed_of_isClosed hS isClosed_Iic)
      ((box_bounded hm.le).subset fun q hq => hq.1.1)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc
    P.locallyLipschitz_field.locallyLipschitzOn
  -- solutions from points of `K` stay in `K`
  have hstay : ∀ φ : ℝ → Fin 3 → ℝ, IsIntegralCurveOn φ (fun _ => P.field) (Ici 0) →
      φ 0 ∈ K → (∀ t, 0 ≤ t → φ t ∈ box (P.lowerBound (γ 0))) → ∀ t, 0 ≤ t → φ t ∈ K := by
    intro φ hφ hφ0 hφbox t ht
    have hφK : ∀ s, 0 ≤ s → φ s ∈ simplex := fun s hs => hbox (hφbox s hs)
    have hφpos : ∀ s, 0 ≤ s → 0 < φ s 1 := fun s hs =>
      MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
        (d := fun s => φ s 1) (g := fun s => P.β₁ * φ s 0 - P.γ₁ - P.lam)
        (((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hφ.continuousOn)).sub
          continuousOn_const).sub continuousOn_const)
        (fun s hs => (hasDerivWithinAt_pi.1 (hφ s hs) 1).congr_deriv
          (by simp only [field_apply_one]; ring)) (hSpos _ hφ0.1).2 hs
    have hW : P.lyapE (φ t) ≤ c := (P.lyapE_le h₁ h₀ hφ hφK hφpos ht).trans hφ0.2
    exact ⟨⟨hφbox t ht, P.le_coord_one h₀ (hφK t ht) (hφpos t ht) hW⟩, hW⟩
  have hinv : IsForwardInvariant P.field K := by
    intro q hq
    obtain ⟨φ, hφ, hφ0, hφbox⟩ := P.isForwardInvariant_box hm.le hmr q hq.1.1
    exact ⟨φ, hφ, hφ0, hstay φ hφ (hφ0 ▸ hq) hφbox⟩
  have hγ0K : γ 0 ∈ K :=
    ⟨⟨P.mem_box_lowerBound h0, P.le_coord_one h₀ h0 hy0 le_rfl⟩, le_refl c⟩
  refine tendsto_of_lasalle (V := P.lyapE) (V' := P.lyapE') hKc hL hinv hγ
    (hstay γ hγ hγ0K fun t ht => P.mem_box_of_curve hm.le hmr hγ (P.mem_box_lowerBound h0) ht)
    (fun q hq => P.hasFDerivAt_lyapE (P.yStar_pos h₀) (hSpos q hq.1).1 (hSpos q hq.1).2)
    (fun q hq => P.lyapE'_field_nonpos h₁ (hbox hq.1.1) (hSpos q hq.1).2) fun p hp => ?_
  have hZ : ∀ q ∈ {x | x ∈ K ∧ P.lyapE' x (P.field x) = 0}, q 0 = P.threshold₁ :=
    fun q hq => (P.eq_of_lyapE'_eq_zero h₁ (hbox hq.1.1.1) (hSpos q hq.1.1).2 hq.2).1
  obtain ⟨hpZ, hf⟩ := P.field_zero_of_mem_largest hZ hp
  obtain ⟨hp0, hp2⟩ := P.eq_of_lyapE'_eq_zero h₁ (hbox hpZ.1.1.1) (hSpos p hpZ.1.1).2 hpZ.2
  have hy := P.β₁_mul_threshold₁_mul_yStar
  rw [field_apply_zero, hp0, hp2] at hf
  have hb := mul_pos P.β₁_pos P.threshold₁_pos
  have hp1 : p 1 = P.yStar := by
    have : P.β₁ * P.threshold₁ * p 1 = P.β₁ * P.threshold₁ * P.yStar := by linarith
    exact mul_left_cancel₀ hb.ne' this
  obtain ⟨e0, e1, e2⟩ := P.endemic₁_apply
  rw [mem_singleton_iff]
  funext i
  fin_cases i
  · change p 0 = P.endemic₁ 0
    rw [hp0, e0]
  · change p 1 = P.endemic₁ 1
    rw [hp1, e1]
  · change p 2 = P.endemic₁ 2
    rw [hp2, e2]

private theorem globallyStable_endemic₁ (h₁ : P.threshold₁ < P.threshold₂)
    (h₀ : P.threshold₁ < P.x₀) :
    GloballyStable P.field simplex {p | p ∈ simplex ∧ 0 < p 1} P.endemic₁ := by
  refine ⟨fun ε hε => ?_, fun γ hγ hK h0 => P.tendsto_endemic₁ h₁ h₀ hγ hK h0.2⟩
  obtain ⟨e0, e1, e2⟩ := P.endemic₁_apply
  have hys := P.yStar_pos h₀
  have hη : 0 < min (P.threshold₁ * ε) (P.threshold₂ * (ε ^ 2 / 2)) :=
    lt_min (mul_pos P.threshold₁_pos hε) (mul_pos P.threshold₂_pos (by positivity))
  have hcont : ContinuousAt P.lyapE P.endemic₁ :=
    (P.hasFDerivAt_lyapE hys (by rw [e0]; exact P.threshold₁_pos)
      (by rw [e1]; exact hys)).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont _ hη
  refine ⟨min δ (P.yStar / 2), lt_min hδ (by linarith), fun γ hγ hK hγ0 t ht => ?_⟩
  have hy0 : 0 < γ 0 1 := by
    have h1 := (dist_le_pi_dist (γ 0) P.endemic₁ 1).trans_lt (hγ0.trans_le (min_le_right _ _))
    rw [e1, Real.dist_eq, abs_lt] at h1
    linarith
  have hpos : ∀ s, 0 ≤ s → 0 < γ s 1 := fun s hs =>
    MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
      (d := fun s => γ s 1) (g := fun s => P.β₁ * γ s 0 - P.γ₁ - P.lam)
      (((continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hγ.continuousOn)).sub
        continuousOn_const).sub continuousOn_const)
      (fun s hs => (hasDerivWithinAt_pi.1 (hγ s hs) 1).congr_deriv
        (by simp only [field_apply_one]; ring)) hy0 hs
  refine P.dist_endemic₁_lt h₀ hε (hK t ht) (hpos t ht) ?_
  have h := hball (hγ0.trans_le (min_le_left _ _))
  rw [P.lyapE_endemic₁ h₀, Real.dist_eq, sub_zero] at h
  exact (P.lyapE_le h₁ h₀ hγ hK hpos ht).trans_lt ((le_abs_self _).trans_lt h)

/-! ### Exchanging the strains -/

-- The parameters with the two strains exchanged.
private def swap : Params :=
  ⟨P.lam, P.ω, P.β₂, P.β₁, P.γ₂, P.γ₁, P.lam_pos, P.ω_nonneg, P.β₂_pos, P.β₁_pos, P.γ₂_nonneg,
    P.γ₁_nonneg⟩

-- Exchanging the infected coordinates.
private def flip (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => p (![0, 2, 1] i)

omit P in
private theorem flip_apply (p : Fin 3 → ℝ) : flip p 0 = p 0 ∧ flip p 1 = p 2 ∧ flip p 2 = p 1 :=
  ⟨rfl, rfl, rfl⟩

omit P in
private theorem flip_flip (p : Fin 3 → ℝ) : flip (flip p) = p := by
  funext i
  fin_cases i <;> rfl

omit P in
private theorem continuous_flip : Continuous flip :=
  continuous_pi fun _ => continuous_apply _

omit P in
private theorem flip_mem_simplex {p : Fin 3 → ℝ} : flip p ∈ simplex ↔ p ∈ simplex := by
  obtain ⟨h0, h1, h2⟩ := flip_apply p
  rw [mem_simplex, mem_simplex, h0, h1, h2]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, c, b, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨a, c, b, by linarith⟩

omit P in
private theorem dist_flip_lt {p q : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    dist (flip p) (flip q) < r ↔ dist p q < r := by
  rw [dist_pi_lt_iff hr, dist_pi_lt_iff hr]
  constructor
  · intro h i
    fin_cases i
    · exact h 0
    · exact h 2
    · exact h 1
  · intro h i
    fin_cases i
    · exact h 0
    · exact h 2
    · exact h 1

private theorem swap_field (p : Fin 3 → ℝ) : P.swap.field (flip p) = flip (P.field p) := by
  funext i
  fin_cases i
  · change P.swap.field (flip p) 0 = P.field p 0
    rw [field_apply_zero, field_apply_zero]
    simp only [swap, flip]
    simp
    ring
  · change P.swap.field (flip p) 1 = P.field p 2
    rw [field_apply_one, field_apply_two]
    simp only [swap, flip]
    simp
  · change P.swap.field (flip p) 2 = P.field p 1
    rw [field_apply_two, field_apply_one]
    simp only [swap, flip]
    simp

private theorem isIntegralCurveOn_flip {γ : ℝ → Fin 3 → ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ => P.field) (Ici 0)) :
    IsIntegralCurveOn (fun t => flip (γ t)) (fun _ => P.swap.field) (Ici 0) := by
  intro t ht
  change HasDerivWithinAt (fun t => flip (γ t)) (P.swap.field (flip (γ t))) (Ici 0) t
  rw [P.swap_field]
  refine hasDerivWithinAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivWithinAt_pi.1 (hγ t ht) 0
  · exact hasDerivWithinAt_pi.1 (hγ t ht) 2
  · exact hasDerivWithinAt_pi.1 (hγ t ht) 1

private theorem swap_threshold₁ : P.swap.threshold₁ = P.threshold₂ := by
  simp only [threshold₁, threshold₂, swap]

private theorem swap_threshold₂ : P.swap.threshold₂ = P.threshold₁ := by
  simp only [threshold₁, threshold₂, swap]

private theorem swap_x₀ : P.swap.x₀ = P.x₀ := by
  simp only [x₀, swap]

private theorem swap_endemic₁ : P.swap.endemic₁ = flip P.endemic₂ := by
  funext i
  fin_cases i
  · change P.swap.endemic₁ 0 = P.endemic₂ 0
    simp [endemic₁, endemic₂, swap_threshold₁]
  · change P.swap.endemic₁ 1 = P.endemic₂ 2
    simp only [endemic₁, endemic₂, swap_threshold₁]
    simp [swap]
  · change P.swap.endemic₁ 2 = P.endemic₂ 1
    simp [endemic₁, endemic₂]

private theorem globallyStable_of_swap {e : Fin 3 → ℝ} {A A' : Set (Fin 3 → ℝ)}
    (hA : ∀ p ∈ A, flip p ∈ A') (h : GloballyStable P.swap.field simplex A' (flip e)) :
    GloballyStable P.field simplex A e := by
  refine ⟨fun ε hε => ?_, fun γ hγ hK h0 => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := h.1 ε hε
    refine ⟨δ, hδ, fun γ hγ hK h0 t ht => ?_⟩
    have := hball _ (P.isIntegralCurveOn_flip hγ) (fun s hs => flip_mem_simplex.2 (hK s hs))
      ((dist_flip_lt hδ).2 h0) t ht
    exact (dist_flip_lt hε).1 this
  · have h' := h.2 _ (P.isIntegralCurveOn_flip hγ) (fun s hs => flip_mem_simplex.2 (hK s hs))
      (hA _ h0)
    have h'' := (continuous_flip.tendsto (flip e)).comp h'
    rw [flip_flip] at h''
    convert h'' using 1
    funext t
    exact (flip_flip (γ t)).symm

private theorem endemic₂_facts (h₁ : P.threshold₂ < P.threshold₁) (h₀ : P.threshold₂ < P.x₀) :
    P.endemic₂ ∈ simplex ∧ 0 < P.endemic₂ 2 ∧ P.field P.endemic₂ = 0 ∧
      GloballyStable P.field simplex {p | p ∈ simplex ∧ 0 < p 2} P.endemic₂ := by
  have h₀' : P.swap.threshold₁ < P.swap.x₀ := by rwa [swap_threshold₁, swap_x₀]
  have h₁' : P.swap.threshold₁ < P.swap.threshold₂ := by rwa [swap_threshold₁, swap_threshold₂]
  have hmem := P.swap.endemic₁_mem h₀'
  have hpos := P.swap.yStar_pos h₀'
  have hfield := P.swap.field_endemic₁
  have hgs := P.swap.globallyStable_endemic₁ h₁' h₀'
  rw [swap_endemic₁] at hmem hfield hgs
  have e1 := P.swap.endemic₁_apply.2.1
  rw [swap_endemic₁, (flip_apply _).2.1] at e1
  refine ⟨flip_mem_simplex.1 hmem, e1 ▸ hpos, ?_, P.globallyStable_of_swap
    (A' := {p | p ∈ simplex ∧ 0 < p 1}) (fun p hp =>
      ⟨flip_mem_simplex.2 hp.1, by rw [(flip_apply p).2.1]; exact hp.2⟩) hgs⟩
  rw [P.swap_field] at hfield
  have := congrArg flip hfield
  rw [flip_flip] at this
  rw [this]
  funext i
  fin_cases i <;> rfl

end Params

/-- **The density formulation.** For a birth rate $\lambda > 0$, a per-capita death rate $\mu$, a
vaccination rate $\omega \ge 0$, contact rates $\beta_1, \beta_2 > 0$ and removal rates
$\gamma_1, \gamma_2 \ge 0$, let a population grow exponentially, $N(t) = N_0 e^{(\lambda - \mu) t}$
with $N_0 > 0$, with no disease mortality, and let the numbers $S$, $I_1$, $I_2$ of susceptible
individuals and of individuals infected by strains 1 and 2 satisfy

$$\dot S = \lambda N - \beta_1 S \frac{I_1}{N} - \beta_2 S \frac{I_2}{N} - (\omega + \mu) S,
\qquad \dot I_i = \beta_i S \frac{I_i}{N} - (\gamma_i + \mu) I_i \quad (i = 1, 2).$$

Then the proportions $x = S/N$, $y = I_1/N$ and $z = I_2/N$ solve the density-scaled model, in
which the death rate $\mu$ does not appear.

Source: derived here from the repository page [Competitive exclusion of strains in the
density-scaled two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Sections 2–4: model and density
formulation)][lindstrom2021stochastic] (not read; unverified). -/
theorem Params.hasDerivAt_proportions (P : Params) {μ N₀ : ℝ} (hN₀ : 0 < N₀) {N S I₁ I₂ : ℝ → ℝ}
    (hN : ∀ t, N t = N₀ * Real.exp ((P.lam - μ) * t))
    (hS : ∀ t, HasDerivAt S (P.lam * N t - P.β₁ * S t * (I₁ t / N t) -
      P.β₂ * S t * (I₂ t / N t) - (P.ω + μ) * S t) t)
    (hI₁ : ∀ t, HasDerivAt I₁ (P.β₁ * S t * (I₁ t / N t) - (P.γ₁ + μ) * I₁ t) t)
    (hI₂ : ∀ t, HasDerivAt I₂ (P.β₂ * S t * (I₂ t / N t) - (P.γ₂ + μ) * I₂ t) t) (t : ℝ) :
    HasDerivAt (fun s => ![S s / N s, I₁ s / N s, I₂ s / N s])
      (P.field ![S t / N t, I₁ t / N t, I₂ t / N t]) t := by
  have hNpos : ∀ s, 0 < N s := fun s => by rw [hN]; positivity
  have hNd : HasDerivAt N ((P.lam - μ) * N t) t := by
    have h := (((hasDerivAt_id' t).const_mul (P.lam - μ)).exp).const_mul N₀
    have hfun : N = fun s => N₀ * Real.exp ((P.lam - μ) * s) := funext hN
    rw [hfun]
    convert h using 1
    beta_reduce
    ring
  have hne := (hNpos t).ne'
  have v0 : ![S t / N t, I₁ t / N t, I₂ t / N t] 0 = S t / N t := rfl
  have v1 : ![S t / N t, I₁ t / N t, I₂ t / N t] 1 = I₁ t / N t := rfl
  have v2 : ![S t / N t, I₁ t / N t, I₂ t / N t] 2 = I₂ t / N t := rfl
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine ((hS t).div hNd hne).congr_deriv ?_
    change _ = P.field ![S t / N t, I₁ t / N t, I₂ t / N t] 0
    rw [Params.field_apply_zero]
    rw [v0, v1, v2]
    field_simp
    ring
  · refine ((hI₁ t).div hNd hne).congr_deriv ?_
    change _ = P.field ![S t / N t, I₁ t / N t, I₂ t / N t] 1
    rw [Params.field_apply_one]
    rw [v0, v1]
    field_simp
    ring
  · refine ((hI₂ t).div hNd hne).congr_deriv ?_
    change _ = P.field ![S t / N t, I₁ t / N t, I₂ t / N t] 2
    rw [Params.field_apply_two]
    rw [v0, v2]
    field_simp
    ring

/-- **Competitive exclusion and global stability in the density-scaled two-strain SIR model.**
For a birth rate $\lambda > 0$, a vaccination rate $\omega \ge 0$, contact rates
$\beta_1, \beta_2 > 0$ and removal rates $\gamma_1, \gamma_2 \ge 0$, let the proportions $x$ of
susceptible individuals and $y$, $z$ of individuals infected by strains 1 and 2 follow
$\dot x = \lambda(1 - x) - \omega x - \beta_1 x y - \beta_2 x z$,
$\dot y = y(\beta_1 x - \gamma_1 - \lambda)$ and $\dot z = z(\beta_2 x - \gamma_2 - \lambda)$, and
write $x_i = (\gamma_i + \lambda)/\beta_i$ for the susceptible thresholds and
$F_i(x) = \frac{\lambda(1 - x) - \omega x}{\beta_i x}$.

1. The simplex $x + y + z \le 1$, $x > 0$, $y, z \ge 0$ is forward invariant: every state of it
   starts a solution on $[0, \infty)$ that stays in it, and every solution on $[0, \infty)$ that
   starts in it stays in it.
2. (Competitive exclusion.) If $\gamma_2 > \gamma_1$ and $\beta_2 - \beta_1 < \gamma_2 - \gamma_1$,
   then $z(t) \to 0$ for every solution starting in the simplex with $y(0) > 0$.
3. The disease-free state $(\lambda/(\lambda + \omega), 0, 0)$ is an equilibrium in the simplex,
   and it is globally asymptotically stable if $x_1, x_2 \ge \lambda/(\lambda + \omega)$.
4. If $x_1 < \min\{x_2, \lambda/(\lambda + \omega)\}$, the endemic equilibrium
   $(x_1, F_1(x_1), 0)$ lies in the simplex with $F_1(x_1) > 0$, and it is globally asymptotically
   stable in the positive octant and in the positive $xy$-plane, that is for the states of the
   simplex with $y > 0$.
5. Symmetrically, if $x_2 < \min\{x_1, \lambda/(\lambda + \omega)\}$, the endemic equilibrium
   $(x_2, 0, F_2(x_2))$ lies in the simplex with $F_2(x_2) > 0$, and it is globally
   asymptotically stable for the states of the simplex with $z > 0$.

A solution on $[0, \infty)$ has its derivative at time $0$ taken within $[0, \infty)$. Global
asymptotic stability is read as global stability within the simplex: Lyapunov stability for the
solutions on $[0, \infty)$ that stay in the simplex, and attraction of every such solution that
starts in the stated set of states. These readings are introduced here.

Source: derived here from the repository page [Competitive exclusion of strains in the
density-scaled two-strain SIR model](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/multi-strain-models/strain-competition-in-growing-sir-populations/competitive-exclusion-of-strains-in-the-density-scaled-two-strain-sir-model.md),
which credits [Torsten Lindström, *On the stochastic engine of transmittable diseases in
exponentially growing populations* (Sections 2–4: model and density formulation, Theorem 1
(competitive exclusion), Theorem 2 and Remark 1 (global stability))][lindstrom2021stochastic]
(not read; unverified). -/
theorem Params.dynamics (P : Params) :
    IsForwardInvariant P.field simplex ∧
    (∀ γ : ℝ → Fin 3 → ℝ, IsIntegralCurveOn γ (fun _ => P.field) (Ici 0) → γ 0 ∈ simplex →
      ∀ t, 0 ≤ t → γ t ∈ simplex) ∧
    (P.γ₁ < P.γ₂ → P.β₂ - P.β₁ < P.γ₂ - P.γ₁ →
      ∀ γ : ℝ → Fin 3 → ℝ, IsIntegralCurveOn γ (fun _ => P.field) (Ici 0) → γ 0 ∈ simplex →
        0 < γ 0 1 → Tendsto (fun t => γ t 2) atTop (𝓝 0)) ∧
    P.diseaseFree ∈ simplex ∧ P.field P.diseaseFree = 0 ∧
    (P.lam / (P.lam + P.ω) ≤ P.threshold₁ → P.lam / (P.lam + P.ω) ≤ P.threshold₂ →
      GloballyStable P.field simplex simplex P.diseaseFree) ∧
    (P.threshold₁ < min P.threshold₂ (P.lam / (P.lam + P.ω)) →
      P.endemic₁ ∈ simplex ∧ 0 < P.endemic₁ 1 ∧ P.field P.endemic₁ = 0 ∧
        GloballyStable P.field simplex {p | p ∈ simplex ∧ 0 < p 1} P.endemic₁) ∧
    (P.threshold₂ < min P.threshold₁ (P.lam / (P.lam + P.ω)) →
      P.endemic₂ ∈ simplex ∧ 0 < P.endemic₂ 2 ∧ P.field P.endemic₂ = 0 ∧
        GloballyStable P.field simplex {p | p ∈ simplex ∧ 0 < p 2} P.endemic₂) := by
  refine ⟨P.isForwardInvariant_simplex, fun γ hγ h0 t ht => P.mem_simplex_of_curve hγ h0 ht,
    fun h₁ h₂ γ hγ h0 hy0 => P.tendsto_coord_two_zero h₁ h₂ hγ h0 hy0, P.diseaseFree_mem,
    P.field_diseaseFree, fun h₁ h₂ => P.globallyStable_diseaseFree h₁ h₂, fun h => ?_,
    fun h => P.endemic₂_facts (h.trans_le (min_le_left _ _)) (h.trans_le (min_le_right _ _))⟩
  have h₁ : P.threshold₁ < P.threshold₂ := h.trans_le (min_le_left _ _)
  have h₀ : P.threshold₁ < P.x₀ := h.trans_le (min_le_right _ _)
  refine ⟨P.endemic₁_mem h₀, ?_, P.field_endemic₁, P.globallyStable_endemic₁ h₁ h₀⟩
  rw [P.endemic₁_apply.2.1]
  exact P.yStar_pos h₀

end Domains.Biology.Epidemiology.TwoStrainGrowingSIR
