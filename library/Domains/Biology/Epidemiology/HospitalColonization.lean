/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Chemostat hospital colonization model with infection-control spending

This module proves `chemostat_hospital_colonization` for the colonized fraction $X$ of a
hospital's patients, with discharge rate $\sigma > 0$, colonized fraction $0 \le \kappa < 1$ of
admissions, clearance rate $\gamma \ge 0$ and transmission rate $\beta(c) = a / (1 + b\sqrt{c})$
for constants $a, b > 0$ and a total investment $c \ge 0$ in infection control. A hospital spending
$h \ge 0$ of its own and paying $D$ per colonized patient bears the cost $h + D\bar X(h)$, where
$\bar X$ is the equilibrium colonized fraction.

* For $\kappa > 0$, $\bar X(c)$ is the only equilibrium in $(0, 1)$, and every solution starting
  in $[0, 1]$ converges to it.
* For $\kappa = 0$, the equilibria are $0$ and $1 - 1/\mathcal{R}_0(c)$, where
  $\mathcal{R}_0(c) = \beta(c)/(\sigma + \gamma)$; the derivatives of the rate of change there have
  opposite signs, the two equilibria coincide exactly when $\mathcal{R}_0(c) = 1$, and for
  $\mathcal{R}_0(c) > 1$ every solution starting in $(0, 1]$ converges to $1 - 1/\mathcal{R}_0(c)$.
* $\bar X$ is non-increasing and convex in $c$.
* At an interior minimiser $h > 0$ of the cost where $\bar X$ is differentiable,
  $1 + D\bar X'(h) = 0$.
* For a fixed subsidy $s$ and an optimal total investment $c^\ast \ge s$, the hospital's optimal own
  spending is $c^\ast - s$; a subsidy per uncolonized patient acts as a higher cost $D$ per
  colonized patient; and a matching subsidy does not raise $\bar X$ for the same own spending.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace Domains.Biology.Epidemiology.HospitalColonization

/-- **Transmission rate under infection-control spending.** For a real $a$, a nonnegative $b$ and
a total investment $c \ge 0$ in infection control, the transmission rate is
$\beta(c) = a / (1 + b\sqrt{c})$, whose denominator is at least $1$. The page takes $a, b > 0$.

Source: as defined on the repository page [Chemostat hospital colonization model with
infection-control spending](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/incentive-design-for-epidemic-control/hospital-infection-control-incentives/chemostat-hospital-colonization-model-with-infection-control-spending.md),
which credits [S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, *Incentivizing hospital
infection control* (Model section (Equation \[1\], "Equilibrium analysis and optimization",
"Subsidies") and Fig. 3)][drohan2019incentivizing] (not read; unverified). -/
noncomputable def transmissionRate (a : ℝ) (b c : ℝ≥0) : ℝ := a / (1 + b * Real.sqrt c)

/-- **Rate of change of the colonized fraction.** In a hospital whose patients are discharged at
rate $\sigma$, where a fraction $\kappa$ of admissions is already colonized, colonization clears at
rate $\gamma$ and the transmission rate is $\beta$, the colonized fraction $X$ changes at the rate
$\sigma(\kappa - X) + \beta X (1 - X) - \gamma X$, a polynomial for all real parameters. The
clearance rate, written $\lambda$ on the page, is $\gamma$ here.

Source: as defined on the repository page [Chemostat hospital colonization model with
infection-control spending](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/incentive-design-for-epidemic-control/hospital-infection-control-incentives/chemostat-hospital-colonization-model-with-infection-control-spending.md),
which credits [S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, *Incentivizing hospital
infection control* (Model section (Equation \[1\], "Equilibrium analysis and optimization",
"Subsidies") and Fig. 3)][drohan2019incentivizing] (not read; unverified). -/
def colonizationRate (σ κ γ β X : ℝ) : ℝ := σ * (κ - X) + β * X * (1 - X) - γ * X

/-- **Solution of the colonization equation.** For a discharge rate $\sigma$, a colonized fraction
$\kappa$ of admissions, a clearance rate $\gamma$ and a transmission rate $\beta$, a function $X$
solves $X' = \sigma(\kappa - X) + \beta X (1 - X) - \gamma X$ on $[0, \infty)$: at every $t \ge 0$
its derivative within $[0, \infty)$ is the rate of change at $X(t)$. At $t = 0$ this is the right
derivative.

This notion of solution, with derivatives within $[0, \infty)$, is introduced here.

Source: as defined on the repository page [Chemostat hospital colonization model with
infection-control spending](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/incentive-design-for-epidemic-control/hospital-infection-control-incentives/chemostat-hospital-colonization-model-with-infection-control-spending.md),
which credits [S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, *Incentivizing hospital
infection control* (Model section (Equation \[1\], "Equilibrium analysis and optimization",
"Subsidies") and Fig. 3)][drohan2019incentivizing] (not read; unverified). -/
def IsSolution (σ κ γ β : ℝ) (X : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt X (colonizationRate σ κ γ β (X t)) (Ici 0) t

/-- **Equilibrium colonized fraction.** For a discharge rate $\sigma \ge 0$, a colonized fraction
$\kappa \ge 0$ of admissions, a clearance rate $\gamma \ge 0$ and a transmission rate $\beta > 0$,
the larger root in $X$ of the rate of change $\sigma(\kappa - X) + \beta X (1 - X) - \gamma X$,
$\bar X = \bigl((\beta - \sigma - \gamma) + \sqrt{(\beta - \sigma - \gamma)^2 + 4\beta\sigma\kappa}
\bigr) / (2\beta)$. Its discriminant is nonnegative and its denominator positive.

Source: as defined on the repository page [Chemostat hospital colonization model with
infection-control spending](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/incentive-design-for-epidemic-control/hospital-infection-control-incentives/chemostat-hospital-colonization-model-with-infection-control-spending.md),
which credits [S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, *Incentivizing hospital
infection control* (Model section (Equation \[1\], "Equilibrium analysis and optimization",
"Subsidies") and Fig. 3)][drohan2019incentivizing] (not read; unverified). -/
noncomputable def equilibrium (σ κ γ : ℝ≥0) (β : {x : ℝ // 0 < x}) : ℝ :=
  (((β : ℝ) - σ - γ) + Real.sqrt (((β : ℝ) - σ - γ) ^ 2 + 4 * β * σ * κ)) / (2 * β)

theorem transmissionRate_def (a : ℝ) (b c : ℝ≥0) :
    transmissionRate a b c = a / (1 + b * Real.sqrt c) := by
  simp only [transmissionRate]

theorem transmissionRate_pos {a : ℝ} (ha : 0 < a) (b c : ℝ≥0) : 0 < transmissionRate a b c := by
  rw [transmissionRate_def]
  positivity

theorem colonizationRate_def (σ κ γ β X : ℝ) :
    colonizationRate σ κ γ β X = σ * (κ - X) + β * X * (1 - X) - γ * X := by
  simp only [colonizationRate]

theorem isSolution_iff (σ κ γ β : ℝ) (X : ℝ → ℝ) :
    IsSolution σ κ γ β X ↔
      ∀ t, 0 ≤ t → HasDerivWithinAt X (colonizationRate σ κ γ β (X t)) (Ici 0) t := by
  simp only [IsSolution]

theorem equilibrium_def (σ κ γ : ℝ≥0) (β : {x : ℝ // 0 < x}) :
    equilibrium σ κ γ β =
      (((β : ℝ) - σ - γ) + Real.sqrt (((β : ℝ) - σ - γ) ^ 2 + 4 * β * σ * κ)) / (2 * β) := by
  simp only [equilibrium]

-- The transmission rate and the equilibrium as formulas in real arguments, for the proofs.
private noncomputable def beta (a b c : ℝ) : ℝ := a / (1 + b * Real.sqrt c)

private noncomputable def root (σ κ γ β : ℝ) : ℝ :=
  ((β - σ - γ) + Real.sqrt ((β - σ - γ) ^ 2 + 4 * β * σ * κ)) / (2 * β)

/-! ### The two roots of the rate of change -/

-- The smaller root of the rate of change.
private noncomputable def otherRoot (σ κ γ β : ℝ) : ℝ :=
  ((β - σ - γ) - Real.sqrt ((β - σ - γ) ^ 2 + 4 * β * σ * κ)) / (2 * β)

variable {σ κ γ β : ℝ}

private theorem disc_nonneg (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 ≤ β) :
    0 ≤ (β - σ - γ) ^ 2 + 4 * β * σ * κ := by
  positivity

-- The rate of change factors through its two roots.
private theorem colonizationRate_eq (hβ : 0 < β) (hd : 0 ≤ (β - σ - γ) ^ 2 + 4 * β * σ * κ)
    (X : ℝ) :
    colonizationRate σ κ γ β X = -β * (X - root σ κ γ β) * (X - otherRoot σ κ γ β) := by
  simp only [colonizationRate, root, otherRoot]
  have hs := Real.sq_sqrt hd
  set q := Real.sqrt ((β - σ - γ) ^ 2 + 4 * β * σ * κ)
  field_simp
  linear_combination (-1 : ℝ) * hs

private theorem otherRoot_nonpos (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) :
    otherRoot σ κ γ β ≤ 0 := by
  have := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity) :
    (β - σ - γ) ^ 2 ≤ (β - σ - γ) ^ 2 + 4 * β * σ * κ)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self (β - σ - γ)]) (by positivity)

private theorem otherRoot_neg (hσ : 0 < σ) (hκ : 0 < κ) (hβ : 0 < β) :
    otherRoot σ κ γ β < 0 := by
  have h : |β - σ - γ| < Real.sqrt ((β - σ - γ) ^ 2 + 4 * β * σ * κ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by have := mul_pos (mul_pos hβ hσ) hκ; nlinarith)
  exact div_neg_of_neg_of_pos (by linarith [le_abs_self (β - σ - γ)]) (by positivity)

private theorem root_nonneg (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) :
    0 ≤ root σ κ γ β := by
  have := Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity) :
    (β - σ - γ) ^ 2 ≤ (β - σ - γ) ^ 2 + 4 * β * σ * κ)
  exact div_nonneg (by linarith [neg_abs_le (β - σ - γ)]) (by positivity)

private theorem otherRoot_le_root (hβ : 0 < β) :
    otherRoot σ κ γ β ≤ root σ κ γ β := by
  have := Real.sqrt_nonneg ((β - σ - γ) ^ 2 + 4 * β * σ * κ)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

-- A point where the rate of change is nonnegative lies at or below the larger root.
private theorem le_root (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) {X : ℝ}
    (hX : 0 ≤ colonizationRate σ κ γ β X) : X ≤ root σ κ γ β := by
  by_contra h
  push Not at h
  have h₂ := (otherRoot_le_root (σ := σ) (κ := κ) (γ := γ) hβ).trans_lt h
  rw [colonizationRate_eq hβ (disc_nonneg hσ hκ hβ.le)] at hX
  have : 0 < β * (X - root σ κ γ β) * (X - otherRoot σ κ γ β) :=
    mul_pos (mul_pos hβ (sub_pos.mpr h)) (sub_pos.mpr h₂)
  linarith

-- Above the smaller root, the larger root is the only zero of the rate of change.
private theorem eq_root (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) {X : ℝ}
    (hX : colonizationRate σ κ γ β X = 0) (h₂ : otherRoot σ κ γ β < X) :
    X = root σ κ γ β := by
  rw [colonizationRate_eq hβ (disc_nonneg hσ hκ hβ.le)] at hX
  rcases mul_eq_zero.mp hX with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (neg_ne_zero.mpr hβ.ne')
    · exact sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) h₂.ne'

private theorem colonizationRate_root (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) :
    colonizationRate σ κ γ β (root σ κ γ β) = 0 := by
  rw [colonizationRate_eq hβ (disc_nonneg hσ hκ hβ.le)]
  ring

private theorem root_pos (hσ : 0 < σ) (hκ : 0 < κ) (hβ : 0 < β) :
    0 < root σ κ γ β := by
  have h₂ := otherRoot_neg (γ := γ) hσ hκ hβ
  by_contra hn
  push Not at hn
  have h0 : colonizationRate σ κ γ β 0 = σ * κ := by
    simp [colonizationRate]
  rw [colonizationRate_eq hβ (disc_nonneg hσ.le hκ.le hβ.le)] at h0
  have : 0 ≤ β * (0 - root σ κ γ β) * (0 - otherRoot σ κ γ β) :=
    mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
  nlinarith [mul_pos hσ hκ]

private theorem root_lt_one (hσ : 0 < σ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hγ : 0 ≤ γ)
    (hβ : 0 < β) : root σ κ γ β < 1 := by
  have h1 : colonizationRate σ κ γ β 1 < 0 := by
    simp only [colonizationRate]
    nlinarith
  by_contra h
  push Not at h
  have h₂ := otherRoot_nonpos (γ := γ) hσ.le hκ0 hβ
  rw [colonizationRate_eq hβ (disc_nonneg hσ.le hκ0 hβ.le)] at h1
  have : 0 ≤ β * (root σ κ γ β - 1) * (1 - otherRoot σ κ γ β) :=
    mul_nonneg (mul_nonneg hβ.le (by linarith)) (by linarith)
  nlinarith

/-! ### Trajectories -/

-- A level where the rate of change is positive is a lower barrier for solutions.
private theorem le_of_isSolution {X : ℝ → ℝ} (hX : IsSolution σ κ γ β X) {ℓ : ℝ}
    (hℓ : 0 < colonizationRate σ κ γ β ℓ) (h0 : ℓ ≤ X 0) {t : ℝ} (ht : 0 ≤ t) : ℓ ≤ X t := by
  have hcont : ContinuousOn X (Icc 0 t) := fun s hs =>
    (hX s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -X s)
    (f' := fun s => -colonizationRate σ κ γ β (X s)) (a := 0) (b := t) hcont.neg
    (fun s hs => ((hX s hs.1).mono (Ici_subset_Ici.mpr hs.1)).neg) (B := fun _ => -ℓ)
    (B' := fun _ => 0) (by simpa using h0) continuousOn_const
    (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s _ hs => by
      have : X s = ℓ := by simpa using hs
      rw [this]
      linarith)
  have := key ⟨ht, le_rfl⟩
  linarith

-- A solution bounded below by a level above the smaller root converges to the larger root.
private theorem tendsto_of_isSolution {X : ℝ → ℝ} (hX : IsSolution σ κ γ β X)
    (hσ : 0 ≤ σ) (hκ : 0 ≤ κ) (hβ : 0 < β) {ℓ : ℝ} (hℓ : otherRoot σ κ γ β < ℓ)
    (hlow : ∀ t, 0 ≤ t → ℓ ≤ X t) : Tendsto X atTop (𝓝 (root σ κ γ β)) := by
  set r := root σ κ γ β with hr
  set δ := 2 * β * (ℓ - otherRoot σ κ γ β) with hδ
  have hδ0 : 0 < δ := mul_pos (mul_pos two_pos hβ) (sub_pos.mpr hℓ)
  let W : ℝ → ℝ := fun t => (X t - r) ^ 2 * Real.exp (δ * t)
  have hW : AntitoneOn W (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t => 2 * (X t - r) * colonizationRate σ κ γ β (X t) * Real.exp (δ * t) +
        (X t - r) ^ 2 * (Real.exp (δ * t) * δ))
    · intro t ht
      exact (((hX t ht).continuousWithinAt.sub continuousWithinAt_const).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hXt : HasDerivAt X (colonizationRate σ κ γ β (X t)) t :=
        (hX t ht.le).hasDerivAt (Ici_mem_nhds ht)
      have h1 : HasDerivAt (fun s => (X s - r) ^ 2)
          (2 * (X t - r) * colonizationRate σ κ γ β (X t)) t := by
        convert (hXt.sub_const r).pow 2 using 1
        ring
      have h2 : HasDerivAt (fun s => Real.exp (δ * s)) (Real.exp (δ * t) * δ) t := by
        simpa using ((hasDerivAt_id t).const_mul δ).exp
      exact (h1.mul h2).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hfac : 2 * (X t - r) * colonizationRate σ κ γ β (X t) * Real.exp (δ * t) +
          (X t - r) ^ 2 * (Real.exp (δ * t) * δ) =
          Real.exp (δ * t) * (X t - r) ^ 2 * (2 * β * (ℓ - X t)) := by
        rw [colonizationRate_eq hβ (disc_nonneg hσ hκ hβ.le), hδ]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hlow t ht.le]))
  have hbound : ∀ t, 0 ≤ t → (X t - r) ^ 2 ≤ (X 0 - r) ^ 2 * Real.exp (-(δ * t)) := by
    intro t ht
    have hWt : W t ≤ W 0 := hW self_mem_Ici ht ht
    simp only [W, mul_zero, Real.exp_zero, mul_one] at hWt
    calc (X t - r) ^ 2 = (X t - r) ^ 2 * Real.exp (δ * t) * Real.exp (-(δ * t)) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
      _ ≤ (X 0 - r) ^ 2 * Real.exp (-(δ * t)) :=
          mul_le_mul_of_nonneg_right hWt (Real.exp_pos _).le
  have hlim : Tendsto (fun t => (X 0 - r) ^ 2 * Real.exp (-(δ * t))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ0)
    simpa using this.const_mul ((X 0 - r) ^ 2)
  have hsq : Tendsto (fun t => (X t - r) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => hbound t ht) hlim
  have habs : Tendsto (fun t => |X t - r|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs

/-! ### Dependence on the transmission rate and on spending -/

private theorem beta_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    0 < beta a b c :=
  div_pos ha (by positivity)

private theorem beta_antitone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Antitone (beta a b) := fun c d hcd =>
  div_le_div_of_nonneg_left ha.le (by positivity)
    (by gcongr)

private theorem beta_zero (a b : ℝ) : beta a b 0 = a := by
  simp [beta]

-- The larger root grows with the transmission rate.
private theorem root_mono (hσ : 0 < σ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hγ : 0 ≤ γ)
    {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) :
    root σ κ γ β₁ ≤ root σ κ γ β₂ := by
  apply le_root hσ.le hκ0 (h1.trans_le h12)
  have hr := colonizationRate_root (γ := γ) hσ.le hκ0 h1
  have hsplit : colonizationRate σ κ γ β₂ (root σ κ γ β₁) =
      colonizationRate σ κ γ β₁ (root σ κ γ β₁) + (β₂ - β₁) * root σ κ γ β₁ *
        (1 - root σ κ γ β₁) := by
    simp only [colonizationRate]
    ring
  rw [hsplit, hr, zero_add]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h12) (root_nonneg hσ.le hκ0 h1))
    (sub_nonneg.mpr (root_lt_one hσ hκ0 hκ1 hγ h1).le)

private theorem root_antitone {a b : ℝ} (hσ : 0 < σ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hγ : 0 ≤ γ) (ha : 0 < a) (hb : 0 < b) :
    Antitone fun c => root σ κ γ (beta a b c) := fun _ d hcd =>
  root_mono hσ hκ0 hκ1 hγ (beta_pos ha hb d)
    (beta_antitone ha hb hcd)

/-! ### No colonized admissions -/

private theorem root_kappa_zero (hβ : 0 < β) :
    root σ 0 γ β = max 0 (1 - (σ + γ) / β) := by
  simp only [root, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (β - σ - γ) with h | h
  · rw [abs_of_nonneg h, max_eq_right]
    · field_simp
      ring
    · rw [sub_nonneg, div_le_one hβ]
      linarith
  · rw [abs_of_nonpos h, max_eq_left]
    · simp
    · rw [sub_nonpos, le_div_iff₀ hβ]
      linarith

private theorem otherRoot_kappa_zero (h : 0 ≤ β - σ - γ) :
    otherRoot σ 0 γ β = 0 := by
  simp [otherRoot, Real.sqrt_sq_eq_abs, abs_of_nonneg h]

private theorem colonizationRate_kappa_zero (X : ℝ) :
    colonizationRate σ 0 γ β X = X * (β * (1 - X) - (σ + γ)) := by
  simp only [colonizationRate]
  ring

private theorem hasDerivAt_colonizationRate (X : ℝ) :
    HasDerivAt (colonizationRate σ κ γ β) (β * (1 - 2 * X) - σ - γ) X := by
  have h : HasDerivAt (fun Y => σ * κ + (β - σ - γ) * Y - β * Y ^ 2)
      (0 + (β - σ - γ) * 1 - β * (↑2 * X ^ (2 - 1) * 1)) X :=
    ((hasDerivAt_const X (σ * κ)).add ((hasDerivAt_id X).const_mul (β - σ - γ))).sub
      (((hasDerivAt_id X).pow 2).const_mul β)
  convert h using 1
  · funext Y
    simp only [colonizationRate]
    ring
  · norm_num
    ring

/-! ### Convexity in spending -/

private theorem div_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k c : ℝ) :
    k / beta a b c = k * (1 + b * Real.sqrt c) / a := by
  have : 0 < 1 + b * Real.sqrt c := by positivity
  simp only [beta]
  field_simp

-- With no colonized admissions, `1 - 1 / R₀` is convex in spending.
private theorem convexOn_one_sub {a b : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hb : 0 < b) : ConvexOn ℝ (Ici 0) fun c => 1 - (σ + γ) / beta a b c := by
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ t s ht hs hts => ?_⟩
  have hsq : t * Real.sqrt c₁ + s * Real.sqrt c₂ ≤ Real.sqrt (t * c₁ + s * c₂) := by
    simpa only [smul_eq_mul] using Real.strictConcaveOn_sqrt.concaveOn.2 hc₁ hc₂ ht hs hts
  simp only [smul_eq_mul, div_beta ha hb]
  have hk : 0 ≤ (σ + γ) * b / a := by positivity
  have key := mul_le_mul_of_nonneg_left hsq hk
  obtain rfl : s = 1 - t := by linarith
  have e : ∀ c, (σ + γ) * (1 + b * Real.sqrt c) / a =
      (σ + γ) / a + (σ + γ) * b / a * Real.sqrt c := fun c => by
    field_simp
  rw [e, e, e]
  nlinarith

private theorem combo_pos {p q t s : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hts : t + s = 1) : 0 < t * p + s * q := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · simp only [zero_mul, zero_add]
    exact mul_pos (by linarith) hq
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' hp) (mul_nonneg hs hq.le)

private theorem inv_combo {u₁ u₂ t s : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (ht : 0 ≤ t)
    (hs : 0 ≤ s) (hts : t + s = 1) : 1 / (t * u₁ + s * u₂) ≤ t * (1 / u₁) + s * (1 / u₂) := by
  have hu := combo_pos hu₁ hu₂ ht hs hts
  rw [div_le_iff₀ hu]
  have e : (t * (1 / u₁) + s * (1 / u₂)) * (t * u₁ + s * u₂) =
      t ^ 2 + s ^ 2 + t * s * (u₁ / u₂ + u₂ / u₁) := by
    field_simp
    ring
  rw [e]
  have h2 : 2 ≤ u₁ / u₂ + u₂ / u₁ := by
    rw [div_add_div _ _ hu₂.ne' hu₁.ne', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u₁ - u₂)]
  nlinarith [mul_nonneg ht hs]

-- With colonized admissions, the larger root is convex in spending: as a function of the root,
-- spending is decreasing and convex, and the root is its inverse.
private theorem convexOn_root_of_pos {a b : ℝ} (hσ : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hγ : 0 ≤ γ) (ha : 0 < a) (hb : 0 < b) :
    ConvexOn ℝ (Ici 0) fun c => root σ κ γ (beta a b c) := by
  set k := σ + γ with hk_def
  set m := σ * κ with hm_def
  have hk : 0 < k := by positivity
  have hm : 0 < m := mul_pos hσ hκ0
  have hmk : m < k := by nlinarith
  set x : ℝ → ℝ := fun c => root σ κ γ (beta a b c) with hx_def
  set φ : ℝ → ℝ := fun X => X * (1 - X) / (k * X - m) with hφ_def
  set g : ℝ → ℝ := fun X => (a * φ X - 1) / b with hg_def
  have hx01 : ∀ c, 0 < x c ∧ x c < 1 := fun c =>
    ⟨root_pos hσ hκ0 (beta_pos ha hb c),
      root_lt_one hσ hκ0.le hκ1 hγ (beta_pos ha hb c)⟩
  have hxF : ∀ c, beta a b c * (x c * (1 - x c)) = k * x c - m := fun c => by
    have := colonizationRate_root (γ := γ) hσ.le hκ0.le (beta_pos ha hb c)
    simp only [colonizationRate] at this
    simp only [x, hk_def, hm_def]
    linear_combination this
  have hxpos : ∀ c, 0 < k * x c - m := fun c => by
    rw [← hxF c]
    exact mul_pos (beta_pos ha hb c) (mul_pos (hx01 c).1 (sub_pos.mpr (hx01 c).2))
  have hgx : ∀ c, g (x c) = Real.sqrt c := fun c => by
    have hβ := beta_pos ha hb c
    have hd : 0 < 1 + b * Real.sqrt c := by positivity
    have h1 : φ (x c) = (1 + b * Real.sqrt c) / a := by
      simp only [φ]
      rw [div_eq_div_iff (hxpos c).ne' ha.ne', ← hxF c]
      simp only [beta]
      field_simp
    simp only [g]
    rw [h1]
    field_simp
    ring
  have hrec : ∀ Y, 0 < k * Y - m → Y < 1 → k * Y - m ≤ a * (Y * (1 - Y)) →
      x (g Y ^ 2) = Y := by
    intro Y hY0 hY1 hYa
    have hY : 0 < Y := by
      by_contra hn
      push Not at hn
      nlinarith
    have hY1' : 0 < Y * (1 - Y) := mul_pos hY (sub_pos.mpr hY1)
    have hφY : a * φ Y = a * (Y * (1 - Y)) / (k * Y - m) := by
      simp only [φ, mul_div_assoc]
    have hgY : 0 ≤ g Y := by
      simp only [g]
      apply div_nonneg _ hb.le
      rw [hφY, sub_nonneg, le_div_iff₀ hY0, one_mul]
      exact hYa
    have h1g : 1 + b * g Y = a * (Y * (1 - Y)) / (k * Y - m) := by
      simp only [g]
      rw [hφY]
      field_simp
      ring
    have hβY : beta a b (g Y ^ 2) = (k * Y - m) / (Y * (1 - Y)) := by
      simp only [beta]
      rw [Real.sqrt_sq hgY, h1g, div_div_eq_mul_div]
      field_simp
    symm
    apply eq_root hσ.le hκ0.le (beta_pos ha hb _)
    · simp only [colonizationRate]
      rw [hβY]
      field_simp
      ring
    · exact (otherRoot_neg hσ hκ0 (beta_pos ha hb _)).trans hY
  have hφ : ∀ X, 0 < k * X - m → φ X =
      (k - 2 * m - (k * X - m)) / k ^ 2 + m * (k - m) / k ^ 2 * (1 / (k * X - m)) := by
    intro X hX
    have hX' : X * k - m ≠ 0 := by rw [mul_comm]; exact hX.ne'
    have hk' := hk.ne'
    simp only [φ]
    rw [show k * X - m = X * k - m by ring]
    field_simp
    ring
  have hanti := root_antitone hσ hκ0.le hκ1 hγ ha hb
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ t s ht hs hts => ?_⟩
  simp only [smul_eq_mul]
  set X₁ := x c₁
  set X₂ := x c₂
  set Y := t * X₁ + s * X₂ with hY_def
  have hu₁ := hxpos c₁
  have hu₂ := hxpos c₂
  have hYu : k * Y - m = t * (k * X₁ - m) + s * (k * X₂ - m) := by
    rw [hY_def]
    linear_combination m * hts
  have hY0 : 0 < k * Y - m := by
    rw [hYu]
    exact combo_pos hu₁ hu₂ ht hs hts
  have hY1 : Y < 1 := by
    have h := combo_pos (sub_pos.mpr (hx01 c₁).2) (sub_pos.mpr (hx01 c₂).2) ht hs hts
    have e : t * (1 - X₁) + s * (1 - X₂) = 1 - Y := by
      rw [hY_def]
      linear_combination hts
    linarith
  have hYpos : 0 < Y := combo_pos (hx01 c₁).1 (hx01 c₂).1 ht hs hts
  have hYa : k * Y - m ≤ a * (Y * (1 - Y)) := by
    have hle : Y ≤ root σ κ γ a := by
      have h0 : root σ κ γ a = x 0 := by simp [x, beta_zero]
      have h₁ : X₁ ≤ x 0 := hanti hc₁
      have h₂ : X₂ ≤ x 0 := hanti hc₂
      have e : t * x 0 + s * x 0 = x 0 := by linear_combination x 0 * hts
      rw [h0, hY_def, ← e]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ ht) (mul_le_mul_of_nonneg_left h₂ hs)
    have hF : 0 ≤ colonizationRate σ κ γ a Y := by
      rw [colonizationRate_eq ha (disc_nonneg hσ.le hκ0.le ha.le)]
      have h₂ := otherRoot_neg (γ := γ) hσ hκ0 ha
      have : 0 ≤ a * (root σ κ γ a - Y) * (Y - otherRoot σ κ γ a) :=
        mul_nonneg (mul_nonneg ha.le (by linarith)) (by linarith)
      nlinarith
    simp only [colonizationRate] at hF
    simp only [hk_def, hm_def]
    nlinarith
  -- `φ`, hence `g`, is convex along the segment.
  have hφY : φ Y ≤ t * φ X₁ + s * φ X₂ := by
    have hinv := inv_combo hu₁ hu₂ ht hs hts
    have hB : 0 ≤ m * (k - m) / k ^ 2 := div_nonneg (mul_nonneg hm.le (by linarith)) (by positivity)
    rw [hφ Y hY0, hφ X₁ hu₁, hφ X₂ hu₂, hYu, ← sub_nonpos]
    obtain rfl : s = 1 - t := by linarith
    have e : (k - 2 * m - (t * (k * X₁ - m) + (1 - t) * (k * X₂ - m))) / k ^ 2 +
        m * (k - m) / k ^ 2 * (1 / (t * (k * X₁ - m) + (1 - t) * (k * X₂ - m))) -
        (t * ((k - 2 * m - (k * X₁ - m)) / k ^ 2 + m * (k - m) / k ^ 2 * (1 / (k * X₁ - m))) +
          (1 - t) * ((k - 2 * m - (k * X₂ - m)) / k ^ 2 +
            m * (k - m) / k ^ 2 * (1 / (k * X₂ - m)))) =
        m * (k - m) / k ^ 2 * (1 / (t * (k * X₁ - m) + (1 - t) * (k * X₂ - m)) -
          (t * (1 / (k * X₁ - m)) + (1 - t) * (1 / (k * X₂ - m)))) := by
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr hinv)
  have hgY : g Y ≤ t * Real.sqrt c₁ + s * Real.sqrt c₂ := by
    rw [← hgx c₁, ← hgx c₂]
    simp only [g]
    obtain rfl : s = 1 - t := by linarith
    have e : t * ((a * φ X₁ - 1) / b) + (1 - t) * ((a * φ X₂ - 1) / b) =
        (a * (t * φ X₁ + (1 - t) * φ X₂) - 1) / b := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [hφY]) hb.le
  have hgY0 : 0 ≤ g Y := by
    simp only [g]
    apply div_nonneg _ hb.le
    have hφY' : a * φ Y = a * (Y * (1 - Y)) / (k * Y - m) := by
      simp only [φ, mul_div_assoc]
    rw [hφY', sub_nonneg, le_div_iff₀ hY0, one_mul]
    exact hYa
  have hsq : g Y ^ 2 ≤ t * c₁ + s * c₂ := by
    have h1 : g Y ^ 2 ≤ (t * Real.sqrt c₁ + s * Real.sqrt c₂) ^ 2 :=
      pow_le_pow_left₀ hgY0 hgY 2
    have h2 : (t * Real.sqrt c₁ + s * Real.sqrt c₂) ^ 2 ≤ t * c₁ + s * c₂ := by
      have e₁ := Real.sq_sqrt (show (0 : ℝ) ≤ c₁ from hc₁)
      have e₂ := Real.sq_sqrt (show (0 : ℝ) ≤ c₂ from hc₂)
      obtain rfl : s = 1 - t := by linarith
      nlinarith [sq_nonneg (Real.sqrt c₁ - Real.sqrt c₂), mul_nonneg ht hs]
    exact h1.trans h2
  calc x (t * c₁ + s * c₂) ≤ x (g Y ^ 2) := hanti hsq
    _ = Y := hrec Y hY0 hY1 hYa

-- The larger root is convex in spending.
private theorem convexOn_root {a b : ℝ} (hσ : 0 < σ) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hγ : 0 ≤ γ) (ha : 0 < a) (hb : 0 < b) :
    ConvexOn ℝ (Ici 0) fun c => root σ κ γ (beta a b c) := by
  rcases eq_or_lt_of_le hκ0 with rfl | hκ
  · have e : (fun c => root σ 0 γ (beta a b c)) =
        (fun _ => (0 : ℝ)) ⊔ fun c => 1 - (σ + γ) / beta a b c := by
      funext c
      simp [root_kappa_zero (beta_pos ha hb c)]
    rw [e]
    exact (convexOn_const 0 (convex_Ici 0)).sup (convexOn_one_sub hσ hγ ha hb)
  · exact convexOn_root_of_pos hσ hκ hκ1 hγ ha hb

/-! ### The hospital's problem -/

private theorem differentiableAt_root {a b : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (ha : 0 < a)
    (hb : 0 < b) {h : ℝ} (hh : 0 < h) :
    DifferentiableAt ℝ (fun c => root σ κ γ (beta a b c)) h := by
  have hβ := beta_pos ha hb h
  have hT : DifferentiableAt ℝ (beta a b) h := by
    have : 0 < 1 + b * Real.sqrt h := by positivity
    exact (differentiableAt_const a).div ((differentiableAt_const 1).add
      ((differentiableAt_const b).mul (differentiableAt_id.sqrt hh.ne'))) this.ne'
  have hE : DifferentiableAt ℝ (root σ κ γ) (beta a b h) := by
    set β₀ := beta a b h
    have hd : (β₀ - σ - γ) ^ 2 + 4 * β₀ * σ * κ ≠ 0 := by
      have := mul_pos (mul_pos (mul_pos four_pos hβ) hσ) hκ
      positivity
    have h1 : DifferentiableAt ℝ (fun β => (β - σ - γ) ^ 2 + 4 * β * σ * κ) β₀ := by fun_prop
    have h2 : DifferentiableAt ℝ (fun β => β - σ - γ) β₀ := by fun_prop
    have h3 : DifferentiableAt ℝ (fun β : ℝ => 2 * β) β₀ := by fun_prop
    exact (h2.add (h1.sqrt hd)).div h3 (by positivity)
  exact hE.comp h hT

-- Convexity on `[0, ∞)` gives convexity of the restriction to the nonnegative reals.
private theorem convexOn_coe {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) :
    ConvexOn ℝ≥0 univ fun c : ℝ≥0 => f c := by
  refine ⟨convex_univ, fun x _ y _ t s _ _ hts => ?_⟩
  have hts' : (t : ℝ) + s = 1 := by exact_mod_cast hts
  have h := hf.2 (mem_Ici.mpr x.2) (mem_Ici.mpr y.2) t.2 s.2 hts'
  simp only [smul_eq_mul] at h
  simpa [NNReal.smul_def, smul_eq_mul] using h

-- A fixed subsidy shifts the hospital's own spending by the subsidy.
private theorem isMinOn_subsidy_iff {f : ℝ≥0 → ℝ} {D : ℝ} {s c : ℝ≥0} (hsc : s ≤ c)
    (hc : IsMinOn (fun c : ℝ≥0 => (c : ℝ) + D * f c) univ c) (h : ℝ≥0) :
    IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * f (h + s)) univ h ↔
      IsMinOn (fun c : ℝ≥0 => (c : ℝ) + D * f c) univ (h + s) := by
  simp only [isMinOn_iff, mem_univ, true_implies] at hc ⊢
  constructor
  · intro H x
    have h1 := H (c - s)
    rw [tsub_add_cancel_of_le hsc, NNReal.coe_sub hsc] at h1
    have h2 := hc x
    push_cast
    linarith
  · intro H x
    have h1 := H (x + s)
    push_cast at h1
    linarith

-- A subsidy per uncolonized patient changes the cost by a constant.
private theorem isMinOn_patientSubsidy_iff {f : ℝ≥0 → ℝ} {D r : ℝ} {h : ℝ≥0} :
    IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * f h - r * (1 - f h)) univ h ↔
      IsMinOn (fun h : ℝ≥0 => (h : ℝ) + (D + r) * f h) univ h := by
  simp only [isMinOn_iff]
  constructor
  · intro H x hx
    nlinarith [H x hx]
  · intro H x hx
    nlinarith [H x hx]

/-! ### The model -/

/-- **Chemostat hospital colonization model with infection-control spending.** Let $\sigma > 0$ be
the discharge rate, $0 \le \kappa < 1$ the colonized fraction of admissions, $\gamma \ge 0$ the
clearance rate and $a, b > 0$. For a total investment $c \ge 0$ in infection control let
$\beta(c) = a / (1 + b\sqrt{c})$ be the transmission rate, $\mathcal{R}_0(c) = \beta(c) /
(\sigma + \gamma)$, and $\bar X(c) = \bigl((\beta(c) - \sigma - \gamma) +
\sqrt{(\beta(c) - \sigma - \gamma)^2 + 4\beta(c)\sigma\kappa}\bigr) / (2\beta(c))$ the larger root
of the rate of change $\sigma(\kappa - X) + \beta(c) X (1 - X) - \gamma X$ of the colonized
fraction $X$. A hospital spending $h \ge 0$ of its own and paying $D$ per colonized patient bears
the cost $h + D\bar X(h)$. Then:

* if $\kappa > 0$, then $\bar X(c)$ is the only equilibrium in $(0, 1)$, and every solution
  starting in $[0, 1]$ converges to it;
* if $\kappa = 0$, the equilibria are $0$ and $1 - 1/\mathcal{R}_0(c)$, and
  $\bar X(c) = \max(0, 1 - 1/\mathcal{R}_0(c))$; the rate of change has derivative
  $(\sigma + \gamma)(\mathcal{R}_0(c) - 1)$ at $0$ and $-(\sigma + \gamma)(\mathcal{R}_0(c) - 1)$ at
  $1 - 1/\mathcal{R}_0(c)$; if $\mathcal{R}_0(c) > 1$, the equilibrium $1 - 1/\mathcal{R}_0(c)$ is
  positive and every solution starting in $(0, 1]$ converges to it; if $\mathcal{R}_0(c) < 1$, the
  only equilibrium in $[0, 1]$ is $0$; and the two equilibria coincide exactly when
  $\mathcal{R}_0(c) = 1$;
* $\bar X$ is non-increasing and convex in $c$, and so is $1 - 1/\mathcal{R}_0$ when $\kappa = 0$;
* if $h > 0$ minimizes the cost over $h \ge 0$ and $\bar X$ has derivative $\bar X'(h)$ at $h$,
  then $1 + D\bar X'(h) = 0$; if $\kappa > 0$, $\bar X$ has a derivative at every $h > 0$;
* for a fixed subsidy $s \ge 0$, so that the total investment is $c = h + s$, and a minimizer
  $c^\ast \ge s$ of $c + D\bar X(c)$ over $c \ge 0$, the own spending $c^\ast - s$ minimizes the
  hospital's cost $h + D\bar X(h + s)$ over $h \ge 0$, and $h$ minimizes this cost exactly when
  $h + s$ minimizes $c + D\bar X(c)$;
* a subsidy $r$ per uncolonized patient, for the cost $h + D\bar X(h) - r(1 - \bar X(h))$, leaves
  the same minimizers as raising $D$ to $D + r$;
* a matching subsidy at rate $m \ge 0$ gives the total investment $c = (1 + m)h$ for the
  hospital's own spending $h \ge 0$, and $\bar X((1 + m)h) \le \bar X(h)$.

The parameters $\sigma$, $\kappa$, $\gamma$ and $b$, the investment and the spending are
nonnegative reals, and derivatives in the spending are taken within $[0, \infty)$. Stability is
read as the sign of the derivative of the rate of change at an equilibrium together with the
convergence of solutions, the transcritical bifurcation as the meeting of the two equilibria at
$\mathcal{R}_0 = 1$ with this exchange of signs, diminishing returns as convexity in $c$, and the
higher return on each dollar under a matching subsidy as an equilibrium no higher for the same own
spending. The clearance rate, written $\lambda$ on the page, is $\gamma$ here.

Source: derived here from the repository page [Chemostat hospital colonization model with
infection-control spending](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/incentive-design-for-epidemic-control/hospital-infection-control-incentives/chemostat-hospital-colonization-model-with-infection-control-spending.md),
which credits [S. E. Drohan, S. A. Levin, B. T. Grenfell, R. Laxminarayan, *Incentivizing hospital
infection control* (Model section (Equation \[1\], "Equilibrium analysis and optimization",
"Subsidies") and Fig. 3)][drohan2019incentivizing] (not read; unverified). -/
public theorem chemostat_hospital_colonization {σ κ γ b : ℝ≥0} {a : ℝ} (hσ : 0 < σ)
    (hκ1 : κ < 1) (ha : 0 < a) (hb : 0 < b) :
    let β : ℝ≥0 → {x : ℝ // 0 < x} := fun c =>
      ⟨transmissionRate a b c, transmissionRate_pos ha b c⟩
    let Xbar : ℝ≥0 → ℝ := fun c => equilibrium σ κ γ (β c)
    let R : ℝ≥0 → ℝ := fun c => β c / ((σ : ℝ) + γ)
    (0 < κ → ∀ c,
      Xbar c ∈ Ioo 0 1 ∧ colonizationRate σ κ γ (β c) (Xbar c) = 0 ∧
      (∀ X ∈ Ioo (0 : ℝ) 1, colonizationRate σ κ γ (β c) X = 0 → X = Xbar c) ∧
      ∀ X : ℝ → ℝ, IsSolution σ κ γ (β c) X → X 0 ∈ Icc 0 1 →
        Tendsto X atTop (𝓝 (Xbar c))) ∧
    (κ = 0 → ∀ c,
      (∀ X, colonizationRate σ κ γ (β c) X = 0 ↔ X = 0 ∨ X = 1 - 1 / R c) ∧
      Xbar c = max 0 (1 - 1 / R c) ∧
      HasDerivAt (colonizationRate σ κ γ (β c)) (((σ : ℝ) + γ) * (R c - 1)) 0 ∧
      HasDerivAt (colonizationRate σ κ γ (β c)) (-(((σ : ℝ) + γ) * (R c - 1))) (1 - 1 / R c) ∧
      (1 < R c → 0 < 1 - 1 / R c ∧ ∀ X : ℝ → ℝ, IsSolution σ κ γ (β c) X →
        X 0 ∈ Ioc 0 1 → Tendsto X atTop (𝓝 (1 - 1 / R c))) ∧
      (R c < 1 → ∀ X ∈ Icc (0 : ℝ) 1, colonizationRate σ κ γ (β c) X = 0 → X = 0) ∧
      (1 - 1 / R c = 0 ↔ R c = 1)) ∧
    Antitone Xbar ∧ ConvexOn ℝ≥0 univ Xbar ∧
    (κ = 0 → Antitone (fun c => 1 - 1 / R c) ∧ ConvexOn ℝ≥0 univ fun c => 1 - 1 / R c) ∧
    (∀ (D d : ℝ) (h : ℝ≥0), 0 < h →
      HasDerivWithinAt (fun c : ℝ => Xbar c.toNNReal) d (Ici 0) h →
      IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * Xbar h) univ h → 1 + D * d = 0) ∧
    (0 < κ → ∀ h : ℝ≥0, 0 < h →
      ∃ d, HasDerivWithinAt (fun c : ℝ => Xbar c.toNNReal) d (Ici 0) h) ∧
    (∀ (D : ℝ) (s c : ℝ≥0), s ≤ c → IsMinOn (fun c : ℝ≥0 => (c : ℝ) + D * Xbar c) univ c →
      IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * Xbar (h + s)) univ (c - s) ∧
      ∀ h, IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * Xbar (h + s)) univ h ↔
        IsMinOn (fun c : ℝ≥0 => (c : ℝ) + D * Xbar c) univ (h + s)) ∧
    (∀ (D r : ℝ) (h : ℝ≥0),
      IsMinOn (fun h : ℝ≥0 => (h : ℝ) + D * Xbar h - r * (1 - Xbar h)) univ h ↔
        IsMinOn (fun h : ℝ≥0 => (h : ℝ) + (D + r) * Xbar h) univ h) ∧
    ∀ m h : ℝ≥0, Xbar ((1 + m) * h) ≤ Xbar h := by
  intro β Xbar R
  have hσr : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hκ0 : (0 : ℝ) ≤ κ := κ.2
  have hκ1r : (κ : ℝ) < 1 := by exact_mod_cast hκ1
  have hγ : (0 : ℝ) ≤ γ := γ.2
  have hbr : (0 : ℝ) < b := NNReal.coe_pos.mpr hb
  have hk : (0 : ℝ) < σ + γ := by linarith
  have hB : ∀ c : ℝ≥0, (β c : ℝ) = beta a b c := fun _ => rfl
  have hX : ∀ c : ℝ≥0, Xbar c = root σ κ γ (beta a b c) := fun _ => rfl
  have hR : ∀ c : ℝ≥0, R c = beta a b c / (σ + γ) := fun _ => rfl
  have hβ : ∀ c : ℝ≥0, 0 < beta a b c := fun c => beta_pos ha hbr c
  have hRpos : ∀ c : ℝ≥0, 0 < R c := fun c => by
    rw [hR c]
    exact div_pos (hβ c) hk
  have hanti : Antitone Xbar :=
    (root_antitone hσr hκ0 hκ1r hγ ha hbr).comp_monotone NNReal.coe_mono
  refine ⟨?_, ?_, hanti, convexOn_coe (convexOn_root hσr hκ0 hκ1r hγ ha hbr), ?_, ?_, ?_, ?_,
    fun D r h => isMinOn_patientSubsidy_iff,
    fun m h => hanti (le_mul_of_one_le_left zero_le (le_add_of_nonneg_right zero_le))⟩
  · intro hκ c
    have hκr : (0 : ℝ) < κ := NNReal.coe_pos.mpr hκ
    have hβc := hβ c
    rw [hX c, hB c]
    refine ⟨⟨root_pos hσr hκr hβc, root_lt_one hσr hκ0 hκ1r hγ hβc⟩,
      colonizationRate_root hσr.le hκ0 hβc, fun X hX' hF =>
        eq_root hσr.le hκ0 hβc hF ((otherRoot_neg hσr hκr hβc).trans hX'.1), ?_⟩
    intro X hXs h0
    have h0F : 0 < colonizationRate σ κ γ (beta a b c) 0 := by
      simp only [colonizationRate]
      nlinarith [mul_pos hσr hκr]
    exact tendsto_of_isSolution hXs hσr.le hκ0 hβc (otherRoot_neg hσr hκr hβc)
      fun t ht => le_of_isSolution hXs h0F h0.1 ht
  · intro hκ c
    have hκr : (κ : ℝ) = 0 := by rw [hκ]; rfl
    have hβc := hβ c
    have hRc : 1 / R c = (σ + γ) / beta a b c := by rw [hR c, one_div_div]
    rw [hX c, hB c, hκr]
    have hroots : ∀ X, colonizationRate σ 0 γ (beta a b c) X = 0 ↔ X = 0 ∨ X = 1 - 1 / R c := by
      intro X
      rw [colonizationRate_kappa_zero, hRc, mul_eq_zero]
      apply or_congr Iff.rfl
      constructor
      · intro h
        field_simp
        linarith
      · intro h
        rw [h]
        field_simp
        ring
    refine ⟨hroots, by rw [hRc]; exact root_kappa_zero hβc, ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_colonizationRate (σ := σ) (κ := 0) (γ := γ) (β := beta a b c) 0 using 1
      rw [hR c]
      field_simp
      ring
    · convert hasDerivAt_colonizationRate (σ := σ) (κ := 0) (γ := γ) (β := beta a b c)
        (1 - 1 / R c) using 1
      rw [hRc, hR c]
      field_simp
      ring
    · intro h1
      have hu : (σ : ℝ) + γ < beta a b c := by
        rw [hR c] at h1
        exact (one_lt_div hk).mp h1
      have hpos : 0 < 1 - 1 / R c := by
        rw [hRc, sub_pos, div_lt_one hβc]
        exact hu
      refine ⟨hpos, fun X hXs h0 => ?_⟩
      have heq : root σ 0 γ (beta a b c) = 1 - 1 / R c := by
        rw [root_kappa_zero hβc, ← hRc, max_eq_right hpos.le]
      have hr₂ : otherRoot σ 0 γ (beta a b c) = 0 := otherRoot_kappa_zero (by linarith)
      set ℓ := min (X 0) (1 - 1 / R c) / 2 with hℓ
      have hm : 0 < min (X 0) (1 - 1 / R c) := lt_min h0.1 hpos
      have hℓ0 : 0 < ℓ := by positivity
      have hℓ1 : ℓ < 1 - 1 / R c := by
        have := min_le_right (X 0) (1 - 1 / R c)
        linarith
      have hℓX : ℓ ≤ X 0 := by
        have := min_le_left (X 0) (1 - 1 / R c)
        linarith
      have hFℓ : 0 < colonizationRate σ 0 γ (beta a b c) ℓ := by
        rw [colonizationRate_kappa_zero]
        apply mul_pos hℓ0
        rw [hRc] at hℓ1
        have h2 : (σ + γ) / beta a b c < 1 - ℓ := by linarith
        rw [div_lt_iff₀ hβc] at h2
        nlinarith
      rw [← heq]
      exact tendsto_of_isSolution hXs hσr.le le_rfl hβc (by rw [hr₂]; exact hℓ0)
        fun t ht => le_of_isSolution hXs hFℓ hℓX ht
    · intro h1 X hX' hF
      rcases (hroots X).mp hF with h | h
      · exact h
      · have hneg : 1 - 1 / R c < 0 := by
          rw [sub_neg, lt_one_div one_pos (hRpos c)]
          simpa using h1
        exact absurd hX'.1 (by rw [h]; exact not_le.mpr hneg)
    · rw [sub_eq_zero, eq_comm, one_div, inv_eq_one]
  · intro _
    have e : (fun c : ℝ≥0 => 1 - 1 / R c) =
        fun c : ℝ≥0 => (fun x : ℝ => 1 - (σ + γ) / beta a b x) c := by
      funext c
      rw [hR c, one_div_div]
    rw [e]
    refine ⟨fun c d hcd => ?_, convexOn_coe (convexOn_one_sub hσr hγ ha hbr)⟩
    have h1 : (σ + γ) / beta a b c ≤ (σ + γ) / beta a b d :=
      div_le_div_of_nonneg_left hk.le (hβ d) (beta_antitone ha hbr (NNReal.coe_le_coe.mpr hcd))
    simp only
    linarith
  · intro D d h hh hd hmin
    have hh' : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
    have hmin' : IsMinOn (fun x : ℝ => x + D * Xbar x.toNNReal) (Ici 0) h := by
      rw [isMinOn_iff] at hmin ⊢
      intro x hx
      have h1 := hmin x.toNNReal (mem_univ _)
      simp only [Real.coe_toNNReal x hx] at h1
      simp only [Real.toNNReal_coe]
      exact h1
    exact (hmin'.isLocalMin (Ici_mem_nhds hh')).hasDerivAt_eq_zero
      ((hasDerivAt_id' (h : ℝ)).add ((hd.hasDerivAt (Ici_mem_nhds hh')).const_mul D))
  · intro hκ h hh
    have hh' : (0 : ℝ) < h := NNReal.coe_pos.mpr hh
    have hd := differentiableAt_root (γ := γ) hσr (NNReal.coe_pos.mpr hκ) ha hbr hh'
    refine ⟨_, hd.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun x hx => ?_) (mem_Ici.mpr hh'.le)⟩
    change root σ κ γ (beta a b ((x.toNNReal : ℝ≥0) : ℝ)) = root σ κ γ (beta a b x)
    rw [Real.coe_toNNReal x hx]
  · intro D s c hsc hc
    exact ⟨(isMinOn_subsidy_iff hsc hc (c - s)).mpr (by rwa [tsub_add_cancel_of_le hsc]),
      isMinOn_subsidy_iff hsc hc⟩

end Domains.Biology.Epidemiology.HospitalColonization
