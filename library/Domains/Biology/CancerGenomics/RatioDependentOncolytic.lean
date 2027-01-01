/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.OrderClosed

/-!
# A ratio-dependent model of oncolytic virotherapy

Uninfected tumour cells $x$ and virus-infected tumour cells $y$ grow logistically with a shared
carrying capacity, infection follows the ratio-dependent law $xy/(x + y)$, and the virus kills
infected cells. This file defines the rescaled vector field and the triangle $\Omega$, relates the
unscaled model to the rescaled one, finds the equilibria in the closed positive quadrant,
classifies the linearizations at the equilibria other than the origin, shows that the field does not
point out of $\Omega$ on its boundary, and computes the divergence condition for the Dulac function
$1/(xy)$.
-/

public section

namespace Domains.Biology.CancerGenomics.RatioDependentOncolytic

open MathlibExt.Biology.Dynamics.PlanarStability

-- Main's oncolytic modules `Domains.Biology.CancerGenomics.VirusFreeOncolytic` and
-- `Domains.Biology.CancerGenomics.VirusReproductionNumber` model the seven-compartment system of
-- Mahasa et al., and `WantedExt.Biology.RatioDependentPredatorPreyWanted` (in
-- `Domains.Biology.Dynamics.RatioDependentPredatorPrey`) is a Michaelis–Menten predator–prey
-- system; neither is the two-population model here. The classification reuses
-- `MathlibExt.Biology.Dynamics.PlanarStability.linearType`.

/-- **Ratio-dependent infection term.** For numbers $x$ and $y$ of uninfected and infected tumour
cells, the infection term of the model is

$$
\frac{x y}{x + y}.
$$

Its value $0$ where $x + y = 0$, the continuous extension at the origin of the closed positive
quadrant (where $0 \le xy/(x + y) \le \min(x, y)$), is introduced here.

Source: as defined on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
noncomputable def infection (x y : ℝ) : ℝ :=
  x * y / (x + y)

/-- **Rescaled field.** Let $\beta, \gamma, \delta$ be the scaled infection rate, the ratio of the
growth rates of infected and uninfected cells, and the scaled rate at which the virus kills
infected cells. At a state $q = (x, y)$ of uninfected and infected tumour cells, the rescaled model
has the vector field

$$
x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad
y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y,
$$

with the infection term $0$ where $x + y = 0$.

The definition does not require the page's assumption that $\beta, \gamma, \delta > 0$.

Source: as defined on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
noncomputable def field (β γ δ : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0 * (1 - q 0 - q 1) - β * infection (q 0) (q 1),
    γ * q 1 * (1 - q 0 - q 1) + β * infection (q 0) (q 1) - δ * q 1]

/-- **The triangle $\Omega$.** The set of states $q = (x, y)$ of uninfected and infected tumour
cells with

$$
\Omega = \{ (x, y) : x \ge 0,\ y \ge 0,\ x + y \le 1 \}.
$$

Source: as defined on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
def triangle : Set (Fin 2 → ℝ) :=
  {q | 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1}

-- The infection term as a quotient, for use outside this module.
theorem infection_eq (x y : ℝ) : infection x y = x * y / (x + y) := by
  rw [infection]

-- The components of the field, for use outside this module.
theorem field_apply_zero (β γ δ : ℝ) (q : Fin 2 → ℝ) :
    field β γ δ q 0 = q 0 * (1 - q 0 - q 1) - β * infection (q 0) (q 1) := by
  simp [field]

theorem field_apply_one (β γ δ : ℝ) (q : Fin 2 → ℝ) :
    field β γ δ q 1 = γ * q 1 * (1 - q 0 - q 1) + β * infection (q 0) (q 1) - δ * q 1 := by
  simp [field]

-- Membership in the triangle, for use outside this module.
theorem mem_triangle_iff {q : Fin 2 → ℝ} : q ∈ triangle ↔ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ q 0 + q 1 ≤ 1 :=
  Iff.rfl

/-- **Bounds on the infection term.** For $x, y \ge 0$,

$$
0 \le \frac{x y}{x + y} \le \min(x, y),
$$

with the value $0$ at the origin.

Source: derived here. -/
theorem infection_nonneg_le_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ infection x y ∧ infection x y ≤ min x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0 hy0
    simp [infection]
  · refine ⟨div_nonneg (mul_nonneg hx hy) h.le, le_min ?_ ?_⟩
    · rw [infection, div_le_iff₀ h]
      nlinarith
    · rw [infection, div_le_iff₀ h]
      nlinarith

-- Scaling both arguments scales the infection term.
private theorem infection_smul (c x y : ℝ) : infection (c * x) (c * y) = c * infection x y := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [infection]
  rcases eq_or_ne (x + y) 0 with hs | hs
  · have : c * x + c * y = 0 := by rw [← mul_add, hs, mul_zero]
    simp [infection, hs, this]
  · have : c * x + c * y ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hc hs
    simp only [infection]
    field_simp

/-- **Rescaling the model.** Let $r_1, K > 0$ and $r_2, b, a$ be real numbers, and let
$(X, Y)$ satisfy at time $t$ the unscaled model

$$
\dot X = r_1 X\Bigl(1 - \frac{X + Y}{K}\Bigr) - \frac{b X Y}{X + Y}, \qquad
\dot Y = r_2 Y\Bigl(1 - \frac{X + Y}{K}\Bigr) + \frac{b X Y}{X + Y} - a Y,
$$

with the infection term $0$ where $X + Y = 0$. Then $x = X/K$, $y = Y/K$ as functions of
$\tau = r_1 t$ satisfy at $\tau = r_1 t$ the rescaled model with $\beta = b/r_1$,
$\gamma = r_2/r_1$ and $\delta = a/r_1$:

$$
x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad
y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y.
$$

The theorem does not require the page's assumptions that $r_2, b, a > 0$ and that
$X(0), Y(0) > 0$.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem hasDerivAt_rescale {r₁ r₂ b a K : ℝ} (hr₁ : 0 < r₁) (hK : 0 < K) {Q : ℝ → Fin 2 → ℝ}
    {t : ℝ}
    (hQ : HasDerivAt Q
      ![r₁ * Q t 0 * (1 - (Q t 0 + Q t 1) / K) - b * infection (Q t 0) (Q t 1),
        r₂ * Q t 1 * (1 - (Q t 0 + Q t 1) / K) + b * infection (Q t 0) (Q t 1) - a * Q t 1] t) :
    HasDerivAt (fun τ => K⁻¹ • Q (τ / r₁))
      (field (b / r₁) (r₂ / r₁) (a / r₁) (K⁻¹ • Q t)) (r₁ * t) := by
  have hτ : HasDerivAt (fun τ : ℝ => τ / r₁) (1 / r₁) (r₁ * t) := by
    simpa using (hasDerivAt_id (r₁ * t)).div_const r₁
  have ht : r₁ * t / r₁ = t := by field_simp
  have hcomp := ((ht ▸ hQ).scomp (r₁ * t) hτ).const_smul K⁻¹
  refine hcomp.congr_deriv ?_
  ext i
  fin_cases i
  · simp [field, infection_smul]
    field_simp
    ring
  · simp [field, infection_smul]
    field_simp
    ring

/-- **The field on the boundary of $\Omega$.** For all real $\beta, \gamma, \delta$ and every state
$q = (x, y)$, the field $(x', y')$ of the rescaled model satisfies $x' = 0$ where $x = 0$, $y' = 0$
where $y = 0$, and

$$
x' + y' = (x + \gamma y)(1 - x - y) - \delta y .
$$

So for $\delta \ge 0$ and $q \in \Omega$ the field does not point out of $\Omega$: $x' \ge 0$ where
$x = 0$, $y' \ge 0$ where $y = 0$, and $x' + y' = -\delta y \le 0$ where $x + y = 1$.

Source: derived here, for the positive invariance of $\Omega$ that the repository page
[Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md)
states, which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev,
*Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor
elimination within the framework of deterministic models* (model (4), rescaled system (10),
Lemmas 1-3 and Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem field_boundary (β γ δ : ℝ) (q : Fin 2 → ℝ) :
    (q 0 = 0 → field β γ δ q 0 = 0) ∧ (q 1 = 0 → field β γ δ q 1 = 0) ∧
      field β γ δ q 0 + field β γ δ q 1 = (q 0 + γ * q 1) * (1 - q 0 - q 1) - δ * q 1 ∧
      (0 ≤ δ → q ∈ triangle → q 0 + q 1 = 1 → field β γ δ q 0 + field β γ δ q 1 ≤ 0) := by
  have hsum : field β γ δ q 0 + field β γ δ q 1 =
      (q 0 + γ * q 1) * (1 - q 0 - q 1) - δ * q 1 := by
    rw [field_apply_zero, field_apply_one]
    ring
  refine ⟨fun h => ?_, fun h => ?_, hsum, fun hδ hq hs => ?_⟩
  · simp [field_apply_zero, infection, h]
  · simp [field_apply_one, infection, h]
  · rw [hsum, show 1 - q 0 - q 1 = 0 by linarith, mul_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hδ hq.2.1

/-- **Equilibria on the boundary of the quadrant.** Let $\gamma \ne 0$. The origin $O = (0, 0)$,
$A_1 = (1, 0)$ and $A_2 = (0, (\gamma - \delta)/\gamma)$ are equilibria of the rescaled model, and
every equilibrium $(x, y)$ with $x, y \ge 0$ and $x = 0$ or $y = 0$ is one of them. Moreover, for
$\gamma, \delta > 0$,

$$
A_2 \in \Omega \setminus \{O\} \iff \delta < \gamma .
$$

The repository page states "$A_2 \in \Omega$ iff $\gamma > \delta$"; the condition is stated here
for $\Omega \setminus \{O\}$.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem boundary_equilibria (β : ℝ) {γ δ : ℝ} (hγ : γ ≠ 0) :
    field β γ δ 0 = 0 ∧ field β γ δ ![1, 0] = 0 ∧ field β γ δ ![0, (γ - δ) / γ] = 0 ∧
      (∀ q : Fin 2 → ℝ, 0 ≤ q 0 → 0 ≤ q 1 → (q 0 = 0 ∨ q 1 = 0) → field β γ δ q = 0 →
        q = 0 ∨ q = ![1, 0] ∨ q = ![0, (γ - δ) / γ]) ∧
      (0 < γ → 0 < δ → (![0, (γ - δ) / γ] ∈ triangle ∧ ![0, (γ - δ) / γ] ≠ 0 ↔ δ < γ)) := by
  refine ⟨?_, ?_, ?_, fun q hx hy hq h => ?_, fun hγp hδ => ?_⟩
  · ext i; fin_cases i <;> simp [field, infection]
  · ext i; fin_cases i <;> simp [field, infection]
  · ext i
    fin_cases i
    · simp [field, infection]
    · simp [field, infection]
      field_simp
      ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [field_apply_zero] at h0
    rw [field_apply_one] at h1
    simp only [Pi.zero_apply] at h0 h1
    rcases hq with hq | hq
    · have hy' : q 1 * (γ * (1 - q 1) - δ) = 0 := by
        simp [infection, hq] at h1
        linarith
      rcases mul_eq_zero.1 hy' with h' | h'
      · left; ext i; fin_cases i <;> simp [hq, h']
      · right; right
        ext i
        fin_cases i
        · simp [hq]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp
          linarith
    · have hx' : q 0 * (1 - q 0) = 0 := by
        rw [hq] at h0
        simpa only [infection, mul_zero, zero_div, sub_zero, add_zero] using h0
      rcases mul_eq_zero.1 hx' with h' | h'
      · left; ext i; fin_cases i <;> simp [hq, h']
      · right; left
        ext i
        fin_cases i
        · simp; linarith
        · simp [hq]
  · have hy : (γ - δ) / γ < 1 := by
      rw [div_lt_one hγp]; linarith
    constructor
    · rintro ⟨⟨-, h1, -⟩, hne⟩
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have h1' : 0 ≤ γ - δ := (div_nonneg_iff.1 h1).elim (fun h => h.1) (fun h => by linarith)
      rcases h1'.eq_or_lt with h | h
      · exact absurd (by ext i; fin_cases i <;> simp [← h]) hne
      · linarith
    · intro h
      have hpos : 0 < (γ - δ) / γ := div_pos (by linarith) hγp
      refine ⟨⟨by simp, by simpa using hpos.le, by simpa using hy.le⟩, fun h0 => ?_⟩
      have h01 : (γ - δ) / γ = 0 := by simpa using congrFun h0 1
      rcases div_eq_zero_iff.1 h01 with h' | h' <;> linarith

-- The equilibrium equations of an interior state, cleared of denominators.
private theorem field_eq_zero_iff_of_pos (β γ δ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    field β γ δ ![x, y] = 0 ↔
      (1 - x - y) * (x + y) = β * y ∧ β * x + β * γ * y = δ * (x + y) := by
  have hs : x + y ≠ 0 := by positivity
  have key : x * y / (x + y) * (x + y) = x * y := div_mul_cancel₀ _ hs
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [field_apply_zero, field_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply, infection] at h0 h1
    have e1 : (1 - x - y) * (x + y) = β * y := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination (x + y) * h0 + β * key
    refine ⟨e1, ?_⟩
    apply mul_left_cancel₀ hy.ne'
    linear_combination (x + y) * h1 - β * key - γ * y * e1
  · rintro ⟨h1, h2⟩
    have hD' : β * (x * y / (x + y)) = x * (1 - x - y) := by
      rw [← mul_div_assoc, div_eq_iff hs]
      linear_combination (-x) * h1
    ext i
    fin_cases i
    · simp only [field_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, infection, Fin.zero_eta, Fin.isValue]
      rw [hD', sub_self]
    · simp only [field_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, infection, Fin.mk_one, Fin.isValue]
      rw [hD']
      apply mul_left_cancel₀ hs
      linear_combination (x + γ * y) * h1 + y * h2

/-- **Interior equilibria.** Let $\beta > 0$, $\gamma \ne 1$ and

$$
k = \frac{\beta - 1 + \gamma - \delta}{\beta(\gamma - 1)^2}, \qquad
A_3 = \bigl(k(\beta\gamma - \delta),\ k(\delta - \beta)\bigr).
$$

A state $(x, y)$ with $x, y > 0$ is an equilibrium of the rescaled model if and only if it is
$A_3$. Moreover $A_3$ has positive coordinates if and only if $\delta < \beta$,
$\beta\gamma < \delta$ and $\beta + \gamma < 1 + \delta$, or $\beta < \delta < \beta\gamma$ and
$\beta + \gamma > 1 + \delta$;
and then $A_3$ lies in $\Omega$, with $x + y < 1$.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem interior_equilibrium {β γ δ : ℝ} (hβ : 0 < β) (hγ : γ ≠ 1) :
    let k := (β - 1 + γ - δ) / (β * (γ - 1) ^ 2)
    (∀ x y : ℝ, 0 < x → 0 < y →
      (field β γ δ ![x, y] = 0 ↔ x = k * (β * γ - δ) ∧ y = k * (δ - β))) ∧
    (0 < k * (β * γ - δ) ∧ 0 < k * (δ - β) ↔
      (δ < β ∧ β * γ < δ ∧ β + γ < 1 + δ) ∨ (β < δ ∧ δ < β * γ ∧ 1 + δ < β + γ)) ∧
    (0 < k * (β * γ - δ) → 0 < k * (δ - β) →
      ![k * (β * γ - δ), k * (δ - β)] ∈ triangle ∧ k * (β * γ - δ) + k * (δ - β) < 1) := by
  intro k
  have hg : γ - 1 ≠ 0 := sub_ne_zero.2 hγ
  have hD : 0 < β * (γ - 1) ^ 2 :=
    mul_pos hβ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg)))
  have hkD : k * (β * (γ - 1) ^ 2) = β - 1 + γ - δ := div_mul_cancel₀ _ hD.ne'
  have heq := fun x y (hx : 0 < x) (hy : 0 < y) => field_eq_zero_iff_of_pos β γ δ hx hy
  -- The explicit point satisfies both cleared equilibrium equations.
  have hA1 : (1 - k * (β * γ - δ) - k * (δ - β)) * (k * (β * γ - δ) + k * (δ - β)) =
      β * (k * (δ - β)) := by linear_combination (-(k * β)) * hkD
  have hA2 : β * (k * (β * γ - δ)) + β * γ * (k * (δ - β)) =
      δ * (k * (β * γ - δ) + k * (δ - β)) := by ring
  refine ⟨fun x y hx hy => ?_, ?_, fun hx hy => ?_⟩
  · rw [heq x y hx hy]
    have hs : 0 < x + y := add_pos hx hy
    constructor
    · rintro ⟨h1, h2⟩
      -- From the second equation, $x\beta(\gamma - 1) = s(\beta\gamma - \delta)$ and
      -- $y\beta(\gamma - 1) = s(\delta - \beta)$ with $s = x + y$; the first then gives $s$.
      have hx' : x * β * (γ - 1) = (x + y) * (β * γ - δ) := by linear_combination -h2
      have hy' : y * β * (γ - 1) = (x + y) * (δ - β) := by linear_combination h2
      have hs' : (1 - x - y) * (γ - 1) = δ - β := by
        apply mul_left_cancel₀ hs.ne'
        linear_combination (γ - 1) * h1 + hy'
      have hsv : (x + y) * (γ - 1) = (γ - 1) - (δ - β) := by linear_combination -hs'
      constructor
      · apply mul_left_cancel₀ hD.ne'
        have : β * (γ - 1) ^ 2 * x = (γ - 1 - (δ - β)) * (β * γ - δ) := by
          linear_combination (γ - 1) * hx' + (β * γ - δ) * hsv
        rw [this]
        linear_combination (-(β * γ - δ)) * hkD
      · apply mul_left_cancel₀ hD.ne'
        have : β * (γ - 1) ^ 2 * y = (γ - 1 - (δ - β)) * (δ - β) := by
          linear_combination (γ - 1) * hy' + (δ - β) * hsv
        rw [this]
        linear_combination (-(δ - β)) * hkD
    · rintro ⟨rfl, rfl⟩
      exact ⟨hA1, hA2⟩
  · have hsign : ∀ c : ℝ, 0 < k * c ↔ 0 < (β - 1 + γ - δ) * c := by
      intro c
      have : k * c = (β - 1 + γ - δ) * c / (β * (γ - 1) ^ 2) := by
        simp only [k]; ring
      rw [this, div_pos_iff_of_pos_right hD]
    rw [hsign, hsign, mul_pos_iff, mul_pos_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · right; exact ⟨by linarith [h2.2], by linarith [h1.2], by linarith [h1.1]⟩
      · exact absurd h2.1 (by linarith [h1.1])
      · exact absurd h2.1 (by linarith [h1.1])
      · left; exact ⟨by linarith [h2.2], by linarith [h1.2], by linarith [h1.1]⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩
      · exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have hs : 0 < k * (β * γ - δ) + k * (δ - β) := add_pos hx hy
    have hlt : k * (β * γ - δ) + k * (δ - β) < 1 := by
      by_contra hge
      have hge' := not_lt.1 hge
      nlinarith [mul_pos hβ hy]
    exact ⟨⟨by simpa using hx.le, by simpa using hy.le, by simpa using hlt.le⟩, hlt⟩

/-- **Jacobian of the field.** For all real $\beta, \gamma, \delta$ and every state $q = (x, y)$
with $x + y \ne 0$, the rescaled field is differentiable at $q$, with Jacobian matrix

$$
J(x, y) = \begin{pmatrix}
1 - 2x - y - \beta \bigl(\frac{y}{x + y}\bigr)^2 & -x - \beta \bigl(\frac{x}{x + y}\bigr)^2 \\
-\gamma y + \beta \bigl(\frac{y}{x + y}\bigr)^2 &
  \gamma(1 - x - 2y) + \beta \bigl(\frac{x}{x + y}\bigr)^2 - \delta
\end{pmatrix}.
$$

Source: derived here, for the linearizations at the equilibria other than the origin that the
repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md)
classifies, which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev,
*Mathematical modeling of tumor therapy with oncolytic viruses: regimes with complete tumor
elimination within the framework of deterministic models* (model (4), rescaled system (10),
Lemmas 1-3 and Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem hasFDerivAt_field (β γ δ : ℝ) {q : Fin 2 → ℝ} (hq : q 0 + q 1 ≠ 0) :
    HasFDerivAt (field β γ δ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![1 - 2 * q 0 - q 1 - β * (q 1 / (q 0 + q 1)) ^ 2, -q 0 - β * (q 0 / (q 0 + q 1)) ^ 2;
        -(γ * q 1) + β * (q 1 / (q 0 + q 1)) ^ 2,
        γ * (1 - q 0 - 2 * q 1) + β * (q 0 / (q 0 + q 1)) ^ 2 - δ])) q := by
  have hN := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q
  have hA := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hq).comp q (hN.add hA)
  have hI := ((hN.mul hA).mul hinv).congr_of_eventuallyEq (f₁ := fun p => infection (p 0) (p 1))
    (Filter.Eventually.of_forall fun p => by
      simp only [infection, Pi.mul_apply, Function.comp_apply, Pi.add_apply, div_eq_mul_inv])
  have hs2 : (q 0 + q 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun p => field β γ δ p 0) _ q
    simp only [field_apply_zero]
    convert (hN.mul (((hasFDerivAt_const (1 : ℝ) q).sub hN).sub hA)).sub (hI.const_mul β)
      using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · change HasFDerivAt (fun p => field β γ δ p 1) _ q
    simp only [field_apply_one]
    convert ((hA.const_mul γ).mul (((hasFDerivAt_const (1 : ℝ) q).sub hN).sub hA)).add
      (hI.const_mul β) |>.sub (hA.const_mul δ) using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

/-- **Linearization at $A_1 = (1, 0)$.** For all real $\beta, \gamma, \delta$, the rescaled field
is differentiable at $A_1 = (1, 0)$ with Jacobian matrix

$$
J = \begin{pmatrix} -1 & -1 - \beta \\ 0 & \beta - \delta \end{pmatrix},
$$

whose eigenvalues are $-1$ and $\beta - \delta$. So $A_1$ is a stable node if $\delta > \beta$ and
a saddle if $\delta < \beta$, in the trace–determinant classification of the linearization.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem linearization_A₁ (β γ δ : ℝ) :
    HasFDerivAt (field β γ δ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' !![-1, -1 - β; 0, β - δ])) ![1, 0] ∧
    (β < δ → linearType (!![-1, -1 - β; 0, β - δ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![-1, -1 - β; 0, β - δ] : Matrix (Fin 2) (Fin 2) ℝ).det = .stableNode) ∧
    (δ < β → linearType (!![-1, -1 - β; 0, β - δ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![-1, -1 - β; 0, β - δ] : Matrix (Fin 2) (Fin 2) ℝ).det = .saddle) := by
  have htri := linearType_of_triangular (M := !![-1, -1 - β; 0, β - δ]) (Or.inr (by simp))
  refine ⟨?_, fun h => htri.1 (by simp) (by simp; linarith), fun h => htri.2.2.1 ?_⟩
  · convert hasFDerivAt_field β γ δ (q := ![1, 0]) (by simp) using 3
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith

/-- **Linearization at $A_2$.** Let $\gamma > 0$ and $\delta < \gamma$, and let
$A_2 = (0, (\gamma - \delta)/\gamma) \in \Omega \setminus \{O\}$. For every real $\beta$ the
rescaled field is differentiable at $A_2$ with Jacobian matrix

$$
J = \begin{pmatrix} \delta/\gamma - \beta & 0 \\ \beta - (\gamma - \delta) & \delta - \gamma
\end{pmatrix},
$$

whose eigenvalues are $\delta/\gamma - \beta$ and $\delta - \gamma < 0$. So $A_2$ is a stable node
if $\delta < \beta\gamma$ and a saddle if $\delta > \beta\gamma$, in the trace–determinant
classification of the linearization.

The page states the classification for $A_2 \in \Omega$; it is stated here for $\delta < \gamma$,
when $A_2 \in \Omega \setminus \{O\}$ and the field is differentiable at $A_2$.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem linearization_A₂ (β : ℝ) {γ δ : ℝ} (hγ : 0 < γ) (hδγ : δ < γ) :
    HasFDerivAt (field β γ δ) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![δ / γ - β, 0; β - (γ - δ), δ - γ])) ![0, (γ - δ) / γ] ∧
    (δ < β * γ → linearType (!![δ / γ - β, 0; β - (γ - δ), δ - γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![δ / γ - β, 0; β - (γ - δ), δ - γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .stableNode) ∧
    (β * γ < δ → linearType (!![δ / γ - β, 0; β - (γ - δ), δ - γ] : Matrix (Fin 2) (Fin 2) ℝ).trace
      (!![δ / γ - β, 0; β - (γ - δ), δ - γ] : Matrix (Fin 2) (Fin 2) ℝ).det = .saddle) := by
  have hy : 0 < (γ - δ) / γ := div_pos (by linarith) hγ
  have htri := linearType_of_triangular (M := !![δ / γ - β, 0; β - (γ - δ), δ - γ])
    (Or.inl (by simp))
  have h00 : δ / γ - β < 0 ↔ δ < β * γ := by
    rw [sub_neg, div_lt_iff₀ hγ]
  refine ⟨?_, fun h => htri.1 (by simpa using h00.2 h) (by simp; linarith), fun h => htri.2.2.1 ?_⟩
  · convert hasFDerivAt_field β γ δ (q := ![0, (γ - δ) / γ]) (by simpa using hy.ne') using 3
    ext i j
    fin_cases i <;> fin_cases j
    · simp [div_self hy.ne']
      field_simp
      ring
    · simp
    · simp [div_self hy.ne']
      field_simp
      ring
    · simp
      field_simp
      ring
  · have hpos : 0 < δ / γ - β := by
      rw [sub_pos, lt_div_iff₀ hγ]
      linarith
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    nlinarith

/-- **Linearization at the interior equilibrium $A_3$.** Let $\beta, \gamma > 0$ and let $(x, y)$
with $x, y > 0$ be an equilibrium of the rescaled model, the equilibrium $A_3$. The field is
differentiable at $(x, y)$ with Jacobian matrix

$$
J = \begin{pmatrix}
1 - 2x - y - \beta \bigl(\frac{y}{x + y}\bigr)^2 & -x - \beta \bigl(\frac{x}{x + y}\bigr)^2 \\
-\gamma y + \beta \bigl(\frac{y}{x + y}\bigr)^2 &
  \gamma(1 - x - 2y) + \beta \bigl(\frac{x}{x + y}\bigr)^2 - \delta
\end{pmatrix},
$$

of trace $-x - \gamma y < 0$ and determinant $\beta x y (1 - \gamma)/(x + y)$. If $\beta > \delta$,
the linearization is stable: both eigenvalues of $J$ have negative real part, and $A_3$ is a stable
node or a stable focus in the trace–determinant classification. If $\beta < \delta$, $A_3$ is a
saddle.

The repository page calls this equilibrium a node; stated here is its linear stability, as a stable
node or a stable focus.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem linearization_interior {β γ δ x y : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hx : 0 < x)
    (hy : 0 < y) (h : field β γ δ ![x, y] = 0) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 - 2 * x - y - β * (y / (x + y)) ^ 2, -x - β * (x / (x + y)) ^ 2;
        -(γ * y) + β * (y / (x + y)) ^ 2, γ * (1 - x - 2 * y) + β * (x / (x + y)) ^ 2 - δ]
    HasFDerivAt (field β γ δ) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ![x, y] ∧
      J.trace = -x - γ * y ∧ J.det = β * x * y * (1 - γ) / (x + y) ∧
      (δ < β → J.IsHurwitz ∧
        (linearType J.trace J.det = .stableNode ∨ linearType J.trace J.det = .stableFocus)) ∧
      (β < δ → linearType J.trace J.det = .saddle) := by
  intro J
  have hs : 0 < x + y := add_pos hx hy
  have hF : HasFDerivAt (field β γ δ) (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
      ![x, y] := by
    convert hasFDerivAt_field β γ δ (q := ![x, y]) (by simpa using hs.ne') using 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  obtain ⟨e1, e2⟩ := (field_eq_zero_iff_of_pos β γ δ hx hy).1 h
  set u := x / (x + y) with hu_def
  set v := y / (x + y) with hv_def
  have hu : u * (x + y) = x := div_mul_cancel₀ _ hs.ne'
  have hv : v * (x + y) = y := div_mul_cancel₀ _ hs.ne'
  have huv : u + v = 1 := by rw [hu_def, hv_def, ← add_div, div_self hs.ne']
  have hvpos : 0 < v := div_pos hy hs
  have e1' : 1 - (x + y) = β * v := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination e1 - β * hv
  have e2' : β * u + β * γ * v = δ := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination β * hu + β * γ * hv + e2
  have hA : J 0 0 = β * u * v - x := by
    simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    linear_combination e1' - β * v * huv
  have hD : J 1 1 = -(γ * y) - β * u * v := by
    simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    linear_combination γ * e1' + β * u * huv + e2'
  have htr : J.trace = -x - γ * y := by
    rw [Matrix.trace_fin_two, hA, hD]
    linear_combination β * v * huv - β * v * huv
  have hdet : J.det = β * x * y * (1 - γ) / (x + y) := by
    rw [Matrix.det_fin_two, hA, hD]
    have hB : J 0 1 = -x - β * u ^ 2 := by
      simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, hu_def]
    have hC : J 1 0 = -(γ * y) + β * v ^ 2 := by
      simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, hv_def]
    rw [hB, hC]
    have hgoal : β * u * v * (x + y) * (1 - γ) = β * x * y * (1 - γ) / (x + y) := by
      rw [hu_def, hv_def]
      field_simp
    rw [← hgoal]
    linear_combination (β * x * v - β * γ * u * y) * huv - β * v * hu + β * γ * u * hv
  have hb : β * u + β * v = β := by rw [← mul_add, huv, mul_one]
  have hτ : J.trace < 0 := by rw [htr]; nlinarith [mul_pos hγ hy]
  refine ⟨hF, htr, hdet, fun hlt => ?_, fun hlt => ?_⟩
  · have hγ1 : γ < 1 := by
      by_contra hge
      have hge' := not_lt.1 hge
      nlinarith [mul_nonneg (sub_nonneg.2 hge') (mul_pos hβ hvpos).le]
    have hΔ : 0 < J.det := by
      rw [hdet]
      exact div_pos (mul_pos (mul_pos (mul_pos hβ hx) hy) (by linarith)) hs
    exact ⟨(isHurwitz_iff_trace_neg_and_det_pos J).2 ⟨hτ, hΔ⟩,
      isLinearlyStable_iff_linearType.1 (isLinearlyStable_iff.2 ⟨hτ, hΔ⟩)⟩
  · have hγ1 : 1 < γ := by
      by_contra hle
      have hle' := not_lt.1 hle
      nlinarith [mul_nonneg (sub_nonneg.2 hle') (mul_pos hβ hvpos).le]
    have hΔ : J.det < 0 := by
      rw [hdet]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos hβ hx) hy)
        (by linarith)) hs
    exact linearType_eq_saddle_iff.2 hΔ

/-- **Divergence condition for the Dulac function $1/(xy)$.** For all real $\beta, \gamma, \delta$
and $x, y > 0$, let $(x', y')$ be the rescaled field at $(x, y)$ and $D(x, y) = 1/(xy)$. Then

$$
\frac{\partial (D x')}{\partial x} = -\frac{1}{y} + \frac{\beta}{(x + y)^2}, \qquad
\frac{\partial (D y')}{\partial y} = -\frac{\gamma}{x} - \frac{\beta}{(x + y)^2},
$$

so the divergence of $D$ times the field is $-1/y - \gamma/x$, which is negative for $\gamma > 0$.

Source: derived here, for the statement of the repository page [Ratio-dependent oncolytic
virotherapy model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md)
that $D(x, y) = 1/(xy)$ is a Dulac function, which credits [A. S. Novozhilov,
F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical modeling of tumor therapy with
oncolytic viruses: regimes with complete tumor elimination within the framework of deterministic
models* (model (4), rescaled system (10), Lemmas 1-3 and Propositions
1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem dulac_divergence (β γ δ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun x' => field β γ δ ![x', y] 0 / (x' * y)) (-1 / y + β / (x + y) ^ 2) x ∧
      HasDerivAt (fun y' => field β γ δ ![x, y'] 1 / (x * y')) (-γ / x - β / (x + y) ^ 2) y ∧
      (0 < γ → -1 / y + β / (x + y) ^ 2 + (-γ / x - β / (x + y) ^ 2) < 0) := by
  have hs : 0 < x + y := add_pos hx hy
  refine ⟨?_, ?_, fun hγ => ?_⟩
  · have h1 := HasDerivAt.div_const (HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const x (1 : ℝ))
      (hasDerivAt_id x)) (hasDerivAt_const x y)) y
    have h2 := HasDerivAt.inv (HasDerivAt.add (hasDerivAt_id x) (hasDerivAt_const x y))
      (by simpa using hs.ne')
    have hg := HasDerivAt.sub h1 (HasDerivAt.const_mul β h2)
    refine (hg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.add_apply, id_eq]
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds hx] with x' hx'
      have hx0 : x' ≠ 0 := hx'.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have hs0 : x' + y ≠ 0 := (add_pos hx' hy).ne'
      simp only [field_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one, infection,
        Pi.add_apply, Pi.sub_apply, Pi.inv_apply, id_eq]
      field_simp
  · have h1 := HasDerivAt.div_const (HasDerivAt.const_mul γ
      (HasDerivAt.sub (hasDerivAt_const y (1 - x)) (hasDerivAt_id y))) x
    have h2 := HasDerivAt.inv (HasDerivAt.add (hasDerivAt_const y x) (hasDerivAt_id y))
      (by simpa using hs.ne')
    have hg := HasDerivAt.sub (HasDerivAt.add h1 (HasDerivAt.const_mul β h2))
      (hasDerivAt_const y (δ / x))
    refine (hg.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.add_apply, id_eq]
      field_simp
      ring
    · filter_upwards [Ioi_mem_nhds hy] with y' hy'
      have hx0 : x ≠ 0 := hx.ne'
      have hy0 : y' ≠ 0 := hy'.ne'
      have hs0 : x + y' ≠ 0 := (add_pos hx hy').ne'
      simp only [field_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        infection, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, id_eq]
      field_simp
  · have : -1 / y + β / (x + y) ^ 2 + (-γ / x - β / (x + y) ^ 2) = -(1 / y + γ / x) := by ring
    rw [this, neg_neg_iff_pos]
    exact add_pos (one_div_pos.2 hy) (div_pos hγ hx)

end Domains.Biology.CancerGenomics.RatioDependentOncolytic
