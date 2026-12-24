/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Analysis.Calculus.SaturatingArgmin
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# The two-patch Rosenzweig–MacArthur model with predation-driven dispersal

Immobile prey $x_1, x_2$ and predators $y_1, y_2$ live in two patches. In patch $i$ the prey grows
logistically with rate $r_i$ ($r_1 = 1$, $r_2 = r$) and carrying capacity $K_i$, and is eaten at
the Holling type II rate $a_i x_i y_i / (1 + x_i)$; predators die at rate $d_i$ and leave patch $i$
for patch $j$ at a rate proportional to the predation term in patch $j$, with dispersal constants
$\rho_1, \rho_2$.

* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params` and
  `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.field`: the parameters and the vector
  field on the states $(x_1, y_1, x_2, y_2)$.
* `Domains.Biology.Ecology.TwoPatchPredationDispersal.Params.invariance_and_bounds`: for
  $\rho_1, \rho_2 \ge 0$, every forward solution starting in $\mathbb{R}_+^4$ stays in
  $\mathbb{R}_+^4$, is bounded, and has $\limsup_{t \to \infty} x_i(t) \le K_i$ for $i = 1, 2$.

Predator extinction is in `Domains.Biology.Ecology.TwoPatchPredationDispersalExtinction`, and the
interior equilibrium with equal death rates and its stability are in
`Domains.Biology.Ecology.TwoPatchPredationDispersalStability`.
-/

public section

open Filter Set Topology

namespace Domains.Biology.Ecology.TwoPatchPredationDispersal

open MathlibExt.Analysis.ODE

/-- **Parameters of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal.**
The prey growth rate $r$ in patch $2$ (the prey growth rate in patch $1$ is $1$), the predation
rates $a_1, a_2$, the prey carrying capacities $K_1, K_2$ and the predator death rates $d_1, d_2$,
all positive. The dispersal constants $\rho_1, \rho_2$ are arguments of the vector field rather
than parameters of the model; this arrangement is introduced here.

Source: as defined on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation*][kang2015twopatch] (not read;
unverified). -/
structure Params where
  /-- The prey growth rate $r$ in patch $2$. -/
  r : ℝ
  /-- The predation rate $a_1$ in patch $1$. -/
  a₁ : ℝ
  /-- The predation rate $a_2$ in patch $2$. -/
  a₂ : ℝ
  /-- The prey carrying capacity $K_1$ in patch $1$. -/
  K₁ : ℝ
  /-- The prey carrying capacity $K_2$ in patch $2$. -/
  K₂ : ℝ
  /-- The predator death rate $d_1$ in patch $1$. -/
  d₁ : ℝ
  /-- The predator death rate $d_2$ in patch $2$. -/
  d₂ : ℝ
  r_pos : 0 < r
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂
  K₁_pos : 0 < K₁
  K₂_pos : 0 < K₂
  d₁_pos : 0 < d₁
  d₂_pos : 0 < d₂

namespace Params

variable (P : Params)

-- Without dispersal each patch is main's Rosenzweig–MacArthur model
-- (`Domains.Biology.Ecology.RosenzweigMacArthur`) with half-saturation constant and yield `1`;
-- the dispersal terms couple the patches, so the coupled field is written out here. Main's
-- two-patch additional-food model (`Domains.Biology.Ecology.TwoPatchAdditionalFood`) couples its
-- patches by a one-way predator drift and has additional food, so it is not reused either.
/-- **Vector field of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal.**
For the parameters of the model and dispersal constants $\rho_1, \rho_2$, at the state
$(x_1, y_1, x_2, y_2)$ of prey and predator densities the field is

$$\begin{aligned} x_1' &= x_1 \Big(1 - \frac{x_1}{K_1}\Big) - \frac{a_1 x_1 y_1}{1 + x_1},\\
y_1' &= \frac{a_1 x_1 y_1}{1 + x_1} - d_1 y_1 + \rho_1 \Big(\frac{a_1 x_1 y_1}{1 + x_1}\, y_2 -
\frac{a_2 x_2 y_2}{1 + x_2}\, y_1\Big),\\
x_2' &= r x_2 \Big(1 - \frac{x_2}{K_2}\Big) - \frac{a_2 x_2 y_2}{1 + x_2},\\
y_2' &= \frac{a_2 x_2 y_2}{1 + x_2} - d_2 y_2 + \rho_2 \Big(\frac{a_2 x_2 y_2}{1 + x_2}\, y_1 -
\frac{a_1 x_1 y_1}{1 + x_1}\, y_2\Big). \end{aligned}$$

The quotients have no meaning at states with $x_1 = -1$ or $x_2 = -1$; the results concern states
with $x_1, x_2 > -1$.

Source: as defined on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation*][kang2015twopatch] (not read;
unverified). -/
noncomputable def field (ρ₁ ρ₂ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0 * (1 - z 0 / P.K₁) - P.a₁ * z 0 * z 1 / (1 + z 0),
    P.a₁ * z 0 * z 1 / (1 + z 0) - P.d₁ * z 1 +
      ρ₁ * (P.a₁ * z 0 * z 1 / (1 + z 0) * z 3 - P.a₂ * z 2 * z 3 / (1 + z 2) * z 1),
    P.r * z 2 * (1 - z 2 / P.K₂) - P.a₂ * z 2 * z 3 / (1 + z 2),
    P.a₂ * z 2 * z 3 / (1 + z 2) - P.d₂ * z 3 +
      ρ₂ * (P.a₂ * z 2 * z 3 / (1 + z 2) * z 1 - P.a₁ * z 0 * z 1 / (1 + z 0) * z 3)]

variable {P}

theorem field_apply_zero (ρ₁ ρ₂ : ℝ) (z : Fin 4 → ℝ) :
    P.field ρ₁ ρ₂ z 0 = z 0 * (1 - z 0 / P.K₁) - P.a₁ * z 0 * z 1 / (1 + z 0) := by
  rw [field]; rfl

theorem field_apply_one (ρ₁ ρ₂ : ℝ) (z : Fin 4 → ℝ) :
    P.field ρ₁ ρ₂ z 1 = P.a₁ * z 0 * z 1 / (1 + z 0) - P.d₁ * z 1 +
      ρ₁ * (P.a₁ * z 0 * z 1 / (1 + z 0) * z 3 - P.a₂ * z 2 * z 3 / (1 + z 2) * z 1) := by
  rw [field]; rfl

theorem field_apply_two (ρ₁ ρ₂ : ℝ) (z : Fin 4 → ℝ) :
    P.field ρ₁ ρ₂ z 2 = P.r * z 2 * (1 - z 2 / P.K₂) - P.a₂ * z 2 * z 3 / (1 + z 2) := by
  rw [field]; rfl

theorem field_apply_three (ρ₁ ρ₂ : ℝ) (z : Fin 4 → ℝ) :
    P.field ρ₁ ρ₂ z 3 = P.a₂ * z 2 * z 3 / (1 + z 2) - P.d₂ * z 3 +
      ρ₂ * (P.a₂ * z 2 * z 3 / (1 + z 2) * z 1 - P.a₁ * z 0 * z 1 / (1 + z 0) * z 3) := by
  rw [field]; rfl

/-! ### Derivative of the field -/

-- The Jacobian matrix of the field at a state with `x₁, x₂ ≠ -1`.
theorem hasFDerivAt_field (ρ₁ ρ₂ : ℝ) {z : Fin 4 → ℝ} (h₀ : 1 + z 0 ≠ 0) (h₂ : 1 + z 2 ≠ 0) :
    HasFDerivAt (P.field ρ₁ ρ₂) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![1 - 2 * z 0 / P.K₁ - P.a₁ / (1 + z 0) ^ 2 * z 1, -(P.a₁ * z 0 / (1 + z 0)), 0, 0;
        P.a₁ / (1 + z 0) ^ 2 * z 1 * (1 + ρ₁ * z 3),
          P.a₁ * z 0 / (1 + z 0) - P.d₁ +
            ρ₁ * z 3 * (P.a₁ * z 0 / (1 + z 0) - P.a₂ * z 2 / (1 + z 2)),
          -(ρ₁ * z 1 * z 3 * (P.a₂ / (1 + z 2) ^ 2)),
          ρ₁ * z 1 * (P.a₁ * z 0 / (1 + z 0) - P.a₂ * z 2 / (1 + z 2));
        0, 0, P.r * (1 - 2 * z 2 / P.K₂) - P.a₂ / (1 + z 2) ^ 2 * z 3, -(P.a₂ * z 2 / (1 + z 2));
        -(ρ₂ * z 1 * z 3 * (P.a₁ / (1 + z 0) ^ 2)),
          ρ₂ * z 3 * (P.a₂ * z 2 / (1 + z 2) - P.a₁ * z 0 / (1 + z 0)),
          P.a₂ / (1 + z 2) ^ 2 * z 3 * (1 + ρ₂ * z 1),
          P.a₂ * z 2 / (1 + z 2) - P.d₂ +
            ρ₂ * z 1 * (P.a₂ * z 2 / (1 + z 2) - P.a₁ * z 0 / (1 + z 0))])) z := by
  have hP : ∀ i : Fin 4, HasFDerivAt (fun w : Fin 4 → ℝ => w i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) z :=
    fun i => hasFDerivAt_apply i z
  -- the Holling type II response `s ↦ a s / (1 + s)` has derivative `a / (1 + s)²`
  have hresp : ∀ (a : ℝ) {s : ℝ}, 1 + s ≠ 0 →
      HasDerivAt (fun s => a * s / (1 + s)) (a / (1 + s) ^ 2) s := fun a s hs => by
    convert Real.hasDerivAt_saturating 0 a hs using 1
    · funext u
      ring
    · ring
  have hg₁ := (hresp P.a₁ h₀).comp_hasFDerivAt z (hP 0)
  have hg₂ := (hresp P.a₂ h₂).comp_hasFDerivAt z (hP 2)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · have h := ((hP 0).sub (((hP 0).mul (hP 0)).const_mul (1 / P.K₁))).sub (hg₁.mul (hP 1))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
    · simp only [Fin.zero_eta, Fin.isValue, field_apply_zero, Function.comp_apply, Pi.mul_apply,
        Pi.sub_apply]
      ring
  · have h := ((hg₁.mul (hP 1)).sub ((hP 1).const_mul P.d₁)).add
      (((((hg₁.mul (hP 1)).mul (hP 3)).sub ((hg₂.mul (hP 3)).mul (hP 1)))).const_mul ρ₁)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue, field_apply_one, Function.comp_apply, Pi.mul_apply,
        Pi.sub_apply, Pi.add_apply]
      ring
  · have h := (((hP 2).const_mul P.r).mul (((hasFDerivAt_const 1 z).sub
      ((hP 2).const_mul (1 / P.K₂))))).sub (hg₂.mul (hP 3))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, field_apply_two, Function.comp_apply, Pi.mul_apply,
        Pi.sub_apply]
      ring
  · have h := ((hg₂.mul (hP 3)).sub ((hP 3).const_mul P.d₂)).add
      (((((hg₂.mul (hP 3)).mul (hP 1)).sub ((hg₁.mul (hP 1)).mul (hP 3)))).const_mul ρ₂)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · ext v
      simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
    · simp only [Fin.reduceFinMk, Fin.isValue, field_apply_three, Function.comp_apply, Pi.mul_apply,
        Pi.sub_apply, Pi.add_apply]
      ring

-- The field is `C¹` near every state with `x₁, x₂ ≠ -1`.
theorem contDiffAt_field (ρ₁ ρ₂ : ℝ) {z : Fin 4 → ℝ} (h₀ : 1 + z 0 ≠ 0) (h₂ : 1 + z 2 ≠ 0) :
    ContDiffAt ℝ 1 (P.field ρ₁ ρ₂) z := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ => w i) z :=
    fun i => contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) i z
  have hg₁ : ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ => P.a₁ * w 0 * w 1 / (1 + w 0)) z :=
    ((contDiffAt_const.mul (hc 0)).mul (hc 1)).div (contDiffAt_const.add (hc 0)) h₀
  have hg₂ : ContDiffAt ℝ 1 (fun w : Fin 4 → ℝ => P.a₂ * w 2 * w 3 / (1 + w 2)) z :=
    ((contDiffAt_const.mul (hc 2)).mul (hc 3)).div (contDiffAt_const.add (hc 2)) h₂
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact ((hc 0).mul (contDiffAt_const.sub ((hc 0).div_const _))).sub hg₁
  · exact (hg₁.sub (contDiffAt_const.mul (hc 1))).add
      (contDiffAt_const.mul ((hg₁.mul (hc 3)).sub (hg₂.mul (hc 1))))
  · exact ((contDiffAt_const.mul (hc 2)).mul (contDiffAt_const.sub ((hc 2).div_const _))).sub hg₂
  · exact (hg₂.sub (contDiffAt_const.mul (hc 3))).add
      (contDiffAt_const.mul ((hg₂.mul (hc 1)).sub (hg₁.mul (hc 3))))

/-! ### Solutions starting in the nonnegative orthant -/

-- A function `u` with `u' = c u` on `[0, ∞)` and `u 0 ≥ 0` stays nonnegative, provided `c` is
-- continuous on every interval of `[0, ∞)` on which `u > -1`: at the last time `σ` before a
-- negative value at which `u ≥ 0`, `u σ = 0`, and on a short interval after `σ` on which
-- `u > -1` the linear equation keeps `u` at `0`.
private theorem nonneg_of_hasDerivAt_eq_mul {u c : ℝ → ℝ}
    (hu : ∀ s, 0 ≤ s → HasDerivAt u (c s * u s) s)
    (hc : ∀ α β, 0 ≤ α → (∀ s ∈ Icc α β, -1 < u s) → ContinuousOn c (Icc α β))
    (h0 : 0 ≤ u 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn u (Icc 0 t) := fun s hs =>
    (hu s hs.1).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc 0 t ∩ u ⁻¹' Ici 0 with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hSbdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
  have hσS : sSup S ∈ S := hSc.csSup_mem hSne hSbdd
  set σ := sSup S with hσ
  have hσ0' : 0 ≤ u σ := hσS.2
  have hσt : σ < t := by
    refine lt_of_le_of_ne hσS.1.2 fun h => ?_
    rw [h] at hσ0'
    exact absurd hσ0' (not_le.2 hneg)
  have hafter : ∀ s ∈ Ioc σ t, u s < 0 := fun s hs => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSbdd ⟨⟨hσS.1.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  have hσc : ContinuousAt u σ := (hu σ hσS.1.1).continuousAt
  have hσ0 : u σ = 0 := by
    refine le_antisymm ?_ hσ0'
    refine le_of_tendsto (hσc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi σ))) ?_
    filter_upwards [Ioo_mem_nhdsGT hσt] with s hs using (hafter s ⟨hs.1, hs.2.le⟩).le
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hσc 1 one_pos
  set β := min (σ + η / 2) t with hβ
  have hσβ : σ < β := lt_min (by linarith) hσt
  have hgt : ∀ s ∈ Icc σ β, -1 < u s := fun s hs => by
    have hd : dist s σ < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2.trans (min_le_left _ _)]
    have h := hball hd
    rw [Real.dist_eq, hσ0, sub_zero, abs_lt] at h
    exact h.1
  have hzero := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc
    (hc σ β hσS.1.1 hgt) (fun s hs => hu s (hσS.1.1.trans hs.1)) ⟨le_rfl, hσβ.le⟩ hσ0 β
    ⟨hσβ.le, le_rfl⟩
  exact absurd hzero (hafter β ⟨hσβ, min_le_right _ _⟩).ne

variable {ρ₁ ρ₂ : ℝ} {z : ℝ → Fin 4 → ℝ}

-- Along a forward solution starting in `ℝ⁴₊` every density stays nonnegative: each coordinate
-- solves a linear equation `u' = c u` whose coefficient is continuous while the prey densities
-- stay above `-1`.
theorem nonneg_of_isForwardSolution (hz : IsForwardSolution (P.field ρ₁ ρ₂) z)
    (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ} (ht : 0 ≤ t) (i : Fin 4) : 0 ≤ z t i := by
  have hd : ∀ i : Fin 4, ∀ s, 0 ≤ s → HasDerivAt (fun s => z s i) (P.field ρ₁ ρ₂ (z s) i) s :=
    fun i s hs => hasDerivAt_pi.1 (hz s hs) i
  have hco : ∀ i : Fin 4, ∀ α β : ℝ, 0 ≤ α → ContinuousOn (fun s => z s i) (Icc α β) :=
    fun i α β hα s hs => (hd i s (hα.trans hs.1)).continuousAt.continuousWithinAt
  have hx₁ : ∀ s, 0 ≤ s → 0 ≤ z s 0 := fun s hs =>
    nonneg_of_hasDerivAt_eq_mul (u := fun s => z s 0)
      (c := fun s => 1 - z s 0 / P.K₁ - P.a₁ * z s 1 / (1 + z s 0))
      (fun s hs => (hd 0 s hs).congr_deriv (by simp only [field_apply_zero]; ring))
      (fun α β hα hgt => (continuousOn_const.sub ((hco 0 α β hα).div_const _)).sub
        ((continuousOn_const.mul (hco 1 α β hα)).div (continuousOn_const.add (hco 0 α β hα))
          fun s hs => (by linarith [hgt s hs] : (0 : ℝ) < 1 + z s 0).ne'))
      (h0 0) hs
  have hx₂ : ∀ s, 0 ≤ s → 0 ≤ z s 2 := fun s hs =>
    nonneg_of_hasDerivAt_eq_mul (u := fun s => z s 2)
      (c := fun s => P.r * (1 - z s 2 / P.K₂) - P.a₂ * z s 3 / (1 + z s 2))
      (fun s hs => (hd 2 s hs).congr_deriv (by simp only [field_apply_two]; ring))
      (fun α β hα hgt => (continuousOn_const.mul (continuousOn_const.sub
        ((hco 2 α β hα).div_const _))).sub
        ((continuousOn_const.mul (hco 3 α β hα)).div (continuousOn_const.add (hco 2 α β hα))
          fun s hs => (by linarith [hgt s hs] : (0 : ℝ) < 1 + z s 2).ne'))
      (h0 2) hs
  have hne₀ : ∀ α β : ℝ, 0 ≤ α → ∀ s ∈ Icc α β, 1 + z s 0 ≠ 0 := fun α β hα s hs =>
    (by linarith [hx₁ s (hα.trans hs.1)] : (0 : ℝ) < 1 + z s 0).ne'
  have hne₂ : ∀ α β : ℝ, 0 ≤ α → ∀ s ∈ Icc α β, 1 + z s 2 ≠ 0 := fun α β hα s hs =>
    (by linarith [hx₂ s (hα.trans hs.1)] : (0 : ℝ) < 1 + z s 2).ne'
  have hg₁ : ∀ α β : ℝ, 0 ≤ α →
      ContinuousOn (fun s => P.a₁ * z s 0 / (1 + z s 0)) (Icc α β) := fun α β hα =>
    (continuousOn_const.mul (hco 0 α β hα)).div (continuousOn_const.add (hco 0 α β hα))
      (hne₀ α β hα)
  have hg₂ : ∀ α β : ℝ, 0 ≤ α →
      ContinuousOn (fun s => P.a₂ * z s 2 / (1 + z s 2)) (Icc α β) := fun α β hα =>
    (continuousOn_const.mul (hco 2 α β hα)).div (continuousOn_const.add (hco 2 α β hα))
      (hne₂ α β hα)
  fin_cases i
  · exact hx₁ t ht
  · exact nonneg_of_hasDerivAt_eq_mul (u := fun s => z s 1)
      (c := fun s => P.a₁ * z s 0 / (1 + z s 0) - P.d₁ +
        ρ₁ * (P.a₁ * z s 0 / (1 + z s 0) * z s 3 - P.a₂ * z s 2 / (1 + z s 2) * z s 3))
      (fun s hs => (hd 1 s hs).congr_deriv (by simp only [field_apply_one]; ring))
      (fun α β hα _ => ((hg₁ α β hα).sub continuousOn_const).add (continuousOn_const.mul
        (((hg₁ α β hα).mul (hco 3 α β hα)).sub ((hg₂ α β hα).mul (hco 3 α β hα)))))
      (h0 1) ht
  · exact hx₂ t ht
  · exact nonneg_of_hasDerivAt_eq_mul (u := fun s => z s 3)
      (c := fun s => P.a₂ * z s 2 / (1 + z s 2) - P.d₂ +
        ρ₂ * (P.a₂ * z s 2 / (1 + z s 2) * z s 1 - P.a₁ * z s 0 / (1 + z s 0) * z s 1))
      (fun s hs => (hd 3 s hs).congr_deriv (by simp only [field_apply_three]; ring))
      (fun α β hα _ => ((hg₂ α β hα).sub continuousOn_const).add (continuousOn_const.mul
        (((hg₂ α β hα).mul (hco 1 α β hα)).sub ((hg₁ α β hα).mul (hco 1 α β hα)))))
      (h0 3) ht

/-! ### Bounds on the densities -/

-- Along a forward solution starting in `ℝ⁴₊`, the prey density in patch 1 never exceeds the larger
-- of its initial value and `K₁`.
theorem prey₁_le_max (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ}
    (ht : 0 ≤ t) : z t 0 ≤ max (z 0 0) P.K₁ :=
  ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0) (f := fun s => z s 0)
    (fun s hs => hasDerivAt_pi.1 (hz s hs) 0) (le_max_left _ _) (fun s hs h1 _ => by
      have hx := nonneg_of_isForwardSolution hz h0 hs 0
      have hy := nonneg_of_isForwardSolution hz h0 hs 1
      have hK : P.K₁ < z s 0 := (le_max_right _ _).trans_lt h1
      have hlog : z s 0 * (1 - z s 0 / P.K₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx
        (by rw [sub_nonpos, one_le_div P.K₁_pos]; exact hK.le)
      have hpred : 0 ≤ P.a₁ * z s 0 * z s 1 / (1 + z s 0) := by have := P.a₁_pos; positivity
      rw [field_apply_zero, zero_mul]
      linarith) t ht

-- Along a forward solution starting in `ℝ⁴₊`, the prey density in patch 2 never exceeds the larger
-- of its initial value and `K₂`.
theorem prey₂_le_max (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ}
    (ht : 0 ≤ t) : z t 2 ≤ max (z 0 2) P.K₂ :=
  ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := 0) (f := fun s => z s 2)
    (fun s hs => hasDerivAt_pi.1 (hz s hs) 2) (le_max_left _ _) (fun s hs h1 _ => by
      have hx := nonneg_of_isForwardSolution hz h0 hs 2
      have hy := nonneg_of_isForwardSolution hz h0 hs 3
      have hK : P.K₂ < z s 2 := (le_max_right _ _).trans_lt h1
      have hlog : P.r * z s 2 * (1 - z s 2 / P.K₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg P.r_pos.le hx)
          (by rw [sub_nonpos, one_le_div P.K₂_pos]; exact hK.le)
      have hpred : 0 ≤ P.a₂ * z s 2 * z s 3 / (1 + z s 2) := by have := P.a₂_pos; positivity
      rw [field_apply_two, zero_mul]
      linarith) t ht

-- Along a forward solution starting in `ℝ⁴₊`, the prey density in patch 1 is eventually at most
-- `K₁ + ε`, for every `ε > 0`.
theorem eventually_prey₁_le (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, z t 0 ≤ P.K₁ + ε := by
  have hK := P.K₁_pos
  refine BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0) (f := fun t => z t 0)
    (c := (P.K₁ + ε) * ε / P.K₁) (by positivity) (fun t ht => hasDerivAt_pi.1 (hz t ht.le) 0)
    fun t ht hle => ?_
  have hx := nonneg_of_isForwardSolution hz h0 ht.le 0
  have hy := nonneg_of_isForwardSolution hz h0 ht.le 1
  have hpred : 0 ≤ P.a₁ * z t 0 * z t 1 / (1 + z t 0) := by have := P.a₁_pos; positivity
  have hlog : z t 0 * (1 - z t 0 / P.K₁) ≤ -((P.K₁ + ε) * ε / P.K₁) := by
    have heq : z t 0 * (1 - z t 0 / P.K₁) = -(z t 0 * (z t 0 - P.K₁) / P.K₁) := by
      field_simp
      ring
    rw [heq, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul hle (by linarith) hε.le hx) hK.le
  rw [field_apply_zero]
  linarith

-- Along a forward solution starting in `ℝ⁴₊`, the prey density in patch 2 is eventually at most
-- `K₂ + ε`, for every `ε > 0`.
theorem eventually_prey₂_le (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, z t 2 ≤ P.K₂ + ε := by
  have hK := P.K₂_pos
  have hr := P.r_pos
  refine BarrierDissipation.eventually_le_of_deriv_le (t₀ := 0) (f := fun t => z t 2)
    (c := P.r * ((P.K₂ + ε) * ε / P.K₂)) (by positivity)
    (fun t ht => hasDerivAt_pi.1 (hz t ht.le) 2) fun t ht hle => ?_
  have hx := nonneg_of_isForwardSolution hz h0 ht.le 2
  have hy := nonneg_of_isForwardSolution hz h0 ht.le 3
  have hpred : 0 ≤ P.a₂ * z t 2 * z t 3 / (1 + z t 2) := by have := P.a₂_pos; positivity
  have hlog : z t 2 * (1 - z t 2 / P.K₂) ≤ -((P.K₂ + ε) * ε / P.K₂) := by
    have heq : z t 2 * (1 - z t 2 / P.K₂) = -(z t 2 * (z t 2 - P.K₂) / P.K₂) := by
      field_simp
      ring
    rw [heq, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul hle (by linarith) hε.le hx) hK.le
  have := mul_le_mul_of_nonneg_left hlog hr.le
  rw [field_apply_two]
  nlinarith

-- The prey densities have `limsup xᵢ ≤ Kᵢ` along a forward solution starting in `ℝ⁴₊`.
theorem limsup_prey_le (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) :
    limsup (fun t => z t 0) atTop ≤ P.K₁ ∧ limsup (fun t => z t 2) atTop ≤ P.K₂ := by
  have hb : ∀ i : Fin 4, IsCoboundedUnder (· ≤ ·) atTop (fun t => z t i) := fun i =>
    (isBoundedUnder_of_eventually_ge (a := 0) ((eventually_ge_atTop 0).mono fun t ht =>
      nonneg_of_isForwardSolution hz h0 ht i)).isCoboundedUnder_le
  exact ⟨le_of_forall_pos_le_add fun ε hε => limsup_le_of_le (hb 0) (eventually_prey₁_le hz h0 hε),
    le_of_forall_pos_le_add fun ε hε => limsup_le_of_le (hb 2) (eventually_prey₂_le hz h0 hε)⟩

-- Forward solutions starting in `ℝ⁴₊` are bounded on `[0, ∞)`. The prey densities are bounded by
-- `prey₁_le_max` and `prey₂_le_max`. For the predators: if `ρ₁, ρ₂ > 0`, the dispersal terms
-- cancel in `W = ρ₂ (x₁ + y₁) + ρ₁ (x₂ + y₂)`, and `W' ≤ C - m W` with `m = min d₁ d₂`; if
-- `ρ₂ = 0`, patch 2 has no dispersal term, so `x₂ + y₂` is bounded, and then so is
-- `x₁ + y₁ / (1 + ρ₁ Y₂)` for a bound `Y₂` on `y₂`; if `ρ₁ = 0`, symmetrically.
theorem bounded_of_isForwardSolution (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) :
    ∃ B, ∀ t, 0 ≤ t → ‖z t‖ ≤ B := by
  have hd : ∀ i : Fin 4, ∀ s, 0 ≤ s → HasDerivAt (fun s => z s i) (P.field ρ₁ ρ₂ (z s) i) s :=
    fun i s hs => hasDerivAt_pi.1 (hz s hs) i
  have hn : ∀ s, 0 ≤ s → ∀ i, 0 ≤ z s i := fun s hs i => nonneg_of_isForwardSolution hz h0 hs i
  set X₁ := max (z 0 0) P.K₁ with hX₁
  set X₂ := max (z 0 2) P.K₂ with hX₂
  have hX₁0 : 0 < X₁ := P.K₁_pos.trans_le (le_max_right _ _)
  have hx₁ : ∀ s, 0 ≤ s → z s 0 ≤ X₁ := fun s hs => prey₁_le_max hz h0 hs
  have hx₂ : ∀ s, 0 ≤ s → z s 2 ≤ X₂ := fun s hs => prey₂_le_max hz h0 hs
  have hlog₁ : ∀ s, 0 ≤ s → z s 0 * (1 - z s 0 / P.K₁) ≤ z s 0 := fun s hs => by
    have := hn s hs 0
    have : 0 ≤ z s 0 * (z s 0 / P.K₁) := by have := P.K₁_pos; positivity
    nlinarith
  have hlog₂ : ∀ s, 0 ≤ s → P.r * z s 2 * (1 - z s 2 / P.K₂) ≤ P.r * z s 2 := fun s hs => by
    have := hn s hs 2
    have : 0 ≤ P.r * z s 2 * (z s 2 / P.K₂) := by have := P.K₂_pos; have := P.r_pos; positivity
    nlinarith
  have hφ₁ : ∀ s, 0 ≤ s → 0 ≤ P.a₁ * z s 0 / (1 + z s 0) := fun s hs => by
    have := hn s hs 0; have := P.a₁_pos; positivity
  have hφ₂ : ∀ s, 0 ≤ s → 0 ≤ P.a₂ * z s 2 / (1 + z s 2) := fun s hs => by
    have := hn s hs 2; have := P.a₂_pos; positivity
  obtain ⟨Y₁, Y₂, hY⟩ : ∃ Y₁ Y₂ : ℝ, ∀ t, 0 ≤ t → z t 1 ≤ Y₁ ∧ z t 3 ≤ Y₂ := by
    rcases hρ₂.eq_or_lt with h₂ | h₂
    · subst h₂
      set c₂ := max (z 0 2 + z 0 3) ((P.r + P.d₂) * X₂ / P.d₂) with hc₂
      have hV₂ : ∀ t, 0 ≤ t → z t 2 + z t 3 ≤ c₂ := fun t ht =>
        ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -P.d₂) (f := fun s => z s 2 + z s 3)
          (fun s hs => (hd 2 s hs).add (hd 3 s hs)) (le_max_left _ _) (fun s hs _ _ => by
            have hc : (P.r + P.d₂) * X₂ ≤ P.d₂ * c₂ := by
              rw [← div_le_iff₀' P.d₂_pos]; exact le_max_right _ _
            have k := mul_le_mul_of_nonneg_left (hx₂ s hs) (add_pos P.r_pos P.d₂_pos).le
            have := hlog₂ s hs
            rw [field_apply_two, field_apply_three]
            nlinarith) t ht
      have hc₂0 : 0 ≤ c₂ := (add_nonneg (h0 2) (h0 3)).trans (le_max_left _ _)
      set κ := 1 / (1 + ρ₁ * c₂) with hκ
      have hκ0 : 0 < κ := by positivity
      have hκ1 : κ * (1 + ρ₁ * c₂) = 1 := by rw [hκ]; field_simp
      set c₁ := max (z 0 0 + κ * z 0 1) ((1 + P.d₁) * X₁ / P.d₁) with hc₁
      have hV₁ : ∀ t, 0 ≤ t → z t 0 + κ * z t 1 ≤ c₁ := fun t ht =>
        ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -P.d₁)
          (f := fun s => z s 0 + κ * z s 1) (fun s hs => (hd 0 s hs).add ((hd 1 s hs).const_mul κ))
          (le_max_left _ _) (fun s hs _ _ => by
            have h1' := hn s hs 1
            have h3' := hn s hs 3
            have hy₂ : z s 3 ≤ c₂ := by linarith [hV₂ s hs, hn s hs 2]
            have hc : (1 + P.d₁) * X₁ ≤ P.d₁ * c₁ := by
              rw [← div_le_iff₀' P.d₁_pos]; exact le_max_right _ _
            have hF : P.field ρ₁ 0 (z s) 0 + κ * P.field ρ₁ 0 (z s) 1 =
                z s 0 * (1 - z s 0 / P.K₁) +
                  P.a₁ * z s 0 / (1 + z s 0) * z s 1 * (κ * (1 + ρ₁ * z s 3) - 1) -
                  κ * P.d₁ * z s 1 - κ * ρ₁ * (P.a₂ * z s 2 / (1 + z s 2)) * z s 3 * z s 1 := by
              rw [field_apply_zero, field_apply_one]
              ring
            rw [hF]
            have k1 : κ * (1 + ρ₁ * z s 3) - 1 ≤ 0 := by
              nlinarith [mul_le_mul_of_nonneg_left hy₂ hρ₁]
            have k2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ₁ s hs) h1') k1
            have k3 : 0 ≤ κ * ρ₁ * (P.a₂ * z s 2 / (1 + z s 2)) * z s 3 * z s 1 :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ0.le hρ₁) (hφ₂ s hs)) h3') h1'
            have k4 := mul_le_mul_of_nonneg_left (hx₁ s hs) (by linarith [P.d₁_pos] :
              (0 : ℝ) ≤ 1 + P.d₁)
            nlinarith [hlog₁ s hs]) t ht
      refine ⟨c₁ / κ, c₂, fun t ht => ⟨?_, by linarith [hV₂ t ht, hn t ht 2]⟩⟩
      rw [le_div_iff₀ hκ0]
      linarith [hV₁ t ht, hn t ht 0]
    · rcases hρ₁.eq_or_lt with h₁ | h₁
      · subst h₁
        set c₁ := max (z 0 0 + z 0 1) ((1 + P.d₁) * X₁ / P.d₁) with hc₁
        have hV₁ : ∀ t, 0 ≤ t → z t 0 + z t 1 ≤ c₁ := fun t ht =>
          ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -P.d₁) (f := fun s => z s 0 + z s 1)
            (fun s hs => (hd 0 s hs).add (hd 1 s hs)) (le_max_left _ _) (fun s hs _ _ => by
              have hc : (1 + P.d₁) * X₁ ≤ P.d₁ * c₁ := by
                rw [← div_le_iff₀' P.d₁_pos]; exact le_max_right _ _
              have k := mul_le_mul_of_nonneg_left (hx₁ s hs) (by linarith [P.d₁_pos] :
                (0 : ℝ) ≤ 1 + P.d₁)
              have := hlog₁ s hs
              rw [field_apply_zero, field_apply_one]
              nlinarith) t ht
        have hc₁0 : 0 ≤ c₁ := (add_nonneg (h0 0) (h0 1)).trans (le_max_left _ _)
        set κ := 1 / (1 + ρ₂ * c₁) with hκ
        have hκ0 : 0 < κ := by positivity
        have hκ1 : κ * (1 + ρ₂ * c₁) = 1 := by rw [hκ]; field_simp
        set c₂ := max (z 0 2 + κ * z 0 3) ((P.r + P.d₂) * X₂ / P.d₂) with hc₂
        have hV₂ : ∀ t, 0 ≤ t → z t 2 + κ * z t 3 ≤ c₂ := fun t ht =>
          ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -P.d₂)
            (f := fun s => z s 2 + κ * z s 3)
            (fun s hs => (hd 2 s hs).add ((hd 3 s hs).const_mul κ))
            (le_max_left _ _) (fun s hs _ _ => by
              have h1' := hn s hs 1
              have h3' := hn s hs 3
              have hy₁ : z s 1 ≤ c₁ := by linarith [hV₁ s hs, hn s hs 0]
              have hc : (P.r + P.d₂) * X₂ ≤ P.d₂ * c₂ := by
                rw [← div_le_iff₀' P.d₂_pos]; exact le_max_right _ _
              have hF : P.field 0 ρ₂ (z s) 2 + κ * P.field 0 ρ₂ (z s) 3 =
                  P.r * z s 2 * (1 - z s 2 / P.K₂) +
                    P.a₂ * z s 2 / (1 + z s 2) * z s 3 * (κ * (1 + ρ₂ * z s 1) - 1) -
                    κ * P.d₂ * z s 3 - κ * ρ₂ * (P.a₁ * z s 0 / (1 + z s 0)) * z s 1 * z s 3 := by
                rw [field_apply_two, field_apply_three]
                ring
              rw [hF]
              have k1 : κ * (1 + ρ₂ * z s 1) - 1 ≤ 0 := by
                nlinarith [mul_le_mul_of_nonneg_left hy₁ hρ₂]
              have k2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ₂ s hs) h3') k1
              have k3 : 0 ≤ κ * ρ₂ * (P.a₁ * z s 0 / (1 + z s 0)) * z s 1 * z s 3 :=
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hκ0.le hρ₂) (hφ₁ s hs)) h1') h3'
              have k4 := mul_le_mul_of_nonneg_left (hx₂ s hs) (add_pos P.r_pos P.d₂_pos).le
              nlinarith [hlog₂ s hs]) t ht
        refine ⟨c₁, c₂ / κ, fun t ht => ⟨by linarith [hV₁ t ht, hn t ht 0], ?_⟩⟩
        rw [le_div_iff₀ hκ0]
        linarith [hV₂ t ht, hn t ht 2]
      · set m := min P.d₁ P.d₂ with hm
        have hm0 : 0 < m := lt_min P.d₁_pos P.d₂_pos
        set C := ρ₂ * (1 + m) * X₁ + ρ₁ * (P.r + m) * X₂ with hC
        set c := max (ρ₂ * (z 0 0 + z 0 1) + ρ₁ * (z 0 2 + z 0 3)) (C / m) with hc
        have hW : ∀ t, 0 ≤ t → ρ₂ * (z t 0 + z t 1) + ρ₁ * (z t 2 + z t 3) ≤ c := fun t ht =>
          ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (L := -m)
            (f := fun s => ρ₂ * (z s 0 + z s 1) + ρ₁ * (z s 2 + z s 3))
            (fun s hs => (((hd 0 s hs).add (hd 1 s hs)).const_mul ρ₂).add
              (((hd 2 s hs).add (hd 3 s hs)).const_mul ρ₁))
            (le_max_left _ _) (fun s hs _ _ => by
              have hCm : C ≤ m * c := by rw [← div_le_iff₀' hm0]; exact le_max_right _ _
              have hF : ρ₂ * (P.field ρ₁ ρ₂ (z s) 0 + P.field ρ₁ ρ₂ (z s) 1) +
                  ρ₁ * (P.field ρ₁ ρ₂ (z s) 2 + P.field ρ₁ ρ₂ (z s) 3) =
                  ρ₂ * (z s 0 * (1 - z s 0 / P.K₁) - P.d₁ * z s 1) +
                    ρ₁ * (P.r * z s 2 * (1 - z s 2 / P.K₂) - P.d₂ * z s 3) := by
                rw [field_apply_zero, field_apply_one, field_apply_two, field_apply_three]
                ring
              rw [hF]
              have k1 := mul_le_mul_of_nonneg_left (hlog₁ s hs) hρ₂
              have k2 := mul_le_mul_of_nonneg_left (hlog₂ s hs) hρ₁
              have k3 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (min_le_left P.d₁ P.d₂) (hn s hs 1)) hρ₂
              have k4 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (min_le_right P.d₁ P.d₂) (hn s hs 3)) hρ₁
              have k5 := mul_le_mul_of_nonneg_left (hx₁ s hs)
                (mul_nonneg hρ₂ (by linarith : (0 : ℝ) ≤ 1 + m))
              have k6 := mul_le_mul_of_nonneg_left (hx₂ s hs)
                (mul_nonneg hρ₁ (by linarith [P.r_pos] : (0 : ℝ) ≤ P.r + m))
              nlinarith) t ht
        refine ⟨c / ρ₂, c / ρ₁, fun t ht => ⟨?_, ?_⟩⟩
        · rw [le_div_iff₀ h₂]
          nlinarith [hW t ht, hn t ht 0, hn t ht 2, hn t ht 3, mul_nonneg hρ₁ (hn t ht 2),
            mul_nonneg hρ₁ (hn t ht 3), mul_nonneg hρ₂ (hn t ht 0)]
        · rw [le_div_iff₀ h₁]
          nlinarith [hW t ht, hn t ht 0, hn t ht 1, hn t ht 2, mul_nonneg hρ₂ (hn t ht 0),
            mul_nonneg hρ₂ (hn t ht 1), mul_nonneg hρ₁ (hn t ht 2)]
  refine ⟨max (max X₁ X₂) (max Y₁ Y₂), fun t ht => ?_⟩
  have hB : 0 ≤ max (max X₁ X₂) (max Y₁ Y₂) :=
    (hX₁0.le.trans (le_max_left _ _)).trans (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hn t ht i)]
  fin_cases i
  · exact (hx₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hY t ht).1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hx₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hY t ht).2.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Invariance and boundedness in the two-patch predation-driven dispersal model.** For the
parameters of the model (prey growth rates $1$ and $r$, predation rates $a_1, a_2$, carrying
capacities $K_1, K_2$ and predator death rates $d_1, d_2$) and dispersal constants
$\rho_1, \rho_2 \ge 0$, let $(x_1, y_1, x_2, y_2)$ be a solution of the model on $[0, \infty)$
with $x_1(0), y_1(0), x_2(0), y_2(0) \ge 0$. Then $(x_1, y_1, x_2, y_2)$ stays in
$\mathbb{R}_+^4$, it is bounded on $[0, \infty)$, and $\limsup_{t \to \infty} x_i(t) \le K_i$
for $i = 1, 2$.

The statement concerns the solutions defined on all of $[0, \infty)$; that every solution from
$\mathbb{R}_+^4$ exists for all time is not stated here.

Source: as stated on the repository page
[Stability of the two-patch Rosenzweig–MacArthur model with predation-driven dispersal](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/predator-dispersal-driven-by-predation-strength/stability-of-the-two-patch-rosenzweig-macarthur-model-with-predation-driven-dispersal.md),
which credits [Y. Kang, S. K. Sasmal and K. Messan, *A two-patch prey-predator model with
dispersal in predators driven by the strength of predation* (Theorem 2.1 (basic properties and
single-patch dynamics))][kang2015twopatch] (not read; unverified). -/
theorem invariance_and_bounds (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hz : IsForwardSolution (P.field ρ₁ ρ₂) z) (h0 : ∀ i, 0 ≤ z 0 i) :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ z t i) ∧ (∃ B, ∀ t, 0 ≤ t → ‖z t‖ ≤ B) ∧
      limsup (fun t => z t 0) atTop ≤ P.K₁ ∧ limsup (fun t => z t 2) atTop ≤ P.K₂ :=
  ⟨fun _ ht i => nonneg_of_isForwardSolution hz h0 ht i,
    bounded_of_isForwardSolution hρ₁ hρ₂ hz h0, limsup_prey_le hz h0⟩

end Params

end Domains.Biology.Ecology.TwoPatchPredationDispersal
