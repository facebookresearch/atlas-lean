/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Domains.Biology.Dynamics.LotkaVolterra
import MathlibExt.Analysis.Control.Barbalat
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.LyapunovIntegral
import MathlibExt.Analysis.ODE.ScalarLinearForcing
import MathlibExt.Analysis.ODE.ScalarLinearNonnegativity
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The damped predator–prey model

Prey `x` and predators `y` evolve by

  `x' = δ - α x - β x y`,   `y' = γ x y - σ y`,

with positive parameters `α, β, γ, δ, σ`: the prey growth term of the Lotka–Volterra model is
replaced by a constant inflow `δ` and a linear loss `α x`. Put `a = γ δ / σ - α`. The vector field
vanishes exactly at the predator-free equilibrium `(δ / α, 0)` and at the coexistence equilibrium
`(σ / γ, a / β)`, which lies in the open positive quadrant exactly when `γ δ > α σ`, coincides
with `(δ / α, 0)` when `γ δ = α σ` and has a negative second coordinate when `γ δ < α σ`. Along
every solution on `[0, ∞)`, the closed and the open positive quadrants are forward invariant, and
a solution starting in the open quadrant converges to `(σ / γ, a / β)` when `γ δ > α σ` and to
`(δ / α, 0)` when `γ δ ≤ α σ`.

## Main results

* `threshold_dynamics`: the equilibria, the threshold `γ δ = α σ`, the invariance of the
  quadrants and the convergence of solutions on either side of the threshold.

## Implementation notes

Solutions are pairs of functions with two-sided derivatives at every `t ≥ 0`, as in
`Domains.Biology.Dynamics.LotkaVolterra`. Existence of solutions is not proved here.

The quadrants are invariant because `y' = (γ x - σ) y`
(`ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul`,
`ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add`) and `x' = -(α + β y) x + δ` with
`δ > 0` (`ScalarLinearForcing.pos_of_hasDerivAt_eq_mul_add_of_nonneg` and its nonnegative
version).

For `A, C ≥ 0` the Lotka–Volterra first integral `V(x, y) = γ x - C log x + β y - A log y`
(`MathlibExt.Biology.Dynamics.LotkaVolterra.firstIntegral`) has, along a positive solution, the
derivative `(γ - C / x) (δ - α x) + β y (C - σ) - A (γ x - σ)`. With `A = a` and `C = σ` (the
Volterra function (5) of the source) this is `-(γ² δ / σ) (x - σ / γ)² / x`, its equation (6).
With `A = 0` and `C = γ δ / α` (the function of its §6) it is
`-α γ (x - δ / α)² / x + β (γ δ / α - σ) y`, at most `-α γ (x - δ / α)² / x` when
`γ δ ≤ α σ`. In both cases `V` does not increase, so its sublevel sets bound `x` and `y`, and
`MathlibExt.Analysis.ODE.LyapunovIntegral.tendsto_of_dissipation` gives `x → σ / γ`,
respectively `x → δ / α`. Then `x'` has a bounded derivative, so it is Lipschitz on `[0, ∞)`, and
Barbălat's lemma (`MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith`) gives
`x' → 0`. As `y = (δ - α x - x') / (β x)`, `y` converges to `(δ - α x̄) / (β x̄)`, where `x̄` is
the limit of `x`. The source argues with ω-limit sets instead (its Theorem 1).

After the substitution `x = (δ / α) S`, `y = (γ δ / (α β)) I` the system becomes the normalized
SIR model with bilinear incidence `(γ δ / α) S I`, birth and death rate `α` and recovery rate
`σ - α` of `Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability`, whose theorems
assume a nonnegative recovery rate, that is `σ ≥ α`. The results here need no relation between
`σ` and `α`.

## References

* [S. Koshkin and I. Meyers, *Harmonic Oscillators of Mathematical Biology: Many Faces of a
  Predator-Prey Model*][koshkin2022harmonic]: the model (1) (p. 1), its equilibria and the
  invariance of the first quadrant (§1, p. 2), the Volterra function (5) and its derivative (6)
  (§4, p. 7), Theorem 2 (§5, p. 8) and the transcritical bifurcation to predator extinction
  (§6, p. 9).
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.PopulationDynamics.DampedPredatorPrey

open MathlibExt.Biology.Dynamics.LotkaVolterra (firstIntegral firstIntegral_equilibrium_le)
open MathlibExt.Analysis.ODE.LyapunovIntegral (lyapunovIntegral_nonneg lyapunovIntegral_id
  mul_one_sub_div_nonneg tendsto_of_dissipation)

variable {α β γ δ σ : ℝ} {x y : ℝ → ℝ}

/-! ### Positivity of solutions -/

-- The predator density solves `y' = (γ x - σ) y`, so it stays positive.
private theorem predator_pos
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (γ * x t * y t - σ * y t) t) (hy0 : 0 < y 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < y t :=
  MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul
    (g := fun s => γ * x s - σ) (fun s hs => by convert hy s hs using 1; ring)
    (fun s hs _ => ((continuousAt_const.mul (hx s hs).continuousAt).sub
      continuousAt_const).continuousWithinAt) hy0 ht

-- The prey density solves `x' = -(α + β y) x + δ` with an inflow `δ ≥ 0`, so it stays positive.
private theorem prey_pos (hδ : 0 ≤ δ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (γ * x t * y t - σ * y t) t) (hx0 : 0 < x 0) {T : ℝ}
    (hT : 0 ≤ T) : 0 < x T := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) (f := y)
    fun s hs => (hy s hs.1).continuousAt.continuousWithinAt
  refine MathlibExt.Analysis.ODE.ScalarLinearForcing.pos_of_hasDerivAt_eq_mul_add_of_nonneg
    (g := fun s => -α - β * y s) (h := fun _ => δ) (K := α + |β| * M) hT
    (fun s hs => by convert hx s hs.1 using 1; ring) (fun _ _ _ => hδ) (fun s hs _ => ?_) hx0
  have h1 : |β * y s| ≤ |β| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM s hs) (abs_nonneg β)
  linarith [le_abs_self (β * y s)]

-- With `y(0) ≥ 0`, the predator density stays nonnegative.
private theorem predator_nonneg
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (γ * x t * y t - σ * y t) t) (hy0 : 0 ≤ y 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ y t :=
  MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add
    (g := fun s => γ * x s - σ) (h := fun _ => 0) (fun s hs => by convert hy s hs using 1; ring)
    (fun s hs => ((continuousAt_const.mul (hx s hs).continuousAt).sub
      continuousAt_const).continuousWithinAt) (fun _ _ _ => rfl) hy0 ht

-- With `x(0) ≥ 0` and `y ≥ 0`, the prey density stays nonnegative.
private theorem prey_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → 0 ≤ y t) (hx0 : 0 ≤ x 0) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ x T :=
  MathlibExt.Analysis.ODE.ScalarLinearForcing.nonneg_of_hasDerivAt_eq_mul_add_of_nonneg
    (g := fun s => -α - β * y s) (h := fun _ => δ) (K := 0) hT
    (fun s hs => by convert hx s hs.1 using 1; ring) (fun _ _ _ => hδ)
    (fun s hs _ => by nlinarith [mul_nonneg hβ (hy s hs.1)]) hx0

/-! ### The Lyapunov functions -/

-- Derivative of the Lotka–Volterra first integral `γ x - C log x + β y - A log y` along a
-- positive solution of the damped system. The computation is adapted from the proof of
-- `hasDerivAt_firstIntegral` in `Domains/Biology/Dynamics/LotkaVolterra.lean`.
private theorem hasDerivAt_lyapunov {A C t : ℝ}
    (hxt : HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hyt : HasDerivAt y (γ * x t * y t - σ * y t) t) (hxpos : 0 < x t) (hypos : 0 < y t) :
    HasDerivAt (fun s => firstIntegral A β C γ (x s) (y s))
      ((γ - C / x t) * (δ - α * x t) + β * y t * (C - σ) - A * (γ * x t - σ)) t := by
  have h := (((hxt.const_mul γ).sub ((hxt.log hxpos.ne').const_mul C)).add
    (hyt.const_mul β)).sub ((hyt.log hypos.ne').const_mul A)
  convert h using 1
  · funext s
    simp only [firstIntegral, Pi.sub_apply, Pi.add_apply]
  · field_simp
    ring

-- `b - b log (b / c) ≤ c z - b log z` for `b, c, z > 0`: the Volterra function
-- `z - a - a log (z / a)` with `a = b / c` is nonnegative.
private theorem sub_mul_log_div_le {b c z : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < z) :
    b - b * log (b / c) ≤ c * z - b * log z := by
  have ha : 0 < b / c := div_pos hb hc
  have h := lyapunovIntegral_nonneg (φ := id) continuousOn_id (fun _ h => h)
    (strictMono_id.strictMonoOn _) ha hz
  rw [lyapunovIntegral_id ha hz, log_div hz.ne' ha.ne'] at h
  have h2 : c * (z - b / c - b / c * (log z - log (b / c))) =
      c * z - b * log z - (b - b * log (b / c)) := by
    field_simp
    ring
  nlinarith [mul_nonneg hc.le h]

-- On the sublevel set `c z - b log z ≤ D` (with `b, c, z > 0`),
-- `z ≤ 2 (D - b + b log (2 b / c)) / c`.
private theorem le_of_mul_sub_mul_log_le {b c z D : ℝ} (hb : 0 < b) (hc : 0 < c) (hz : 0 < z)
    (h : c * z - b * log z ≤ D) : z ≤ 2 * (D - b + b * log (2 * b / c)) / c := by
  have hs : 0 < 2 * b / c := by positivity
  have h1 := log_le_sub_one_of_pos (div_pos hz hs)
  rw [log_div hz.ne' hs.ne'] at h1
  have h2 : b * (z / (2 * b / c)) = c * z / 2 := by
    field_simp
  rw [le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]

/-! ### Convergence -/

-- If a nonnegative function `W` decreases at least at the rate `k (x - x₀) (1 - x₀ / x)` along a
-- positive bounded solution, then the solution converges to `(x₀, (δ - α x₀) / (β x₀))`.
private theorem tendsto_of_lyapunov (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (hσ : 0 < σ) {X Y k x₀ : ℝ} (hk : 0 < k) (hx₀ : 0 < x₀)
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t)
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (γ * x t * y t - σ * y t) t)
    (hxpos : ∀ t, 0 ≤ t → 0 < x t) (hypos : ∀ t, 0 ≤ t → 0 < y t)
    (hX : ∀ t, 0 ≤ t → x t ≤ X) (hY : ∀ t, 0 ≤ t → y t ≤ Y) {W W' : ℝ → ℝ}
    (hW : ∀ t, 0 ≤ t → HasDerivAt W (W' t) t) (hW0 : ∀ t, 0 ≤ t → 0 ≤ W t)
    (hW' : ∀ t, 0 ≤ t → W' t ≤ -(k * ((x t - x₀) * (1 - x₀ / x t)))) :
    Tendsto (fun t => (x t, y t)) atTop (𝓝 (x₀, (δ - α * x₀) / (β * x₀))) := by
  have hX0 : 0 < X := (hxpos 0 le_rfl).trans_le (hX 0 le_rfl)
  have hY0 : 0 < Y := (hypos 0 le_rfl).trans_le (hY 0 le_rfl)
  -- bounds on the solution and on its derivative
  have hxy : ∀ t, 0 ≤ t → x t * y t ≤ X * Y := fun t ht =>
    mul_le_mul (hX t ht) (hY t ht) (hypos t ht).le hX0.le
  set U : ℝ := δ + α * X + β * (X * Y) with hU
  have hu : ∀ t, 0 ≤ t → |δ - α * x t - β * x t * y t| ≤ U := by
    intro t ht
    have h1 := hxpos t ht
    have h2 := hypos t ht
    have h3 : α * x t ≤ α * X := mul_le_mul_of_nonneg_left (hX t ht) hα.le
    have h4 : β * (x t * y t) ≤ β * (X * Y) := mul_le_mul_of_nonneg_left (hxy t ht) hβ.le
    have h5 : 0 < α * x t := mul_pos hα h1
    have h6 : 0 < β * (x t * y t) := mul_pos hβ (mul_pos h1 h2)
    rw [abs_le]
    constructor <;> nlinarith
  have hxlim : Tendsto x atTop (𝓝 x₀) :=
    (tendsto_of_dissipation (φ := id) (fun _ h => h) (strictMono_id.strictMonoOn _) hx₀ hk
      (fun t ht => (hx t ht).hasDerivWithinAt) hxpos hu (fun t ht => (hW t ht).hasDerivWithinAt)
      hW0 hW').1
  refine hxlim.prodMk_nhds ?_
  -- `x'` has a bounded derivative, so Barbălat's lemma gives `x' → 0`
  set u : ℝ → ℝ := fun t => δ - α * x t - β * x t * y t with hudef
  set V : ℝ := γ * (X * Y) + σ * Y with hV
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u
      (-(α * u t) - β * (u t * y t + x t * (γ * x t * y t - σ * y t))) t := by
    intro t ht
    have h := ((hasDerivAt_const t δ).sub ((hx t ht).const_mul α)).sub
      (((hx t ht).mul (hy t ht)).const_mul β)
    convert h using 1
    · funext s
      simp only [hudef, Pi.sub_apply, Pi.mul_apply]
      ring
    · simp only [hudef]
      ring
  set K : ℝ := α * U + β * (U * Y + X * V) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ t, 0 ≤ t →
      |-(α * u t) - β * (u t * y t + x t * (γ * x t * y t - σ * y t))| ≤ K := by
    intro t ht
    have h1 := hxpos t ht
    have h2 := hypos t ht
    have hut : |u t| ≤ U := hu t ht
    have hyt : |γ * x t * y t - σ * y t| ≤ V := by
      have h3 : γ * (x t * y t) ≤ γ * (X * Y) := mul_le_mul_of_nonneg_left (hxy t ht) hγ.le
      have h4 : σ * y t ≤ σ * Y := mul_le_mul_of_nonneg_left (hY t ht) hσ.le
      have h5 : 0 < γ * (x t * y t) := mul_pos hγ (mul_pos h1 h2)
      have h6 : 0 < σ * y t := mul_pos hσ h2
      rw [abs_le]
      constructor <;> nlinarith
    have hw : |u t * y t + x t * (γ * x t * y t - σ * y t)| ≤
        |u t| * y t + x t * |γ * x t * y t - σ * y t| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos h2, abs_of_pos h1])
    calc |-(α * u t) - β * (u t * y t + x t * (γ * x t * y t - σ * y t))|
        ≤ |-(α * u t)| + |β * (u t * y t + x t * (γ * x t * y t - σ * y t))| := abs_sub _ _
      _ = α * |u t| + β * |u t * y t + x t * (γ * x t * y t - σ * y t)| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
      _ ≤ α * U + β * (U * Y + X * V) := by
          gcongr
          calc |u t * y t + x t * (γ * x t * y t - σ * y t)|
              ≤ |u t| * y t + x t * |γ * x t * y t - σ * y t| := hw
            _ ≤ U * Y + X * V := by
                gcongr
                · exact hY t ht
                · exact hX t ht
  have hlip : LipschitzOnWith (Real.toNNReal K) u (Ici 0) :=
    (convex_Ici 0).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hu' t ht).hasDerivWithinAt) fun t ht => by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK0, Real.norm_eq_abs]
        exact hbound t ht
  have hu0 : Tendsto u atTop (𝓝 0) :=
    MetaMathlibExt.tendsto_zero_of_hasDerivAt_of_lipschitzOnWith hxlim hx hlip
  -- `y = (δ - α x - x') / (β x)`
  have heq : ∀ᶠ t in atTop, (δ - α * x t - u t) / (β * x t) = y t := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := hxpos t ht
    simp only [hudef]
    field_simp
    ring
  have hlim : Tendsto (fun t => (δ - α * x t - u t) / (β * x t)) atTop
      (𝓝 ((δ - α * x₀ - 0) / (β * x₀))) :=
    ((tendsto_const_nhds.sub (hxlim.const_mul α)).sub hu0).div (hxlim.const_mul β)
      (by positivity)
  rw [sub_zero] at hlim
  exact hlim.congr' heq

/-! ### The threshold theorem -/

/-- **Threshold dynamics of the damped predator–prey model.** Let
$\alpha, \beta, \gamma, \delta, \sigma > 0$ and $a = \gamma\delta/\sigma - \alpha$, and consider the
system $x' = \delta - \alpha x - \beta x y$, $y' = \gamma x y - \sigma y$.

1. Its vector field $(\delta - \alpha x - \beta x y, \gamma x y - \sigma y)$ vanishes exactly at
   the predator-free equilibrium $(\delta/\alpha, 0)$ and at the coexistence equilibrium
   $p_* = (\sigma/\gamma, a/\beta)$.
2. If $\gamma\delta > \alpha\sigma$, then $a > 0$; if $\gamma\delta = \alpha\sigma$, then
   $p_* = (\delta/\alpha, 0)$; and if $\gamma\delta < \alpha\sigma$, then $a/\beta < 0$.
3. Let $x, y : \mathbb{R} \to \mathbb{R}$ have derivatives
   $x'(t) = \delta - \alpha x(t) - \beta x(t) y(t)$ and $y'(t) = \gamma x(t) y(t) - \sigma y(t)$
   at every $t \ge 0$ (two-sided at $t = 0$). If $x(0) \ge 0$ and $y(0) \ge 0$, then
   $x(t) \ge 0$ and $y(t) \ge 0$ for every $t \ge 0$. If $x(0) > 0$ and $y(0) > 0$, then
   $x(t) > 0$ and $y(t) > 0$ for every $t \ge 0$; moreover $(x(t), y(t)) \to p_*$ as
   $t \to \infty$ if $\gamma\delta > \alpha\sigma$, and $(x(t), y(t)) \to (\delta/\alpha, 0)$
   as $t \to \infty$ if $\gamma\delta \le \alpha\sigma$.

Source: [S. Koshkin and I. Meyers, *Harmonic Oscillators of Mathematical Biology: Many Faces of a
Predator-Prey Model* (§1, p. 2: the two equilibria, $a > 0$ when $\gamma\delta > \alpha\sigma$
and the invariance of the first quadrant; Theorem 2, p. 8: the attraction of $p_*$ when
$\gamma\delta > \alpha\sigma$; §6, p. 9: the merger of the equilibria at $a = 0$, the
equilibrium $p_*$ below the $x$-axis when $a < 0$, and the attraction of $(\delta/\alpha, 0)$
when $\gamma\delta \le \alpha\sigma$)][koshkin2022harmonic]. The invariance of the open
quadrant is derived here. -/
theorem threshold_dynamics (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) (hσ : 0 < σ)
    {a : ℝ} (ha : a = γ * δ / σ - α) :
    (∀ p : ℝ × ℝ, (δ - α * p.1 - β * p.1 * p.2 = 0 ∧ γ * p.1 * p.2 - σ * p.2 = 0) ↔
      p = (δ / α, 0) ∨ p = (σ / γ, a / β)) ∧
    (α * σ < γ * δ → 0 < a) ∧ (γ * δ = α * σ → (σ / γ, a / β) = (δ / α, (0 : ℝ))) ∧
    (γ * δ < α * σ → a / β < 0) ∧
    ∀ x y : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt x (δ - α * x t - β * x t * y t) t) →
      (∀ t, 0 ≤ t → HasDerivAt y (γ * x t * y t - σ * y t) t) →
      (0 ≤ x 0 → 0 ≤ y 0 → ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t) ∧
      (0 < x 0 → 0 < y 0 → (∀ t, 0 ≤ t → 0 < x t ∧ 0 < y t) ∧
        (α * σ < γ * δ → Tendsto (fun t => (x t, y t)) atTop (𝓝 (σ / γ, a / β))) ∧
        (γ * δ ≤ α * σ → Tendsto (fun t => (x t, y t)) atTop (𝓝 (δ / α, 0)))) := by
  subst ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- the equilibria
    rintro ⟨u, v⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : v * (γ * u - σ) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with hv | hu
      · left
        subst hv
        refine ⟨?_, rfl⟩
        field_simp
        linarith
      · right
        have hu' : u = σ / γ := by
          field_simp
          linarith
        subst hu'
        refine ⟨rfl, ?_⟩
        field_simp at h1 ⊢
        linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · constructor
        · field_simp
          ring
        · ring
      · constructor <;> field_simp <;> ring
  · -- above the threshold, `a > 0`
    intro h
    rw [sub_pos, lt_div_iff₀ hσ]
    linarith
  · -- at the threshold the equilibria merge
    intro h
    simp only [Prod.mk.injEq]
    constructor
    · rw [div_eq_div_iff hγ.ne' hα.ne']
      linarith
    · rw [h]
      field_simp
      ring
  · -- below the threshold, `a / β < 0`
    intro h
    refine div_neg_of_neg_of_pos ?_ hβ
    rw [sub_neg, div_lt_iff₀ hσ]
    linarith
  · -- solutions
    intro x y hx hy
    refine ⟨fun hx0 hy0 t ht => ?_, fun hx0 hy0 => ?_⟩
    · have hynn : ∀ s, 0 ≤ s → 0 ≤ y s := fun s hs => predator_nonneg hx hy hy0 hs
      exact ⟨prey_nonneg hα.le hβ.le hδ.le hx hynn hx0 ht, hynn t ht⟩
    have hypos : ∀ t, 0 ≤ t → 0 < y t := fun t ht => predator_pos hx hy hy0 ht
    have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht => prey_pos hδ.le hx hy hx0 ht
    refine ⟨fun t ht => ⟨hxpos t ht, hypos t ht⟩, ?_, ?_⟩
    · -- above the threshold: the Volterra function `γ x - σ log x + β y - a log y`
      intro hR
      set a : ℝ := γ * δ / σ - α with ha
      have ha0 : 0 < a := by
        rw [ha, sub_pos, lt_div_iff₀ hσ]
        linarith
      set V : ℝ → ℝ := fun s => firstIntegral a β σ γ (x s) (y s) with hVdef
      set V' : ℝ → ℝ := fun s =>
        (γ - σ / x s) * (δ - α * x s) + β * y s * (σ - σ) - a * (γ * x s - σ) with hV'def
      have hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t := fun t ht =>
        hasDerivAt_lyapunov (hx t ht) (hy t ht) (hxpos t ht) (hypos t ht)
      have hk : 0 < γ ^ 2 * δ / σ := by positivity
      have hx₀ : 0 < σ / γ := div_pos hσ hγ
      have hV'eq : ∀ t, 0 ≤ t →
          V' t = -(γ ^ 2 * δ / σ * ((x t - σ / γ) * (1 - σ / γ / x t))) := by
        intro t ht
        have h1 := hxpos t ht
        simp only [hV'def, ha]
        field_simp
        ring
      have hV'nonpos : ∀ t, 0 ≤ t → V' t ≤ 0 := by
        intro t ht
        rw [hV'eq t ht, neg_nonpos]
        exact mul_nonneg hk.le (mul_one_sub_div_nonneg (φ := id) (fun _ h => h)
          (strictMono_id.strictMonoOn _) hx₀ (hxpos t ht))
      have hVle : ∀ t, 0 ≤ t → V t ≤ V 0 := by
        intro t ht
        have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) le_rfl ht
          (fun s hs => (hV s hs).hasDerivWithinAt) fun s hs => by
            simpa using hV'nonpos s (le_rfl.trans hs.1)
        simpa using this
      -- the sublevel set `V ≤ V 0` bounds the solution
      have hsplit : ∀ t, V t = (γ * x t - σ * log (x t)) + (β * y t - a * log (y t)) := by
        intro t
        simp only [hVdef, firstIntegral]
        ring
      have hxb : ∀ t, 0 ≤ t → γ * x t - σ * log (x t) ≤ V 0 - (a - a * log (a / β)) := by
        intro t ht
        have := sub_mul_log_div_le ha0 hβ (hypos t ht)
        linarith [hsplit t, hVle t ht]
      have hyb : ∀ t, 0 ≤ t → β * y t - a * log (y t) ≤ V 0 - (σ - σ * log (σ / γ)) := by
        intro t ht
        have := sub_mul_log_div_le hσ hγ (hxpos t ht)
        linarith [hsplit t, hVle t ht]
      have hlim := tendsto_of_lyapunov hα hβ hγ hδ hσ hk hx₀ hx hy hxpos hypos
        (fun t ht => le_of_mul_sub_mul_log_le hσ hγ (hxpos t ht) (hxb t ht))
        (fun t ht => le_of_mul_sub_mul_log_le ha0 hβ (hypos t ht) (hyb t ht))
        (W := fun t => V t - firstIntegral a β σ γ (σ / γ) (a / β))
        (fun t ht => (hV t ht).sub_const _)
        (fun t ht => sub_nonneg.2 (firstIntegral_equilibrium_le ha0 hβ hσ hγ (hxpos t ht)
          (hypos t ht)))
        (fun t ht => (hV'eq t ht).le)
      have hy₀ : (δ - α * (σ / γ)) / (β * (σ / γ)) = a / β := by
        rw [ha]
        field_simp
      rwa [hy₀] at hlim
    · -- at or below the threshold: `γ x - (γ δ / α) log x + β y`
      intro hR
      set b : ℝ := γ * δ / α with hb
      have hb0 : 0 < b := by positivity
      have hbσ : b ≤ σ := by
        rw [hb, div_le_iff₀ hα]
        linarith
      set V : ℝ → ℝ := fun s => firstIntegral 0 β b γ (x s) (y s) with hVdef
      set V' : ℝ → ℝ := fun s =>
        (γ - b / x s) * (δ - α * x s) + β * y s * (b - σ) - 0 * (γ * x s - σ) with hV'def
      have hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t := fun t ht =>
        hasDerivAt_lyapunov (hx t ht) (hy t ht) (hxpos t ht) (hypos t ht)
      have hk : 0 < α * γ := mul_pos hα hγ
      have hx₀ : 0 < δ / α := div_pos hδ hα
      have hV'le : ∀ t, 0 ≤ t → V' t ≤ -(α * γ * ((x t - δ / α) * (1 - δ / α / x t))) := by
        intro t ht
        have h1 := hxpos t ht
        have h2 : (γ - b / x t) * (δ - α * x t) =
            -(α * γ * ((x t - δ / α) * (1 - δ / α / x t))) := by
          rw [hb]
          field_simp
          ring
        have h3 : β * y t * (b - σ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hβ (hypos t ht)).le (by linarith)
        simp only [hV'def]
        linarith
      have hV'nonpos : ∀ t, 0 ≤ t → V' t ≤ 0 := by
        intro t ht
        refine (hV'le t ht).trans ?_
        rw [neg_nonpos]
        exact mul_nonneg hk.le (mul_one_sub_div_nonneg (φ := id) (fun _ h => h)
          (strictMono_id.strictMonoOn _) hx₀ (hxpos t ht))
      have hVle : ∀ t, 0 ≤ t → V t ≤ V 0 := by
        intro t ht
        have := MathlibExt.Analysis.ODE.BarrierDissipation.le_sub_of_deriv_le (c := 0) le_rfl ht
          (fun s hs => (hV s hs).hasDerivWithinAt) fun s hs => by
            simpa using hV'nonpos s (le_rfl.trans hs.1)
        simpa using this
      have hsplit : ∀ t, V t = (γ * x t - b * log (x t)) + β * y t := by
        intro t
        simp only [hVdef, firstIntegral]
        ring
      have hxmin : ∀ t, 0 ≤ t → b - b * log (b / γ) ≤ γ * x t - b * log (x t) :=
        fun t ht => sub_mul_log_div_le hb0 hγ (hxpos t ht)
      have hxb : ∀ t, 0 ≤ t → γ * x t - b * log (x t) ≤ V 0 := by
        intro t ht
        have := mul_pos hβ (hypos t ht)
        linarith [hsplit t, hVle t ht]
      have hyb : ∀ t, 0 ≤ t → y t ≤ (V 0 - (b - b * log (b / γ))) / β := by
        intro t ht
        rw [le_div_iff₀ hβ]
        linarith [hsplit t, hVle t ht, hxmin t ht]
      have hlim := tendsto_of_lyapunov hα hβ hγ hδ hσ hk hx₀ hx hy hxpos hypos
        (fun t ht => le_of_mul_sub_mul_log_le hb0 hγ (hxpos t ht) (hxb t ht)) hyb
        (W := fun t => V t - (b - b * log (b / γ)))
        (fun t ht => (hV t ht).sub_const _)
        (fun t ht => by
          have := mul_pos hβ (hypos t ht)
          linarith [hsplit t, hxmin t ht])
        hV'le
      have hy₀ : (δ - α * (δ / α)) / (β * (δ / α)) = 0 := by
        field_simp
        ring
      rwa [hy₀] at hlim

end Domains.Biology.PopulationDynamics.DampedPredatorPrey
