/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest

/-!
# Weak-selection fixation in a competitive Lotka–Volterra diffusion

Czuppon and Traulsen (2018) follow a mutant type `X` and a resident type `Y` with common
per-capita birth rate `β` and death rate `γ`. Each individual also dies from competition: an
`X` individual at per-capita rate `x / a + y / b` and a `Y` individual at rate `x / c + y / d`,
where `x = X / M` and `y = Y / M` are the numbers of individuals divided by the system size `M`
and `a, b, c, d > 0` are inverse competition strengths. Individuals reproduce asexually: each
offspring has its parent's type (`X → X + X`, `Y → Y + Y`). Time is measured in the units of the
rates `β` and `γ`, and `M` is the system size of Czuppon and Traulsen, which sets the scale of the
equilibrium population; it is neither the number `2N` of gene copies nor the `2N`-generation
time unit of the conventions of `Domains/Biology/README.md`. The diffusion approximation of
this system (their Eq. (4), driven by two independent Brownian motions) has the generator of
their Eq. (5), with `β_X = β_Y = β` and `γ_X = γ_Y = γ`,

`G f = x (β - γ - x / a - y / b) ∂ₓ f + y (β - γ - x / c - y / d) ∂_y f`
`    + x / (2 M) (β + γ + x / a + y / b) ∂ₓ² f + y / (2 M) (β + γ + x / c + y / d) ∂_y² f`.

The type `X` *fixes* if at some time `y = 0` while `x > 0` (their Definition 1). In the
coordinates `p = x / (x + y)` and `z = x + y`, the mutant frequency of the interior equilibrium
of the deterministic system is `p* = a c (b - d) / (a c (b - d) + b d (c - a))`. Their
Theorem 1 states that under weak selection the fixation probability is
`p + p (1 - p) (1 - p / p*) (1 - d / b) ψ(z) + O((1 - d / b) ^ 2)`, where `ψ` solves the linear
equation of their Eq. (10); their Appendix E singles out the solution with `ψ(z) → 0` as
`z → 0⁺` and `ψ(z) ∼ log z` as `z → ∞`.
`WantedExt.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWanted` states the
theorem with that `ψ`.

## Main definitions

* `generator`: the generator `G` above.
* `IsSolution`: the martingale problem for `G` on the closed quadrant, with compactly
  supported `C²` test functions.
* `fixation`: the event that `X` fixes.
* `coexistenceFrequency`: the frequency `p*`.
* `sizeFactorEquation`, `IsSizeFactor`: Eq. (10), and its solution `ψ` with the two boundary
  behaviours.
* `weakSelectionApprox`: the first-order formula of Theorem 1 (Eq. (9) without its remainder).

## Main results

* `coexistenceFrequency_eq_of_rate_eq`, `coexistenceFrequency_eq_of_isEquilibrium`:
  `p* = x / (x + y)` whenever the per-capita competition rates of the two types agree at
  `(x, y)`, in particular at an interior equilibrium.
* `IsSizeFactor.pos`: `ψ > 0` on `(0, ∞)` (Lemma 1). The proof is a maximum-principle argument,
  not the source's integral representation of `ψ` (their Eq. (31)).
* `weakSelectionApprox_coexistenceFrequency`, `lt_weakSelectionApprox_iff`,
  `strictMonoOn_weakSelectionApprox`: the first-order formula equals `p*` at `p = p*`, exceeds
  the neutral value `p` for `0 < p < 1` with `p < p*` exactly when `b > d`, and increases
  strictly with `a` (Corollary 1 and Eq. (11)).

## References

* P. Czuppon and A. Traulsen, *Fixation probabilities in populations under demographic
  fluctuations*, J. Math. Biol. 77 (2018), 1233–1277, doi:10.1007/s00285-018-1251-9.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), Chapter 5.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal

/-- **Generator of the competitive Lotka–Volterra diffusion** (Czuppon and Traulsen 2018,
Eq. (5), with common birth rate `β` and death rate `γ`). For a test function
`f : ℝ × ℝ → ℝ` and a point `q = (x, y)`, with `∂ₓ` and `∂_y` the partial derivatives
(`deriv` of the restrictions of `f` to the horizontal and vertical lines through `q`) and
Lean's convention `t / 0 = 0`,

`G f (x, y) = x (β - γ - x / a - y / b) ∂ₓ f + y (β - γ - x / c - y / d) ∂_y f`
`    + x / (2 M) (β + γ + x / a + y / b) ∂ₓ² f + y / (2 M) (β + γ + x / c + y / d) ∂_y² f`.

Here `x` and `y` are the numbers of mutant (`X`) and resident (`Y`) individuals divided by
the system size `M`. Each individual gives birth to an offspring of its own type at per-capita
rate `β` and dies at per-capita rate `γ`; an `X` individual also dies from competition at
per-capita rate `x / a + y / b` and a `Y` individual at rate `x / c + y / d`. Time is in the
units of the rates, and `M` is the source's system size, not the number `2N` of gene copies of
`Domains/Biology/README.md`. -/
noncomputable def generator (β γ M a b c d : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 * (β - γ - q.1 / a - q.2 / b) * deriv (fun x => f (x, q.2)) q.1 +
    q.2 * (β - γ - q.1 / c - q.2 / d) * deriv (fun y => f (q.1, y)) q.2 +
    q.1 / (2 * M) * (β + γ + q.1 / a + q.2 / b) *
      deriv (fun x => deriv (fun x' => f (x', q.2)) x) q.1 +
    q.2 / (2 * M) * (β + γ + q.1 / c + q.2 / d) *
      deriv (fun y => deriv (fun y' => f (q.1, y')) y) q.2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `X` solves the **martingale problem for the competitive Lotka–Volterra diffusion** with
birth rate `β`, death rate `γ`, system size `M` and inverse competition strengths
`a, b, c, d` (`generator`), with respect to the filtration `ℱ` and the measure `μ`: the
process `X t = (x t, y t)` of rescaled numbers of mutant and resident individuals takes values
in the closed quadrant `[0, ∞) × [0, ∞)`, has continuous paths, is adapted to `ℱ`, and for
every compactly supported `C²` function `f : ℝ × ℝ → ℝ` the process
`f (X t) - f (X 0) - ∫₀ᵗ generator β γ M a b c d f (X s) ds` is an `ℱ`-martingale. This is the
martingale-problem form (Ethier and Kurtz 1986, Chapter 5) of the stochastic differential
equations of Czuppon and Traulsen (2018), Eq. (4), with common birth and death rates. -/
def IsSolution (β γ M a b c d : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ × ℝ) : Prop :=
  (∀ t ω, 0 ≤ (X t ω).1 ∧ 0 ≤ (X t ω).2) ∧ (∀ ω, Continuous fun t => X t ω) ∧
    StronglyAdapted ℱ X ∧
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), generator β γ M a b c d f (X (Real.toNNReal s) ω)) ℱ μ

/-- **Fixation of the mutant** (Czuppon and Traulsen 2018, Definition 1): the event that at
some time `t` the resident coordinate of `X t = (x t, y t)` is `0` while the mutant
coordinate is positive. -/
def fixation (X : ℝ≥0 → Ω → ℝ × ℝ) : Set Ω :=
  {ω | ∃ t, (X t ω).2 = 0 ∧ 0 < (X t ω).1}

/-- **Coexistence frequency** `p* = a c (b - d) / (a c (b - d) + b d (c - a))` of the
competitive Lotka–Volterra system with inverse competition strengths `a, b, c, d`
(Czuppon and Traulsen 2018, Section 2), with Lean's convention `t / 0 = 0`. If `a, b, c, d`
are nonzero, `b ≠ d`, and the per-capita competition rates `x / a + y / b` and
`x / c + y / d` of the two types agree at a point with `x, y > 0`, as they do at an interior
equilibrium of the deterministic system with common birth and death rates (their Eq. (3)),
then `p*` is the mutant frequency `x / (x + y)` there (`coexistenceFrequency_eq_of_rate_eq`,
`coexistenceFrequency_eq_of_isEquilibrium`). -/
noncomputable def coexistenceFrequency (a b c d : ℝ) : ℝ :=
  a * c * (b - d) / (a * c * (b - d) + b * d * (c - a))

/-- **The equation of the size factor** (Czuppon and Traulsen 2018, Eq. (10)): for
`ψ : ℝ → ℝ`, birth rate `β`, death rate `γ`, system size `M`, inverse competition strength
`d` and a point `z`, the right-hand side of

`0 = z + 1 / M + z ((β - γ) d - z) ψ'(z) - 3 / (z M) ((β + γ) d + z) ψ(z)`
`    + z / (2 M) ((β + γ) d + z) ψ''(z)`,

with `ψ'` and `ψ''` the first and second derivatives (`deriv`) and Lean's convention
`t / 0 = 0`. -/
noncomputable def sizeFactorEquation (β γ M d : ℝ) (ψ : ℝ → ℝ) (z : ℝ) : ℝ :=
  z + 1 / M + z * ((β - γ) * d - z) * deriv ψ z - 3 / (z * M) * ((β + γ) * d + z) * ψ z +
    z / (2 * M) * ((β + γ) * d + z) * deriv (deriv ψ) z

/-- `ψ` is the **size factor** of the weak-selection fixation probability (Czuppon and
Traulsen 2018, Theorem 1 and Appendix E) for birth rate `β`, death rate `γ`, system size `M`
and inverse competition strength `d`: `ψ` is `C²` on `(0, ∞)`, solves Eq. (10)
(`sizeFactorEquation β γ M d ψ z = 0`) at every `z > 0`, tends to `0` as `z → 0⁺`, and is
asymptotically equivalent to `log z` as `z → ∞` (their Eq. (30)). Czuppon and Traulsen single
out the solution of Eq. (10) by these two boundary behaviours and write it as the integral of
their Eq. (31). -/
structure IsSizeFactor (β γ M d : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- `ψ` is twice continuously differentiable on `(0, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 ψ (Ioi 0)
  /-- `ψ` solves Eq. (10) at every `z > 0`. -/
  equation : ∀ z, 0 < z → sizeFactorEquation β γ M d ψ z = 0
  /-- `ψ(z) → 0` as `z → 0⁺`. -/
  tendsto_zero : Tendsto ψ (𝓝[>] 0) (𝓝 0)
  /-- `ψ(z) ∼ log z` as `z → ∞`. -/
  isEquivalent_log : ψ ~[atTop] Real.log

/-- **First-order weak-selection formula** (Czuppon and Traulsen 2018, Eq. (9) without its
remainder): for inverse competition strengths `a, b, c, d`, a function `ψ`, an initial mutant
frequency `p` and an initial rescaled population size `z`,

`p + p (1 - p) (1 - p / p*) (1 - d / b) ψ(z)`,

with `p* = coexistenceFrequency a b c d` and Lean's convention `t / 0 = 0`. -/
noncomputable def weakSelectionApprox (a b c d : ℝ) (ψ : ℝ → ℝ) (p z : ℝ) : ℝ :=
  p + p * (1 - p) * (1 - p / coexistenceFrequency a b c d) * (1 - d / b) * ψ z

/-! ### The coexistence frequency -/

-- The mutant frequency of a point with `x, y > 0` where the per-capita competition rates of
-- the two types agree is the coexistence frequency (Czuppon and Traulsen 2018, Section 2).
theorem coexistenceFrequency_eq_of_rate_eq {a b c d x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hbd : b ≠ d) (hx : 0 < x) (hy : 0 < y)
    (h : x / a + y / b = x / c + y / d) :
    x / (x + y) = coexistenceFrequency a b c d := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  -- the competition balance `x b d (c - a) = y a c (b - d)`
  have hbal : x * (b * d * (c - a)) = y * (a * c * (b - d)) := by
    field_simp at h
    linear_combination h
  have hxy : x + y ≠ 0 := by positivity
  have hden : a * c * (b - d) + b * d * (c - a) ≠ 0 := by
    intro h0
    have h1 : (x + y) * (a * c * (b - d)) = 0 := by linear_combination x * h0 - hbal
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hxy h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact mul_ne_zero ha hc h3
      · exact hbd' h3
  unfold coexistenceFrequency
  rw [div_eq_div_iff hxy hden]
  linear_combination hbal

-- At an interior equilibrium of the deterministic system with common birth rate `β` and death
-- rate `γ` (Czuppon and Traulsen 2018, Eq. (3)), where both per-capita growth rates vanish at
-- a point with `x, y > 0`, the mutant frequency is the coexistence frequency, for nonzero
-- `a, b, c, d` with `b ≠ d`.
theorem coexistenceFrequency_eq_of_isEquilibrium {β γ a b c d x y : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hbd : b ≠ d) (hx : 0 < x) (hy : 0 < y)
    (hX : β - γ - x / a - y / b = 0) (hY : β - γ - x / c - y / d = 0) :
    x / (x + y) = coexistenceFrequency a b c d :=
  coexistenceFrequency_eq_of_rate_eq ha hb hc hd hbd hx hy (by linarith)

-- The reciprocal form `1 / p* = 1 + (b d / (a c)) (c - a) / (b - d)` of the coexistence
-- frequency (Czuppon and Traulsen 2018, Section 3), for `a, c ≠ 0` and `b ≠ d`.
theorem one_div_coexistenceFrequency {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hbd : b ≠ d) :
    1 / coexistenceFrequency a b c d = 1 + b * d / (a * c) * ((c - a) / (b - d)) := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  unfold coexistenceFrequency
  rw [one_div_div]
  field_simp

/-! ### Positivity of the size factor (Lemma 1) -/

-- At a local minimum `x₀` of a function `f` that is continuous at `x₀`, the second derivative
-- `deriv (deriv f) x₀` is nonnegative.
private theorem deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ} (hmin : IsLocalMin f x₀)
    (hc : ContinuousAt f x₀) : 0 ≤ deriv (deriv f) x₀ := by
  by_contra hneg
  push Not at hneg
  have hmax := isStrictLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have hmin' : ∀ᶠ x in 𝓝[≠] x₀, f x₀ ≤ f x := nhdsWithin_le_nhds hmin
  obtain ⟨x, hx₁, hx₂⟩ := (hmin'.and hmax).exists
  exact absurd hx₂ (not_lt.mpr hx₁)

namespace IsSizeFactor

variable {β γ M d : ℝ} {ψ : ℝ → ℝ}

-- No local minimum of the size factor on `(0, ∞)` has a nonpositive value: there Eq. (10)
-- would give `0 ≥ z + 1 / M > 0`.
private theorem not_isLocalMin_of_nonpos (hM : 0 < M) (hβγ : 0 ≤ (β + γ) * d)
    (hψ : IsSizeFactor β γ M d ψ) {z : ℝ} (hz : 0 < z) (hmin : IsLocalMin ψ z)
    (hneg : ψ z ≤ 0) : False := by
  have hcont : ContinuousAt ψ z :=
    hψ.contDiffOn.continuousOn.continuousAt (Ioi_mem_nhds hz)
  have h1 : deriv ψ z = 0 := hmin.deriv_eq_zero
  have h2 : 0 ≤ deriv (deriv ψ) z := deriv_deriv_nonneg_of_isLocalMin hmin hcont
  have heq := hψ.equation z hz
  unfold sizeFactorEquation at heq
  rw [h1] at heq
  have hA : 0 < (β + γ) * d + z := by linarith
  have hc3 : 0 ≤ 3 / (z * M) * ((β + γ) * d + z) := by positivity
  have hterm1 : 0 ≤ -(3 / (z * M) * ((β + γ) * d + z) * ψ z) := by nlinarith
  have hterm2 : 0 ≤ z / (2 * M) * ((β + γ) * d + z) * deriv (deriv ψ) z := by positivity
  have hpos : 0 < z + 1 / M := by positivity
  nlinarith

-- Lemma 1 of Czuppon and Traulsen (2018): the size factor is positive on `(0, ∞)`, for
-- `M > 0` and `(β + γ) d ≥ 0`. The proof is a maximum principle: as `ψ` tends to `0` at `0⁺`
-- and to `∞` at `∞`, a nonpositive value would give a nonpositive local minimum.
theorem pos (hM : 0 < M) (hβγ : 0 ≤ (β + γ) * d) (hψ : IsSizeFactor β γ M d ψ) {z : ℝ}
    (hz : 0 < z) : 0 < ψ z := by
  have hcont : ContinuousOn ψ (Ioi 0) := hψ.contDiffOn.continuousOn
  have htop : Tendsto ψ atTop atTop :=
    hψ.isEquivalent_log.symm.tendsto_atTop Real.tendsto_log_atTop
  -- Step 1: `ψ ≥ 0` on `(0, ∞)`.
  have hnonneg : ∀ w, 0 < w → 0 ≤ ψ w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    -- `ψ > ψ w` at a point `δ ∈ (0, w)` and at a point `R > w`
    obtain ⟨δ, hδ, hδw, hδψ⟩ : ∃ δ, 0 < δ ∧ δ < w ∧ ψ w < ψ δ := by
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ψ w < ψ t ∧ t < w) ∧ 0 < t :=
        ((hψ.tendsto_zero.eventually (lt_mem_nhds hlt)).and
          (nhdsWithin_le_nhds (gt_mem_nhds hw))).and self_mem_nhdsWithin
      obtain ⟨t, ⟨ht₁, ht₂⟩, ht₀⟩ := hev.exists
      exact ⟨t, ht₀, ht₂, ht₁⟩
    obtain ⟨R, hwR, hRψ⟩ : ∃ R, w < R ∧ ψ w < ψ R := by
      obtain ⟨R, hR₁, hR₂⟩ :=
        ((htop.eventually (eventually_gt_atTop (ψ w))).and (eventually_gt_atTop w)).exists
      exact ⟨R, hR₂, hR₁⟩
    -- the minimum of `ψ` on `[δ, R]` is attained inside
    have hsub : Icc δ R ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hδ ht.1
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (hδw.trans hwR).le) (hcont.mono hsub)
    have hmw : ψ m ≤ ψ w := hmin ⟨hδw.le, hwR.le⟩
    have hmδ : m ≠ δ := by
      rintro rfl
      exact lt_irrefl _ (hmw.trans_lt hδψ)
    have hmR : m ≠ R := by
      rintro rfl
      exact lt_irrefl _ (hmw.trans_lt hRψ)
    have hmIoo : m ∈ Ioo δ R := ⟨lt_of_le_of_ne hm.1 (Ne.symm hmδ), lt_of_le_of_ne hm.2 hmR⟩
    have hloc : IsLocalMin ψ m := hmin.isLocalMin (Icc_mem_nhds hmIoo.1 hmIoo.2)
    exact not_isLocalMin_of_nonpos hM hβγ hψ (hδ.trans hmIoo.1) hloc (hmw.trans hlt.le)
  -- Step 2: a zero of `ψ` would be a local minimum.
  refine lt_of_le_of_ne (hnonneg z hz) fun h0 => ?_
  have hloc : IsLocalMin ψ z := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    rw [← h0]
    exact hnonneg t ht
  exact not_isLocalMin_of_nonpos hM hβγ hψ hz hloc h0.symm.le

end IsSizeFactor

/-! ### The first-order formula (Corollary 1 and Eq. (11)) -/

-- At the coexistence frequency the first-order formula is neutral (Czuppon and Traulsen 2018,
-- Section 3.2 and Eq. (11)): for `p* ≠ 0`, `weakSelectionApprox` at `p = p*` equals `p*`.
theorem weakSelectionApprox_coexistenceFrequency {a b c d : ℝ} (ψ : ℝ → ℝ) (z : ℝ)
    (h : coexistenceFrequency a b c d ≠ 0) :
    weakSelectionApprox a b c d ψ (coexistenceFrequency a b c d) z =
      coexistenceFrequency a b c d := by
  simp [weakSelectionApprox, div_self h]

-- Corollary 1, part 1, of Czuppon and Traulsen (2018), for the first-order formula: for
-- `b > 0`, `0 < p < 1`, `p < p*` and `ψ(z) > 0`, the formula exceeds the neutral value `p`
-- exactly when `b > d`.
theorem lt_weakSelectionApprox_iff {a b c d : ℝ} {ψ : ℝ → ℝ} {p z : ℝ} (hb : 0 < b)
    (hp : 0 < p) (hp1 : p < 1) (hpp : p < coexistenceFrequency a b c d) (hψ : 0 < ψ z) :
    p < weakSelectionApprox a b c d ψ p z ↔ d < b := by
  have hps : 0 < coexistenceFrequency a b c d := hp.trans hpp
  have hfac : 0 < p * (1 - p) * (1 - p / coexistenceFrequency a b c d) := by
    have : p / coexistenceFrequency a b c d < 1 := (div_lt_one hps).mpr hpp
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < 1 - p / coexistenceFrequency a b c d := by linarith
    positivity
  unfold weakSelectionApprox
  constructor
  · intro h
    by_contra hdb
    push Not at hdb
    have hs : 1 - d / b ≤ 0 := by
      have : 1 ≤ d / b := (one_le_div hb).mpr hdb
      linarith
    have : p * (1 - p) * (1 - p / coexistenceFrequency a b c d) * (1 - d / b) * ψ z ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac.le hs) hψ.le
    linarith
  · intro h
    have hs : 0 < 1 - d / b := by
      have : d / b < 1 := (div_lt_one hb).mpr h
      linarith
    have : 0 < p * (1 - p) * (1 - p / coexistenceFrequency a b c d) * (1 - d / b) * ψ z := by
      positivity
    linarith

-- The first-order formula with its dependence on `a` made explicit: for `a, c ≠ 0` and
-- `b ≠ d`, it is `p + p (1 - p) (1 - p - p (b d / (b - d)) (1 / a - 1 / c)) (1 - d / b) ψ(z)`.
private theorem weakSelectionApprox_eq {a b c d : ℝ} (ψ : ℝ → ℝ) (p z : ℝ) (ha : a ≠ 0)
    (hc : c ≠ 0) (hbd : b ≠ d) :
    weakSelectionApprox a b c d ψ p z =
      p + p * (1 - p) * (1 - p - p * (b * d / (b - d)) * (1 / a - 1 / c)) * (1 - d / b) *
        ψ z := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have hpstar : p / coexistenceFrequency a b c d =
      p * (1 + b * d / (b - d) * (1 / a - 1 / c)) := by
    rw [div_eq_mul_one_div, one_div_coexistenceFrequency ha hc hbd]
    field_simp
  unfold weakSelectionApprox
  rw [hpstar]
  ring

-- Derivative in `a` of the first-order formula (Czuppon and Traulsen 2018, proof of
-- Corollary 1): for `a > 0`, `b, c ≠ 0` and `b ≠ d` it is `p² (1 - p) ψ(z) d / a²`, which is
-- their `p (1 - p) ψ(z) (p / p*²) d c² (b - d)² / (a c (b - d) + b d (c - a))²` when `p* ≠ 0`.
theorem hasDerivAt_weakSelectionApprox {a b c d : ℝ} (ψ : ℝ → ℝ) (p z : ℝ) (ha : 0 < a)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbd : b ≠ d) :
    HasDerivAt (fun a' => weakSelectionApprox a' b c d ψ p z)
      (p ^ 2 * (1 - p) * ψ z * d / a ^ 2) a := by
  have hbd' : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have heq : (fun a' => weakSelectionApprox a' b c d ψ p z) =ᶠ[𝓝 a] fun a' =>
      p + p * (1 - p) * (1 - p - p * (b * d / (b - d)) * (1 / a' - 1 / c)) * (1 - d / b) *
        ψ z := by
    filter_upwards [Ioi_mem_nhds ha] with a' ha'
    exact weakSelectionApprox_eq ψ p z (ne_of_gt ha') hc hbd
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hinv : HasDerivAt (fun a' : ℝ => 1 / a') (-(a ^ 2)⁻¹) a := by
    simpa [one_div] using hasDerivAt_inv (ne_of_gt ha)
  have h := ((((hinv.sub_const (1 / c)).const_mul (p * (b * d / (b - d)))).const_sub
    (1 - p)).const_mul (p * (1 - p))).mul_const ((1 - d / b) * ψ z) |>.const_add p
  convert h using 1
  · funext a'
    ring
  · field_simp

-- Corollary 1, part 2, of Czuppon and Traulsen (2018), for the first-order formula: for
-- `b, c, d > 0`, `b ≠ d`, `0 < p < 1` and `ψ(z) > 0`, it increases strictly with `a > 0`.
theorem strictMonoOn_weakSelectionApprox {b c d : ℝ} {ψ : ℝ → ℝ} {p z : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hbd : b ≠ d) (hp : 0 < p) (hp1 : p < 1) (hψ : 0 < ψ z) :
    StrictMonoOn (fun a => weakSelectionApprox a b c d ψ p z) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro a ha
    exact (hasDerivAt_weakSelectionApprox ψ p z ha (ne_of_gt hb) (ne_of_gt hc)
      hbd).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    rw [(hasDerivAt_weakSelectionApprox ψ p z ha (ne_of_gt hb) (ne_of_gt hc) hbd).deriv]
    have h1 : 0 < 1 - p := by linarith
    have ha' : (0 : ℝ) < a := ha
    positivity

end Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
