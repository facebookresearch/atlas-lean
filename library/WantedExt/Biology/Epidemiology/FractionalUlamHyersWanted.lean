/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ulam–Hyers stability of fractional-order compartmental models

This module records the fixed-point argument for Caputo and Atangana–Baleanu–Caputo initial value
problems on a finite time interval. Approximate solutions are stated in their integrated form: an
additive residual bounded by `ζ` is inserted before applying the corresponding fractional integral.
For a sufficiently regular trajectory this is the integral form of saying that the fractional
derivative differs from the vector field by at most `ζ`.

## References

* T.-Q. Tang, R. Jan, E. Bonyah, Z. Shah and E. Alzahrani, "Qualitative analysis of the
  transmission dynamics of dengue with the effect of memory, reinfection, and vaccination",
  Computational and Mathematical Methods in Medicine 2022 (2022) 7893570, Eqs. (17)–(22) and
  (31)–(37), Theorem 4, Definitions 4–5, Lemma 2 and Theorem 5,
  https://doi.org/10.1155/2022/7893570.
* A. Selvam et al., "Ulam–Hyers stability of tuberculosis and COVID-19 co-infection model under
  Atangana–Baleanu fractal-fractional operator", Scientific Reports 13 (2023) 9012,
  Definitions 1–3 and Theorems 1–4, https://doi.org/10.1038/s41598-023-35624-4.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.FractionalUlamHyersWanted

open Filter MeasureTheory Set
open scoped Topology

/-- A finite vector of compartment values.

Source: Tang et al. (2022), the state vector in Eqs. (17)–(22). -/
abbrev State (n : ℕ) := Fin n → ℝ

/-- A time-indexed compartment trajectory.

Source: Tang et al. (2022), the function space before Definition 4. -/
abbrev Trajectory (n : ℕ) := ℝ → State n

/-- Continuity of a trajectory on `[0, τ]`.

Source: Tang et al. (2022), the Banach space `𝒳 = C([0, τ]; ℝⁿ)` before Definition 4. -/
def IsContinuousTrajectory {n : ℕ} (τ : ℝ) (P : Trajectory n) : Prop :=
  ContinuousOn P (Icc 0 τ)

/-- Uniform closeness by `c` on `[0, τ]`, the pointwise form of a sup-norm bound.

Source: Tang et al. (2022), Definitions 4–5. -/
def UniformlyCloseOn {n : ℕ} (τ : ℝ) (P Q : Trajectory n) (c : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) τ, ‖P t - Q t‖ ≤ c

/-- A continuous fixed point of an operator on `[0, τ]`.

Source: Tang et al. (2022), Eqs. (31)–(32). -/
def IsFixedPointOn {n : ℕ} (τ : ℝ) (T : Trajectory n → Trajectory n)
    (P : Trajectory n) : Prop :=
  IsContinuousTrajectory τ P ∧ ∀ t ∈ Icc (0 : ℝ) τ, T P t = P t

/-- The Riemann–Liouville integral of order `θ` with lower terminal zero.

Source: Tang et al. (2022), Eqs. (19)–(22). -/
noncomputable def caputoIntegral (θ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.Gamma θ) * ∫ r in (0 : ℝ)..t, (t - r) ^ (θ - 1) * f r

/-- The integral operator for the Caputo initial value problem.

Source: Tang et al. (2022), Eqs. (17)–(22) and (31). -/
noncomputable def caputoOperator {n : ℕ} (θ : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (P : Trajectory n) : Trajectory n :=
  fun t i => P₀ i + caputoIntegral θ (fun r => Z r (P r) i) t

/-- A solution of the Caputo initial value problem in its equivalent integral form.

Source: Tang et al. (2022), Eqs. (17)–(22) and (31). -/
def IsCaputoSolution {n : ℕ} (θ τ : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (P : Trajectory n) : Prop :=
  P 0 = P₀ ∧ IsFixedPointOn τ (caputoOperator θ P₀ Z) P

/-- A `ζ`-approximate Caputo solution in integrated residual form: `ω` is the derivative residual,
`‖ω(t)‖ ≤ ζ`, before applying the fractional integral.

Source: Tang et al. (2022), Remark 2, Eq. (35), and Lemma 2. -/
def IsApproximateCaputoSolution {n : ℕ} (θ τ : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (ζ : ℝ) (V : Trajectory n) : Prop :=
  IsContinuousTrajectory τ V ∧ V 0 = P₀ ∧
    ∃ ω : Trajectory n, IsContinuousTrajectory τ ω ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ‖ω t‖ ≤ ζ) ∧
      ∀ t ∈ Icc (0 : ℝ) τ, ∀ i,
        V t i = P₀ i + caputoIntegral θ (fun r => Z r (V r) i + ω r i) t

/-- The normalization `AB(k) = 1 - k + k / Γ(k)` of the Atangana–Baleanu derivative.

Source: Selvam et al. (2023), Definitions 1–3, specialized to the non-fractal ABC operator. -/
noncomputable def abcNormalization (k : ℝ) : ℝ :=
  1 - k + k / Real.Gamma k

/-- The Atangana–Baleanu–Caputo integral applied to a scalar function.

Source: Selvam et al. (2023), Definitions 1–3, specialized to the non-fractal ABC operator. -/
noncomputable def abcIntegral (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - k) / abcNormalization k * f t +
    k / (abcNormalization k * Real.Gamma k) *
      ∫ s in (0 : ℝ)..t, (t - s) ^ (k - 1) * f s

/-- The integral operator for the Atangana–Baleanu–Caputo initial value problem.

Source: Selvam et al. (2023), Definitions 1–3, specialized to the non-fractal ABC operator. -/
noncomputable def abcOperator {n : ℕ} (k : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (P : Trajectory n) : Trajectory n :=
  fun t i => P₀ i + abcIntegral k (fun s => Z s (P s) i) t

/-- An ABC solution in integrated form, including the prescribed initial value.

For `k < 1`, evaluating the fixed-point equation at zero forces `Z 0 P₀ = 0`.

Source: Selvam et al. (2023), Definitions 1–3; the compatibility condition is derived here. -/
def IsABCSolution {n : ℕ} (k τ : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (P : Trajectory n) : Prop :=
  P 0 = P₀ ∧ IsFixedPointOn τ (abcOperator k P₀ Z) P

/-- A `ζ`-approximate ABC solution in integrated residual form.

Source: Selvam et al. (2023), Theorem 4 and its proof, specialized to the non-fractal ABC operator.
-/
def IsApproximateABCSolution {n : ℕ} (k τ : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (ζ : ℝ) (V : Trajectory n) : Prop :=
  IsContinuousTrajectory τ V ∧ V 0 = P₀ ∧
    ∃ ω : Trajectory n, IsContinuousTrajectory τ ω ∧
      (∀ t ∈ Icc (0 : ℝ) τ, ‖ω t‖ ≤ ζ) ∧
      ∀ t ∈ Icc (0 : ℝ) τ, ∀ i,
        V t i = P₀ i + abcIntegral k (fun s => Z s (V s) i + ω s i) t

/-- Continuity and a global-in-state Lipschitz bound for a time-dependent vector field on
`[0, τ]`.

Source: Tang et al. (2022), hypotheses preceding Theorem 5. -/
def IsContinuousLipschitzField {n : ℕ} (τ L : ℝ)
    (Z : ℝ → State n → State n) : Prop :=
  ContinuousOn (fun q : ℝ × State n => Z q.1 q.2) (Icc (0 : ℝ) τ ×ˢ univ) ∧
    0 ≤ L ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ x y,
      ‖Z t x - Z t y‖ ≤ L * ‖x - y‖

/-- Ulam–Hyers stability with linear modulus `C ζ`.

Source: Tang et al. (2022), Definition 4. -/
def IsUlamHyersStable {n : ℕ} (τ C : ℝ) (Exact : Trajectory n → Prop)
    (Approx : ℝ → Trajectory n → Prop) : Prop :=
  0 < C ∧ ∀ ζ > 0, ∀ V, Approx ζ V →
    ∃ Vbar, Exact Vbar ∧ UniformlyCloseOn τ V Vbar (C * ζ)

/-- Generalized Ulam–Hyers stability with a continuous modulus vanishing at zero.

Source: Tang et al. (2022), Definition 5. -/
def IsGeneralizedUlamHyersStable {n : ℕ} (τ : ℝ) (Exact : Trajectory n → Prop)
    (Approx : ℝ → Trajectory n → Prop) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧
    ∀ ζ > 0, ∀ V, Approx ζ V →
      ∃ Vbar, Exact Vbar ∧ UniformlyCloseOn τ V Vbar (φ ζ)

/-- The Caputo integral bound `a = τ^θ / Γ(θ + 1)`.

Source: Tang et al. (2022), Lemma 2. -/
noncomputable def caputoScale (τ θ : ℝ) : ℝ :=
  τ ^ θ / Real.Gamma (θ + 1)

/-- The ABC integral bound
`a_AB = (1-k)/AB(k) + τ^k/(AB(k) Γ(k))`.

Source: Selvam et al. (2023), Theorems 3–4, specialized to the non-fractal ABC operator on
`[0, 1]`; the displayed general-`τ` bound is derived here. -/
noncomputable def abcScale (τ k : ℝ) : ℝ :=
  (1 - k) / abcNormalization k +
    τ ^ k / (abcNormalization k * Real.Gamma k)

/-- **Ulam–Hyers stability of fractional-order compartmental models.** Let `Z` be continuous on
`[0, τ] × ℝⁿ` and globally Lipschitz in its state argument with constant `L`.

For Caputo order `0 < θ ≤ 1`, write `a = τ^θ / Γ(θ + 1)`. If `aL < 1`, the integral operator maps
continuous trajectories to continuous trajectories and contracts uniform errors by the factor
`aL`; it has a solution unique on `[0, τ]`. A `ζ`-approximate solution lies within `aζ` of its
image, and the problem is Ulam–Hyers stable with constant `a / (1 - aL)`, hence generalized
Ulam–Hyers stable.

For ABC order `0 < k ≤ 1`, the same conclusions hold with
`a_AB = (1-k)/AB(k) + τ^k/(AB(k) Γ(k))`. Its integral operator has a fixed point unique on
`[0, τ]` and is Ulam–Hyers stable relative to that fixed point. If `Z 0 P₀ = 0`, the fixed point has
the prescribed initial value. Conversely, for `k < 1`, any fixed point with that initial value
forces `Z 0 P₀ = 0`. In particular, at `k = 1/2`, `P₀ = 0`, and `Z ≡ 1`, the zero path is a
`ζ`-approximate solution for every `ζ ≥ 1`, but no exact solution has initial value zero.

Sources: Tang et al. (2022), Theorem 4, Definitions 4–5, Lemma 2 and Theorem 5;
Selvam et al. (2023), Definitions 1–3 and Theorems 1–4. The general-`τ` ABC bound, compatibility
statement and counterexample are derived here. -/
public theorem_wanted ulam_hyers_stability {n : ℕ} (τ θ k L : ℝ) (P₀ : State n)
    (Z : ℝ → State n → State n) (hτ : 0 < τ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hk : 0 < k) (hk1 : k ≤ 1) (hZ : IsContinuousLipschitzField τ L Z) :
    let a := caputoScale τ θ
    let aAB := abcScale τ k
    let TC := caputoOperator θ P₀ Z
    let TA := abcOperator k P₀ Z
    (a * L < 1 →
      (∀ P, IsContinuousTrajectory τ P → IsContinuousTrajectory τ (TC P)) ∧
      (∀ P Q d, IsContinuousTrajectory τ P → IsContinuousTrajectory τ Q → 0 ≤ d →
        UniformlyCloseOn τ P Q d →
        UniformlyCloseOn τ (TC P) (TC Q) (a * L * d)) ∧
      (∃ P, IsCaputoSolution θ τ P₀ Z P ∧
        ∀ Q, IsCaputoSolution θ τ P₀ Z Q → EqOn Q P (Icc 0 τ)) ∧
      (∀ ζ > 0, ∀ V, IsApproximateCaputoSolution θ τ P₀ Z ζ V →
        UniformlyCloseOn τ V (TC V) (a * ζ)) ∧
      IsUlamHyersStable τ (a / (1 - a * L))
        (IsCaputoSolution θ τ P₀ Z) (IsApproximateCaputoSolution θ τ P₀ Z) ∧
      IsGeneralizedUlamHyersStable τ
        (IsCaputoSolution θ τ P₀ Z) (IsApproximateCaputoSolution θ τ P₀ Z)) ∧
    (aAB * L < 1 →
      (∀ P, IsContinuousTrajectory τ P → IsContinuousTrajectory τ (TA P)) ∧
      (∀ P Q d, IsContinuousTrajectory τ P → IsContinuousTrajectory τ Q → 0 ≤ d →
        UniformlyCloseOn τ P Q d →
        UniformlyCloseOn τ (TA P) (TA Q) (aAB * L * d)) ∧
      (∃ P, IsFixedPointOn τ TA P ∧
        ∀ Q, IsFixedPointOn τ TA Q → EqOn Q P (Icc 0 τ)) ∧
      (∀ ζ > 0, ∀ V, IsApproximateABCSolution k τ P₀ Z ζ V →
        UniformlyCloseOn τ V (TA V) (aAB * ζ)) ∧
      IsUlamHyersStable τ (aAB / (1 - aAB * L))
        (IsFixedPointOn τ TA) (IsApproximateABCSolution k τ P₀ Z) ∧
      IsGeneralizedUlamHyersStable τ
        (IsFixedPointOn τ TA) (IsApproximateABCSolution k τ P₀ Z) ∧
      (Z 0 P₀ = 0 → ∃ P, IsABCSolution k τ P₀ Z P ∧
        ∀ Q, IsABCSolution k τ P₀ Z Q → EqOn Q P (Icc 0 τ)) ∧
      (k < 1 → ∀ P, IsFixedPointOn τ TA P → P 0 = P₀ → Z 0 P₀ = 0)) ∧
    (let oneField : ℝ → State 1 → State 1 := fun _ _ _ => 1
     let zeroState : State 1 := 0
     let zeroPath : Trajectory 1 := fun _ => 0
     (¬∃ P, IsABCSolution (1 / 2 : ℝ) τ zeroState oneField P) ∧
       ∀ ζ, 1 ≤ ζ →
         IsApproximateABCSolution (1 / 2 : ℝ) τ zeroState oneField ζ zeroPath)

end WantedExt.Biology.Epidemiology.FractionalUlamHyersWanted
