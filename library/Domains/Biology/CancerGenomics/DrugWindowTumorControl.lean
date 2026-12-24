/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowConcentration
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Drug-window-constrained optimal control of tumor density

The anti-tumor therapy model of Kovtanyuk, Kuttler, Koshel and Chebotarev couples the normalized
tumor-cell density `y(x, t)` on a tissue domain `Ω ⊆ ℝⁿ` with the normalized tissue drug
concentration `s(t)` driven by the drug supply `u(t)`:

  `y_t - ∇ · (k ∇y) = d(s) y`,  `y = 0` on `∂Ω`,  `y(·, 0) = y₀`;
  `s' + M₀ s = u`,  `s(0) = 0`,

on the time interval `(0, T)`. Here `k(x)` is the diffusion coefficient and `d(s)` the net growth
rate of tumor cells at concentration `s`, positive below a threshold `s_m` and negative above it.
Problem (P) minimizes `J(y, u) = ½ ‖y‖²_{L²(Q)} + (λ / 2) ‖u‖²_{L²(0, T)}` over supplies
`u ∈ L²(0, T)` subject to the therapeutic window `s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`;
Problem (P_ε) drops the window and adds the penalty
`ε⁻¹ (∫_{(0, T)} (s - s₊)₊² + ∫_{(t₀, T)} (s₋ - s)₊²)`.

This file defines the state, the costs and the admissible and optimal controls of both problems,
and the adjoint system of (P_ε). The concentration is the Duhamel integral
`DrugWindowConcentration.drugConcentration M₀ u`, the unique solution of `s' + M₀ s = u`,
`s(0) = 0`, and the window and penalties are those of `DrugWindowConcentration`.
`Domains.Biology.CancerGenomics.DrugWindowTumorControlExistsIsOptimal` proves existence of a
constrained optimal control under condition (6) (`exists_isOptimal`, Theorem 1) and the penalized
optimality system for continuously differentiable `d` (`exists_isAdjointState`, Theorem 4).

## Conventions

* **Space.** `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure, and space–time
  `ℝ × ℝⁿ` carries the product measure. Functions of `(t, x)` are curried, `y : ℝ → ℝⁿ → ℝ`,
  and only their values on the cylinder `Q = (0, T) × Ω` (`cylinder`) matter.
* **Energy class.** The source's state space is
  `Y = {y ∈ L²(0, T; H¹₀(Ω)) : y' ∈ L²(0, T; H⁻¹(Ω))}`. A pair `(y, g)` is in
  `L²(0, T; H¹₀(Ω))` with spatial weak gradient `g` (`IsDirichletEnergy`) when both are square
  integrable on `Q` and `(y, g)` is the `L²(Q)`-limit of `(φ, ∇ₓφ)` for smooth test functions
  `φ` with compact support in `ℝ × Ω`; this closure is exactly `L²(0, T; H¹₀(Ω))`, for every open
  `Ω`, with no boundary regularity: `g` is then the spatial weak gradient of `y`, and `y(t)`
  vanishes on `∂Ω` in the sense of `H¹₀(Ω)` for almost every `t ∈ (0, T)`. The gradient is
  carried as data so that no Sobolev space needs to be built.
* **Weak solutions.** `IsWeakSolution` is the space–time weak form of
  `y_t - ∇ · (k ∇y) = c(t) y`, `y(0) = y₀`: for every smooth test function `φ` with compact support
  in `(-∞, T) × Ω`,
  `∫_Q (-y φ_t + k ⟨g, ∇ₓφ⟩ - c y φ) = ∫_Ω y₀ φ(0, ·)`.
  For a bounded measurable coefficient `c` and an energy-class pair this is equivalent to the
  source's weak form (3), `y' + A y = c y`, `y(0) = y₀`, in `Y` with `(A y, v) = (k ∇y, ∇v)`: the
  identity gives `y' ∈ L²(0, T; H⁻¹(Ω))` and the initial value. `IsBackwardWeakSolution` is the
  analogous weak form of the adjoint equation `-p_t - ∇ · (k ∇p) - c(t) p = f`, `p(T) = 0`, tested
  with `φ` supported in `(0, ∞) × Ω`; these test functions may be nonzero at `t = T`, which
  encodes `p(T) = 0`, and for bounded measurable `c` and `f ∈ L²(Q)` it is the source's weak form
  of `-p' + A p - c p = f`, `p(T) = 0`.
* **Domain.** The deferred results are stated for every bounded open `Ω`, which contains the
  source's bounded Lipschitz domains: the Dirichlet space `H¹₀(Ω)` and its compact embedding in
  `L²(Ω)` need no boundary regularity.
* **Coefficients.** `k` is measurable with `0 < k₀ ≤ k(x) ≤ k₁` on `Ω`, `y₀ ∈ L²(Ω)`, and `d` is
  Lipschitz on each bounded interval `[-a, a]` (hypotheses (i)–(ii), `Model.Hypotheses`). The
  integrals in the weak forms and costs are Bochner integrals; under these hypotheses and for the
  energy-class pairs used here all their integrands are integrable, so no value is a convention
  for a divergent integral.
* **Controls.** A control is a supply `u` square integrable on `(0, T)`; it enters only through
  the concentration `s = drugConcentration M₀ u`, whose values on `[0, T]` depend only on `u` on
  `(0, T)`.

## References

* A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model*, arXiv:2407.08345 (2024), Sections 2–4,
  <https://doi.org/10.48550/arXiv.2407.08345>; published in 2024 Days on Diffraction (DD),
  90–95, <https://doi.org/10.1109/dd62861.2024.10767971>. Locators refer to the arXiv version.
* J.-L. Lions, *Optimal Control of Systems Governed by Partial Differential Equations*,
  Springer (1971), Chapter III, Theorem 1.2, for the weak formulation of the parabolic problem.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open scoped ContDiff
open Domains.Biology.CancerGenomics.DrugWindowConcentration

namespace Domains.Biology.CancerGenomics.DrugWindowTumorControl

variable {n : ℕ}

/-! ### Weak formulation of the tumor-density equation -/

/-- **Space–time cylinder.** `Q = (0, T) × Ω ⊆ ℝ × ℝⁿ` for a spatial domain `Ω` and a horizon
`T`; it is empty when `T ≤ 0`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2,
https://doi.org/10.48550/arXiv.2407.08345. -/
def cylinder (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Ioo 0 T ×ˢ Ω

/-- **Space–time test function.** A function `φ(t, x)` on `ℝ × ℝⁿ` is a test function supported
in `S` when it is infinitely differentiable (`C^∞`, not analytic), has compact support, and its
closed support lies in `S`. -/
def IsTestFunction (S : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
    tsupport (Function.uncurry φ) ⊆ S

/-- **Dirichlet energy class `L²(0, T; H¹₀(Ω))`.** A density `y(t, x)` with spatial gradient field
`g(t, x)` is in the energy class on `Q = (0, T) × Ω` when `y` and `g` are square integrable on `Q`
and `(y, g)` is the limit in `L²(Q)` of `(φₘ, ∇ₓφₘ)` for smooth test functions `φₘ` with compact
support in `ℝ × Ω`:
`∫_Q ((φₘ - y)² + ‖∇ₓφₘ - g‖²) → 0`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, the spaces `V` and `Y`,
https://doi.org/10.48550/arXiv.2407.08345. -/
def IsDirichletEnergy (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp (Function.uncurry y) 2 (volume.restrict (cylinder Ω T)) ∧
    MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Ω T)) ∧
    ∃ φ : ℕ → ℝ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ m, IsTestFunction (univ ×ˢ Ω) (φ m)) ∧
      Tendsto (fun m => ∫ p in cylinder Ω T,
        ((φ m p.1 p.2 - y p.1 p.2) ^ 2 + ‖gradient (φ m p.1) p.2 - g p.1 p.2‖ ^ 2))
        atTop (𝓝 0)

/-- **Weak solution of the tumor-density equation.** A pair `(y, g)` is a weak solution of
`y_t - ∇ · (k ∇y) = c(t) y` in `Q = (0, T) × Ω`, `y = 0` on `∂Ω`, `y(·, 0) = y₀`, when it is in the
Dirichlet energy class (`IsDirichletEnergy`, `g` the spatial gradient of `y`) and for every smooth
test function `φ` with compact support in `(-∞, T) × Ω`
`∫_Q (-y ∂ₜφ + k ⟨g, ∇ₓφ⟩ - c(t) y φ) dx dt = ∫_Ω y₀(x) φ(0, x) dx`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equations (1) and (3),
https://doi.org/10.48550/arXiv.2407.08345. -/
def IsWeakSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (k : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℝ → ℝ) (y₀ : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDirichletEnergy Ω T y g ∧
    ∀ φ, IsTestFunction (Iio T ×ˢ Ω) φ →
      ∫ p in cylinder Ω T, (-(y p.1 p.2 * deriv (fun t => φ t p.2) p.1) +
          k p.2 * inner ℝ (g p.1 p.2) (gradient (φ p.1) p.2) - c p.1 * y p.1 p.2 * φ p.1 p.2) =
        ∫ x in Ω, y₀ x * φ 0 x

/-- **Weak solution of the backward adjoint equation.** A pair `(p, h)` is a weak solution of
`-p_t - ∇ · (k ∇p) - c(t) p = f` in `Q = (0, T) × Ω`, `p = 0` on `∂Ω`, `p(·, T) = 0`, when it is in
the Dirichlet energy class (`IsDirichletEnergy`, `h` the spatial gradient of `p`) and for every
smooth test function `φ` with compact support in `(0, ∞) × Ω`
`∫_Q (p ∂ₜφ + k ⟨h, ∇ₓφ⟩ - c(t) p φ - f φ) dx dt = 0`.
The test functions may be nonzero at `t = T`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (9),
https://doi.org/10.48550/arXiv.2407.08345. -/
def IsBackwardWeakSolution (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ → ℝ) (f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (T : ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDirichletEnergy Ω T p h ∧
    ∀ φ, IsTestFunction (Ioi 0 ×ˢ Ω) φ →
      ∫ q in cylinder Ω T, (p q.1 q.2 * deriv (fun t => φ t q.2) q.1 +
          k q.2 * inner ℝ (h q.1 q.2) (gradient (φ q.1) q.2) - c q.1 * p q.1 q.2 * φ q.1 q.2 -
          f q.1 q.2 * φ q.1 q.2) = 0

/-- **Zero density stays zero.** For every domain `Ω`, coefficients `k` and `c` and horizon `T`, if
the initial density vanishes almost everywhere on `Ω`, then `(y, g) = (0, 0)` is a weak solution
of `y_t - ∇ · (k ∇y) = c(t) y`, `y = 0` on `∂Ω`, `y(0) = y₀`. -/
theorem isWeakSolution_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ → ℝ} {y₀ : EuclideanSpace ℝ (Fin n) → ℝ} {T : ℝ}
    (hy₀ : y₀ =ᵐ[volume.restrict Ω] 0) :
    IsWeakSolution Ω k c y₀ T (fun _ _ => 0) (fun _ _ => 0) := by
  have hz : Function.uncurry (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin n)) => (0 : ℝ)) = 0 := rfl
  refine ⟨⟨?_, ?_, fun _ _ _ => 0, fun _ => ⟨?_, ?_, ?_⟩, ?_⟩, fun φ _ => ?_⟩
  · exact MemLp.zero
  · exact MemLp.zero
  · exact contDiff_const
  · exact HasCompactSupport.zero
  · rw [hz, tsupport_zero]
    exact empty_subset _
  · have h0 : ∀ x : EuclideanSpace ℝ (Fin n),
        gradient (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x = 0 := fun x =>
      gradient_const x 0
    simp [h0]
  · rw [integral_congr_ae (hy₀.mono fun x hx => by simp [hx] : (fun x => y₀ x * φ 0 x) =ᵐ[_] 0)]
    simp

/-! ### The model and the control problems -/

/-- **Tumor-therapy model.** The data of the coupled model on a tissue domain `Ω ⊆ ℝⁿ` over the
time interval `(0, T)`: the diffusion coefficient `k(x)`, the net growth rate `d(s)` of tumor cells
at drug concentration `s`, the threshold concentration `s_m` at which `d` changes sign, the drug
elimination rate `M₀`, and the initial tumor density `y₀`. Their conditions are
`Model.Hypotheses`. -/
structure Model (n : ℕ) where
  /-- The tissue domain `Ω ⊆ ℝⁿ`. -/
  Ω : Set (EuclideanSpace ℝ (Fin n))
  /-- The diffusion coefficient `k(x)`. -/
  k : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The net growth rate `d(s)` of tumor cells at drug concentration `s`. -/
  d : ℝ → ℝ
  /-- The threshold concentration `s_m`: net growth below it, net kill above it. -/
  sThreshold : ℝ
  /-- The drug elimination rate `M₀`. -/
  M₀ : ℝ
  /-- The initial tumor density `y₀(x)`. -/
  y₀ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- The time horizon `T`. -/
  T : ℝ

/-- **Standing hypotheses (i)–(ii).** `Ω` is a bounded open set; `k` is measurable with
`0 < k₀ ≤ k(x) ≤ k₁` on `Ω` for constants `k₀`, `k₁`, and `y₀ ∈ L²(Ω)` (hypothesis (i));
`d(s) (s - s_m) < 0` for every `s ≠ s_m`, and `d` is Lipschitz on each interval `[-a, a]`:
`|d(s₁) - d(s₂)| ≤ L_a |s₁ - s₂|` for `|s₁|, |s₂| ≤ a` (hypothesis (ii)); and `M₀ > 0`, `T > 0`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, conditions (i) and (ii),
https://doi.org/10.48550/arXiv.2407.08345. -/
structure Model.Hypotheses (M : Model n) : Prop where
  /-- `Ω` is open. -/
  isOpen_Ω : IsOpen M.Ω
  /-- `Ω` is bounded. -/
  isBounded_Ω : Bornology.IsBounded M.Ω
  /-- `k` is measurable. -/
  measurable_k : Measurable M.k
  /-- `0 < k₀ ≤ k(x) ≤ k₁` on `Ω`. -/
  k_bounds : ∃ k₀ k₁ : ℝ, 0 < k₀ ∧ ∀ x ∈ M.Ω, k₀ ≤ M.k x ∧ M.k x ≤ k₁
  /-- `y₀ ∈ L²(Ω)`. -/
  memLp_y₀ : MemLp M.y₀ 2 (volume.restrict M.Ω)
  /-- `d(s) (s - s_m) < 0` for `s ≠ s_m`. -/
  growth_sign : ∀ s, s ≠ M.sThreshold → M.d s * (s - M.sThreshold) < 0
  /-- `d` is Lipschitz on each interval `[-a, a]`. -/
  lipschitzOnWith_d : ∀ a : ℝ, ∃ L : NNReal, LipschitzOnWith L M.d (Icc (-a) a)
  /-- `M₀ > 0`. -/
  M₀_pos : 0 < M.M₀
  /-- `T > 0`. -/
  T_pos : 0 < M.T

/-- **Tumor-density state of a supply.** For a supply `u`, a pair `(y, g)` is a state of the model
when it is a weak solution (`IsWeakSolution`) of
`y_t - ∇ · (k ∇y) = d(s(t)) y`, `y = 0` on `∂Ω`, `y(0) = y₀`, with the drug concentration
`s = drugConcentration M₀ u`, `s(t) = ∫₀ᵗ e^{-M₀ (t - τ)} u(τ) dτ`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equations (1)–(3),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Model.IsState (M : Model n) (u : ℝ → ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsWeakSolution M.Ω M.k (fun t => M.d (drugConcentration M.M₀ u t)) M.y₀ M.T y g

/-- **Drug-window control problem.** A model together with the control-cost weight `λ`
(`controlCost`), the toxicity ceiling `s₊` (`sPlus`), the efficacy floor `s₋` (`sMinus`) and the
loading time `t₀` after which the floor applies. -/
structure Problem (n : ℕ) extends Model n where
  /-- The control-cost weight `λ`. -/
  controlCost : ℝ
  /-- The toxicity ceiling `s₊`. -/
  sPlus : ℝ
  /-- The efficacy floor `s₋`. -/
  sMinus : ℝ
  /-- The loading time `t₀`. -/
  t₀ : ℝ

/-- **Hypotheses of Problem (P).** The model hypotheses (i)–(ii) (`Model.Hypotheses`) together with
`λ > 0`, `s₋ > 0` and `t₀ > 0`; the ceiling `s₊` is any real number.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, Problem (P),
https://doi.org/10.48550/arXiv.2407.08345. -/
structure Problem.Hypotheses (P : Problem n) : Prop extends Model.Hypotheses P.toModel where
  /-- `λ > 0`. -/
  controlCost_pos : 0 < P.controlCost
  /-- `s₋ > 0`. -/
  sMinus_pos : 0 < P.sMinus
  /-- `t₀ > 0`. -/
  t₀_pos : 0 < P.t₀

/-- **Window compatibility condition (6).**
`(1 - e^{-M₀ T}) / (1 - e^{-M₀ t₀}) · s₋ ≤ s₊`: the constant loading infusion that reaches the floor
`s₋` at `t₀` stays below the ceiling `s₊` up to `T`
(`DrugWindowConcentration.inWindow_loadingRate`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 1, condition (6),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Problem.WindowCompatible (P : Problem n) : Prop :=
  (1 - exp (-P.M₀ * P.T)) / (1 - exp (-P.M₀ * P.t₀)) * P.sMinus ≤ P.sPlus

/-- **Tracking cost `J`.** `J(y, u) = ½ ∫_Q y² + (λ / 2) ∫_{(0, T)} u²`, with `Q = (0, T) × Ω`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), equation (4),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def Problem.cost (P : Problem n) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) : ℝ :=
  1 / 2 * (∫ p in cylinder P.Ω P.T, y p.1 p.2 ^ 2) + P.controlCost / 2 * ∫ t in Ioo 0 P.T, u t ^ 2

/-- **Penalized cost `J_ε`.** For `ε > 0`,
`J_ε(y, u) = J(y, u) + ε⁻¹ (∫_{(0, T)} f₁(s) + ∫_{(t₀, T)} f₂(s))` with the concentration
`s = drugConcentration M₀ u`, the ceiling penalty `f₁(s) = (s - s₊)₊²` and the floor penalty
`f₂(s) = (s₋ - s)₊²` (`DrugWindowConcentration.windowPenalty`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def Problem.penalizedCost (P : Problem n) (ε : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ) : ℝ :=
  P.cost y u + ε⁻¹ * windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)

/-- **Admissible triple of Problem (P).** A supply `u ∈ L²(0, T)` with a state `(y, g)`
(`Model.IsState`) whose concentration `s = drugConcentration M₀ u` lies in the therapeutic window:
`s ≤ s₊` on `(0, T)` and `s ≥ s₋` on `(t₀, T)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, Problem (P),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Problem.IsAdmissible (P : Problem n) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ioo 0 P.T)) ∧ P.IsState u y g ∧
    InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)

/-- **Solution of Problem (P).** An admissible triple `(y, g, u)` (`Problem.IsAdmissible`) whose
tracking cost `J(y, u)` is at most that of every admissible triple.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 2, Problem (P),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Problem.IsOptimal (P : Problem n) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ) : Prop :=
  P.IsAdmissible y g u ∧ ∀ y' g' u', P.IsAdmissible y' g' u' → P.cost y u ≤ P.cost y' u'

/-- **Solution of the penalized Problem (P_ε).** A supply `u ∈ L²(0, T)` with a state `(y, g)`
(`Model.IsState`), with no window constraint, whose penalized cost `J_ε(y, u)` is at most that of
every supply in `L²(0, T)` with a state.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Problem.IsPenaltyOptimal (P : Problem n) (ε : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (u : ℝ → ℝ) : Prop :=
  (MemLp u 2 (volume.restrict (Ioo 0 P.T)) ∧ P.IsState u y g) ∧
    ∀ y' g' u', MemLp u' 2 (volume.restrict (Ioo 0 P.T)) → P.IsState u' y' g' →
      P.penalizedCost ε y u ≤ P.penalizedCost ε y' u'

/-- **Right-hand side of the concentration adjoint equation.** For a penalty parameter `ε`, a
density `y`, a supply `u` with concentration `s = drugConcentration M₀ u`, and adjoint states `p₁`,
`p₂`, the function
`τ ↦ d'(s(τ)) (y(τ), p₁(τ)) - M₀ p₂(τ) - ε⁻¹ (f₁'(s(τ)) + χ(s(τ), τ))`, where
`(y(τ), p₁(τ)) = ∫_Ω y(τ, x) p₁(τ, x) dx` and `f₁' + χ` is
`DrugWindowConcentration.penaltyGradient`. Equation (10) reads `-p₂' = (this)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (10),
https://doi.org/10.48550/arXiv.2407.08345. -/
noncomputable def Problem.adjointRhs (P : Problem n) (ε : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  deriv P.d (drugConcentration P.M₀ u τ) * (∫ x in P.Ω, y τ x * p₁ τ x) - P.M₀ * p₂ τ -
    ε⁻¹ * penaltyGradient P.sPlus P.sMinus P.t₀ (drugConcentration P.M₀ u τ) τ

/-- **Adjoint state of Problem (P_ε).** For a penalty parameter `ε`, a density `y` and a supply `u`
with concentration `s = drugConcentration M₀ u`, a triple `(p₁, h₁, p₂)` solves the dual system
(9)–(10) when `(p₁, h₁)` is a weak solution (`IsBackwardWeakSolution`) of
`-p₁' + A p₁ - d(s) p₁ = -y`, `p₁(T) = 0`, and `p₂` solves
`-p₂' + M₀ p₂ + ε⁻¹ f₁'(s) + ε⁻¹ χ(s, t) = d'(s) (y, p₁)`, `p₂(T) = 0`, in integral form:
the right-hand side `Problem.adjointRhs` is integrable on `[0, T]` and
`p₂(t) = ∫_t^T (d'(s) (y, p₁) - M₀ p₂ - ε⁻¹ (f₁'(s) + χ(s, τ))) dτ` for every `t ∈ [0, T]`. Here
`f₁'(s) = 2 (s - s₊)₊`, `χ(s, t) = -2 (s₋ - s)₊` for `t ≥ t₀` and `0` for `t < t₀`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equations (9) and (10),
https://doi.org/10.48550/arXiv.2407.08345. -/
def Problem.IsAdjointState (P : Problem n) (ε : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) (p₁ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (h₁ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p₂ : ℝ → ℝ) : Prop :=
  IsBackwardWeakSolution P.Ω P.k (fun t => P.d (drugConcentration P.M₀ u t)) (fun t x => -y t x)
      P.T p₁ h₁ ∧
    IntervalIntegrable (P.adjointRhs ε y u p₁ p₂) volume 0 P.T ∧
    ∀ t ∈ Icc 0 P.T, p₂ t = ∫ τ in t..P.T, P.adjointRhs ε y u p₁ p₂ τ

/-! ### Penalty inequalities -/

namespace Problem

variable (P : Problem n)

/-- **The tracking cost is nonnegative.** For `λ ≥ 0`, every density `y` and supply `u`,
`J(y, u) ≥ 0`. -/
theorem cost_nonneg (hcost : 0 ≤ P.controlCost) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) : 0 ≤ P.cost y u :=
  add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _))

/-- **The penalty only adds cost.** For `ε > 0`, every density `y` and supply `u`,
`J(y, u) ≤ J_ε(y, u)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Section 4, Problem (P_ε),
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem cost_le_penalizedCost {ε : ℝ} (hε : 0 < ε) (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → ℝ) : P.cost y u ≤ P.penalizedCost ε y u :=
  le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hε.le) (windowPenalty_nonneg _ _ _ _ _))

/-- **No penalty inside the window.** For every `ε`, density `y` and supply `u` whose concentration
lies in the therapeutic window, `J_ε(y, u) = J(y, u)`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 3,
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem penalizedCost_eq_cost {ε : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    (h : InWindow P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)) :
    P.penalizedCost ε y u = P.cost y u := by
  rw [penalizedCost, windowPenalty_eq_zero_of_inWindow h, mul_zero, add_zero]

/-- **The penalized cost decreases in `ε`.** For `0 < ε₁ ≤ ε₂`, every density `y` and supply `u`,
`J_{ε₂}(y, u) ≤ J_{ε₁}(y, u)`: a smaller penalty parameter penalizes window violations more. -/
theorem penalizedCost_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂)
    (y : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (u : ℝ → ℝ) :
    P.penalizedCost ε₂ y u ≤ P.penalizedCost ε₁ y u := by
  unfold penalizedCost
  have := mul_le_mul_of_nonneg_right (inv_anti₀ hε₁ h)
    (windowPenalty_nonneg P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u))
  linarith

/-- **Penalized solutions beat every admissible triple.** Let `λ ≥ 0` and `ε > 0`. If `(y, g, u)`
solves the penalized Problem (P_ε) and `(y', g', u')` is admissible for Problem (P), then
`J(y, u) ≤ J(y', u')` and the window penalty of `u` is at most `ε J(y', u')`:
`∫_{(0, T)} f₁(s) + ∫_{(t₀, T)} f₂(s) ≤ ε J(y', u')` for `s = drugConcentration M₀ u`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 3, inequalities (8),
https://doi.org/10.48550/arXiv.2407.08345. -/
theorem IsPenaltyOptimal.cost_le {P : Problem n} (hcost : 0 ≤ P.controlCost) {ε : ℝ}
    (hε : 0 < ε) {y y' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {u u' : ℝ → ℝ}
    (h : P.IsPenaltyOptimal ε y g u) (h' : P.IsAdmissible y' g' u') :
    P.cost y u ≤ P.cost y' u' ∧
      windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u) ≤ ε * P.cost y' u' := by
  have hle := h.2 y' g' u' h'.1 h'.2.1
  rw [P.penalizedCost_eq_cost h'.2.2, penalizedCost] at hle
  have hp := windowPenalty_nonneg P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)
  have hc := P.cost_nonneg hcost y u
  have hq : 0 ≤ ε⁻¹ * windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u) :=
    mul_nonneg (inv_nonneg.2 hε.le) hp
  refine ⟨by linarith, ?_⟩
  have hw : ε⁻¹ * windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u) ≤
      P.cost y' u' := by linarith
  calc windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)
      = ε * (ε⁻¹ * windowPenalty P.sPlus P.sMinus P.t₀ P.T (drugConcentration P.M₀ u)) := by
        field_simp
    _ ≤ ε * P.cost y' u' := mul_le_mul_of_nonneg_left hw hε.le

/-- **Penalized controls are bounded in `L²`.** Let `λ > 0` and `ε > 0`. If `(y, g, u)` solves the
penalized Problem (P_ε) and `(y', g', u')` is admissible for Problem (P), then
`∫_{(0, T)} u² ≤ (2 / λ) J(y', u')`, a bound that does not depend on `ε`.

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), proof of Theorem 3, the bound on `u_ε`
following (8), https://doi.org/10.48550/arXiv.2407.08345. -/
theorem IsPenaltyOptimal.integral_sq_le {P : Problem n} (hcost : 0 < P.controlCost) {ε : ℝ}
    (hε : 0 < ε) {y y' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g g' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {u u' : ℝ → ℝ}
    (h : P.IsPenaltyOptimal ε y g u) (h' : P.IsAdmissible y' g' u') :
    ∫ t in Ioo 0 P.T, u t ^ 2 ≤ 2 / P.controlCost * P.cost y' u' := by
  have h8 := (h.cost_le hcost.le hε h').1
  have hy : 0 ≤ ∫ p in cylinder P.Ω P.T, y p.1 p.2 ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have e : P.cost y u = 1 / 2 * (∫ p in cylinder P.Ω P.T, y p.1 p.2 ^ 2) +
      P.controlCost / 2 * ∫ t in Ioo 0 P.T, u t ^ 2 := rfl
  have hB : P.controlCost / 2 * ∫ t in Ioo 0 P.T, u t ^ 2 ≤ P.cost y' u' := by linarith
  calc ∫ t in Ioo 0 P.T, u t ^ 2
      = 2 / P.controlCost * (P.controlCost / 2 * ∫ t in Ioo 0 P.T, u t ^ 2) := by
        field_simp
    _ ≤ 2 / P.controlCost * P.cost y' u' := mul_le_mul_of_nonneg_left hB (by positivity)

end Problem

end Domains.Biology.CancerGenomics.DrugWindowTumorControl
