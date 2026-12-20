/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimal activation of unbranched metabolic pathways

Admissible activation and the sequential bang-bang optimum of Oyarzún, Ingalls, Middleton
and Kalamatianos (2008).
-/

open Set Filter Topology MeasureTheory
open MathlibExt.Biology.Dynamics.SystemsBiology

@[expose] public section

namespace WantedExt.Biology.BangBangSequentialActivationWanted

/-- The rate factor of reaction `i` in a pathway with `n` intermediates: `w₀(x₀)` for reaction
`0`, where `x₀` is the constant concentration of the feeding substrate, and `wᵢ(xᵢ)` for reaction
`i ≥ 1`, where `xᵢ` is the intermediate that reaction `i` consumes. Reaction `i` runs at the rate
`vᵢ = wᵢ(xᵢ) uᵢ`, linear in its enzyme concentration `uᵢ`. -/
def rateLaw (n : ℕ) (x₀ : ℝ) (w : Fin (n + 1) → ℝ → ℝ)
    (i : Fin (n + 1)) (x : Fin n → ℝ) : ℝ :=
  w i (Fin.cases x₀ x i)

/-- A control is piecewise continuous on `[0, T]` if a finite partition makes it continuous
on each open subinterval with finite limits at both ends. Values at partition points may differ
from these limits. -/
def IsPiecewiseContinuous (n : ℕ) (T : ℝ) (u : ℝ → Fin (n + 1) → ℝ) : Prop :=
  ∃ k : ℕ, ∃ σ : Fin (k + 1) → ℝ,
    σ 0 = 0 ∧ σ (Fin.last k) = T ∧ StrictMono σ ∧
      ∀ j : Fin k, ContinuousOn u (Ioo (σ j.castSucc) (σ j.succ)) ∧
        ∃ a b : Fin (n + 1) → ℝ,
          Tendsto u (𝓝[Ioo (σ j.castSucc) (σ j.succ)] (σ j.castSucc)) (𝓝 a) ∧
          Tendsto u (𝓝[Ioo (σ j.castSucc) (σ j.succ)] (σ j.succ)) (𝓝 b)

/-- An admissible activation with enzyme budget `E` and target flux `V`: a final time `T > 0`;
a piecewise continuous control `u` on `[0, T]` with `uᵢ(t) ≥ 0` and `∑ᵢ uᵢ(t) ≤ E`; and a state
`x`, continuous and nonnegative on `[0, T]`, with `x(0) = 0`, whose balance terms
`v_{j-1} - v_j` (where `vᵢ = wᵢ(xᵢ) uᵢ`) are integrable on `[0, T]` and satisfy
`x_j(t) = ∫₀ᵗ (v_{j-1}(s) - v_j(s)) ds` for `t ∈ [0, T]` and `j = 1, …, n`; and at the end
`wᵢ(xᵢ(T)) > 0` for every reaction and `∑ᵢ V / wᵢ(xᵢ(T)) ≤ E`. The integral form allows jumps
in the control; by continuity `x(T)` is the left limit `x(T⁻)`. -/
def IsAdmissible (n : ℕ) (x₀ E V : ℝ) (w : Fin (n + 1) → ℝ → ℝ)
    (T : ℝ) (u : ℝ → Fin (n + 1) → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  0 < T ∧ IsPiecewiseContinuous n T u ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = 0 ∧
    (∀ t ∈ Icc 0 T, ∀ j, 0 ≤ x t j) ∧
    (∀ t ∈ Icc 0 T, (∀ i, 0 ≤ u t i) ∧ ∑ i, u t i ≤ E) ∧
    (∀ j : Fin n,
      IntervalIntegrable
        (fun t => flux (rateLaw n x₀ w) (u t) (x t) j.castSucc -
          flux (rateLaw n x₀ w) (u t) (x t) j.succ) volume 0 T ∧
      ∀ t ∈ Icc 0 T,
        x t j = ∫ s in 0..t, flux (rateLaw n x₀ w) (u s) (x s) j.castSucc -
          flux (rateLaw n x₀ w) (u s) (x s) j.succ) ∧
    (∀ i, 0 < rateLaw n x₀ w i (x T)) ∧
    ∑ i, V / rateLaw n x₀ w i (x T) ≤ E

/-- Time plus weighted enzyme usage during activation, `∫₀ᵀ (1 + ∑ᵢ αᵢ uᵢ(t)) dt`. -/
noncomputable def activationCost (n : ℕ) (α : Fin (n + 1) → ℝ)
    (T : ℝ) (u : ℝ → Fin (n + 1) → ℝ) : ℝ :=
  ∫ t in 0..T, 1 + ∑ i, α i * u t i

/-- The activation interval `[τᵢ, τᵢ₊₁)` of reaction `i`, for switching times
`τ₀ < τ₁ < ⋯ < τₙ`. -/
def activationInterval {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin n) : Set ℝ :=
  Ico (τ i.castSucc) (τ i.succ)

/-- **Bang-bang sequential activation of an unbranched metabolic pathway.** For `n ≥ 1`
intermediates, positive constant feeding substrate and enzyme budget, and nonnegative cost
weights, assume the rate factors are continuously differentiable on nonnegative concentrations,
vanish at zero, and have positive derivative at positive concentrations. Assume the prescribed
positive flux is feasible, expressed by the existence of an admissible activation.

The minimum over all piecewise continuous admissible controls and free final times is attained.
Its final time is unique, and its control is unique almost everywhere during activation. A
representative allocates the entire budget sequentially to reactions `0, …, n - 1` on strictly
ordered half-open intervals partitioning `[0, T)`, leaving reaction `n` inactive. At and after
`T`, constant enzyme levels `V / wᵢ(xᵢ(T⁻))` sustain flux `V`, with constant intermediate states.
Here `τ (i + 1)` is the source's `tᵢ`; the value at each switch is that of the next interval.
Isolated control values do not affect the integral dynamics or cost, hence the almost-everywhere
uniqueness convention. The constant substrate, piecewise continuity, differentiability, and
feasibility hypotheses are those of the source's Sections 2–3 and Assumption 1.

Source: D. Oyarzún, B. Ingalls, R. Middleton and D. Kalamatianos, "Optimal Metabolic Pathway
Activation", IFAC Proceedings Volumes 41 (2008), 12587–12592,
<https://doi.org/10.3182/20080706-5-kr-1001.02130>; preprint arXiv:0801.2447, Assumption 1,
Problem 1 and Theorem 1, <https://doi.org/10.48550/arXiv.0801.2447>. -/
public theorem_wanted exists_unique_optimal_sequential_activation
    (n : ℕ) (hn : 0 < n) (x₀ E V : ℝ) (hx₀ : 0 < x₀) (hE : 0 < E) (hV : 0 < V)
    (w : Fin (n + 1) → ℝ → ℝ)
    (hw : ∀ i, ContDiffOn ℝ 1 (w i) (Ici 0))
    (hw₀ : ∀ i, w i 0 = 0) (hw_pos : ∀ i s, 0 < s → 0 < deriv (w i) s)
    (α : Fin (n + 1) → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hfeasible : ∃ T u x, IsAdmissible n x₀ E V w T u x) :
    ∃ (T : ℝ) (u : ℝ → Fin (n + 1) → ℝ) (x : ℝ → Fin n → ℝ),
      IsAdmissible n x₀ E V w T u x ∧
      (∀ T' u' x', IsAdmissible n x₀ E V w T' u' x' →
        activationCost n α T u ≤ activationCost n α T' u') ∧
      (∀ T' u' x', IsAdmissible n x₀ E V w T' u' x' →
        activationCost n α T' u' = activationCost n α T u →
          T' = T ∧ u' =ᵐ[volume.restrict (Ico 0 T)] u) ∧
      (∃ τ : Fin (n + 1) → ℝ,
        τ 0 = 0 ∧ StrictMono τ ∧ τ (Fin.last n) = T ∧
        (⋃ i : Fin n, activationInterval τ i) = Ico 0 T ∧
        (∀ i j : Fin n, i ≠ j → Disjoint (activationInterval τ i) (activationInterval τ j)) ∧
        (∀ t ∈ Ico 0 T, ∀ i : Fin n,
          u t i.castSucc = if τ i.castSucc ≤ t ∧ t < τ i.succ then E else 0) ∧
        (∀ t ∈ Ico 0 T, u t (Fin.last n) = 0) ∧
        (∀ t ∈ Ico 0 T, ∑ i, u t i = E)) ∧
      ∀ t ∈ Ici T, x t = x T ∧ (∀ i, 0 ≤ u t i) ∧ (∑ i, u t i ≤ E) ∧
        ∀ i, u t i = V / rateLaw n x₀ w i (x T) ∧
          flux (rateLaw n x₀ w) (u t) (x t) i = V

end WantedExt.Biology.BangBangSequentialActivationWanted
