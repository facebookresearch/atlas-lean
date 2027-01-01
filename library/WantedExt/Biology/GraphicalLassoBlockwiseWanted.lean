/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
import Domains.Biology.StatisticalGenetics.Lassosum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fin.Tuple.Basic
import MathlibExt.Probability.Statistics.GraphicalLasso
import MathlibExt.Probability.Statistics.LinearModel.WeightedLasso

/-! # Graphical lasso by block coordinate descent -/

noncomputable section

namespace MathlibExt.Probability.Statistics.GraphicalLasso

open Matrix Finset
open scoped MatrixOrder
open WantedExt.Biology.LassosumWanted (summaryObjective)

variable {n : ℕ}

private abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ

-- Move column j to the last position, retaining the order of the other variables.
private def principal (A : Mat (n + 1)) (j : Fin (n + 1)) : Mat n :=
  A.submatrix j.succAbove j.succAbove

private def cross (A : Mat (n + 1)) (j : Fin (n + 1)) : Fin n → ℝ :=
  fun i => A (j.succAbove i) j

private def blockLoss (V : Mat n) (u : Fin n → ℝ) (ρ : ℝ) :=
  WeightedLasso.loss (CFC.sqrt V) ((CFC.sqrt V)⁻¹ *ᵥ u) (fun _ => ρ)

private def coordinateStep (V : Mat n) (u : Fin n → ℝ) (ρ : ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  let x := u i - ∑ k ∈ univ.erase i, V k i * b k
  Function.update b i (Real.sign x * max (|x| - ρ) 0 / V i i)

private def signVector (x γ : Fin n → ℝ) : Prop :=
  (∀ i, x i ≠ 0 → γ i = Real.sign (x i)) ∧ (∀ i, x i = 0 → γ i ∈ Set.Icc (-1) 1)

private def blockReduction (S : Mat (n + 1)) (ρ : ℝ) : Prop :=
  ∀ Θ : Mat (n + 1), Θ.PosDef → ∀ j : Fin (n + 1),
    let W := Θ⁻¹
    let V := principal W j
    let w := cross W j
    let u := cross S j
    let a := cross Θ j
    V.PosDef ∧
    ((∃ γ, signVector a γ ∧ w - u - ρ • γ = 0) ↔
      ∃ β, w = V *ᵥ β ∧ IsMinOn (blockLoss V u ρ) Set.univ β) ∧
    ∀ β, w = V *ᵥ β →
      a = (-Θ j j) • β ∧ Θ j j = 1 / (W j j - w ⬝ᵥ β)

-- The Gram form also makes sense for singular S₁₁, without taking its inverse square root.
private def regression (S : Mat (n + 1)) (ρ : ℝ) : Prop :=
  ∀ j : Fin (n + 1),
    let u := cross S j
    (∀ V : Mat n, V.PosDef → ∀ b,
      IsMinOn (blockLoss V u ρ) Set.univ b ↔ IsMinOn (summaryObjective 0 V u ρ) Set.univ b) ∧
    ∀ (N : ℕ) (X : Matrix (Fin N) (Fin (n + 1)) ℝ), S = Xᵀ * X → ∀ b,
      IsMinOn (summaryObjective 0 (principal S j) u ρ) Set.univ b ↔
        IsMinOn (WeightedLasso.loss (X.submatrix id j.succAbove) (X.col j) (fun _ => ρ))
          Set.univ b

private def recover (W : Mat (n + 1)) (B : Fin (n + 1) → Fin n → ℝ) : Mat (n + 1) :=
  of fun i j =>
    let d := 1 / (W j j - cross W j ⬝ᵥ B j)
    Fin.insertNth (α := fun _ => ℝ) j d ((-d) • B j) i

-- An arbitrary finite schedule of inner updates. The method specifies neither a starting
-- vector nor a tolerance; the exact solve is a minimizer fixed by all coordinate moves.
private abbrev Descent (n : ℕ) := (Fin n → ℝ) → List (Fin n) → Fin n → ℝ

private def blockStep (S W W' : Mat (n + 1)) (ρ : ℝ) (j : Fin (n + 1)) (β : Fin n → ℝ)
    (descend : Descent n) : Prop :=
  let V := principal W j
  let u := cross S j
  let loss := blockLoss V u ρ
  V.PosDef ∧ descend = List.foldl (coordinateStep V u ρ) ∧
    IsMinOn loss Set.univ β ∧ (∀ i, descend β [i] = β) ∧
    (∀ b i, IsMinOn (fun z => loss (Function.update b i z)) Set.univ (descend b [i] i)) ∧
    W'.IsSymm ∧ principal W' j = V ∧ W' j j = W j j ∧ cross W' j = V *ᵥ β

private def sweeps (S : Mat (n + 1)) (ρ : ℝ) (W : ℕ → Mat (n + 1))
    (β : ℕ → Fin n → ℝ) (descend : ℕ → Descent n) : Prop :=
  W 0 = S + ρ • 1 ∧ (∀ t, (W t).diag = (W 0).diag) ∧
    (∀ q : ℕ, ∀ j : Fin (n + 1),
      let t := q * (n + 1) + j.val
      blockStep S (W t) (W (t + 1)) ρ j (β t) (descend t)) ∧
    (∀ q : ℕ,
      let t := q * (n + 1)
      let Θ := recover (W t) (fun j => β (t + j.val))
      (∀ j : Fin (n + 1), W (t + j.val + 1) = W (t + j.val)) →
        Θ = (W t)⁻¹ ∧ IsGraphicalLassoEstimate (of fun _ _ => ρ) S Θ) ∧
    (ρ = 0 → S.PosDef → (∀ t, W t = S) ∧ recover S (fun j => β j.val) = S⁻¹)

/-- **Blockwise graphical lasso.** For a positive semidefinite real sample covariance `S` on
`n + 1` variables and constant penalty `ρ ≥ 0`, construct the iteration of Friedman, Hastie
and Tibshirani, with its block reduction. Any variable can be moved last, even for `n = 0`.

For positive definite precision `Θ` put `W = Θ⁻¹`, `V = W₁₁`, `w = w₁₂` and `u = s₁₂`.
The specified reduction has `V` positive definite. There is a sign subgradient `γ` of `θ₁₂`
(sign off zero, any value in `[-1,1]` at zero) with `w - u - ρ γ = 0` iff `w = V β` for a
minimizer of `‖V^(1/2) β - V^(-1/2) u‖₂² / 2 + ρ ‖β‖₁`. For `w = V β`, require
`θ₁₂ = -θ₂₂ β` and `θ₂₂ = 1 / (w₂₂ - wᵀ β)`. At an estimate, the optimality witness
restricts to the negative of a lasso subgradient at `β = V⁻¹ w`.

Use the equivalent quadratic loss `βᵀ V β - 2 βᵀ u + 2 ρ ‖β‖₁` for the substitution
`V = S₁₁`. For any normalized data matrix `X` with `S = Xᵀ X`, require the same minimizers
as regressing the target column on the others with half squared error and penalty `ρ ‖β‖₁`.

For `ρ > 0` or positive definite `S`, start at `S + ρ I`, positive definite even for singular
`S` when `ρ > 0`. Store the covariance at every step and one coefficient vector per step.
Cycle in index order, preserving the diagonal and the complementary block, and replace the
selected off-diagonal column and row symmetrically by `V β`. Provide the inner descent map
for any starting vector and finite list of coordinates, updating in list order. The exact
inner solve is a minimizer fixed by every update: at any iterate `b` replace only `bᵢ` by
`sign(x) max(|x| - ρ, 0) / Vᵢᵢ`, `x = uᵢ - ∑_{k ≠ i} Vₖᵢ bₖ`, minimizing in that coordinate.
On a full sweep without changes, the stored vectors give `W⁻¹` columnwise by the formulas
above and this is a graphical lasso estimate. No finite stopping time is required. For
`ρ = 0` and positive definite `S`, require `W = S` throughout and `S⁻¹` after one sweep.
For any `X` as above with `N` rows and zero column sums, require rank at most `N - 1`
(truncated at zero) for `S`, ruling out positive definiteness when `N ≤ n + 1`.

Source: [J. Friedman, T. Hastie and R. Tibshirani, *Sparse inverse covariance estimation with
the graphical lasso* (Section 2, equations (2.2)–(2.14) and algorithm)
(not read; unverified)][friedman2008graphical]. -/
public def_wanted blockwiseGraphicalLasso (S : Mat (n + 1)) (hS : S.PosSemidef)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    {run : (0 < ρ ∨ S.PosDef) → (ℕ → Mat (n + 1)) × (ℕ → Fin n → ℝ) × (ℕ → Descent n) //
      blockReduction S ρ ∧
      (∀ Θ : Mat (n + 1), ∀ h : IsGraphicalLassoEstimate (of fun _ _ => ρ) S Θ,
        let Γ := ((isGraphicalLassoEstimate_const_iff hρ hS.isHermitian.isSymm h.1).mp h).choose
        ∀ j : Fin (n + 1),
          let V := principal Θ⁻¹ j
          let β := V⁻¹ *ᵥ cross Θ⁻¹ j
          let ν := -cross Γ j
          signVector β ν ∧ V *ᵥ β - cross S j + ρ • ν = 0) ∧
      regression S ρ ∧
      (∀ (N : ℕ) (X : Matrix (Fin N) (Fin (n + 1)) ℝ), S = Xᵀ * X →
        (∀ j, ∑ i, X i j = 0) → S.rank ≤ N - 1 ∧ (N ≤ n + 1 → ¬S.PosDef)) ∧
      (0 < ρ → (S + ρ • (1 : Mat (n + 1))).PosDef) ∧
      ∀ h, sweeps S ρ (run h).1 (run h).2.1 (run h).2.2}

end MathlibExt.Probability.Statistics.GraphicalLasso
