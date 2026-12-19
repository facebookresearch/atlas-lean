/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.SummaryStatisticNNLSWanted

open Matrix
open scoped BigOperators

structure ActiveState (r : ℕ) where
  weights : Fin r → ℝ
  active : Finset (Fin r)
  solving : Bool

noncomputable def quadratic {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b w : Fin r → ℝ) : ℝ :=
  w ⬝ᵥ (H *ᵥ w) - 2 * (w ⬝ᵥ b)

def feasible (r : ℕ) : Set (Fin r → ℝ) := {w | ∀ j, 0 ≤ w j}

noncomputable def restrictedWeights {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (A : Finset (Fin r)) : Fin r → ℝ := by
  classical
  let z := (H.submatrix (fun j : A => j.val) (fun j : A => j.val))⁻¹ *ᵥ
    (fun j : A => b j.val)
  exact fun j => if hj : j ∈ A then z ⟨j, hj⟩ else 0

noncomputable def terminal {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (s : ActiveState r) : Prop :=
  s.solving = false ∧ ∀ j, j ∉ s.active → (b - H *ᵥ s.weights) j ≤ 0

noncomputable def lawsonHansonStep {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (s t : ActiveState r) : Prop := by
  classical
  let g := b - H *ᵥ s.weights
  let z := restrictedWeights H b s.active
  exact
    if s.solving = false then
      ((∀ j, j ∉ s.active → g j ≤ 0) ∧ t = s) ∨
      (∃ j, j ∉ s.active ∧ 0 < g j ∧
        (∀ k, k ∉ s.active → g k ≤ g j) ∧
        t = ⟨s.weights, insert j s.active, true⟩)
    else
      ((∀ j ∈ s.active, 0 < z j) ∧ t = ⟨z, s.active, false⟩) ∨
      (∃ j ∈ s.active, z j ≤ 0 ∧
        let α := s.weights j / (s.weights j - z j)
        (∀ k ∈ s.active, z k ≤ 0 →
          α ≤ s.weights k / (s.weights k - z k)) ∧
        let w := s.weights + α • (z - s.weights)
        t = ⟨w, s.active.filter (fun k => 0 < w k), true⟩)

noncomputable def lawsonHansonRun {r : ℕ} (H : Matrix (Fin r) (Fin r) ℝ)
    (b : Fin r → ℝ) (run : ℕ → ActiveState r) : Prop :=
  run 0 = ⟨0, ∅, false⟩ ∧ ∀ t, lawsonHansonStep H b (run t) (run (t + 1))

noncomputable def tuningLoss {n m r : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (y : Fin n → ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (w : Fin r → ℝ) : ℝ :=
  ∑ i, (y i - ((X * P) *ᵥ w) i) ^ 2

noncomputable def averageWeights {r : ℕ} (w : Fin 4 → Fin r → ℝ) : Fin r → ℝ :=
  (1 / 4 : ℝ) • ∑ s, w s

noncomputable def ensembleCoefficients {mfull r : ℕ}
    (Pfull : Matrix (Fin mfull) (Fin r) ℝ) (w : Fin 4 → Fin r → ℝ) : Fin mfull → ℝ :=
  Pfull *ᵥ averageWeights w

/-- **Summary-statistic NNLS weights for combining polygenic scores.**
For four tuning splits with positive finite sample counts and finitely many component
scores, assume the exact moment identities `X_sᵀ X_s = n_s D` and
`X_sᵀ y_s = n_s β̃_s`, and positive definiteness of `H_s = P_sᵀ D P_s`.
Then residual correlations and every genuinely restricted least-squares solve agree
exactly with their summary-statistic expressions. This is the in-sample specialization
of the reference-LD approximations, not an error bound or an asymptotic assertion.

The exact-arithmetic Lawson–Hanson run starts with zero weights and an empty active
set. In the outer phase it enters an inactive index maximizing a positive residual
correlation (ties may be resolved arbitrarily). In the inner phase it solves the
principal active system, accepts a strictly positive solution, or takes the minimum
ratio step to the nonnegative boundary and releases all zeroed active indices.
Terminal states are repeated. Runs exist, remain feasible, and every run reaches a
terminal state after finitely many transitions and stays there. Its weights are the
unique nonnegative minimizer of the summary quadratic, equivalently of the tuning
residual sum of squares. Inverses act on the active subtype, including the empty set.

The four fitted vectors are averaged with coefficient `1/4`, and the resulting
nonnegative weights are applied to the separate full-data refit matrix `Pfull`, indexed
by the full, unpruned SNP set `Fin mfull`. The tuning matrices and marginal statistics
use the LD-pruned SNP set `Fin m`; no equality or correspondence between these SNP
index sets is assumed.
The Gaussian data-fission prerequisite supplies the pseudo-GWAS split context;
no Gaussian law or unproved prerequisite is assumed here.

Source: L. Xu, Y. Dong, X. Zeng, Z. Bian, G. Zhou, L. Guan and H. Zhao,
"MIXPRS enables multi-population and multi-method polygenic risk scores using summary
statistics", Nature Genetics (2026), Methods, Steps 2–3 and Algorithm 1,
https://doi.org/10.1038/s41588-026-02637-4.

Source: C. L. Lawson and R. J. Hanson, Solving Least Squares Problems, SIAM (1995). -/
public theorem_wanted summaryStatisticNNLS
    (m mfull r : ℕ) (hr : 0 < r) (n : Fin 4 → ℕ) (hn : ∀ s, 0 < n s)
    (X : (s : Fin 4) → Matrix (Fin (n s)) (Fin m) ℝ)
    (y : (s : Fin 4) → Fin (n s) → ℝ)
    (P : Fin 4 → Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (β : Fin 4 → Fin m → ℝ)
    (Pfull : Matrix (Fin mfull) (Fin r) ℝ)
    (hGram : ∀ s, (X s)ᵀ * X s = (n s : ℝ) • D)
    (hMarginal : ∀ s, (X s)ᵀ *ᵥ y s = (n s : ℝ) • β s)
    (hPD : ∀ s, ((P s)ᵀ * D * P s).PosDef) :
    let H := fun s => (P s)ᵀ * D * P s
    let b := fun s => (P s)ᵀ *ᵥ β s
    (∀ s,
      (∀ w : Fin r → ℝ,
        (X s * P s)ᵀ *ᵥ (y s - (X s * P s) *ᵥ w) =
          (n s : ℝ) • (b s - H s *ᵥ w)) ∧
      (∀ A : Finset (Fin r),
        let PA := (P s).submatrix id (fun j : A => j.val)
        (((X s * PA)ᵀ * (X s * PA))⁻¹ *ᵥ ((X s * PA)ᵀ *ᵥ y s)) =
          ((PAᵀ * D * PA)⁻¹ *ᵥ (PAᵀ *ᵥ β s))) ∧
      (∃ run, lawsonHansonRun (H s) (b s) run) ∧
      (∃! w, w ∈ feasible r ∧ IsMinOn (quadratic (H s) (b s)) (feasible r) w) ∧
      (∀ w, w ∈ feasible r →
        (IsMinOn (quadratic (H s) (b s)) (feasible r) w ↔
          IsMinOn (tuningLoss (X s) (y s) (P s)) (feasible r) w)) ∧
      (∀ run, lawsonHansonRun (H s) (b s) run →
        (∀ t, (run t).weights ∈ feasible r) ∧
        ∃ T, terminal (H s) (b s) (run T) ∧
          (∀ t, T ≤ t → run t = run T) ∧
          IsMinOn (quadratic (H s) (b s)) (feasible r) (run T).weights)) ∧
    (∀ w : Fin 4 → Fin r → ℝ,
      (∀ s, w s ∈ feasible r ∧
        IsMinOn (quadratic (H s) (b s)) (feasible r) (w s)) →
      averageWeights w ∈ feasible r ∧
      averageWeights w = (1 / 4 : ℝ) • ∑ s, w s ∧
      ensembleCoefficients Pfull w = Pfull *ᵥ averageWeights w)

end WantedExt.Biology.SummaryStatisticNNLSWanted
