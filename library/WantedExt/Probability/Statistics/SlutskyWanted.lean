/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Slutsky's theorem for matrix-vector products

Each pair may live on a different probability space, so the convergence in probability
hypothesis uses the measure of each deviation event rather than a single fixed measure.
-/

@[expose] public section

open Filter Matrix Topology
open scoped Matrix.Norms.Elementwise

namespace MeasureTheory

/-- **Slutsky's theorem for a random matrix times a random vector.** Let $k,m$ be nonnegative
integers. For each $n \in \mathbb N$, let $A_n$ be a real $k \times m$ random matrix and $Y_n$
a random vector in $\mathbb R^m$ on the same probability space $(\Omega_n,P_n)$. Let $B$ be a
fixed real $k \times m$ matrix and $Z$ a random vector in $\mathbb R^m$ on any probability
space. All entries and coordinates are measurable up to null sets. No independence is assumed.

Suppose $Y_n$ converges in distribution to $Z$ and $A_n$ converges in probability to $B$:
for every $\varepsilon > 0$,

$$P_n\{\|A_n-B\|_{\max} \ge \varepsilon\} \longrightarrow 0,$$

where the norm is the largest absolute entry, or zero for an empty matrix. Then $A_nY_n$
converges in distribution to $BZ$ as $n \to \infty$. An empty sum is zero, and for $k=0$
the output space has just one vector.

Source: A. W. van der Vaart, *Asymptotic Statistics* (1998),
Chapter 2 (Slutsky's lemma) (not read; unverified). -/
theorem_wanted TendstoInDistribution.mulVec_of_tendstoInMeasure_const {k m : ℕ}
    {Ω : ℕ → Type*} {Ω' : Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {mΩ' : MeasurableSpace Ω'}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {Y : (n : ℕ) → Ω n → Fin m → ℝ} {Z : Ω' → Fin m → ℝ}
    {A : (n : ℕ) → Ω n → Matrix (Fin k) (Fin m) ℝ} {B : Matrix (Fin k) (Fin m) ℝ}
    (hY : TendstoInDistribution Y atTop Z P Q)
    (hA : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤ ‖A n ω - B‖}) atTop (𝓝 0))
    (hA_meas : ∀ n i j, AEMeasurable (fun ω ↦ A n ω i j) (P n)) :
    TendstoInDistribution (fun n ω ↦ A n ω *ᵥ Y n ω) atTop (fun ω ↦ B *ᵥ Z ω) P Q

end MeasureTheory
