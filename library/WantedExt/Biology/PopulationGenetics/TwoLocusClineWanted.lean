/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TwoLocusCline.Threshold

/-! # Elliptic and parabolic stability of the monomorphic cline equilibria -/

open Set MeasureTheory
open scoped NNReal ENNReal
open Domains.Biology.PopulationGenetics.TwoLocusCline

@[expose] public section

namespace WantedExt.Biology.TwoLocusCline

variable {n : ℕ}

/-- For a Hölder continuous Neumann weight, the lowest real eigenvalue exists and is the
infimum used in the principal-eigenvalue definition. For a sign-changing weight with
nonnegative mean it is strictly negative at every positive selection strength, even at
zero mean.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 3.1(a), equations (3.5)–(3.8)](https://arxiv.org/abs/1808.03665v2). -/
theorem_wanted scalar_neumann_principal (H : Habitat n) (h : Space n → ℝ)
    (γ C : ℝ≥0) (hγ : 0 < γ) (hγ1 : γ < 1) (hC : HolderOnWith C γ h (closure H.region)) :
    ∀ lam > 0, IsLeast {μ | ScalarEigen H h lam μ} (principal H h lam) ∧
      (SignChanging H h → 0 ≤ average H h → principal H h lam < 0)

/-- A branch with negative mean has a positive threshold. It crosses zero at the threshold
if the weight is positive somewhere, and otherwise the threshold is infinite. This applies
to both unshifted and recombination-shifted branches, including constant negative weights.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 3.1(b), Remark 3.2, and before (4.14)](https://arxiv.org/abs/1808.03665v2). -/
theorem_wanted scalar_negative_mean_threshold (H : Habitat n) (h : Space n → ℝ)
    (γ C : ℝ≥0) (hγ : 0 < γ) (hγ1 : γ < 1) (hC : HolderOnWith C γ h (closure H.region))
    (hmean : average H h < 0) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    let L := cutoff (principal H h) ρ
    0 < L ∧ (L < ⊤ ↔ ∃ x ∈ H.region, 0 < h x) ∧
      ∀ lam > 0,
        (ENNReal.ofReal lam < L → 0 < principal H h lam + ρ) ∧
        (ENNReal.ofReal lam = L → principal H h lam + ρ = 0) ∧
        (L < ENNReal.ofReal lam → principal H h lam + ρ < 0)

/-- The triangular Neumann system has exactly the two neighboring scalar spectra and the
complementary scalar spectrum shifted by `+ρ`. This includes coincident eigenvalues;
it does not assert that the coupled operator is diagonalizable.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Lemma 4.1 and equations (4.10)–(4.13)](https://arxiv.org/abs/1808.03665v2). -/
theorem_wanted vertex_spectrum (H : Habitat n) (a b : Space n → ℝ)
    (hA : SelectionHypotheses H a b) (lam ρ : ℝ) (hlam : 0 < lam) (hρ : 0 ≤ ρ)
    (j : Gamete) (μ : ℂ) : ModeEigen H a b lam ρ j μ ↔
      μ.im = 0 ∧
        ((∃ k, Neighbor j k ∧ ScalarEigen H (weight a b k j) lam μ.re) ∨
          ScalarEigen H (weight a b (opposite j) j) lam (μ.re - ρ))

/-- Theorem 4.4: only the uniquely highest-mean vertex can be stable. For it, the
critical strength is the finite positive minimum of the three scalar thresholds. No
stability conclusion is drawn at equality.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Theorem 4.4 and equation (4.14)](https://arxiv.org/abs/1808.03665v2). -/
theorem_wanted generic_vertex_stability (H : Habitat n) (a b : Space n → ℝ)
    (hA : SelectionHypotheses H a b) (i : Gamete) (hi : Best (average H a) (average H b) i)
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ j ≠ i, ∀ lam > 0, LinearlyUnstable H a b lam ρ j) ∧
    0 < critical H a b i ρ ∧ critical H a b i ρ < ⊤ ∧
    ∀ lam > 0,
      (ENNReal.ofReal lam < critical H a b i ρ → LinearlyStable H a b lam ρ i) ∧
      (critical H a b i ρ < ENNReal.ofReal lam → LinearlyUnstable H a b lam ρ i)

/-- In the tied-mean case, including when both allelic means are zero, every vertex
has a sign-changing neighboring mode of zero mean. Each vertex is linearly unstable.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, equation (4.8b) and Proposition 4.8](https://arxiv.org/abs/1808.03665v2). -/
theorem_wanted tied_vertex_instability (H : Habitat n) (a b : Space n → ℝ)
    (hA : SelectionHypotheses H a b) (htie : average H a = 0 ∨ average H b = 0)
    (lam ρ : ℝ) (hlam : 0 < lam) (hρ : 0 ≤ ρ) : ∀ j, LinearlyUnstable H a b lam ρ j

/-- Large diffusion at fixed unscaled selection and recombination makes the best vertex
stable and uniformly attracting for strictly positive initial profiles. It cannot attract
every profile on the closed simplex: the other vertices remain stationary.

Source: Su, Lam and Bürger, [arXiv:1808.03665v2, Theorem 4.6, (4.17b) and Remark 4.7](https://arxiv.org/abs/1808.03665v2).

The basin reflects the interior used in the source proof, not unconditional attraction
on invariant faces. The unscaled rates are held fixed as diffusion grows. -/
theorem_wanted best_vertex_large_diffusion (H : Habitat n) (a b : Space n → ℝ)
    (hA : SelectionHypotheses H a b) (i : Gamete) (hi : Best (average H a) (average H b) i)
    (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) :
    ∃ d₀ > 0, ∀ d > d₀, UniformStable H a b d s r i ∧
      ∀ u, IsTrajectory H a b d s r u →
        (∀ x ∈ closure H.region, ∀ j, 0 < u 0 x j) → UniformLimit H u i

end WantedExt.Biology.TwoLocusCline
