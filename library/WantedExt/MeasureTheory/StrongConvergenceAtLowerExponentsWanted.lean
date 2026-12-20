/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Batteries.Util.ProofWanted
import MathlibExt.Geometry.SymmetricMahlerVolume.SymmetricMahlerVolumeBound
import MathlibExt.Probability.Martingale.RealizedQV

/-!
# Strong convergence below the exponent of weak convergence

For a proof by truncation, the Markov bound on the level sets of $|u_j - f|^p$ is
`MathlibExt.Probability.Martingale.measure_ge_le_ofReal_integral_div` from `RealizedQV`.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- Let $A \subseteq \mathbb R^n$ be Lebesgue measurable and of finite measure, and let
$1 < p < \infty$. Suppose a sequence $(u_j)$ in the real space $L^p(A)$ converges to
$f \in L^p(A)$ both against every continuous linear functional and pointwise almost everywhere
on $A$. Then $\|u_j - f\|_{L^q(A)}$ tends to zero for every $q$ with $1 < q < p$.

Source: [Juha Kinnunen, *Real Analysis* (Aalto University, 2026, §5.4, Theorem 5.29,
pp. 142–143)][kinnunen2026real] (not read; unverified). -/
theorem_wanted tendsto_eLpNorm_sub_of_weak_tendsto_of_ae_tendsto
    {n : ℕ} {A : Set (Fin n → ℝ)} (hA : NullMeasurableSet A volume)
    (hAfin : OpenProblem30000631.euclideanVolume A < ∞)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p < ∞)
    {u : ℕ → Lp ℝ p (volume.restrict A)} {f : Lp ℝ p (volume.restrict A)}
    (hweak : letI hp₁ : Fact (1 ≤ p) := ⟨hp.le⟩
      ∀ ℓ : StrongDual ℝ (Lp ℝ p (volume.restrict A)),
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 (ℓ f)))
    (hae : ∀ᵐ x ∂volume.restrict A, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    ∀ q : ℝ≥0∞, 1 < q → q < p →
      Tendsto (fun j => eLpNorm (fun x => u j x - f x) q (volume.restrict A)) atTop (𝓝 0)

end MeasureTheory
