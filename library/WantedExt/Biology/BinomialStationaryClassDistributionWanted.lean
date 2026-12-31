/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace WantedExt.Biology.BinomialStationaryClassDistributionWanted

/-- **Binomial stationary class distribution.** Start with one particle of class $r$ among
the classes $0,\ldots,R$. Each class-$j$ particle produces exactly $j$ copies. On a probability
space of total mass $1$, the neutral-effect events for individual copies are measurable and
mutually independent. Each copy stays in its parent's class with probability $1-d$ and drops
one class otherwise, where $0<d\leq 1$.

Write $Z_n^k$ for the number of class-$k$ particles in generation $n$, and let
$S_r=\{\omega:\ Z_n^r(\omega)>0\text{ for every }n\}$. If $r(1-d)>1$, then $S_r$ has
positive probability. Conditional on $S_r$, almost surely the relative frequencies of all
classes converge to $u_k=\binom{r}{k}(1-d)^k d^{(r-k)}$ for $0\leq k\leq r$, and to
$u_k=0$ for $r<k\leq R$. These masses sum to $1$. Their mean is
$\bar{k}=\sum_{k=0}^{R}k u_k=r(1-d)$, and their variance is
$\bigl(\sum_{k=0}^{R}k^2u_k\bigr)-\bar{k}^2=rd(1-d)$. Taking $r=R$ gives the
maximal-class result. If $r(1-d)<1$, then $S_r$ has probability zero. Classes $0$ and $1$,
when present, are always subcritical.

Source: Fernando Antoneli, Francisco Bosco, Diogo Castro and Luiz Mario Janini,
“Viral Evolution and Adaptation as a Multivariate Branching Process”, arXiv:1110.3368,
Theorem 3.2. -/
theorem_wanted binomial_stationary_class_distribution
    {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (R : ℕ) (r : Fin (R + 1)) (d : ℝ) (_hd_pos : 0 < d) (_hd_le : d ≤ 1)
    (B : ℕ × Fin (R + 1) × ℕ × ℕ → Ω → Bool)
    (_hMeas : ∀ i, MeasurableSet {ω | B i ω = true})
    (_hIndep : ProbabilityTheory.iIndepSet (fun i => {ω | B i ω = true}) P)
    (_hNeutral : ∀ i, P {ω | B i ω = true} = ENNReal.ofReal (1 - d))
    (Z : ℕ → Fin (R + 1) → Ω → ℕ)
    (_hStart : ∀ k ω, Z 0 k ω = if k = r then 1 else 0)
    (_hStep : ∀ (n : ℕ) (k : Fin (R + 1)) (ω : Ω),
      Z (n + 1) k ω =
        ∑ j : Fin (R + 1), ∑ a ∈ Finset.range (Z n j ω), ∑ b ∈ Finset.range j.val,
          if (if B (n, j, a, b) ω = true then j.val else j.val - 1) = k.val
          then 1 else 0) :
    let S : Set Ω := {ω | ∀ n : ℕ, 0 < Z n r ω}
    let u : Fin (R + 1) → ℝ := fun k =>
      (Nat.choose r.val k.val : ℝ) * (1 - d) ^ k.val * d ^ (r.val - k.val)
    let m : ℝ := ∑ k : Fin (R + 1), (k.val : ℝ) * u k
    (∀ j : Fin (R + 1), j.val ≤ 1 → (j.val : ℝ) * (1 - d) < 1) ∧
    ((r.val : ℝ) * (1 - d) < 1 → P S = 0) ∧
    (1 < (r.val : ℝ) * (1 - d) →
      0 < P S ∧
      (∀ᵐ ω ∂(P.restrict S), ∀ k : Fin (R + 1),
        Tendsto (fun n : ℕ => (Z n k ω : ℝ) / (∑ j : Fin (R + 1), (Z n j ω : ℝ)))
          atTop (𝓝 (u k))) ∧
      (∑ k : Fin (R + 1), u k) = 1 ∧
      m = (r.val : ℝ) * (1 - d) ∧
      (∑ k : Fin (R + 1), (k.val : ℝ) ^ 2 * u k) - m ^ 2 =
        (r.val : ℝ) * d * (1 - d))

end WantedExt.Biology.BinomialStationaryClassDistributionWanted
