/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight

/-!
# Normal limits for spanning IBD segments

For haploid samples, `N` is the gene-copy population size (twice the diploid individual count).
A time unit is `N` generations and thresholds `w` are measured in Morgans.
The spanning event uses the sum of the left and right extents on the same marked Kingman tree.

Both limits assume only the scaling regime `Regime`. The source states them only under its further
condition 3 (Theorems 3.3 and 4.3), a sign condition on each centered indicator given the sum of
the others (`ConditionalSign`). The source does not prove them without this condition.

For the right-sided event, `Regime.not_eventually_sign_right` and
`Regime.not_eventually_block_sign_right` prove that the sign condition is incompatible with this
regime, in the scalar model and, for `ℓ ≥ 1`, in each of the `ℓ` samples. This does not decide
whether the right-sided standardized counts themselves converge normally.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), Eq. (5), §3 (Theorems 3.1 and 3.3) and Theorem 4.3,
<https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Asymptotics
open ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-- The limit of Theorem 3.3, for the **spanning** event: on one marked Kingman tree with `n`
sampled gene copies, a pair is counted if the left and right extents of its shared segment add up
to at least `w`. Let `N > 0` and `w > 0`, and let `n` and `N w` tend to infinity with
`N w / n² → 0` and `n / (N w) → 0` (`Regime n N w`). Then the centered pair count divided by the
square root of the sum of its marginal variances tends weakly to the standard normal. `N` counts
haploid gene copies (twice the diploid individual count), time is in units of `N` generations, and
`w` is in Morgans.

The source states this limit only under its further condition 3: for every pair, the centered
indicator times the sum of the other centered indicators has nonnegative conditional expectation
given that sum. This statement does not assume condition 3. The source does not prove the limit
without it.

Source: [S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*
(Theorem 3.3)][temple2025identity]. -/
theorem_wanted tendsto_standardized_spanning (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w) :
    TendstoInDistribution (fun k => normalizedCenteredSum (law (n k)) (hit .spanning (N k) (w k)))
      atTop id (fun k => law (n k)) (gaussianReal 0 1)

/-- Spanning-segment version of Theorem 4.3. A fixed number `ℓ` of disjoint samples of `n` gene
copies each are blocks of one pooled tree. In each sample a pair is counted if the left and right
extents of its shared segment add up to at least `w`. Let `N > 0` and `w > 0`, and let `n` and
`N w` tend to infinity with `N w / n² → 0` and `n / (N w) → 0` (`Regime n N w`). Then the vector of
the `ℓ` centered pair counts, each divided by the square root of the sum of its marginal variances,
tends weakly to `ℓ` independent standard normals (for `ℓ = 0` this is trivial). `N` is the
population gene-copy count (`2D` for `D` diploid individuals); `w` is in Morgans and one coalescent
unit equals `N` generations. Only the limit is a product of independent standard normals.

The source states this limit only under its further condition 3: in each sample and for every pair,
the centered indicator times the sum of the other centered indicators of that sample has
nonnegative conditional expectation given that sum. This statement does not assume condition 3.
The source does not prove the limit without it.

Source: [S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*
(Theorem 4.3)][temple2025identity]. -/
theorem_wanted tendsto_standardized_spanning_blocks (ℓ : ℕ) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w) :
    TendstoInDistribution (fun k ω (i : Fin ℓ) => normalizedCenteredSum (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s)) ω) atTop id
      (fun k => law (ℓ * n k)) (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)

/-- Marginal orders from §3: Eq. (5), the bounds immediately after Eq. (6), and the paragraph
before Theorem 3.3. Fig. 2 attributes the right-sided bounds to Eq. (5) and Lemmas A.3–A.4,
and the spanning bounds to Lemma A.5. The population scale `N` counts haploid gene copies
(twice the diploid individual count); `w` is in Morgans.
Two pairs covering `m` labels have variance order `1/(Nw)` when equal (`m=2`), covariance
order `1/(Nw)²` with one common label (`m=3`), and `1/(Nw)³` when disjoint (`m=4`). -/
theorem_wanted covariance_hit_isBigO {m : ℕ} (s t : LineagePair m)
    (hcover : s.val ∪ t.val = Finset.univ) (e : Extent) (N w : ℕ → ℝ)
    (hN : ∀ k, 0 < N k) (hw : ∀ k, 0 < w k)
    (hscale : Tendsto (fun k => N k * w k) atTop atTop) :
    (fun k => covariance (hit e (N k) (w k) s) (hit e (N k) (w k) t) (law m))
      =O[atTop] (fun k => ((N k * w k) ^ (m - 1))⁻¹)

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
