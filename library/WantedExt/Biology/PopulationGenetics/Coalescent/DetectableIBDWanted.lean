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
# Conditional normal limits for spanning IBD segments

For haploid samples, `N` is the gene-copy population size (twice the diploid individual count).
A time unit is `N` generations and thresholds `w` are measured in Morgans.
The spanning event uses the sum of the left and right extents on the same marked Kingman tree.
The sign condition is given the sum of the other centered indicators, for every pair in every
sufficiently late row. A finite prefix is immaterial to weak convergence.

The one-sided event is different: `Regime.not_eventually_sign_right` and
`Regime.not_eventually_block_sign_right` prove that its sign premise is incompatible with this
regime, in the scalar model and in every nonempty block. The corresponding conditional
implications therefore yield no distributional conclusion for an admissible right-sided array.
This does not decide whether the right-sided standardized counts themselves converge normally.
Nor does the argument about cuts apply to the sum of the two extents.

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

/-- Theorem 3.3, for the **spanning** event. The centered pair count divided by the square root
of the sum of its marginal variances tends weakly to the standard normal, conditional on the
stated sign assumption for these spanning indicators. `N` counts haploid gene copies (twice the
diploid individual count), time is in units of `N` generations, and `w` is in Morgans. -/
theorem_wanted tendsto_standardized_spanning (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit .spanning (N k) (w k))) :
    TendstoInDistribution (fun k => normalizedCenteredSum (law (n k)) (hit .spanning (N k) (w k)))
      atTop id (fun k => law (n k)) (gaussianReal 0 1)

/-- Spanning-segment version of Theorem 4.3. Fixed, disjoint, equally sized samples are blocks
of one pooled tree. `N` is the population gene-copy count (`2D` for `D` diploid individuals); `w`
is in Morgans and one coalescent unit equals `N` generations. Only the limit is a product of
independent standard normals. -/
theorem_wanted tendsto_standardized_spanning_blocks (ℓ : ℕ) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ∀ i : Fin ℓ, ConditionalSign (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s))) :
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
