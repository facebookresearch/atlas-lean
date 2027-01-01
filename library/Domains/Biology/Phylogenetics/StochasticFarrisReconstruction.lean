/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MultilocusCoalescentJC
public import Domains.Biology.PopulationGenetics.MultispeciesCoalescentSitePatterns
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Triplet reconstruction from the stochastic Farris transform

Two disjoint reduction groups estimate root-to-leaf height offsets. Two other groups
estimate quantiles after adding Jukes–Cantor noise and then select a strict winner. The
joint mass sums over the original observations and the added randomized increments. The
estimator never receives the true tree or true height offsets.

Source: Dasarathy, Mossel, Nowak and Roch, arXiv:1707.04300v1, §2.2, Algorithms 1–2, §3.2
(Definition 5), and Appendix C (Proposition 3). See `estimateOffset` for the orientation of the
logarithmic height difference.
-/

@[expose] public noncomputable section

open Finset
open scoped BigOperators
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent.SitePatterns (RootedTriple)

namespace Domains.Biology.Phylogenetics.StochasticFarris

/-- The four sets of loci used for estimating preliminary quantiles, estimating height
differences, estimating final quantiles, and scoring candidate cherries. Disjointness
and coverage are the separate `LocusGroups.Partition` condition.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix C, Proposition 3. -/
structure LocusGroups (m : ℕ) where
  /-- Loci for quantiles in the untransformed data. -/
  r₁ : Finset (Fin m)
  /-- Held-out loci to estimate height differences, with each locus split into two halves. -/
  r₂ : Finset (Fin m)
  /-- Loci for transformed-data quantiles. -/
  q₁ : Finset (Fin m)
  /-- Held-out loci for the final scores. -/
  q₂ : Finset (Fin m)

/-- The four locus groups form a partition.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix C, Proposition 3. -/
def LocusGroups.Partition {m : ℕ} (G : LocusGroups m) : Prop :=
  Disjoint G.r₁ G.r₂ ∧ Disjoint G.r₁ G.q₁ ∧ Disjoint G.r₁ G.q₂ ∧
    Disjoint G.r₂ G.q₁ ∧ Disjoint G.r₂ G.q₂ ∧ Disjoint G.q₁ G.q₂ ∧
    G.r₁ ∪ G.r₂ ∪ G.q₁ ∪ G.q₂ = univ

/-- The observed mismatch count of two leaves on the selected sites of a locus.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 1 and Algorithm 2. -/
def mismatchCount {m k n : ℕ} (data : Alignment m k n) (i : Fin m)
    (sites : Finset (Fin k)) (x y : Fin n) : ℕ :=
  (sites.filter fun j => data i j x ≠ data i j y).card

/-- The mismatch fraction: divide the number of differing sites by the number in the set.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 2. -/
def mismatchFraction {m k n : ℕ} (data : Alignment m k n) (i : Fin m)
    (sites : Finset (Fin k)) (x y : Fin n) : ℝ :=
  (mismatchCount data i sites x y : ℝ) / sites.card

/-- The empirical `p`-quantile of the values in `loci`: sort the observations with
multiplicities and take the one-based `max 1 (floor (p * count))`-th value. Returns `none`
if there is no such order statistic.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 2; zero-index clipping and empty data are Lean conventions. -/
def empiricalQuantile {m : ℕ} (loci : Finset (Fin m)) (value : Fin m → ℝ) (p : ℝ) : Option ℝ :=
  let values := (loci.sort (· ≤ ·)).map value
  let sorted := values.mergeSort fun a b => decide (a ≤ b)
  let idx := ⌊p * loci.card⌋₊
  sorted[(max 1 idx - 1)]?

/-- The ordered offset of two leaves from their mean mismatch proportions to the third leaf.
The Jukes–Cantor inverse is used only below `3/4`; empirical proportions are nonnegative.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix D.1.2, difference of the two Jukes–Cantor distances. -/
def offsetFromMismatch (pxz pyz : ℝ) : Option ℝ :=
  if pxz < 3 / 4 ∧ pyz < 3 / 4 then some (jcDistance pxz - jcDistance pyz) else none

/-- From the second halves of matching loci, estimate `height x - height y` by subtracting
`d_yz` from `d_xz`, with `d` the Jukes–Cantor distance of the mean mismatch fraction. In
arXiv:1707.04300v1, Algorithm 2 and the display before Proposition 6 print the reversed ratio.
The identity in Appendix D.1.2 explicitly uses `d_xz - d_yz`, as required by Definition 5.
Empty selected groups and fractions outside the finite inverse's domain return `none`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 2 and Appendix D.1.2; odd lengths use the sizes of the two halves. -/
def estimateOffset {m k : ℕ} (data : Alignment m k 3) (G : LocusGroups m)
    (x y z : Fin 3) : Option ℝ := do
  let full i a b := mismatchFraction data i univ a b
  let down := (univ : Finset (Fin k)).filter fun j => j.val < k / 2
  let up := (univ : Finset (Fin k)).filter fun j => k / 2 ≤ j.val
  let xyLow ← empiricalQuantile G.r₁ (fun i => full i x y) (1 / 3)
  let xzLow ← empiricalQuantile G.r₁ (fun i => full i x z) (2 / 3)
  let xzHigh ← empiricalQuantile G.r₁ (fun i => full i x z) (5 / 6)
  let yzLow ← empiricalQuantile G.r₁ (fun i => full i y z) (2 / 3)
  let yzHigh ← empiricalQuantile G.r₁ (fun i => full i y z) (5 / 6)
  let selected := G.r₂.filter fun i =>
    mismatchFraction data i down x y ≤ xyLow ∧
      mismatchFraction data i down x z ∈ Set.Icc xzLow xzHigh ∧
      mismatchFraction data i down y z ∈ Set.Icc yzLow yzHigh
  if selected = ∅ ∨ up = ∅ ∨ down = ∅ then none else
    let mxz := (∑ i ∈ selected, mismatchFraction data i up x z) / selected.card
    let myz := (∑ i ∈ selected, mismatchFraction data i up y z) / selected.card
    offsetFromMismatch mxz myz

/-- Run the two offset estimates on pairs `(0,1)` and `(1,2)` and infer the third by
subtraction. Return nonnegative distances to the longest estimated root-to-leaf path,
using zero as the unidentifiable common baseline for the height of leaf `2`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 2 and §3.2, Definition 5; the additive baseline is a convention. -/
def estimatedExtensions {m k : ℕ} (data : Alignment m k 3) (G : LocusGroups m) :
    Option (Fin 3 → ℝ) := do
  let d₀₁ ← estimateOffset data G 0 1 2
  let d₁₂ ← estimateOffset data G 1 2 0
  let height : Fin 3 → ℝ := ![d₀₁ + d₁₂, d₁₂, 0]
  let tallest := max (height 0) (max (height 1) (height 2))
  return fun x => tallest - height x

/-- The quantile level scale of Proposition 3, `max(log(m)/m, sqrt(log(k))/sqrt(k))`. The
paper uses this for positive numbers of loci and sites.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
Appendix C, Proposition 3. -/
def quantileScale (m k : ℕ) : ℝ :=
  max (Real.log m / m) (Real.sqrt (Real.log k) / Real.sqrt k)

/-- A triplet is selected only when its cherry score is strictly greater than both others;
a tie between the highest scores has no output.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 1's return step, with `none` for no strict winner. -/
def strictWinner (sab sbc sca : ℕ) : Option RootedTriple :=
  if sbc < sab ∧ sca < sab then some .ab
  else if sab < sbc ∧ sca < sbc then some .bc
  else if sab < sca ∧ sbc < sca then some .ca else none

/-- Algorithm 1 on transformed observations. `q₁` supplies three empirical quantiles at level
`c * quantileScale m k`. Use their maximum as the common threshold and return the unique
cherry with the strictly greatest fraction of `q₂` loci at or below the threshold.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, Algorithm 1; absence of a strict winner is represented by `none`. -/
def quantileTest {m k : ℕ} (data : Alignment m k 3) (G : LocusGroups m) (c : ℝ) :
    Option RootedTriple := do
  let count i x y := (mismatchCount data i univ x y : ℝ)
  let level := c * quantileScale m k
  let ab ← empiricalQuantile G.q₁ (fun i => count i 0 1) level
  let bc ← empiricalQuantile G.q₁ (fun i => count i 1 2) level
  let ca ← empiricalQuantile G.q₁ (fun i => count i 2 0) level
  let cutoff := max ab (max bc ca)
  let score x y := (G.q₂.filter fun i => count i x y ≤ cutoff).card
  return ← strictWinner (score 0 1) (score 1 2) (score 2 0)

/-- A predicted cherry is correct if a clade of the true tree includes its two leaves and
excludes the third. The three sampled labels are given by an injective map `pick`.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.2, paragraph defining rooted triplets before Theorem 1; clade test derived here. -/
def RootedTripleMatches {n : ℕ} (S : SpeciesPhylogeny n) (pick : Fin 3 ↪ Fin n)
    (found : RootedTriple) : Prop :=
  let separates (x y z : Fin 3) :=
    ∃ U ∈ S.tree.clusters, pick x ∈ U ∧ pick y ∈ U ∧ pick z ∉ U
  match found with
  | .ab => separates 0 1 2
  | .bc => separates 1 2 0
  | .ca => separates 2 0 1

/-- Success mass for the full experiment. Sum the MSC–JC alignment mass times the conditional
success mass under the independent leaf increments. A failed preliminary estimate or a tied
quantile test contributes zero; the estimator sees only the selected triple's sequences.

Source: Dasarathy, Mossel, Nowak and Roch, <https://arxiv.org/abs/1707.04300v1>,
§2.1 and §2.2, Algorithms 1–2; explicit finite success mass as in Theorem 1. -/
def reconstructionSuccess {m k n : ℕ} (S : SpeciesPhylogeny n) (pick : Fin 3 ↪ Fin n)
    (G : LocusGroups m) (c : ℝ) : ℝ := by
  classical
  exact ∑ observed : Alignment m k n,
    let data : Alignment m k 3 := fun i j x => observed i j (pick x)
    S.alignmentMass observed *
      match estimatedExtensions data G with
      | none => 0
      | some ext => ∑ ε : Alignment m k 3,
        if ∃ found, quantileTest (addNoise data ε) G c = some found ∧
            RootedTripleMatches S pick found then noiseMass ext ε else 0

end Domains.Biology.Phylogenetics.StochasticFarris
