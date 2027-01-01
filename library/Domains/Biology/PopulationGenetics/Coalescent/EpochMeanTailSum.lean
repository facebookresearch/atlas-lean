/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

/-! # Tail sums of coalescent epoch means -/

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength

/-- For a sample of size `n ≥ 2` and `2 ≤ k ≤ n`, $\psi_{n,k}$ sums the epoch means for
`j = k, …, n` lineages. The empty tail at `k = n + 1` is zero.

For arbitrary size functions `η` and natural indices, the same sum uses the raw occupation
integrals `epochMean η n j`, with zero for a nonintegrable term. They represent expected
holding times in the time-changed Kingman model for positive size, locally integrable
reciprocal size, integrable occupation probabilities and `2 ≤ j ≤ n`.

Source: [A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of
population demographic models from genomic variation data* (§3, proof of Lemma 1,
definitions before (8)) (not read; unverified)][bhaskar2014descartes]. -/
@[expose] public noncomputable def epochMeanTailSum (η : ℝ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc k n, epochMean η n j

end Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
