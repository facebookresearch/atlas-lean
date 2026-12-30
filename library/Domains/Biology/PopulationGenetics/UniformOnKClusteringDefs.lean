/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.Distributions.Dirichlet

@[expose] public section

namespace WantedExt.Biology.UniformOnKClusteringWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Unlabeled partitions of the sequence indices into nonempty blocks. -/
abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- An alignment of `n` sequences at `L` sites: to each sequence `i : Fin n` and site `j : Fin L`
it assigns one of the `r j + 1` variants of site `j` (writing `r j + 1` keeps every Dirichlet
parameter vector nonempty). -/
abbrev Alignment (n L : ℕ) (r : Fin L → ℕ) :=
  Fin n → (j : Fin L) → Fin (r j + 1)

def partitionsWith (n k : ℕ) : Finset (Partition n) :=
  Finset.univ.filter fun S ↦ S.parts.card = k

def variantCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) (a : Fin (r j + 1)) : ℕ :=
  (c.filter fun i ↦ x i j = a).card

def siteCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) : ℕ :=
  ∑ a, variantCount x c j a

noncomputable def partitionPrior {n : ℕ} (K : ℕ) (S : Partition n) : ℝ :=
  if 1 ≤ S.parts.card ∧ S.parts.card ≤ K then
    (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹
  else 0

abbrev Frequencies {n L : ℕ} (r : Fin L → ℕ) (S : Partition n) :=
  S.parts → (j : Fin L) → (Fin (r j + 1) → ℝ)

/-- Independent Dirichlet frequency vectors for every block and site. -/
noncomputable def frequencyPrior {n L : ℕ} {r : Fin L → ℕ}
    (α : (j : Fin L) → Fin (r j + 1) → ℝ) (S : Partition n) :
    Measure (Frequencies r S) :=
  Measure.pi fun _ : S.parts ↦ Measure.pi fun j ↦ dirichletMeasure (α j)

/-- Likelihood of the individual observations, conditional on the frequency vectors. -/
noncomputable def sequenceLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (S : Partition n) (θ : Frequencies r S) : ℝ≥0∞ :=
  ∏ c : S.parts, ∏ j : Fin L, ∏ i ∈ c.val, ENNReal.ofReal (θ c j (x i j))

noncomputable def marginalLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ≥0∞ :=
  ∫⁻ θ, sequenceLikelihood x S θ ∂frequencyPrior α S

noncomputable def gammaLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ :=
  ∏ c : S.parts, ∏ j : Fin L,
    (Real.Gamma (∑ a, α j a) /
      Real.Gamma ((∑ a, α j a) + siteCount x c.val j)) *
      ∏ a, Real.Gamma (α j a + variantCount x c.val j a) / Real.Gamma (α j a)

noncomputable def posteriorWeight {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  (marginalLikelihood x α S).toReal * partitionPrior K S

noncomputable def evidence {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ) (K : ℕ) : ℝ :=
  ∑ S : Partition n, posteriorWeight x α K S

noncomputable def posterior {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  posteriorWeight x α K S / evidence x α K

noncomputable def polymorphicSites {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (c : Finset (Fin n)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ c, ∃ i' ∈ c, x i j ≠ x i' j

end WantedExt.Biology.UniformOnKClusteringWanted
