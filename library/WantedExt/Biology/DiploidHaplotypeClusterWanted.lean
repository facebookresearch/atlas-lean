/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Data.Sym.Sym2
public import Domains.Biology.StatisticalGenetics.LocalizedHaplotypeCluster

/-!
# The diploid HMM of a localized haplotype-cluster model and backward sampling

The haploid HMM induced by a localized haplotype-cluster model, its diploid HMM on ordered pairs
of edges under Hardy–Weinberg equilibrium, the consistency of an observed genotype with possibly
missing alleles, and the forward-filtering, backward-sampling procedure that draws a hidden path
conditional on an individual's genotypes.

## References

S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods sections "The Induced HMM" and
"Sampling from an HMM", and Appendix A.
-/

@[expose] public section

namespace WantedExt.Biology.DiploidHaplotypeClusterWanted

open scoped ENNReal
open Cslib.MachineLearning.Sequence.HiddenMarkov
open WantedExt.Biology.LocalizedHaplotypeClusterWanted

section Definitions

variable {M : ℕ} {A : Fin M → Type*} {V : Type*} [Quiver V]

open scoped Classical in
/-- For a valid cluster model `G, H`, the haploid HMM has edges as hidden states. Each edge
emits its allele (marker and label) with probability `1`. The initial probability of an edge
`e` is `n(e) / n_p(e)` if its parent is the root and `0` otherwise. From a nonterminal edge
`e₂`, the transition probability to `e₁` is `n(e₁) / n_p(e₁)` if the parent of `e₁` is the
child of `e₂` and `0` otherwise. Here `n(e)` counts the haplotypes of `H` whose
spelling path traverses `e` and `n_p(e)` those that traverse the parent node of `e`.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods section "The Induced HMM". -/
noncomputable def inducedHMM (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) :
    HMM (Edge V) (Σ i : Fin M, A i) ℝ≥0∞ where
  init e := if parent e = G.root then
    (edgeCount G H e : ℝ≥0∞) / (parentCount G H e : ℝ≥0∞) else 0
  trans e₂ e₁ := if parent e₁ = child e₂ then
    (edgeCount G H e₁ : ℝ≥0∞) / (parentCount G H e₁ : ℝ≥0∞) else 0
  emit e a := if a = allele G e then 1 else 0

/-- An observed genotype `g`, an unordered pair of possibly missing alleles (`none` is a missing
allele), is consistent with the ordered pair of alleles `(a₁, a₂)` when `g = s(o₁, o₂)` for some
`o₁` that is missing or equal to `a₁` and some `o₂` that is missing or equal to `a₂`. Thus a
genotype with both alleles missing is consistent with every pair, one with a single missing allele
is consistent with `(a₁, a₂)` exactly when its other allele is `a₁` or `a₂`, and one with no
missing allele exactly when it is the unordered pair `s(a₁, a₂)`.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods section "Sampling from an HMM", the
emission probabilities for genotypes with missing alleles. -/
def Consistent {α : Type*} (g : Sym2 (Option α)) (a₁ a₂ : α) : Prop :=
  ∃ o₁ o₂ : Option α, g = s(o₁, o₂) ∧ (o₁ = none ∨ o₁ = some a₁) ∧ (o₂ = none ∨ o₂ = some a₂)

open scoped Classical in
/-- The diploid HMM of a cluster graph `G` and a multiset `H` of haplotypes has ordered pairs
of edges as hidden states. For a valid model under Hardy–Weinberg equilibrium, its initial
probability of `(e₁, e₂)` is `P(e₁) P(e₂)`. From a nonterminal pair `(e₃, e₄)` its transition
probability to `(e₁, e₂)` is `P(e₁ | e₃) P(e₂ | e₄)`, using the probabilities of `inducedHMM G H`.
A state assigns compatibility weight `1` to each observed genotype consistent with its two
alleles and `0` otherwise. These weights are not a probability law over observations: missing
alleles can make several genotypes consistent with the same state. Alleles include their
marker index, which must match the edge's index.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods sections "The Induced HMM" (the diploid
HMM) and "Sampling from an HMM" (the emission probabilities). -/
noncomputable def diploidHMM (G : ClusterGraph M A V) (H : Multiset ((i : Fin M) → A i)) :
    HMM (Edge V × Edge V) (Sym2 (Option (Σ i : Fin M, A i))) ℝ≥0∞ where
  init s := (inducedHMM G H).init s.1 * (inducedHMM G H).init s.2
  trans s' s := (inducedHMM G H).trans s'.1 s.1 * (inducedHMM G H).trans s'.2 s.2
  emit s g := if Consistent g (allele G s.1) (allele G s.2) then 1 else 0

/-- The backward-sampling step of the diploid HMM of `G` and `H` for the genotypes `x 0, x 1, …`:
given the state `s'` at marker index `m + 1`, the weight for state `s` at marker `m` is
`α_m(s) P(s' | s) / ∑ᵤ α_m(u) P(s' | u)`, where `α_m` are the forward variables and the sum
runs over all states `u`. In a valid model this gives sampling probabilities when the denominator
is nonzero. A zero denominator gives zero weights by convention.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods section "Sampling from an HMM", induction
step of the backward sampling, in the normalized form; the source writes it as
`P(g_{m+1} | s') P(s' | s) α_m(s) / α_{m+1}(s')`, which agrees when `α_{m+1}(s') ≠ 0`. -/
noncomputable def backwardProb [Fintype (Edge V)] (G : ClusterGraph M A V)
    (H : Multiset ((i : Fin M) → A i)) (x : ℕ → Sym2 (Option (Σ i : Fin M, A i))) (m : ℕ)
    (s' s : Edge V × Edge V) : ℝ≥0∞ :=
  forward (diploidHMM G H) x m s * (diploidHMM G H).trans s s' /
    ∑ u, forward (diploidHMM G H) x m u * (diploidHMM G H).trans u s'

/-- Backward weight of a hidden path `z = (z_0, …, z_t)` for genotypes `x 0, …, x t`:
multiply `α_t(z_t) / ∑ₛ α_t(s)` by the factors `backwardProb G H x m (z_{m+1}) (z_m)`
for `m = t - 1, …, 0`. With nonzero normalizers these are sampling probabilities in a valid
model, conditioning on consistency with the observations. A zero denominator gives weight `0`.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods section "Sampling from an HMM", initiation
and induction steps of the backward sampling. -/
noncomputable def sampledPathProb [Fintype (Edge V)] (G : ClusterGraph M A V)
    (H : Multiset ((i : Fin M) → A i)) (x : ℕ → Sym2 (Option (Σ i : Fin M, A i))) (t : ℕ)
    (z : Fin (t + 1) → Edge V × Edge V) : ℝ≥0∞ :=
  (forward (diploidHMM G H) x t (z (Fin.last t)) / ∑ s, forward (diploidHMM G H) x t s) *
    ∏ m : Fin t, backwardProb G H x m (z m.succ) (z m.castSucc)

end Definitions

open scoped Classical in
/-- Forward filtering and backward sampling in the diploid HMM of a localized haplotype-cluster
model `G` for a multiset `H` of haplotypes on `M = t + 1` markers, given an individual's observed
genotypes `x 0, …, x t` (unordered pairs of possibly missing alleles). The type of edges is finite
and nonempty, and, writing `p(z)` for the joint weight of a hidden path `z` and the genotypes and
`L = ∑_z p(z)` for the likelihood:

1. the forward variable `α_m(s)` is the joint weight of the genotypes `x 0, …, x m` and the state
   `s` at marker index `m`, the sum of `p` over the paths of length `m + 1` ending in `s`;
2. each component of a path of nonzero weight is a complete root-to-terminal path of `G` with its
   edge at marker index `i` in the layer `L_{i+1}`, and the genotype `x i` is consistent with the
   alleles of the two edges at `i`;
3. two paths of nonzero weight with the same alleles at every marker index are equal, so such a
   path is determined by its ordered pair of haplotypes;
4. the backward weights `α_m(s) P(s' | s) / ∑ᵤ α_m(u) P(s' | u)` form a probability distribution
   over `s` when their normalizer is nonzero. Multiplying the final-state weight `α_t(z_t) / L`
   by the backward weights along `z` gives `p(z) / L`. A zero denominator gives weight `0`
   by convention. For `L ≠ 0` the path law is conditional on consistency with the observations;
5. there is a path of largest weight `p`, and its weight is the largest final Viterbi variable.

Source: S. R. Browning and B. L. Browning, "Rapid and Accurate Haplotype Phasing and Missing-Data
Inference for Whole-Genome Association Studies By Use of Localized Haplotype Clustering",
The American Journal of Human Genetics 81 (2007), 1084–1097,
https://doi.org/10.1086/521987 (PMC2265661), Methods section "Sampling from an HMM" (the
forward variables, reconstruction of the hidden path backwards given the genotypes,
the sampled path as an ordered haplotype pair consistent with the genotypes, and the Viterbi
algorithm for the most likely pair). The source does not prove the finiteness and nonemptiness of
the edges, the layers and completeness in item 2, item 3, the case `L = 0` of item 4, or the
normalization of each sampling step. -/
public theorem_wanted diploidHMM_backwardSampling
    (t : ℕ) (A : Fin (t + 1) → Type*) (V : Type*) [Quiver V]
    (H : Multiset ((i : Fin (t + 1)) → A i)) (G : ClusterGraph (t + 1) A V)
    (hmodel : IsModel G H) (x : ℕ → Sym2 (Option (Σ i : Fin (t + 1), A i))) :
    ∃ _ : Finite (Edge V),
      letI := Fintype.ofFinite (Edge V)
      (∀ (m : ℕ) (s : Edge V × Edge V), forward (diploidHMM G H) x m s =
        ∑ z : Fin (m + 1) → Edge V × Edge V,
          if z (Fin.last m) = s then pathProb (diploidHMM G H) x m z else 0) ∧
      (∀ z : Fin (t + 1) → Edge V × Edge V, pathProb (diploidHMM G H) x t z ≠ 0 →
        CompletePath G (fun i => (z i).1) ∧ CompletePath G (fun i => (z i).2) ∧
        ∀ i, (z i).1 ∈ layer G i ∧ (z i).2 ∈ layer G i ∧
          Consistent (x i) (allele G (z i).1) (allele G (z i).2)) ∧
      (∀ z z' : Fin (t + 1) → Edge V × Edge V, pathProb (diploidHMM G H) x t z ≠ 0 →
        pathProb (diploidHMM G H) x t z' ≠ 0 →
        (∀ i, allele G (z i).1 = allele G (z' i).1 ∧ allele G (z i).2 = allele G (z' i).2) →
        z = z') ∧
      (∀ (m : ℕ) (s' : Edge V × Edge V),
        (∑ u, forward (diploidHMM G H) x m u * (diploidHMM G H).trans u s') ≠ 0 →
        ∑ s, backwardProb G H x m s' s = 1) ∧
      (∀ z, sampledPathProb G H x t z =
        pathProb (diploidHMM G H) x t z / likelihood (diploidHMM G H) x t) ∧
      ∃ _ : Nonempty (Edge V × Edge V),
        ∃ z, (∀ z', pathProb (diploidHMM G H) x t z' ≤ pathProb (diploidHMM G H) x t z) ∧
          pathProb (diploidHMM G H) x t z =
            Finset.univ.sup' Finset.univ_nonempty (viterbi (diploidHMM G H) x t)

end WantedExt.Biology.DiploidHaplotypeClusterWanted
