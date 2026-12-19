/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.SimpleGraph.WeightedVertexCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Compatible mutation patterns as a minimum-weight vertex cover

The vertices are all subsets of the tumour samples `S`, including `∅` and `univ`. The normal
sample is a separate leaf: it is `none` in the tree on `Option S`, never a graph coordinate.
Two patterns conflict when they overlap without either containing the other.

`perfectPhylogeny_vertexCover_duality` characterizes the most reliable families that a tree can
realize, using the normalized score of Reiter et al., equation (5). Its probability interpretation
assumes independent calls across samples and variants. The algebraic formulas are total over the
reals; at a zero product they return weight zero, not an infinite reliability.

## Reference

J. G. Reiter, A. P. Makohon-Moore, J. M. Gerold, I. Bozic, K. Chatterjee,
C. A. Iacobuzio-Donahue, B. Vogelstein and M. A. Nowak,
*Reconstructing metastatic seeding patterns of human cancers*, Nature Communications 8,
14114 (2017), <https://doi.org/10.1038/ncomms14114>. Methods: “Bayesian inference model”
and “Identifying evolutionarily compatible mutation patterns”.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CompatibleMutationPatterns

open Finset
open Cslib.Bioinformatics.Phylogenetics

/-- Two finite presence patterns `v` and `u` are compatible if `v ⊆ u`, `u ⊆ v`, or `v` and `u`
are disjoint. -/
def Compatible {S : Type*} (v u : Finset S) : Prop :=
  v ⊆ u ∨ u ⊆ v ∨ Disjoint v u

instance {S : Type*} [DecidableEq S] : DecidableRel (Compatible (S := S)) :=
  fun v u => inferInstanceAs (Decidable (v ⊆ u ∨ u ⊆ v ∨ Disjoint v u))

/-- The graph on all finite subsets of the tumour samples `S`, with two patterns adjacent exactly
when they intersect and neither contains the other. For finite `S` it has `2 ^ |S|` vertices. -/
def incompatGraph (S : Type*) : SimpleGraph (Finset S) where
  Adj v u := ¬ Compatible v u
  symm := ⟨fun v u h hc => h (by
    rcases hc with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm))⟩
  loopless := ⟨fun _ h => h (Or.inl le_rfl)⟩

/-- Two finite patterns are adjacent in the conflict graph if and only if they are incompatible. -/
theorem adj_iff_not_compatible {S : Type*} {v u : Finset S} :
    (incompatGraph S).Adj v u ↔ ¬ Compatible v u := Iff.rfl

instance {S : Type*} [DecidableEq S] : DecidableRel (incompatGraph S).Adj :=
  fun v u => inferInstanceAs (Decidable (¬ Compatible v u))

/-- The binary character matrix of a finite family `I` of tumour patterns. The column indexed by
`v ∈ I` is false at the normal leaf `none` and true at `some s` exactly when `s ∈ v`. -/
def patternMatrix {S : Type} [DecidableEq S] (I : Finset (Finset S)) : Option S → I → Bool
  | none, _ => false
  | some s, v => decide (s ∈ v.val)

private theorem charSplit_patternMatrix {S : Type} [Fintype S] [DecidableEq S]
    {I : Finset (Finset S)} (v : I) :
    Splits.charSplit (patternMatrix I · v) = v.val.map Function.Embedding.some := by
  ext s
  rw [Splits.charSplit, Finset.mem_filter]
  cases s <;> simp [patternMatrix, Finset.mem_map]

/-- On a nonempty finite set of tumour samples, the matrix of a family `I` has a perfect phylogeny
with an all-absent normal leaf if and only if its members are pairwise nested or disjoint.
The tree may be a binary refinement; an everywhere-absent character requires no edge. -/
theorem exists_perfectPhylogeny_iff_compatible {S : Type} [Fintype S] [DecidableEq S]
    [Nonempty S] (I : Finset (Finset S)) :
    (∃ T, Splits.IsPerfectPhylogeny T (patternMatrix I)) ↔
      (I : Set (Finset S)).Pairwise Compatible := by
  have hS : 1 < Fintype.card (Option S) := by simpa using (Fintype.card_pos (α := S))
  have hn (v : I) : none ∉ Splits.charSplit (patternMatrix I · v) := by
    simp [charSplit_patternMatrix, Finset.mem_map]
  rw [Splits.exists_perfectPhylogeny_iff hS]
  simp only [← Splits.compatible_iff_not_fourGametes,
    Splits.compatible_iff_nested_or_disjoint (hn _) (hn _)]
  simp only [charSplit_patternMatrix, Finset.map_subset_map, Finset.disjoint_map]
  constructor
  · intro h v hv u hu _
    exact h ⟨v, hv⟩ ⟨u, hu⟩
  · intro h v u
    by_cases e : v.val = u.val
    · exact Or.inl e.le
    · exact h v.property u.property e

/-- A set of finite patterns is independent in the conflict graph if and only if every two
distinct members are nested or disjoint. -/
theorem isIndepSet_iff_pairwise {S : Type*} (I : Set (Finset S)) :
    (incompatGraph S).IsIndepSet I ↔ I.Pairwise Compatible := by
  simp only [SimpleGraph.IsIndepSet, adj_iff_not_compatible, not_not]

/-- For finite `S`, the complement of `I` among all tumour patterns covers every conflict edge
if and only if the members of `I` are pairwise compatible. -/
theorem isVertexCover_compl_iff_pairwise {S : Type*} [Fintype S] [DecidableEq S]
    (I : Finset (Finset S)) :
    (incompatGraph S).IsVertexCover (Iᶜ : Finset (Finset S)) ↔ (I : Set (Finset S)).Pairwise
      Compatible := by
  rw [Finset.coe_compl, SimpleGraph.isVertexCover_compl, isIndepSet_iff_pairwise]

section Likelihood

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- For finite `S` and `p` in a commutative ring, `L(v) = (∏ s ∈ v, p s) · ∏ s ∉ v, (1 − p s)`.
If the real inputs in `[0,1]` are presence probabilities and calls are independent across samples,
this is the probability of presence in exactly `v` (Reiter et al., equation (4)). -/
def patternLikelihood {R : Type*} [CommRing R] (p : S → R) (v : Finset S) : R :=
  (∏ s ∈ v, p s) * ∏ s ∈ vᶜ, (1 - p s)

/-- For finite `S` and arbitrary inputs `p` in a commutative ring, `∑ v ⊆ S, L(v) = 1`,
including when `S` is empty. -/
theorem sum_patternLikelihood {R : Type*} [CommRing R] (p : S → R) :
    ∑ v, patternLikelihood p v = 1 := by
  simpa [patternLikelihood, Finset.compl_eq_univ_sdiff] using
    (Finset.prod_add p (fun s => 1 - p s) univ).symm

/-- For finite `S`, if `0 ≤ p s ≤ 1` for every sample, then `0 ≤ L(v) ≤ 1` for every pattern. -/
theorem patternLikelihood_mem_Icc {p : S → ℝ} (hp : ∀ s, p s ∈ Set.Icc 0 1) (v : Finset S) :
    patternLikelihood p v ∈ Set.Icc 0 1 := by
  have hn (u : Finset S) : 0 ≤ patternLikelihood p u :=
    mul_nonneg (prod_nonneg fun s _ => (hp s).1)
      (prod_nonneg fun s _ => sub_nonneg.mpr (hp s).2)
  exact ⟨hn v, sum_patternLikelihood p ▸ single_le_sum (fun u _ => hn u) (mem_univ v)⟩

variable {M : Type*} [Fintype M]

/-- For finite variants and samples and inputs in a commutative ring, `Q(v) = ∏ μ, (1 − Lμ(v))`.
If the real inputs in `[0,1]` are presence probabilities, independence across samples within each
variant and independence across variants make `Q(v)` the probability that no variant has `v`. -/
def noVariantProbability {R : Type*} [CommRing R] (p : M → S → R) (v : Finset S) : R :=
  ∏ μ, (1 - patternLikelihood (p μ) v)

/-- For finite variants and samples, if every real input lies in `[0,1]`, then the product
`∏ μ, (1 − Lμ(v))` lies in `[0,1]` for every pattern `v`. -/
theorem noVariantProbability_mem_Icc {p : M → S → ℝ} (hp : ∀ μ s, p μ s ∈ Set.Icc 0 1)
    (v : Finset S) : noVariantProbability p v ∈ Set.Icc 0 1 := by
  have h (μ : M) := patternLikelihood_mem_Icc (hp μ) v
  exact ⟨prod_nonneg (fun μ _ => sub_nonneg.mpr (h μ).2),
    prod_le_one₀ (fun μ _ => sub_nonneg.mpr (h μ).2) (fun μ _ => sub_le_self _ (h μ).1)⟩

/-- For finite variants and samples, the real score `−log (∏ μ, (1 − Lμ(v)))`. For inputs in
`[0,1]` with every `Lμ(v) < 1`, the product is positive and this is the finite unnormalized score.
If any `Lμ(v) = 1`, the limiting score is `+∞`, whereas `Real.log 0 = 0` gives zero here. -/
noncomputable def rawReliability (p : M → S → ℝ) (v : Finset S) : ℝ :=
  -Real.log (noVariantProbability p v)

/-- For finite variants and samples, `−log (∏ μ, (1 − Lμ(v))) / |M|`. For nonempty `M`, inputs in
`[0,1]`, and every `Lμ(v) < 1`, this is the normalized score of Reiter et al., equation (5) (used
as the conflict-graph vertex weight in the source). The total real formula returns zero when `M` is
empty or some `Lμ(v) = 1`. -/
noncomputable def reliabilityWeight (p : M → S → ℝ) (v : Finset S) : ℝ :=
  rawReliability p v / Fintype.card M

/-- For finite variants and samples, if every real input lies in `[0,1]`, the normalized real
weight is nonnegative for every pattern, including when the product or variant count is zero. -/
theorem reliabilityWeight_nonneg {p : M → S → ℝ} (hp : ∀ μ s, p μ s ∈ Set.Icc 0 1)
    (v : Finset S) : 0 ≤ reliabilityWeight p v := by
  have h := noVariantProbability_mem_Icc hp v
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos h.1 h.2)) (Nat.cast_nonneg _)

end Likelihood

section Optimization

variable (S : Type*) [Fintype S] [DecidableEq S]

/-- The pairwise compatible families of tumour patterns on finite `S`: the independent sets of
its conflict graph. -/
abbrev compatibleFamilies := (incompatGraph S).indepFinsets

/-- The families of patterns on finite `S` that contain an endpoint of every conflict edge. -/
abbrev vertexCovers := (incompatGraph S).vertexCoverFinsets

variable {S}

/-- On finite `S`, `I` belongs to `compatibleFamilies S` exactly when its patterns are pairwise
compatible. -/
theorem mem_compatibleFamilies {I : Finset (Finset S)} :
    I ∈ compatibleFamilies S ↔ (I : Set (Finset S)).Pairwise Compatible :=
  ((incompatGraph S).mem_indepFinsets).trans (isIndepSet_iff_pairwise _)

variable {W : Type*} [AddCommMonoid W] [LinearOrder W]

/-- For finite `S` and weights in an additive commutative monoid with a linear order, the maximum
sum `∑ v ∈ I, w v` over pairwise compatible families `I` of tumour patterns. -/
abbrev maxCompatibleWeight (w : Finset S → W) := (incompatGraph S).maxIndepWeight w

/-- For finite `S` and weights in an additive commutative monoid with a linear order, the minimum
sum `∑ v ∈ C, w v` over families `C` covering every conflict edge. -/
abbrev minCoverWeight (w : Finset S → W) := (incompatGraph S).minVertexCoverWeight w

end Optimization

section Duality

variable {S W : Type*} [Fintype S] [DecidableEq S] [AddCommGroup W] [LinearOrder W]
  [IsOrderedAddMonoid W]

/-- For finite tumour samples and weights in a linearly ordered additive commutative group with
order-compatible addition (`IsOrderedAddMonoid`), the maximum compatible weight is the sum of all
pattern weights minus the minimum cover weight. -/
theorem maxCompatibleWeight_eq_total_sub_minCoverWeight (w : Finset S → W) :
    maxCompatibleWeight w = (∑ v, w v) - minCoverWeight w :=
  (incompatGraph S).maxIndepWeight_eq_total_sub_minVertexCoverWeight w

/-- For finite tumour samples and weights in a linearly ordered additive commutative group with
order-compatible addition (`IsOrderedAddMonoid`), `I` is a maximum-weight pairwise compatible
family if and only if its complement among all patterns is a minimum-weight cover of the conflict
graph. -/
theorem optimal_iff_compl_optimal (w : Finset S → W) (I : Finset (Finset S)) :
    (I ∈ compatibleFamilies S ∧ ∑ v ∈ I, w v = maxCompatibleWeight w) ↔
      Iᶜ ∈ vertexCovers S ∧ ∑ v ∈ Iᶜ, w v = minCoverWeight w := by
  rw [SimpleGraph.mem_indepFinsets, SimpleGraph.mem_vertexCoverFinsets]
  exact (incompatGraph S).maxWeightIndepSet_iff_compl_minWeightVertexCover w I

end Duality

/-- **Reliability-weighted vertex-cover formulation.** Let the tumour samples be finite and
nonempty, the variants finite, and every real input lie in `[0,1]`. The normalized weights
`w(v) = −log (∏ μ, (1 − Lμ(v))) / |M|` are nonnegative. A family `I` admits a perfect phylogeny
with an all-absent normal leaf exactly when `I` is pairwise compatible, equivalently when its
complement covers every conflict. The greatest compatible weight is the total weight minus the
least cover weight; `I` admits such a tree and attains the greatest weight exactly when its
complement is a least-weight cover. These are real weights: the finite-score interpretation of
equation (5) requires at least one variant and `Lμ(v) < 1` for every variant and pattern. -/
theorem perfectPhylogeny_vertexCover_duality {S M : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype M] (p : M → S → ℝ) (hp : ∀ μ s, p μ s ∈ Set.Icc 0 1) (I : Finset (Finset S)) :
    let w := reliabilityWeight p
    let realizable := ∃ T, Splits.IsPerfectPhylogeny T (patternMatrix I)
    (∀ v, 0 ≤ w v) ∧ (realizable ↔ (I : Set (Finset S)).Pairwise Compatible) ∧
      (Iᶜ ∈ vertexCovers S ↔ (I : Set (Finset S)).Pairwise Compatible) ∧
      maxCompatibleWeight w = (∑ v, w v) - minCoverWeight w ∧
      ((realizable ∧ ∑ v ∈ I, w v = maxCompatibleWeight w) ↔
        Iᶜ ∈ vertexCovers S ∧ ∑ v ∈ Iᶜ, w v = minCoverWeight w) := by
  dsimp only
  refine ⟨reliabilityWeight_nonneg hp, exists_perfectPhylogeny_iff_compatible I, ?_,
    maxCompatibleWeight_eq_total_sub_minCoverWeight _, ?_⟩
  · exact ((incompatGraph S).mem_vertexCoverFinsets).trans (isVertexCover_compl_iff_pairwise I)
  · rw [exists_perfectPhylogeny_iff_compatible, ← mem_compatibleFamilies]
    exact optimal_iff_compl_optimal _ _

end Domains.Biology.CancerGenomics.CompatibleMutationPatterns
