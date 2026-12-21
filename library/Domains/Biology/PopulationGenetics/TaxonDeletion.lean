/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
import Mathlib.Data.List.GetD

/-!
# Species tree estimation under taxon deletion

Nute, Chou, Molloy and Warnow (2018) study species tree estimation from gene trees in which some
taxa are missing. A species tree `T` on the taxa `Fin n` generates independent gene trees under
the multispecies coalescent (`geneTreeProb`, one lineage per species, branch lengths in
coalescent units). For each gene, a set `Y` of taxa is present in the data, drawn from a law that
may depend on the gene tree (`Deletion`), and the observed gene tree is the true gene tree
restricted to `Y` (`restrictClusters`). Gene trees are recorded by their clusters, as in the
multispecies coalescent module, so the data are rooted gene tree topologies.

`obsProb T D g` is the weight of the observed gene tree `g` of one gene, `fullDataProb T D` that of
complete data, and `estimateProb T D φ m τ` that of the event that an estimator `φ` returns `τ`
from `m` independent genes. On a model species tree (`Admissible`: each taxon labels exactly one
leaf and every internal branch has positive length; the length stored at the root does not enter
the multispecies coalescent, `geneTreeProb_node_length`) they are probabilities: the weights of
the observed gene tree are nonnegative and sum to one (`obsProb_nonneg`, `sum_obsProb`), and
`fullDataProb` and `estimateProb` lie in `[0, 1]` (`fullDataProb_nonneg`, `fullDataProb_le_one`,
`estimateProb_nonneg`, `estimateProb_le_one`). With a negative branch length they are only signed
weights, as `geneTreeProb` is.

A species tree estimator maps the observed gene trees of `m` genes to a family of sets of taxa,
which is compared with the unrooted topology of the species tree (`unrootedTopology`, the sides
of the splits of a tree); it is statistically consistent (`IsConsistent`) if, for every model
species tree, the probability that it returns the unrooted topology of the species tree tends to
one as the number of genes grows.

## Main definitions

* `Admissible`: the model species trees of Nute et al.
* `unrootedTopology`: the unrooted topology of a rooted tree, recorded by its splits.
* `restrictClusters`, `restrictTree`: a gene tree, and a species tree, restricted to a set of
  taxa (`restrictTree` prunes the other leaves and suppresses the nodes left with one child,
  adding their branch lengths).
* `Deletion`: a taxon-deletion mechanism, which may depend on the gene tree.
* `obsProb`, `fullDataProb`, `estimateProb`: the weights of the observed gene tree of one gene,
  of complete data, and of the event that an estimator returns a given family of sets of taxa.
* `IsConsistent`: statistical consistency of a species tree estimator.

## Main results

* `exists_deletion_not_isConsistent`: for at least four taxa there is a deletion mechanism,
  depending on the gene tree topology, under which every gene has all taxa with positive
  probability whatever the model species tree, two model species trees with different unrooted
  topologies give the same law of the observed gene tree, and no species tree estimator is
  statistically consistent (Nute et al. 2018, Theorem 3).

The proof takes the deletion mechanism that keeps every taxon of a gene when its gene tree is
unchanged by swapping the taxa `0` and `1`, and deletes every taxon otherwise. A species tree and
its image under that swap give the same weights of the observed gene tree. The proof takes a model
species tree with the cherry `{0, 2}`: the split of `{0, 2}` from the other taxa is in its
unrooted topology and not in that of its image, so the two unrooted topologies differ. On a model
species tree complete data has positive probability because, with positive probability, no
lineages coalesce below the root and the lineages of `0` and `1` coalesce first.

## References

* M. Nute, J. Chou, E. K. Molloy and T. Warnow, "The performance of coalescent-based species tree
  estimation methods under models of missing data", BMC Genomics 19 (Suppl. 5) (2018) 286,
  Results, "New theoretical results": "Taxon-Deletion Models" (the presence indicators `Y_ij`,
  Lemma 2, the models `M_iid` and `M_fsc`) and "Results under an adversary model" (Theorem 3).
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open MathlibExt.Biology.Phylogenetics.TreeCount

noncomputable section

namespace Domains.Biology.PopulationGenetics.TaxonDeletion

variable {n : ℕ}

/-! ### Model species trees, unrooted topologies and restrictions -/

/-- Every branch length stored in the species tree, including the one at its root, is
positive. -/
def PositiveLengths : SpeciesTree n → Prop
  | .leaf _ => True
  | .node l r t => PositiveLengths l ∧ PositiveLengths r ∧ 0 < t

/-- A **model species tree** of Nute et al. (2018): each species of `Fin n` labels exactly one
leaf, and every internal branch below the root has positive length (in coalescent units). The
length stored at the root is unrestricted. -/
def Admissible (T : SpeciesTree n) : Prop :=
  T.shape.leaves = (univ : Finset (Fin n)).val ∧
    match T with
    | .leaf _ => True
    | .node l r _ => PositiveLengths l ∧ PositiveLengths r

/-- The **unrooted topology** of a rooted tree on the taxa `Fin n` with clusters `C`, recorded by
its splits: each cluster `A` gives the split `{A, Aᶜ}` of the taxa, and the result is the set of
the sides of these splits. -/
def unrootedTopology (C : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  C ∪ C.image (univ \ ·)

/-- The gene tree with clusters `G` **restricted to the taxa** `Y`: its clusters are the nonempty
intersections of the clusters of `G` with `Y`, none when `Y` is empty (no data). -/
def restrictClusters (Y : Finset (Fin n)) (G : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  (G.image (· ∩ Y)).erase ∅

/-- Add `t` to the length of the branch above the root of a species tree (a leaf records no
branch length). -/
def addRootLength (t : ℝ) : SpeciesTree n → SpeciesTree n
  | .leaf i => .leaf i
  | .node l r s => .node l r (s + t)

/-- The species tree **restricted to the taxa** `Y` (`𝒯|Y` in Nute et al. 2018): the leaves
outside `Y` are pruned, and each node left with one child is suppressed, the length of its
branch being added to the length of the branch above that child; the result is `none` when every
leaf is pruned. -/
def restrictTree (Y : Finset (Fin n)) : SpeciesTree n → Option (SpeciesTree n)
  | .leaf i => if i ∈ Y then some (.leaf i) else none
  | .node l r t =>
    match restrictTree Y l, restrictTree Y r with
    | some l', some r' => some (.node l' r' t)
    | some l', none => some (addRootLength t l')
    | none, some r' => some (addRootLength t r')
    | none, none => none

/-! ### Taxon deletion and statistical consistency -/

/-- A **taxon-deletion mechanism** (Nute et al. 2018, Taxon-Deletion Models), which may depend on
the gene tree: for a gene whose gene tree has the clusters `G`, `prob G Y` is the probability that
exactly the taxa of `Y` are present in the data for that gene. Deletion independent of the gene
tree, as in Lemma 2 and the models `M_iid` and `M_fsc` of Nute et al., is the case where `prob G`
does not depend on `G`. -/
structure Deletion (n : ℕ) where
  /-- The probability that exactly the taxa of `Y` are present, given the gene tree `G`. -/
  prob : Finset (Finset (Fin n)) → Finset (Fin n) → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ G Y, 0 ≤ prob G Y
  /-- For each gene tree, the probabilities of the sets of present taxa sum to one. -/
  sum_eq_one : ∀ G, ∑ Y, prob G Y = 1

/-- The weight of the **observed gene tree** `g` of one gene, under the multispecies coalescent on
`T` and the deletion mechanism `D`: the sum of `geneTreeProb T (· = G) * D.prob G Y` over the
gene trees `G` (by their clusters) and the sets `Y` of taxa such that `G` restricted to `Y`
(`restrictClusters Y G`) is `g`. Here `geneTreeProb T (· = G)` is the weight of the gene tree `G`
under the multispecies coalescent on `T`, and `D.prob G Y` the probability that exactly the taxa
of `Y` are present, given `G`. -/
def obsProb (T : SpeciesTree n) (D : Deletion n) (g : Finset (Finset (Fin n))) : ℝ :=
  ∑ G, geneTreeProb T (· = G) * ∑ Y, D.prob G Y * if restrictClusters Y G = g then 1 else 0

/-- The weight of **complete data** for one gene, every taxon present, under the multispecies
coalescent on `T` and the deletion mechanism `D`: the sum over the gene trees `G` (by their
clusters) of `geneTreeProb T (· = G) * D.prob G univ`. -/
def fullDataProb (T : SpeciesTree n) (D : Deletion n) : ℝ :=
  ∑ G, geneTreeProb T (· = G) * D.prob G univ

/-- The weight of the event that the species tree estimator `φ` returns `τ` from the observed gene
trees of `m` independent genes: the sum of the products `∏ i, obsProb T D (d i)` over the data
`d` of the `m` genes (an observed gene tree for each) such that `φ m d = τ`. -/
def estimateProb (T : SpeciesTree n) (D : Deletion n)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) (m : ℕ)
    (τ : Finset (Finset (Fin n))) : ℝ :=
  ∑ d : Fin m → Finset (Finset (Fin n)), (∏ i, obsProb T D (d i)) * if φ m d = τ then 1 else 0

/-- A species tree estimator `φ`, which maps the observed gene trees of `m` genes to a family of
sets of taxa, is **statistically consistent** under the deletion mechanism `D` if, for every
model species tree `T` (`Admissible`), the weight of the event that `φ` returns the unrooted
topology of `T` from `m` independent genes,
`estimateProb T D φ m (unrootedTopology T.clusters)`, tends to one as `m → ∞`. -/
def IsConsistent (D : Deletion n)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) : Prop :=
  ∀ T : SpeciesTree n, Admissible T →
    Tendsto (fun m => estimateProb T D φ m (unrootedTopology T.clusters)) atTop (𝓝 1)

/-! ### Finite additivity of gene-tree weights -/

-- Probabilities of equivalent events agree.
theorem geneTreeProb_congr (T : SpeciesTree n) {E F : Finset (Finset (Fin n)) → Prop}
    [DecidablePred E] [DecidablePred F] (h : ∀ G, E G ↔ F G) :
    geneTreeProb T E = geneTreeProb T F := by
  have hEF : E = F := funext fun G => propext (h G)
  subst hEF
  congr

-- The impossible event has weight zero.
theorem geneTreeProb_false (T : SpeciesTree n) : geneTreeProb T (fun _ => False) = 0 := by
  have h := geneTreeProb_or T (fun _ => False) (fun _ => True) fun _ h _ => h
  have h1 := geneTreeProb_eq_one T (fun _ => False ∨ True) fun _ => Or.inr trivial
  rw [geneTreeProb_true] at h
  linarith

-- Finite additivity over single gene trees.
theorem sum_geneTreeProb_eq (T : SpeciesTree n) (s : Finset (Finset (Finset (Fin n)))) :
    ∑ G ∈ s, geneTreeProb T (· = G) = geneTreeProb T (· ∈ s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, geneTreeProb_congr T (F := fun _ => False) fun G => by simp,
      geneTreeProb_false]
  | insert a s ha ih =>
    rw [sum_insert ha, ih, ← geneTreeProb_or T (· = a) (· ∈ s) fun G hG hs => ha (hG ▸ hs)]
    exact geneTreeProb_congr T fun G => by simp

-- The weights of the single gene trees sum to one.
theorem sum_geneTreeProb_eq_one (T : SpeciesTree n) : ∑ G, geneTreeProb T (· = G) = 1 := by
  rw [sum_geneTreeProb_eq, geneTreeProb_eq_one T _ fun G => mem_univ G]

-- The weight of an event as a sum over single gene trees.
theorem sum_geneTreeProb_mul_ite (T : SpeciesTree n) (E : Finset (Finset (Fin n)) → Prop)
    [DecidablePred E] :
    ∑ G, geneTreeProb T (· = G) * (if E G then 1 else 0) = geneTreeProb T E := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_geneTreeProb_eq]
  exact geneTreeProb_congr T fun G => by simp

-- Positive lengths are nonnegative.
theorem PositiveLengths.nonnegLengths {T : SpeciesTree n} (h : PositiveLengths T) :
    T.NonnegLengths := by
  induction T with
  | leaf i => trivial
  | node l r t ihl ihr => exact ⟨ihl h.1, ihr h.2.1, h.2.2.le⟩

-- On a model species tree gene-tree probabilities are nonnegative (the root length is unused).
theorem geneTreeProb_nonneg_of_admissible {T : SpeciesTree n} (hT : Admissible T)
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] : 0 ≤ geneTreeProb T E := by
  cases T with
  | leaf i => exact geneTreeProb_nonneg (T := .leaf i) trivial E
  | node l r t =>
    have h2 : PositiveLengths l ∧ PositiveLengths r := hT.2
    rw [geneTreeProb_node_length l r t 0]
    exact geneTreeProb_nonneg (T := .node l r 0) ⟨h2.1.nonnegLengths, h2.2.nonnegLengths, le_rfl⟩ E

/-! ### The observed data -/

-- On a model species tree the weights of the observed gene tree are nonnegative; for every
-- species tree they sum to one.
theorem obsProb_nonneg {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n)
    (g : Finset (Finset (Fin n))) : 0 ≤ obsProb T D g :=
  sum_nonneg fun G _ => mul_nonneg (geneTreeProb_nonneg_of_admissible hT _)
    (sum_nonneg fun Y _ => mul_nonneg (D.nonneg G Y) (by split_ifs <;> norm_num))

theorem sum_obsProb (T : SpeciesTree n) (D : Deletion n) : ∑ g, obsProb T D g = 1 := by
  calc ∑ g, obsProb T D g
      = ∑ G, geneTreeProb T (· = G) *
          ∑ Y, D.prob G Y * ∑ g, (if restrictClusters Y G = g then (1 : ℝ) else 0) := by
        simp only [obsProb, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun G _ => ?_
        rw [sum_comm]
    _ = ∑ G, geneTreeProb T (· = G) := by simp [D.sum_eq_one]
    _ = 1 := sum_geneTreeProb_eq_one T

-- The data of `m` genes have total weight one.
theorem sum_prod_obsProb (T : SpeciesTree n) (D : Deletion n) (m : ℕ) :
    ∑ d : Fin m → Finset (Finset (Fin n)), ∏ i, obsProb T D (d i) = 1 := by
  rw [← Fintype.sum_pow, sum_obsProb, one_pow]

-- On a model species tree, complete data has a probability in `[0, 1]`.
theorem fullDataProb_nonneg {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n) :
    0 ≤ fullDataProb T D :=
  sum_nonneg fun G _ => mul_nonneg (geneTreeProb_nonneg_of_admissible hT _) (D.nonneg G univ)

theorem fullDataProb_le_one {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n) :
    fullDataProb T D ≤ 1 := by
  refine le_of_le_of_eq (sum_le_sum fun G _ => ?_) (sum_geneTreeProb_eq_one T)
  refine mul_le_of_le_one_right (geneTreeProb_nonneg_of_admissible hT _) ?_
  rw [← D.sum_eq_one G]
  exact single_le_sum (fun Y _ => D.nonneg G Y) (mem_univ univ)

-- On a model species tree, an estimator returns a given family with a probability in `[0, 1]`.
theorem estimateProb_nonneg {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) (m : ℕ)
    (τ : Finset (Finset (Fin n))) : 0 ≤ estimateProb T D φ m τ :=
  sum_nonneg fun d _ => mul_nonneg (prod_nonneg fun i _ => obsProb_nonneg hT D _)
    (by split_ifs <;> norm_num)

theorem estimateProb_le_one {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) (m : ℕ)
    (τ : Finset (Finset (Fin n))) : estimateProb T D φ m τ ≤ 1 := by
  refine le_of_le_of_eq (sum_le_sum fun d _ => ?_) (sum_prod_obsProb T D m)
  refine mul_le_of_le_one_right (prod_nonneg fun i _ => obsProb_nonneg hT D _) ?_
  split_ifs <;> norm_num

-- On a model species tree, an estimator returns one of two different families of sets of taxa
-- with probability at most one.
theorem estimateProb_add_le_one {T : SpeciesTree n} (hT : Admissible T) (D : Deletion n)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) (m : ℕ)
    {τ₁ τ₂ : Finset (Finset (Fin n))} (h : τ₁ ≠ τ₂) :
    estimateProb T D φ m τ₁ + estimateProb T D φ m τ₂ ≤ 1 := by
  rw [estimateProb, estimateProb, ← sum_add_distrib]
  refine le_of_le_of_eq (sum_le_sum fun d _ => ?_) (sum_prod_obsProb T D m)
  rw [← mul_add]
  refine mul_le_of_le_one_right (prod_nonneg fun i _ => obsProb_nonneg hT D _) ?_
  by_cases h1 : φ m d = τ₁
  · simp [h1, h]
  · by_cases h2 : φ m d = τ₂
    · simp [h2, Ne.symm h]
    · simp [h1, h2]

-- The weights of an estimator's outputs depend on the species tree only through the weights of
-- the observed gene tree.
theorem estimateProb_congr {T₁ T₂ : SpeciesTree n} {D : Deletion n}
    (h : obsProb T₁ D = obsProb T₂ D)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) (m : ℕ)
    (τ : Finset (Finset (Fin n))) : estimateProb T₁ D φ m τ = estimateProb T₂ D φ m τ := by
  simp only [estimateProb, h]

-- If two model species trees with different unrooted topologies give the same law of the
-- observed gene tree, no estimator is statistically consistent.
theorem not_isConsistent_of_obsProb_eq {D : Deletion n} {T₁ T₂ : SpeciesTree n}
    (h₁ : Admissible T₁) (h₂ : Admissible T₂)
    (hne : unrootedTopology T₁.clusters ≠ unrootedTopology T₂.clusters)
    (heq : obsProb T₁ D = obsProb T₂ D)
    (φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n))) :
    ¬ IsConsistent D φ := by
  intro hφ
  have ht₁ := hφ T₁ h₁
  have ht₂ := hφ T₂ h₂
  simp only [← estimateProb_congr heq] at ht₂
  have hle := le_of_tendsto' (ht₁.add ht₂) fun m => estimateProb_add_le_one h₁ D φ m hne
  norm_num at hle

/-! ### Relabeling the taxa -/

/-- The species tree with every leaf label `i` replaced by `σ i`. -/
private def relabel (σ : Equiv.Perm (Fin n)) : SpeciesTree n → SpeciesTree n
  | .leaf i => .leaf (σ i)
  | .node l r t => .node (relabel σ l) (relabel σ r) t

private theorem toFinset_map {f : Finset (Fin n) → Finset (Fin n)} (l : List (Finset (Fin n))) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext s
  simp

private theorem mergeBlocks_map {f : Finset (Fin n) → Finset (Fin n)} (hf0 : f ∅ = ∅)
    (hf : ∀ x y, f (x ∪ y) = f x ∪ f y) (bs : List (Finset (Fin n))) (i j : ℕ) :
    mergeBlocks (bs.map f) i j = (mergeBlocks bs i j).map f := by
  have hget : ∀ k, (bs.map f).getD k ∅ = f (bs.getD k ∅) := fun k => by
    conv_lhs => rw [← hf0]
    rw [List.getD_map]
  simp only [mergeBlocks, hget, ← hf, ← List.map_set, List.eraseIdx_map]

private theorem mergeAlong_map {f : Finset (Fin n) → Finset (Fin n)} (hf0 : f ∅ = ∅)
    (hf : ∀ x y, f (x ∪ y) = f x ∪ f y) {m : ℕ} (bs : List (Finset (Fin n)))
    (h : RankedHistory m) (t : ℕ) :
    mergeAlong (bs.map f) h t = (mergeAlong bs h t).map f := by
  unfold mergeAlong
  generalize (List.finRange (m - 1)).take t = L
  induction L generalizing bs with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [mergeBlocks_map hf0 hf, ih]

private theorem cladesAlong_map {f : Finset (Fin n) → Finset (Fin n)} (hf0 : f ∅ = ∅)
    (hf : ∀ x y, f (x ∪ y) = f x ∪ f y) {m : ℕ} (bs : List (Finset (Fin n)))
    (h : RankedHistory m) (t : ℕ) :
    cladesAlong (bs.map f) h t = (cladesAlong bs h t).image f := by
  simp only [cladesAlong, mergeAlong_map hf0 hf, toFinset_map, biUnion_image]

private theorem branchStep_map {f : Finset (Fin n) → Finset (Fin n)} (hf0 : f ∅ = ∅)
    (hf : ∀ x y, f (x ∪ y) = f x ∪ f y) (t : ℝ) (m : ℕ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n))) (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep t m (bs.map f) (acc.image f) k =
      branchStep t m bs acc fun j bs' acc' => k j (bs'.map f) (acc'.image f) := by
  simp only [branchStep, mergeAlong_map hf0 hf, cladesAlong_map hf0 hf, image_union]

private theorem map_empty' (σ : Equiv.Perm (Fin n)) :
    (∅ : Finset (Fin n)).map σ.toEmbedding = ∅ := Finset.map_empty _

private theorem map_union' (σ : Equiv.Perm (Fin n)) (x y : Finset (Fin n)) :
    (x ∪ y).map σ.toEmbedding = x.map σ.toEmbedding ∪ y.map σ.toEmbedding := Finset.map_union _ _

private theorem exitLaw_relabel (σ : Equiv.Perm (Fin n)) (T : SpeciesTree n)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    exitLaw (relabel σ T) k = exitLaw T fun m bs acc =>
      k m (bs.map (Finset.map σ.toEmbedding)) (acc.image (Finset.map σ.toEmbedding)) := by
  induction T generalizing k with
  | leaf i => simp [relabel, exitLaw]
  | node l r t ihl ihr =>
    simp only [relabel, exitLaw]
    rw [ihl]
    congr 1
    funext ml bl al
    rw [ihr]
    congr 1
    funext mr br ar
    rw [← List.map_append, ← image_union, branchStep_map (map_empty' σ) (map_union' σ)]

private theorem geneTreeProb_relabel (σ : Equiv.Perm (Fin n)) (T : SpeciesTree n)
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    geneTreeProb (relabel σ T) E =
      geneTreeProb T fun G => E (G.image (Finset.map σ.toEmbedding)) := by
  cases T with
  | leaf i => simp [relabel, geneTreeProb]
  | node l r t =>
    simp only [relabel, geneTreeProb]
    rw [exitLaw_relabel]
    congr 1
    funext ml bl al
    rw [exitLaw_relabel]
    congr 1
    funext mr br ar
    simp only [← List.map_append, cladesAlong_map (map_empty' σ) (map_union' σ), image_union]

private theorem taxa_relabel (σ : Equiv.Perm (Fin n)) (T : SpeciesTree n) :
    (relabel σ T).taxa = T.taxa.map σ.toEmbedding := by
  induction T with
  | leaf i => simp [relabel, SpeciesTree.taxa]
  | node l r t ihl ihr => simp [relabel, SpeciesTree.taxa, ihl, ihr, Finset.map_union]

private theorem clusters_relabel (σ : Equiv.Perm (Fin n)) (T : SpeciesTree n) :
    (relabel σ T).clusters = T.clusters.image (Finset.map σ.toEmbedding) := by
  induction T with
  | leaf i => simp [relabel, SpeciesTree.clusters]
  | node l r t ihl ihr =>
    simp [relabel, SpeciesTree.clusters, taxa_relabel, ihl, ihr, image_insert, image_union,
      Finset.map_union]

private theorem unrootedTopology_image (σ : Equiv.Perm (Fin n)) (C : Finset (Finset (Fin n))) :
    unrootedTopology (C.image (Finset.map σ.toEmbedding)) =
      (unrootedTopology C).image (Finset.map σ.toEmbedding) := by
  simp only [unrootedTopology, image_union, image_image]
  congr 1
  refine image_congr fun A _ => ?_
  simp [Finset.map_sdiff]

private theorem positiveLengths_relabel (σ : Equiv.Perm (Fin n)) :
    ∀ {T : SpeciesTree n}, PositiveLengths T → PositiveLengths (relabel σ T)
  | .leaf _, _ => trivial
  | .node _ _ _, ⟨hl, hr, ht⟩ => ⟨positiveLengths_relabel σ hl, positiveLengths_relabel σ hr, ht⟩

private theorem shape_leaves_relabel (σ : Equiv.Perm (Fin n)) (T : SpeciesTree n) :
    (relabel σ T).shape.leaves = T.shape.leaves.map σ := by
  induction T with
  | leaf i => simp [relabel, SpeciesTree.shape, PlaneTree.leaves]
  | node l r t ihl ihr => simp [relabel, SpeciesTree.shape, PlaneTree.leaves, ihl, ihr]

private theorem admissible_relabel (σ : Equiv.Perm (Fin n)) {T : SpeciesTree n}
    (hT : Admissible T) : Admissible (relabel σ T) := by
  refine ⟨?_, ?_⟩
  · rw [shape_leaves_relabel, hT.1]
    have := congrArg Finset.val (Finset.map_univ_equiv σ)
    simp at this ⊢
  · cases T with
    | leaf i => trivial
    | node l r t =>
      have h2 : PositiveLengths l ∧ PositiveLengths r := hT.2
      exact ⟨positiveLengths_relabel σ h2.1, positiveLengths_relabel σ h2.2⟩

/-! ### Gene trees with no coalescence below the root -/

/-- The leaf labels of a species tree, from left to right. -/
private def leafList : SpeciesTree n → List (Fin n)
  | .leaf i => [i]
  | .node l r _ => leafList l ++ leafList r

private theorem coe_leafList (T : SpeciesTree n) :
    (leafList T : Multiset (Fin n)) = T.shape.leaves := by
  induction T with
  | leaf i => rfl
  | node l r t ihl ihr =>
    simp [leafList, SpeciesTree.shape, PlaneTree.leaves, ← ihl, ← ihr]

private theorem one_le_length_leafList (T : SpeciesTree n) : 1 ≤ (leafList T).length := by
  induction T with
  | leaf i => simp [leafList]
  | node l r t ihl ihr =>
    simp only [leafList, List.length_append]
    omega

private theorem tavareProb_self_pos {m : ℕ} (hm : 1 ≤ m) (t : ℝ) : 0 < tavareProb m m t := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [tavareProb, Finset.Icc_self, sum_singleton, Nat.sub_self, pow_zero, Nat.factorial_zero,
    Nat.descFactorial_self]
  have h1 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
    push_cast
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have h2 : (0 : ℝ) < ((m + 1).ascFactorial (m + 1 - 1) : ℕ) := by
    exact_mod_cast Nat.ascFactorial_pos m _
  have h3 : (0 : ℝ) < ((m + 1).ascFactorial (m + 1) : ℕ) := by
    exact_mod_cast Nat.ascFactorial_pos m _
  have h4 : (0 : ℝ) < ((m + 1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  have h5 := Real.exp_pos (-(((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) * t / 2))
  simp only [mul_one, Nat.cast_one]
  exact div_pos (mul_pos (mul_pos (mul_pos h5 h1) h2) h4) (mul_pos h4 h3)

/-- The product, over the nodes of a species tree, of Tavaré's probability `tavareProb m m t`
that none of the `m` lineages entering the branch of length `t` above the node (one per leaf
below it) coalesce along that branch. For nonnegative branch lengths it is the probability that
no two lineages coalesce in any branch population of the tree, the one above its root
included. -/
private def noCoalProb : SpeciesTree n → ℝ
  | .leaf _ => 1
  | .node l r t => noCoalProb l * noCoalProb r *
      tavareProb ((leafList l).length + (leafList r).length)
        ((leafList l).length + (leafList r).length) t

private theorem noCoalProb_pos (T : SpeciesTree n) : 0 < noCoalProb T := by
  induction T with
  | leaf i => simp [noCoalProb]
  | node l r t ihl ihr =>
    simp only [noCoalProb]
    have := one_le_length_leafList l
    exact mul_pos (mul_pos ihl ihr) (tavareProb_self_pos (by omega) t)

private theorem exitLaw_mono {T : SpeciesTree n} (hT : T.NonnegLengths)
    {k₁ k₂ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ}
    (h : ∀ m bs acc, 1 ≤ m → k₁ m bs acc ≤ k₂ m bs acc) : exitLaw T k₁ ≤ exitLaw T k₂ := by
  have hadd := exitLaw_add T k₁ fun m bs acc => k₂ m bs acc - k₁ m bs acc
  have hnn := exitLaw_nonneg T hT (fun m bs acc => k₂ m bs acc - k₁ m bs acc)
    fun m bs acc hm => sub_nonneg.2 (h m bs acc hm)
  simp only [add_sub_cancel] at hadd
  linarith

private theorem branchStep_ge {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m)
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ j bs acc, 1 ≤ j → 0 ≤ k j bs acc) :
    tavareProb m m t * k m bs (acc ∪ bs.toFinset) ≤ branchStep t m bs acc k := by
  have hterm : tavareProb m m t * ∫ h, k m (mergeAlong bs h (m - m))
      (acc ∪ cladesAlong bs h (m - m)) ∂randomJoining m =
      tavareProb m m t * k m bs (acc ∪ bs.toFinset) := by
    simp [mergeAlong, cladesAlong, integral_const, probReal_univ]
  rw [← hterm, branchStep]
  exact single_le_sum (f := fun j => tavareProb m j t * ∫ h, k j (mergeAlong bs h (m - j))
      (acc ∪ cladesAlong bs h (m - j)) ∂randomJoining m)
    (fun j hj => mul_nonneg (tavareProb_nonneg hj ht)
      (integral_nonneg fun _ => hk j _ _ (mem_Icc.1 hj).1))
    (mem_Icc.2 ⟨hm, le_rfl⟩)

/-- The singleton blocks of the leaves of a species tree, from left to right. -/
private def leafBlocks (T : SpeciesTree n) : List (Finset (Fin n)) :=
  (leafList T).map fun i => {i}

private theorem exitLaw_ge (T : SpeciesTree n) (hT : T.NonnegLengths)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ m bs acc, 1 ≤ m → 0 ≤ k m bs acc) :
    noCoalProb T * k (leafList T).length (leafBlocks T) (leafBlocks T).toFinset ≤
      exitLaw T k := by
  induction T generalizing k with
  | leaf i => simp [noCoalProb, leafList, leafBlocks, exitLaw]
  | node l r t ihl ihr =>
    obtain ⟨hl, hr, ht⟩ := hT
    set a := (leafList l).length
    set b := (leafList r).length
    have hb := one_le_length_leafList r
    -- the continuation after the left subtree
    set K : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ := fun ml bl al =>
      noCoalProb r * (tavareProb (ml + b) (ml + b) t *
        k (ml + b) (bl ++ leafBlocks r) (al ∪ (leafBlocks r).toFinset ∪
          (bl ++ leafBlocks r).toFinset)) with hK
    have hKnn : ∀ ml bl al, 1 ≤ ml → 0 ≤ K ml bl al := fun ml bl al hml =>
      mul_nonneg (noCoalProb_pos r).le (mul_nonneg
        (tavareProb_nonneg (mem_Icc.2 ⟨by omega, le_rfl⟩) ht) (hk _ _ _ (by omega)))
    have step : ∀ ml bl al, 1 ≤ ml →
        K ml bl al ≤ exitLaw r fun mr br ar => branchStep t (ml + mr) (bl ++ br) (al ∪ ar) k := by
      intro ml bl al hml
      have h1 := ihr hr (fun mr br ar => tavareProb (ml + mr) (ml + mr) t *
          k (ml + mr) (bl ++ br) (al ∪ ar ∪ (bl ++ br).toFinset))
        (fun mr br ar hmr => mul_nonneg
          (tavareProb_nonneg (mem_Icc.2 ⟨by omega, le_rfl⟩) ht) (hk _ _ _ (by omega)))
      exact le_trans h1
        (exitLaw_mono hr fun mr br ar hmr => branchStep_ge ht (by omega) _ _ _ hk)
    have hacc : (leafBlocks l).toFinset ∪ (leafBlocks r).toFinset ∪
        (leafBlocks l ++ leafBlocks r).toFinset = (leafBlocks (.node l r t)).toFinset := by
      simp [leafBlocks, leafList, List.toFinset_append]
    calc noCoalProb (.node l r t) * k (leafList (.node l r t)).length
          (leafBlocks (.node l r t)) (leafBlocks (.node l r t)).toFinset
        = noCoalProb l * K a (leafBlocks l) (leafBlocks l).toFinset := by
          rw [hK]
          simp only [noCoalProb, hacc]
          simp only [leafBlocks, leafList, List.length_append, List.map_append, a, b]
          ring
      _ ≤ exitLaw l K := ihl hl K hKnn
      _ ≤ exitLaw l (fun ml bl al => exitLaw r fun mr br ar =>
            branchStep t (ml + mr) (bl ++ br) (al ∪ ar) k) := exitLaw_mono hl step
      _ = exitLaw (.node l r t) k := rfl

private theorem geneTreeProb_node_ge (l r : SpeciesTree n) (t₀ : ℝ) (hl : l.NonnegLengths)
    (hr : r.NonnegLengths) (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    noCoalProb l * noCoalProb r *
        ∫ h, (if E ((leafBlocks (.node l r t₀)).toFinset ∪
          cladesAlong (leafBlocks (.node l r t₀)) h ((leafList (.node l r t₀)).length - 1))
          then 1 else 0) ∂randomJoining (leafList (.node l r t₀)).length ≤
      geneTreeProb (.node l r t₀) E := by
  set a := (leafList l).length
  set b := (leafList r).length
  set K : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ := fun ml bl al =>
    noCoalProb r * ∫ h, (if E (al ∪ (leafBlocks r).toFinset ∪
      cladesAlong (bl ++ leafBlocks r) h (ml + b - 1)) then 1 else 0) ∂randomJoining (ml + b)
    with hK
  have hKnn : ∀ ml bl al, 1 ≤ ml → 0 ≤ K ml bl al := fun ml bl al _ =>
    mul_nonneg (noCoalProb_pos r).le (integral_nonneg fun _ => by split_ifs <;> norm_num)
  have step : ∀ ml bl al, 1 ≤ ml → K ml bl al ≤ exitLaw r fun mr br ar =>
      ∫ h, (if E (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - 1)) then 1 else 0)
        ∂randomJoining (ml + mr) := fun ml bl al _ =>
    exitLaw_ge r hr (fun mr br ar => ∫ h, (if E (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - 1))
      then 1 else 0) ∂randomJoining (ml + mr))
      fun _ _ _ _ => integral_nonneg fun _ => by split_ifs <;> norm_num
  have hbl : leafBlocks (.node l r t₀) = leafBlocks l ++ leafBlocks r := by
    simp [leafBlocks, leafList]
  have hlen : (leafList (.node l r t₀)).length = a + b := by simp [leafList, a, b]
  calc noCoalProb l * noCoalProb r * ∫ h, (if E ((leafBlocks (.node l r t₀)).toFinset ∪
          cladesAlong (leafBlocks (.node l r t₀)) h ((leafList (.node l r t₀)).length - 1))
          then 1 else 0) ∂randomJoining (leafList (.node l r t₀)).length
      = noCoalProb l * K a (leafBlocks l) (leafBlocks l).toFinset := by
        rw [hK, hbl, hlen, List.toFinset_append, mul_assoc]
    _ ≤ exitLaw l K := exitLaw_ge l hl K hKnn
    _ ≤ _ := exitLaw_mono hl step
    _ = geneTreeProb (.node l r t₀) E := rfl

private theorem integral_randomJoining_pos {m : ℕ} (f : RankedHistory m → ℝ)
    (hf : ∀ h, 0 ≤ f h) (h₀ : RankedHistory m) (hpos : 0 < f h₀) :
    0 < ∫ h, f h ∂randomJoining m := by
  rw [integral_randomJoining]
  refine div_pos (lt_of_lt_of_le hpos (single_le_sum (fun h _ => hf h) (mem_univ h₀)))
    (prod_pos fun k hk => ?_)
  have : 2 ≤ k := (mem_Icc.1 hk).1
  exact_mod_cast Nat.choose_pos (by omega)

/-! ### Gene trees unchanged by swapping two taxa -/

private theorem bal_mergeBlocks {a b : Fin n} {bs : List (Finset (Fin n))}
    (hbs : ∀ s ∈ bs, (a ∈ s ↔ b ∈ s)) (i j : ℕ) :
    ∀ s ∈ mergeBlocks bs i j, (a ∈ s ↔ b ∈ s) := by
  have hget : ∀ k, (a ∈ bs.getD k ∅ ↔ b ∈ bs.getD k ∅) := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases hk : bs[k]? with
    | none => simp
    | some s => exact hbs s (List.mem_of_getElem? hk)
  intro s hs
  rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_eraseIdx hs) with h | rfl
  · exact hbs s h
  · simp only [mem_union, hget i, hget j]

private theorem bal_mergeBlocks_first {L : List (Fin n)} (hL : L.Nodup) {p q : ℕ}
    (hp : p < L.length) (hq : q < L.length) (hpq : p < q) :
    ∀ s ∈ mergeBlocks (L.map fun i => ({i} : Finset (Fin n))) p q, (L[p] ∈ s ↔ L[q] ∈ s) := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  simp only [mergeBlocks] at hk ⊢
  rw [List.getElem_eraseIdx]
  split_ifs with hkq
  · rw [List.getElem_set]
    split_ifs with hpk
    · simp [List.getD_eq_getElem?_getD, hp, hq]
    · rw [List.getElem_map]
      have h1 : L[p] ≠ L[k] := fun h => hpk (hL.getElem_inj_iff.1 h)
      have h2 : L[q] ≠ L[k] := fun h => by have := hL.getElem_inj_iff.1 h; omega
      simp [h1, h2]
  · have hk' : k + 1 < L.length := by
      simp only [List.length_eraseIdx, List.length_set, List.length_map] at hk
      split_ifs at hk
      omega
    rw [List.getElem_set]
    split_ifs with hpk
    · omega
    · rw [List.getElem_map]
      have h1 : L[p] ≠ L[k + 1] := fun h => hpk (hL.getElem_inj_iff.1 h)
      have h2 : L[q] ≠ L[k + 1] := fun h => by have := hL.getElem_inj_iff.1 h; omega
      simp [h1, h2]

private theorem mergeAlong_succ {m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m)
    (t : ℕ) (ht : t < m - 1) :
    mergeAlong bs h (t + 1) =
      mergeBlocks (mergeAlong bs h t) (((h ⟨t, ht⟩).1.map Fin.valEmbedding).min.getD 0)
        (((h ⟨t, ht⟩).1.map Fin.valEmbedding).max.getD 0) := by
  unfold mergeAlong
  have htake : (List.finRange (m - 1)).take (t + 1) =
      (List.finRange (m - 1)).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    have hmem : t < (List.finRange (m - 1)).length := by simp; omega
    rw [List.getElem?_eq_getElem hmem]
    have hget : (List.finRange (m - 1))[t] = (⟨t, ht⟩ : Fin (m - 1)) := by
      rw [List.getElem_finRange]
      ext
      simp
    rw [hget]
    simp
  rw [htake, List.foldl_append]
  simp

private theorem pair_min_getD (x y : ℕ) : ({x, y} : Finset ℕ).min.getD 0 = min x y := by
  rw [Finset.min_insert, Finset.min_singleton, ← WithTop.coe_min]
  rfl

private theorem pair_max_getD (x y : ℕ) : ({x, y} : Finset ℕ).max.getD 0 = max x y := by
  rw [Finset.max_insert, Finset.max_singleton, ← WithBot.coe_max]
  rfl

private theorem map_swap_eq_self {a b : Fin n} {s : Finset (Fin n)} (h : a ∈ s ↔ b ∈ s) :
    s.map (Equiv.swap a b).toEmbedding = s := by
  ext x
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left]
    exact h.symm
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- The clusters of a gene tree after swapping the taxa `a` and `b`. -/
private def swapImage (a b : Fin n) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  G.image (Finset.map (Equiv.swap a b).toEmbedding)

private theorem swapImage_swapImage (a b : Fin n) (G : Finset (Finset (Fin n))) :
    swapImage a b (swapImage a b G) = G := by
  rw [swapImage, swapImage, image_image]
  conv_rhs => rw [← image_id (s := G)]
  refine image_congr fun s _ => ?_
  ext x
  simp [Finset.mem_map_equiv, Equiv.symm_swap]

-- On every model species tree, the gene tree is unchanged by swapping two taxa with positive
-- probability: no lineages coalesce below the root, and the first coalescence at the root merges
-- the lineages of the two taxa.
private theorem geneTreeProb_swapImage_pos {a b : Fin n} (hab : a ≠ b) {T : SpeciesTree n}
    (hT : Admissible T) : 0 < geneTreeProb T fun G => swapImage a b G = G := by
  have hcoe : (leafList T : Multiset (Fin n)) = (univ : Finset (Fin n)).val := by
    rw [coe_leafList]
    exact hT.1
  have hnodup : (leafList T).Nodup := by
    have := (univ : Finset (Fin n)).nodup
    rw [← hcoe] at this
    exact Multiset.coe_nodup.1 this
  have hmem : ∀ i, i ∈ leafList T := fun i => by
    have : i ∈ (univ : Finset (Fin n)).val := mem_univ i
    rw [← hcoe] at this
    exact Multiset.mem_coe.1 this
  cases T with
  | leaf i =>
    exfalso
    have ha := hmem a
    have hb := hmem b
    simp only [leafList, List.mem_singleton] at ha hb
    exact hab (ha.trans hb.symm)
  | node l r t₀ =>
    have h2 : PositiveLengths l ∧ PositiveLengths r := hT.2
    refine lt_of_lt_of_le ?_
      (geneTreeProb_node_ge l r t₀ h2.1.nonnegLengths h2.2.nonnegLengths _)
    refine mul_pos (mul_pos (noCoalProb_pos l) (noCoalProb_pos r)) ?_
    set L := leafList (.node l r t₀) with hL
    set N := L.length with hNdef
    set bs := leafBlocks (.node l r t₀) with hbs
    have hbsL : bs = L.map fun i => ({i} : Finset (Fin n)) := rfl
    have hpa : L.idxOf a < N := List.idxOf_lt_length_iff.2 (hmem a)
    have hpb : L.idxOf b < N := List.idxOf_lt_length_iff.2 (hmem b)
    have hLa : L[L.idxOf a] = a := List.getElem_idxOf hpa
    have hLb : L[L.idxOf b] = b := List.getElem_idxOf hpb
    have hne : L.idxOf a ≠ L.idxOf b := by
      intro h
      apply hab
      rw [← hLa, ← hLb]
      simp only [h]
    have hN : 1 < N := by omega
    -- the history whose first coalescence merges the lineages of `a` and `b`
    let p₀ : LineagePair (N - ((⟨0, by omega⟩ : Fin (N - 1)) : ℕ)) :=
      ⟨{⟨L.idxOf a, by simp; omega⟩, ⟨L.idxOf b, by simp; omega⟩}, by
        rw [card_pair]
        simpa [Fin.ext_iff] using hne⟩
    let h₀ : RankedHistory N := Function.update (Classical.arbitrary _) ⟨0, by omega⟩ p₀
    have hh₀ : ((h₀ ⟨0, by omega⟩).1.map Fin.valEmbedding) = {L.idxOf a, L.idxOf b} := by
      simp [h₀, p₀]
    have hfirst : ∀ s ∈ mergeAlong bs h₀ 1, (a ∈ s ↔ b ∈ s) := by
      rw [mergeAlong_succ bs h₀ 0 (by omega), hh₀, pair_min_getD, pair_max_getD]
      have h0 : mergeAlong bs h₀ 0 = bs := by simp [mergeAlong]
      rw [h0, hbsL]
      intro s hs
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hs
        have := bal_mergeBlocks_first hnodup hpa hpb hlt s hs
        rwa [hLa, hLb] at this
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hs
        have := bal_mergeBlocks_first hnodup hpb hpa hlt s hs
        rw [hLa, hLb] at this
        exact this.symm
    have hbal : ∀ u, 1 ≤ u → u ≤ N - 1 → ∀ s ∈ mergeAlong bs h₀ u, (a ∈ s ↔ b ∈ s) := by
      intro u hu1 huN
      induction u with
      | zero => omega
      | succ u ih =>
        rcases Nat.eq_zero_or_pos u with rfl | hu
        · exact hfirst
        · rw [mergeAlong_succ bs h₀ u (by omega)]
          exact bal_mergeBlocks (ih hu (by omega)) _ _
    have hsingle : ∀ s ∈ bs, Finset.map (Equiv.swap a b).toEmbedding s ∈ bs := by
      intro s hs
      rw [hbsL, List.mem_map] at hs ⊢
      obtain ⟨i, hi, rfl⟩ := hs
      exact ⟨Equiv.swap a b i, hmem _, by simp⟩
    set G := bs.toFinset ∪ cladesAlong bs h₀ (N - 1) with hG
    have hsub : swapImage a b G ⊆ G := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
      rcases mem_union.1 ht with ht | ht
      · exact mem_union_left _ (List.mem_toFinset.2 (hsingle t (List.mem_toFinset.1 ht)))
      · simp only [cladesAlong, mem_biUnion, mem_range, List.mem_toFinset] at ht
        obtain ⟨u, hu, htu⟩ := ht
        rcases Nat.eq_zero_or_pos u with rfl | hu0
        · have h0 : mergeAlong bs h₀ 0 = bs := by simp [mergeAlong]
          rw [h0] at htu
          exact mem_union_left _ (List.mem_toFinset.2 (hsingle t htu))
        · rw [map_swap_eq_self (hbal u hu0 (by omega) t htu)]
          exact mem_union_right _ (mem_biUnion.2 ⟨u, mem_range.2 hu, List.mem_toFinset.2 htu⟩)
    have hGeq : swapImage a b G = G :=
      eq_of_subset_of_card_le hsub (by
        rw [swapImage, card_image_of_injective _ (Finset.map_injective _)])
    refine integral_randomJoining_pos _ (fun h => by split_ifs <;> norm_num) h₀ ?_
    split_ifs with hc
    · norm_num
    · exact absurd hGeq hc

/-! ### The deletion mechanism and two indistinguishable species trees -/

/-- The deletion mechanism that keeps every taxon of a gene when its gene tree is unchanged by
swapping the taxa `a` and `b`, and deletes every taxon otherwise. -/
private def swapDeletion (a b : Fin n) : Deletion n where
  prob G Y := if swapImage a b G = G then (if Y = univ then 1 else 0) else (if Y = ∅ then 1 else 0)
  nonneg G Y := by split_ifs <;> norm_num
  sum_eq_one G := by by_cases h : swapImage a b G = G <;> simp [h]

private theorem fullDataProb_swapDeletion (a b : Fin n) (hn : 0 < n) (T : SpeciesTree n) :
    fullDataProb T (swapDeletion a b) = geneTreeProb T fun G => swapImage a b G = G := by
  have hne : (univ : Finset (Fin n)) ≠ ∅ := (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty
  rw [fullDataProb, ← sum_geneTreeProb_mul_ite]
  refine sum_congr rfl fun G _ => ?_
  simp [swapDeletion, hne]

private theorem restrictClusters_empty (G : Finset (Finset (Fin n))) :
    restrictClusters ∅ G = ∅ := by
  ext s
  simp only [restrictClusters, mem_erase, mem_image, inter_empty, notMem_empty, iff_false,
    not_and]
  rintro hs ⟨t, -, rfl⟩
  exact hs rfl

-- Swapping two taxa of a species tree leaves the weights of the observed gene tree unchanged.
private theorem obsProb_relabel_swap (a b : Fin n) (T : SpeciesTree n) :
    obsProb (relabel (Equiv.swap a b) T) (swapDeletion a b) = obsProb T (swapDeletion a b) := by
  funext g
  have hP : ∀ G, geneTreeProb (relabel (Equiv.swap a b) T) (· = G) =
      geneTreeProb T (· = swapImage a b G) := by
    intro G
    rw [geneTreeProb_relabel]
    refine geneTreeProb_congr T fun G' => ?_
    change swapImage a b G' = G ↔ G' = swapImage a b G
    constructor
    · intro h
      rw [← h, swapImage_swapImage]
    · intro h
      rw [h, swapImage_swapImage]
  let w : Finset (Finset (Fin n)) → ℝ := fun G =>
    ∑ Y, (swapDeletion a b).prob G Y * if restrictClusters Y G = g then 1 else 0
  have hdel : ∀ X, ¬ swapImage a b X = X →
      w X = if (∅ : Finset (Finset (Fin n))) = g then 1 else 0 := by
    intro X hX
    simp only [w, swapDeletion, hX, ↓reduceIte]
    rw [Finset.sum_eq_single ∅]
    · simp [restrictClusters_empty]
    · intro Y _ hY
      simp [hY]
    · simp
  have hw : ∀ G, w (swapImage a b G) = w G := by
    intro G
    by_cases h : swapImage a b G = G
    · rw [h]
    · have h' : ¬ swapImage a b (swapImage a b G) = swapImage a b G := by
        rw [swapImage_swapImage]
        exact fun e => h e.symm
      rw [hdel _ h', hdel _ h]
  let e : Finset (Finset (Fin n)) ≃ Finset (Finset (Fin n)) :=
    ⟨swapImage a b, swapImage a b, swapImage_swapImage a b, swapImage_swapImage a b⟩
  calc obsProb (relabel (Equiv.swap a b) T) (swapDeletion a b) g
      = ∑ G, geneTreeProb T (· = swapImage a b G) * w G := by
        simp only [obsProb, hP]
        rfl
    _ = ∑ G, geneTreeProb T (· = swapImage a b G) * w (swapImage a b G) := by
        simp only [hw]
    _ = ∑ G, geneTreeProb T (· = G) * w G := e.sum_comp fun G => geneTreeProb T (· = G) * w G
    _ = obsProb T (swapDeletion a b) g := rfl

private theorem taxa_eq_toFinset (T : SpeciesTree n) : T.taxa = (leafList T).toFinset := by
  induction T with
  | leaf i => simp [SpeciesTree.taxa, leafList]
  | node l r t ihl ihr => simp [SpeciesTree.taxa, leafList, ihl, ihr, List.toFinset_append]

private theorem subset_taxa_of_mem_clusters {T : SpeciesTree n} {c : Finset (Fin n)}
    (hc : c ∈ T.clusters) : c ⊆ T.taxa := by
  induction T with
  | leaf i =>
    simp only [SpeciesTree.clusters, mem_singleton] at hc
    simp [hc, SpeciesTree.taxa]
  | node l r t ihl ihr =>
    simp only [SpeciesTree.clusters, mem_insert, mem_union] at hc
    rcases hc with rfl | hc | hc
    · simp [SpeciesTree.taxa]
    · exact (ihl hc).trans (by simp [SpeciesTree.taxa])
    · exact (ihr hc).trans (by simp [SpeciesTree.taxa])

/-- A comb attaching the taxa of `L` above the species tree `S₀`, with unit branch lengths. -/
private def comb (L : List (Fin n)) (S₀ : SpeciesTree n) : SpeciesTree n :=
  L.foldr (fun i S => .node (.leaf i) S 1) S₀

private theorem leafList_comb (L : List (Fin n)) (S₀ : SpeciesTree n) :
    leafList (comb L S₀) = L ++ leafList S₀ := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [comb, List.foldr_cons, leafList, List.cons_append] at ih ⊢
    rw [ih]
    rfl

private theorem positiveLengths_comb (L : List (Fin n)) {S₀ : SpeciesTree n}
    (h : PositiveLengths S₀) : PositiveLengths (comb L S₀) := by
  induction L with
  | nil => exact h
  | cons i L ih =>
    simp only [comb, List.foldr_cons] at ih ⊢
    exact ⟨trivial, ih, one_pos⟩

/-- The taxa `4, …, n - 1`. -/
private def restTaxa (n : ℕ) : List (Fin n) := (List.finRange n).filter fun i => 4 ≤ (i : ℕ)

private theorem mem_restTaxa {i : Fin n} : i ∈ restTaxa n ↔ 4 ≤ (i : ℕ) := by
  simp [restTaxa]

/-- The model species tree `(((0, 2), 1), R)`, where `R` is the comb `(4, (5, …, 3))` on the
other taxa, for at least four taxa. -/
private def witnessTree (hn : 4 ≤ n) : SpeciesTree n :=
  .node (.node (.node (.leaf ⟨0, by omega⟩) (.leaf ⟨2, by omega⟩) 1) (.leaf ⟨1, by omega⟩) 1)
    (comb (restTaxa n) (.leaf ⟨3, by omega⟩)) 1

private theorem leafList_witnessTree (hn : 4 ≤ n) :
    leafList (witnessTree hn) = ([⟨0, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩] : List (Fin n)) ++
      (restTaxa n ++ [⟨3, by omega⟩]) := by
  simp [witnessTree, leafList, leafList_comb]

private theorem admissible_witnessTree (hn : 4 ≤ n) : Admissible (witnessTree hn) := by
  refine ⟨?_, ⟨⟨trivial, trivial, one_pos⟩, trivial, one_pos⟩, positiveLengths_comb _ trivial⟩
  rw [← coe_leafList, leafList_witnessTree]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 ?_) univ.nodup).2 fun i => ?_
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨?_, ⟨(List.nodup_finRange n).filter _, List.nodup_singleton _, ?_⟩, ?_⟩
    · simp [Fin.ext_iff]
    · intro x hx y hy
      rw [mem_restTaxa] at hx
      rw [List.mem_singleton] at hy
      subst hy
      intro h
      rw [Fin.ext_iff] at h
      simp only at h
      omega
    · intro x hx y hy h
      subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [List.mem_append, mem_restTaxa, List.mem_singleton] at hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy <;> simp_all [Fin.ext_iff]
  · obtain ⟨k, hk⟩ := i
    simp only [Multiset.mem_coe, mem_univ_val, iff_true, List.mem_append, List.mem_cons,
      mem_restTaxa, Fin.ext_iff, List.not_mem_nil, or_false]
    omega

private theorem witnessTree_clusters (hn : 4 ≤ n) :
    ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∈ (witnessTree hn).clusters ∧
      ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∉ (witnessTree hn).clusters ∧
      univ \ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∉ (witnessTree hn).clusters := by
  have hmem02 : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ∈ (witnessTree hn).clusters := by
    simp [witnessTree, SpeciesTree.clusters, SpeciesTree.taxa]
  set x0 : Fin n := ⟨0, by omega⟩ with hx0
  set x1 : Fin n := ⟨1, by omega⟩ with hx1
  set x2 : Fin n := ⟨2, by omega⟩ with hx2
  set x3 : Fin n := ⟨3, by omega⟩ with hx3
  set R : SpeciesTree n := comb (restTaxa n) (.leaf x3) with hR
  have hRtaxa : ∀ x ∈ R.taxa, 3 ≤ (x : ℕ) := by
    intro x hx
    rw [taxa_eq_toFinset, hR, leafList_comb, List.mem_toFinset, List.mem_append,
      mem_restTaxa] at hx
    rcases hx with hx | hx
    · omega
    · simp only [leafList, List.mem_singleton] at hx
      simp [hx, x3]
  have hRcl : ∀ c ∈ R.clusters, ∀ x ∈ c, 3 ≤ (x : ℕ) := fun c hc x hx =>
    hRtaxa x (subset_taxa_of_mem_clusters hc hx)
  have hcl : ∀ c ∈ (witnessTree hn).clusters, c = {x0} ∪ {x2} ∪ {x1} ∪ R.taxa ∨
      c = {x0} ∪ {x2} ∪ {x1} ∨ c = {x0} ∪ {x2} ∨ c = {x0} ∨ c = {x2} ∨ c = {x1} ∨
      c ∈ R.clusters := by
    intro c hc
    simp only [witnessTree, SpeciesTree.clusters, SpeciesTree.taxa, mem_insert, mem_union,
      mem_singleton] at hc
    tauto
  have hne : ∀ (s t : Finset (Fin n)) (x : Fin n), x ∈ s → x ∉ t → s ≠ t :=
    fun s t x hs ht h => ht (h ▸ hs)
  have h01 : x0 ≠ x1 := by simp [x0, x1, Fin.ext_iff]
  have h02 : x0 ≠ x2 := by simp [x0, x2, Fin.ext_iff]
  have h12 : x1 ≠ x2 := by simp [x1, x2, Fin.ext_iff]
  have h13 : x1 ≠ x3 := by simp [x1, x3, Fin.ext_iff]
  have h23 : x2 ≠ x3 := by simp [x2, x3, Fin.ext_iff]
  have h03 : x0 ≠ x3 := by simp [x0, x3, Fin.ext_iff]
  refine ⟨hmem02, fun h => ?_, fun h => ?_⟩
  · rcases hcl _ h with h | h | h | h | h | h | h
    · exact hne _ _ x0 (by simp) (by simp [h01, h02]) h.symm
    · exact hne _ _ x0 (by simp) (by simp [h01, h02]) h.symm
    · exact hne _ _ x0 (by simp) (by simp [h01, h02]) h.symm
    · exact hne _ _ x1 (by simp) (by simp [h01.symm]) h
    · exact hne _ _ x1 (by simp) (by simp [h12]) h
    · exact hne _ _ x2 (by simp) (by simp [h12.symm]) h
    · have := hRcl _ h x1 (by simp)
      simp [x1] at this
  · rcases hcl _ h with h | h | h | h | h | h | h
    · exact hne _ _ x1 (by simp) (by simp) h.symm
    · exact hne _ _ x3 (by simp [h13.symm, h23.symm]) (by simp [h03.symm, h13.symm, h23.symm]) h
    · exact hne _ _ x3 (by simp [h13.symm, h23.symm]) (by simp [h03.symm, h23.symm]) h
    · exact hne _ _ x3 (by simp [h13.symm, h23.symm]) (by simp [h03.symm]) h
    · exact hne _ _ x3 (by simp [h13.symm, h23.symm]) (by simp [h23.symm]) h
    · exact hne _ _ x3 (by simp [h13.symm, h23.symm]) (by simp [h13.symm]) h
    · have := hRcl _ h x0 (by simp [h01, h02])
      simp [x0] at this

-- The unrooted topologies of the witness tree and of its image under swapping the taxa `0` and
-- `1` differ: the first has the split `{0, 2}`, the second does not.
private theorem unrootedTopology_witnessTree_ne (hn : 4 ≤ n) :
    unrootedTopology (witnessTree hn).clusters ≠ unrootedTopology
      (relabel (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (witnessTree hn)).clusters := by
  obtain ⟨h02, h12, hc12⟩ := witnessTree_clusters hn
  set x0 : Fin n := ⟨0, by omega⟩ with hx0
  set x1 : Fin n := ⟨1, by omega⟩ with hx1
  set x2 : Fin n := ⟨2, by omega⟩ with hx2
  rw [clusters_relabel, unrootedTopology_image]
  intro h
  have hmem : ({x0, x2} : Finset (Fin n)) ∈ unrootedTopology (witnessTree hn).clusters :=
    mem_union_left _ h02
  rw [h, mem_image] at hmem
  obtain ⟨s, hs, hseq⟩ := hmem
  have hmap : Finset.map (Equiv.swap x0 x1).toEmbedding {x1, x2} = {x0, x2} := by
    have h20 : x2 ≠ x0 := by simp [x0, x2, Fin.ext_iff]
    have h21 : x2 ≠ x1 := by simp [x1, x2, Fin.ext_iff]
    simp [Finset.map_insert, Equiv.swap_apply_of_ne_of_ne h20 h21]
  have hs' : s = {x1, x2} := Finset.map_injective _ (hseq.trans hmap.symm)
  rw [hs'] at hs
  rcases mem_union.1 hs with hs | hs
  · exact h12 hs
  · obtain ⟨A, hA, hAeq⟩ := mem_image.1 hs
    apply hc12
    have hA' : A = univ \ {x1, x2} := by
      rw [← hAeq, Finset.sdiff_sdiff_eq_self (subset_univ A)]
    exact hA' ▸ hA

/-! ### Topology-dependent taxon deletion destroys identifiability -/

/-- **Topology-dependent taxon deletion destroys identifiability** (Nute, Chou, Molloy and
Warnow 2018, Theorem 3). Let gene trees evolve independently under the multispecies coalescent
(one lineage per species) on a species tree on `n ≥ 4` taxa, and let the data of each gene be its
rooted gene tree topology restricted to the taxa present for that gene. There is a
taxon-deletion mechanism `D`, which depends on the gene tree topology, such that

* under every model species tree (`Admissible`: each taxon labels exactly one leaf, every
  internal branch has positive length), all taxa are present for a gene with positive
  probability (`fullDataProb`);
* two model species trees with different unrooted topologies give the same law of the observed
  gene tree (`obsProb`): the unrooted species tree topology is not identifiable from the data;
* no species tree estimator is statistically consistent (`IsConsistent`). -/
theorem exists_deletion_not_isConsistent (hn : 4 ≤ n) :
    ∃ D : Deletion n,
      (∀ T : SpeciesTree n, Admissible T → 0 < fullDataProb T D) ∧
      (∃ T₁ T₂ : SpeciesTree n, Admissible T₁ ∧ Admissible T₂ ∧
        unrootedTopology T₁.clusters ≠ unrootedTopology T₂.clusters ∧
        obsProb T₁ D = obsProb T₂ D) ∧
      ∀ φ : (m : ℕ) → (Fin m → Finset (Finset (Fin n))) → Finset (Finset (Fin n)),
        ¬ IsConsistent D φ := by
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hpair : ∃ T₁ T₂ : SpeciesTree n, Admissible T₁ ∧ Admissible T₂ ∧
      unrootedTopology T₁.clusters ≠ unrootedTopology T₂.clusters ∧
      obsProb T₁ (swapDeletion ⟨0, by omega⟩ ⟨1, by omega⟩) =
        obsProb T₂ (swapDeletion ⟨0, by omega⟩ ⟨1, by omega⟩) :=
    ⟨witnessTree hn, relabel (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) (witnessTree hn),
      admissible_witnessTree hn, admissible_relabel _ (admissible_witnessTree hn),
      unrootedTopology_witnessTree_ne hn, (obsProb_relabel_swap _ _ _).symm⟩
  refine ⟨swapDeletion ⟨0, by omega⟩ ⟨1, by omega⟩, fun T hT => ?_, hpair, fun φ => ?_⟩
  · rw [fullDataProb_swapDeletion _ _ (by omega)]
    exact geneTreeProb_swapImage_pos hab hT
  · obtain ⟨T₁, T₂, h₁, h₂, hne, heq⟩ := hpair
    exact not_isConsistent_of_obsProb_eq h₁ h₂ hne heq φ

end Domains.Biology.PopulationGenetics.TaxonDeletion
