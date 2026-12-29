/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import CSLibExt.MachineLearning.Discriminative.ExponentialFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Treewidth-parameterized Boltzmann sampling of multi-target RNA designs

Hammer, Wang, Will and Ponty (2019) sample RNA sequences compatible with several target
secondary structures `R₁, …, R_k` from a weighted Boltzmann distribution. A sequence
`S ∈ {A, C, G, U}ⁿ` is a valid design if every base pair of every `R_ℓ` is canonical
(`AU`, `GC` or `GU`). Features `F₀, …, F_k` (the GC content and the energies of `S` folded into
the targets) are sums of local contributions, each depending on the nucleotides at a set
`dep(f)` of positions, and weights `π_ℓ > 0` define the distribution
`ℙ(S ∣ π) = ∏_ℓ π_ℓ ^ (-F_ℓ(S)) / Z_π` on the valid designs. Given a tree decomposition of the
dependency hypergraph `G_F` (hyperedges `dep(f)` and the base pairs), cluster tree elimination
computes `Z_π` (Algorithm 1) and stochastic backtracking draws exact samples (Algorithm 2). In
the stacking energy model the precomputation and `t` samples cost `O(n k 4 ^ (w + 1) + t n k)`
for a decomposition of width `w` (`sampling_cost_stackingModel`).

## Main definitions

* `ClusterTree`: a rooted cluster tree in elimination form, whose nodes are the positions and a
  root, node `x` introducing position `x`; `ClusterTree.message`, `ClusterTree.rootValue`
  (Algorithm 1) and `ClusterTree.choiceProb`, `ClusterTree.backtrackProb` (Algorithm 2), over
  any finite alphabet, for any finite family of functions `w i` assigned to nodes and an
  admissibility test `adm` of the bags (`fun _ _ => true` for the unrestricted algorithm).
* `TreeDecomposition`: a tree decomposition of a hypergraph on `Fin n`, given as a forest with
  parent pointers; `TreeDecomposition.width`; `TreeDecomposition.normalize`, its elimination
  form, and `TreeDecomposition.normHome`, the node of a hyperedge.
* `Nucleotide`, `IsValidDesign`, `Contribution`, `Feature`, `boltzmannWeight`,
  `partitionFunction`, `designProb`, `dependencyHypergraph`: the design model; `designWeight`,
  `designHome`: its functions (one validity function per base pair, one Boltzmann factor
  `π_ℓ ^ (-f(S))` per contribution) and their nodes.
* `gcFeature`, `stackFeature`, `stackingModel`: the GC content and the stacking energy model.
* `IsCCValidOn`, `ccAdm`: assignments compatible with the purine/pyrimidine bipartition of the
  components of the base-pair dependency graph.
* `expectedFeature`, `featureVariance`, `calibrationObjective`, `WithinTolerance`: weight
  calibration and the final rejection step.

## Main results

* `ClusterTree.message_eq_sum`, `ClusterTree.rootValue_eq`: each message is the partition
  function of its subtree, and the root value is the sum over the admissible assignments of the
  product of all functions.
* `ClusterTree.backtrackProb_eq`, `ClusterTree.sum_choiceProb`: stochastic backtracking draws
  each assignment with probability proportional to its weight, through choices that are
  probability distributions.
* `ClusterTree.precomputationCost_le_of_card_bag`, `ClusterTree.sampleCost_le`: the
  precomputation costs at most `(|F| + n) |σ| ^ (w + 1)` and a sample at most `|σ| (|F| + n)`.
* `TreeDecomposition.card_normalize_bag_le`, `TreeDecomposition.subset_bagOf_normHome`: the
  elimination form keeps the width and covers every hyperedge;
  `TreeDecomposition.card_le_of_mem`: hyperedges of size `a` force width at least `a - 1`.
* `rootValue_design`, `backtrackProb_design`, `cost_design`: for a tree decomposition of `G_F`
  of width at most `w`, Algorithm 1 computes `Z_π`, Algorithm 2 samples exactly from
  `ℙ(· ∣ π)`, at costs `4 ^ (w + 1) (|F| + n)` and `4 (|F| + n)` per sample.
* `sampling_cost_stackingModel`: in the stacking model with `k ≥ 1` structures whose distinct
  pairs have distinct left ends, the precomputation and `t` samples cost at most
  `4 n k 4 ^ (w + 1) + 16 t n k`.
* `rootValue_design_ccAdm`, `backtrackProb_design_ccAdm`, `precomputationCost_ccAdm_le`,
  `precomputationCost_ccAdm_stackingModel`: restricting the tables to cc-valid assignments keeps
  `Z_π` and the samples, and costs at most `2 ^ (w + 1) 2 ^ c (|F| + n)` (in the stacking model
  `4 n k 2 ^ (w + 1) 2 ^ c`) when the bags carry at most `c ≤ w + 1` component labels
  (`card_image_comp_normalize_bag_le`).
* `calibrationObjective_eq_logPartition`, `designProb_exp_eq_density`,
  `expectedFeature_exp_eq_neg_mean`: in the log-weights `ln π`, the design distribution is the
  exponential family of `CSLibExt/MachineLearning/Discriminative/ExponentialFamily.lean` with base
  measure the indicator of the valid designs and sufficient statistic `−F`;
  `convexOn_calibrationObjective`, `expectedFeature_eq_iff_isMinOn`: so the weights with
  `𝔼(F_ℓ ∣ π) = E⋆_ℓ` for all `ℓ` are the minimizers of a convex function of `ln π`.
* `hasDerivAt_expectedFeature`, `antitoneOn_expectedFeature`, `strictAntiOn_expectedFeature`:
  `∂ 𝔼(F_ℓ ∣ π) / ∂ π_ℓ = −Var(F_ℓ ∣ π) / π_ℓ`, so `𝔼(F_ℓ ∣ π)` decreases in `π_ℓ`.
* `tsum_rejection_design`: the final rejection step returns the Boltzmann distribution
  conditioned on the tolerance window; `expected_eq_of_affine_target`: an affine fit of a
  realistic energy to the stacking energy transfers targets.

## Cost model

The charged operations are the combinations of functions in a table entry, as in the proof of
Proposition 3 of the source's Additional file 1: Algorithm 1 charges, at each node `x`, the
number of functions assigned to `x` plus the number of children of `x` for each table entry
(admissible assignment of the bag `χ(x)`), and the root once; Algorithm 2 charges the same
number for each of the `|σ|` values of `x`. Additions, divisions, random draws, admissibility
tests, the elimination form of the decomposition and the assignment of functions to nodes are
free. `message` is a specification by recursion: evaluated directly it recomputes the messages
of the children; the cost counts the tabulated computation of Algorithm 1.

## Encoding

Positions are `Fin n`; structures are finite sets of pairs of positions. The validity
constraint is encoded by functions with values in `{0, 1}` rather than contributions with values
in `ℝ ∪ {+∞}`. The forest of a tree decomposition is given by parent pointers, with every parent
numbered after its children. `Contribution` and `Contribution.IsLocal` are the `Factor` and
`Factor.WellScoped` of `CSLibExt/MachineLearning/GraphicalModels/BucketElimination.lean` over the
positions, the nucleotides and `ℝ`; that file eliminates along a variable ordering, while this one
runs cluster tree elimination on a given tree decomposition and adds stochastic backtracking.

## References

* S. Hammer, W. Wang, S. Will and Y. Ponty, *Fixed-parameter tractable sampling for RNA design
  with multiple target structures*, BMC Bioinformatics 20 (2019), 209,
  https://doi.org/10.1186/s12859-019-2784-7.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.MultiTargetDesign

open Finset

/-! ### Sums over the assignments of a set of positions -/

section Extensions

variable {n : ℕ} {σ : Type*}

/- A function of assignments ignores `D` when it does not change if the values at `D` do. -/
private def Ignores {β : Type*} (g : (Fin n → σ) → β) (D : Finset (Fin n)) : Prop :=
  ∀ S₁ S₂, (∀ i, i ∉ D → S₁ i = S₂ i) → g S₁ = g S₂

private theorem Ignores.mono {β : Type*} {g : (Fin n → σ) → β} {D E : Finset (Fin n)}
    (h : Ignores g E) (hDE : D ⊆ E) : Ignores g D :=
  fun S₁ S₂ hS => h S₁ S₂ fun i hi => hS i fun hD => hi (hDE hD)

private theorem ignores_of_dependsOn {β : Type*} {g : (Fin n → σ) → β} {A D : Finset (Fin n)}
    (h : DependsOn g (A : Set (Fin n))) (hAD : Disjoint A D) : Ignores g D :=
  fun _ _ hS => h fun i hi => hS i fun hD => Finset.disjoint_left.mp hAD hi hD

variable [Fintype σ] [DecidableEq σ]

/-- **Extensions of an assignment.** The assignments `S'` of the positions `Fin n` that agree with
`S` at every position outside `D`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (partial sequences `PS(Y)`). -/
def ext (D : Finset (Fin n)) (S : Fin n → σ) : Finset (Fin n → σ) :=
  univ.filter fun S' => ∀ i, i ∉ D → S' i = S i

private theorem mem_ext {D : Finset (Fin n)} {S S' : Fin n → σ} :
    S' ∈ ext D S ↔ ∀ i, i ∉ D → S' i = S i := by
  simp [ext]

private theorem ext_empty (S : Fin n → σ) : ext ∅ S = {S} := by
  ext S'
  simp only [mem_ext, Finset.notMem_empty, not_false_eq_true, forall_const, mem_singleton]
  exact ⟨fun h => funext h, fun h => by simp [h]⟩

private theorem ext_univ (S : Fin n → σ) : ext univ S = univ := by
  ext S'
  simp [mem_ext]

variable {K : Type*} [CommSemiring K]

private theorem sum_ext_insert {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D)
    (S : Fin n → σ) (g : (Fin n → σ) → K) :
    ∑ S' ∈ ext (insert y D) S, g S' = ∑ a, ∑ S' ∈ ext D (Function.update S y a), g S' := by
  classical
  have hset : ext (insert y D) S = univ.biUnion fun a => ext D (Function.update S y a) := by
    ext S'
    simp only [mem_ext, Finset.mem_insert, not_or, mem_biUnion, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨S' y, fun i hi => ?_⟩
      by_cases hiy : i = y
      · subst hiy; simp
      · rw [Function.update_of_ne hiy]; exact h i ⟨hiy, hi⟩
    · rintro ⟨a, ha⟩ i ⟨hiy, hi⟩
      rw [ha i hi, Function.update_of_ne hiy]
  rw [hset, sum_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun S' ha hb => hab ?_
  have h1 := (mem_ext.mp ha) y hy
  have h2 := (mem_ext.mp hb) y hy
  simp only [Function.update_self] at h1 h2
  exact h1.symm.trans h2

private theorem sum_ext_update_of_ignores {D : Finset (Fin n)} {y : Fin n} (hy : y ∉ D)
    (S : Fin n → σ) (a : σ) {g : (Fin n → σ) → K} (hg : Ignores g {y}) :
    ∑ S' ∈ ext D (Function.update S y a), g S' = ∑ S' ∈ ext D S, g S' := by
  refine Finset.sum_nbij' (fun S' => Function.update S' y (S y))
    (fun S' => Function.update S' y a) ?_ ?_ ?_ ?_ ?_
  · intro S' hS'
    rw [mem_ext] at hS' ⊢
    intro i hi
    by_cases hiy : i = y
    · subst hiy; simp
    · rw [Function.update_of_ne hiy, hS' i hi, Function.update_of_ne hiy]
  · intro S' hS'
    rw [mem_ext] at hS' ⊢
    intro i hi
    by_cases hiy : i = y
    · subst hiy; simp
    · rw [Function.update_of_ne hiy, hS' i hi, Function.update_of_ne hiy]
  · intro S' hS'
    rw [mem_ext] at hS'
    have := hS' y hy
    simp only [Function.update_self] at this
    simp [← this]
  · intro S' hS'
    rw [mem_ext] at hS'
    have := hS' y hy
    simp [← this]
  · intro S' _
    exact (hg _ _ fun i hi => by
      rw [Finset.mem_singleton] at hi
      rw [Function.update_of_ne hi]).symm

private theorem sum_ext_union_mul {D₁ D₂ : Finset (Fin n)} (hD : Disjoint D₁ D₂)
    {g₁ g₂ : (Fin n → σ) → K} (h₁ : Ignores g₁ D₂) (h₂ : Ignores g₂ D₁) (S : Fin n → σ) :
    ∑ S' ∈ ext (D₁ ∪ D₂) S, g₁ S' * g₂ S' =
      (∑ S' ∈ ext D₁ S, g₁ S') * ∑ S' ∈ ext D₂ S, g₂ S' := by
  classical
  induction D₁ using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.empty_union, ext_empty, sum_singleton, mul_sum]
    refine sum_congr rfl fun S' hS' => ?_
    rw [h₁ S' S (mem_ext.mp hS')]
  | insert y D ihy ih =>
    have hyD₂ : y ∉ D₂ := Finset.disjoint_left.mp hD (mem_insert_self y D)
    have hD' : Disjoint D D₂ := Finset.disjoint_of_subset_left (subset_insert y D) hD
    have h₂' : Ignores g₂ D := h₂.mono (subset_insert y D)
    have hy : y ∉ D ∪ D₂ := by simp [ihy, hyD₂]
    rw [Finset.insert_union, sum_ext_insert hy, sum_ext_insert ihy, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [ih hD' h₂' (Function.update S y a),
      sum_ext_update_of_ignores hyD₂ S a (h₂.mono (by simp))]

private theorem sum_ext_biUnion_prod {ι : Type*} [DecidableEq ι] (C : Finset ι)
    (D : ι → Finset (Fin n)) (G : ι → (Fin n → σ) → K)
    (hdisj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (D c) (D c'))
    (hign : ∀ c ∈ C, Ignores (G c) ((C.erase c).biUnion D)) (S : Fin n → σ) :
    ∑ S' ∈ ext (C.biUnion D) S, ∏ c ∈ C, G c S' = ∏ c ∈ C, ∑ S' ∈ ext (D c) S, G c S' := by
  induction C using Finset.induction_on with
  | empty => simp [ext_empty]
  | insert c₀ C hc₀ ih =>
    rw [biUnion_insert]
    simp only [prod_insert hc₀]
    have hdisj' : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (D c) (D c') :=
      fun c hc c' hc' h => hdisj c (mem_insert_of_mem hc) c' (mem_insert_of_mem hc') h
    have hne : ∀ c ∈ C, c₀ ≠ c := fun c hc h => hc₀ (h ▸ hc)
    have hign' : ∀ c ∈ C, Ignores (G c) ((C.erase c).biUnion D) := fun c hc =>
      (hign c (mem_insert_of_mem hc)).mono
        (biUnion_subset_biUnion_of_subset_left _ (erase_subset_erase c (subset_insert c₀ C)))
    rw [sum_ext_union_mul, ih hdisj' hign']
    · rw [Finset.disjoint_biUnion_right]
      exact fun c hc => hdisj c₀ (mem_insert_self _ _) c (mem_insert_of_mem hc) (hne c hc)
    · have := hign c₀ (mem_insert_self _ _)
      rwa [erase_insert hc₀] at this
    · intro S₁ S₂ hS
      refine prod_congr rfl fun c hc => (hign c (mem_insert_of_mem hc)) S₁ S₂ fun i hi => hS i ?_
      intro hi0
      exact hi (mem_biUnion.mpr ⟨c₀, mem_erase.mpr ⟨hne c hc, mem_insert_self _ _⟩, hi0⟩)

end Extensions

/-! ### Cluster trees in elimination form -/

/-- **Cluster tree in elimination form.** A rooted tree whose nodes are the positions `Fin n` and a
root `r` (written `none`), each node `x` introducing the position `x`: its bag is
`χ(x) = {x} ∪ sep x`, where `sep x` is its separator with its parent. A rank increases from each
node to its parent, so following parents always reaches `r`; the children of `r` have empty
separators (the bag of `r` is empty); and the separator of a node lies in the bag of its parent.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (cluster trees and their assumed properties). -/
structure ClusterTree (n : ℕ) where
  /-- The parent of each node; `none` is the root `r`. -/
  parent : Fin n → Option (Fin n)
  /-- A rank that increases from each node to its parent. -/
  rank : Fin n → ℕ
  /-- The rank of a node is smaller than that of its parent. -/
  rank_lt : ∀ x p, parent x = some p → rank x < rank p
  /-- The separator of each node with its parent. -/
  sep : Fin n → Finset (Fin n)
  /-- The children of the root have empty separators: the bag of the root is empty. -/
  sep_eq_empty : ∀ x, parent x = none → sep x = ∅
  /-- The separator of a node lies in the bag of its parent. -/
  sep_subset : ∀ x p, parent x = some p → sep x ⊆ insert p (sep p)

namespace ClusterTree

variable {n : ℕ} (T : ClusterTree n)

/-- **Bag of a node.** The bag `χ(x) = {x} ∪ sep x` of node `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (bags `χ(v)` and separators). -/
def bag (x : Fin n) : Finset (Fin n) := insert x (T.sep x)

/-- **Bag of a node or of the root.** The bag of `some x` is `χ(x)`; the root `none` has the empty
bag.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (the root `r` with `χ(r) = ∅`). -/
def bagOf : Option (Fin n) → Finset (Fin n)
  | none => ∅
  | some x => T.bag x

/-- **Children of a node.** The nodes whose parent is `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (edges oriented towards the root). -/
def children (x : Fin n) : Finset (Fin n) := univ.filter fun c => T.parent c = some x

/-- **Children of the root.** The nodes whose parent is the root `r`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (edges oriented towards the root). -/
def roots : Finset (Fin n) := univ.filter fun c => T.parent c = none

/-- **Membership in the children.** `c` is a child of `x` exactly when `parent c = some x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem mem_children {x c : Fin n} : c ∈ T.children x ↔ T.parent c = some x := by
  simp [children]

/-- **Membership in the children of the root.** `c` is a child of the root exactly when
`parent c = none`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem mem_roots {c : Fin n} : c ∈ T.roots ↔ T.parent c = none := by
  simp [roots]

/-- Induction from the children of a node to the node. -/
private theorem induction_children {P : Fin n → Prop}
    (h : ∀ x, (∀ c, T.parent c = some x → P c) → P x) (x : Fin n) : P x := by
  induction hx : T.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih => exact h x fun c hc => ih _ (hx ▸ T.rank_lt c x hc) c rfl

/-- Induction from the parent of a node to the node. -/
private theorem induction_parent {P : Fin n → Prop}
    (h : ∀ x, (∀ p, T.parent x = some p → P p) → P x) (x : Fin n) : P x := by
  have hM : ∀ y, T.rank y ≤ univ.sup T.rank := fun y => le_sup (mem_univ y)
  induction hx : univ.sup T.rank - T.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    exact h x fun p hp => ih (univ.sup T.rank - T.rank p)
      (by have := T.rank_lt x p hp; have := hM p; omega) p rfl

/-- **Subtree of a node.** The nodes `y` whose path to the root passes through `x`, that is, `x` and
the subtrees of its children.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section H
(the subtree `T_r(u)`). -/
def subtree (x : Fin n) : Finset (Fin n) :=
  insert x ((T.children x).attach.biUnion fun c => subtree c.1)
termination_by T.rank x
decreasing_by exact T.rank_lt _ _ (T.mem_children.mp c.2)

private theorem subtree_eq (x : Fin n) :
    T.subtree x = insert x ((T.children x).biUnion T.subtree) := by
  rw [subtree, Finset.attach_biUnion (f := fun c => T.subtree c)]

private theorem mem_subtree {x y : Fin n} :
    y ∈ T.subtree x ↔ y = x ∨ ∃ c, T.parent c = some x ∧ y ∈ T.subtree c := by
  rw [subtree_eq]
  simp [mem_children]

private theorem self_mem_subtree (x : Fin n) : x ∈ T.subtree x :=
  T.mem_subtree.mpr (Or.inl rfl)

private theorem subtree_subset_of_parent {c x : Fin n} (h : T.parent c = some x) :
    T.subtree c ⊆ T.subtree x :=
  fun _ hy => T.mem_subtree.mpr (Or.inr ⟨c, h, hy⟩)

private theorem rank_le_of_mem_subtree {x y : Fin n} (h : y ∈ T.subtree x) :
    T.rank y ≤ T.rank x := by
  induction x using T.induction_children with
  | h x ih =>
    rcases T.mem_subtree.mp h with rfl | ⟨c, hc, hy⟩
    · exact le_rfl
    · exact (ih c hc hy).trans (T.rank_lt c x hc).le

private theorem exists_parent_mem_subtree {x y : Fin n} (h : y ∈ T.subtree x) (hyx : y ≠ x) :
    ∃ p, T.parent y = some p ∧ p ∈ T.subtree x := by
  induction x using T.induction_children with
  | h x ih =>
    rcases T.mem_subtree.mp h with rfl | ⟨c, hc, hy⟩
    · exact absurd rfl hyx
    · by_cases hyc : y = c
      · subst hyc; exact ⟨x, hc, T.self_mem_subtree x⟩
      · obtain ⟨p, hp, hpc⟩ := ih c hc hy hyc
        exact ⟨p, hp, T.subtree_subset_of_parent hc hpc⟩

private theorem mem_subtree_of_parent {x y p : Fin n} (hy : T.parent y = some p)
    (hp : p ∈ T.subtree x) : y ∈ T.subtree x := by
  induction x using T.induction_children with
  | h x ih =>
    rcases T.mem_subtree.mp hp with rfl | ⟨c, hc, hpc⟩
    · exact T.subtree_subset_of_parent hy (T.self_mem_subtree y)
    · exact T.subtree_subset_of_parent hc (ih c hc hpc)

private theorem subtree_nested {a b y : Fin n} (ha : y ∈ T.subtree a) (hb : y ∈ T.subtree b) :
    a ∈ T.subtree b ∨ b ∈ T.subtree a := by
  induction a using T.induction_children with
  | h a ih =>
    rcases T.mem_subtree.mp ha with rfl | ⟨c, hc, hyc⟩
    · exact Or.inl hb
    · rcases ih c hc hyc with h | h
      · by_cases hcb : c = b
        · subst hcb; exact Or.inr (T.subtree_subset_of_parent hc (T.self_mem_subtree c))
        · obtain ⟨p, hp, hpb⟩ := T.exists_parent_mem_subtree h hcb
          rw [hc] at hp
          cases hp
          exact Or.inl hpb
      · exact Or.inr (T.subtree_subset_of_parent hc h)

private theorem disjoint_subtree {c₁ c₂ : Fin n} (h : T.parent c₁ = T.parent c₂) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  refine Finset.disjoint_left.mpr fun y h₁ h₂ => ?_
  have key : ∀ {a b : Fin n}, T.parent a = T.parent b → a ≠ b → a ∈ T.subtree b → False := by
    intro a b hab hne' hab'
    obtain ⟨p, hp, hpb⟩ := T.exists_parent_mem_subtree hab' hne'
    have h1 := T.rank_le_of_mem_subtree hpb
    have h2 := T.rank_lt b p (hab ▸ hp)
    omega
  rcases T.subtree_nested h₁ h₂ with h' | h'
  · exact key h hne h'
  · exact key h.symm hne.symm h'

private theorem exists_root_mem_subtree (y : Fin n) : ∃ r ∈ T.roots, y ∈ T.subtree r := by
  induction y using T.induction_parent with
  | h y ih =>
    cases hy : T.parent y with
    | none => exact ⟨y, T.mem_roots.mpr hy, T.self_mem_subtree y⟩
    | some p =>
      obtain ⟨r, hr, hpr⟩ := ih p hy
      exact ⟨r, hr, T.mem_subtree_of_parent hy hpr⟩

/-- **Separators lie above their node.** Every position `y` of the separator of `x` is a proper
ancestor of `x`: its rank is larger and `x` lies in the subtree of `y`. So when the nodes are
visited by decreasing rank (preorder), the separator of `x` has been assigned before `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2 and its caption
(preorder processing). -/
theorem rank_lt_of_mem_sep {x y : Fin n} (hy : y ∈ T.sep x) :
    T.rank x < T.rank y ∧ x ∈ T.subtree y := by
  induction x using T.induction_parent with
  | h x ih =>
    cases hx : T.parent x with
    | none => simp [T.sep_eq_empty x hx] at hy
    | some p =>
      rcases Finset.mem_insert.mp (T.sep_subset x p hx hy) with rfl | hyp
      · exact ⟨T.rank_lt x _ hx, T.mem_subtree_of_parent hx (T.self_mem_subtree _)⟩
      · obtain ⟨h1, h2⟩ := ih p hx hyp
        exact ⟨(T.rank_lt x p hx).trans h1, T.mem_subtree_of_parent hx h2⟩

private theorem not_mem_sep (x : Fin n) : x ∉ T.sep x := fun h =>
  (lt_irrefl _ (T.rank_lt_of_mem_sep h).1)

/-- A position in a bag of the subtree of `x` but outside that subtree lies in `sep x`. -/
private theorem mem_sep_of_mem_bag {x d y : Fin n} (hd : d ∈ T.subtree x) (hy : y ∈ T.bag d)
    (hyx : y ∉ T.subtree x) : y ∈ T.sep x := by
  induction d using T.induction_parent with
  | h d ih =>
    by_cases hdx : d = x
    · subst hdx
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact absurd hd hyx
      · exact h
    · obtain ⟨p, hp, hpx⟩ := T.exists_parent_mem_subtree hd hdx
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact absurd hd hyx
      · exact ih p hp hpx (T.sep_subset d p hp h)

private theorem disjoint_bag_subtree_sibling {c c' d : Fin n} (hd : d ∈ T.subtree c)
    (hpar : T.parent c = T.parent c') (hne : c ≠ c') : Disjoint (T.bag d) (T.subtree c') := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  have hyc : y ∉ T.subtree c := fun h =>
    Finset.disjoint_left.mp (T.disjoint_subtree hpar hne) h hy'
  have hsep := T.mem_sep_of_mem_bag hd hy hyc
  cases hc : T.parent c with
  | none => simp [T.sep_eq_empty c hc] at hsep
  | some x =>
    have hc' : T.parent c' = some x := hpar ▸ hc
    have hrc' := T.rank_le_of_mem_subtree hy'
    have hx := T.rank_lt c' x hc'
    rcases Finset.mem_insert.mp (T.sep_subset c x hc hsep) with rfl | hyx
    · omega
    · have := (T.rank_lt_of_mem_sep hyx).1
      omega

private theorem disjoint_bag_subtree_child {x c : Fin n} (hc : T.parent c = some x) :
    Disjoint (T.bag x) (T.subtree c) := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  have h1 := T.rank_le_of_mem_subtree hy'
  have h2 := T.rank_lt c x hc
  rcases Finset.mem_insert.mp hy with rfl | hyx
  · omega
  · have := (T.rank_lt_of_mem_sep hyx).1
    omega

private theorem not_mem_biUnion_children (x : Fin n) :
    x ∉ (T.children x).biUnion T.subtree := by
  simp only [mem_biUnion, mem_children, not_exists, not_and]
  intro c hc h
  have := T.rank_le_of_mem_subtree h
  have := T.rank_lt c x hc
  omega

private theorem biUnion_roots_subtree : T.roots.biUnion T.subtree = univ := by
  refine Finset.eq_univ_of_forall fun y => ?_
  obtain ⟨r, hr, hy⟩ := T.exists_root_mem_subtree y
  exact mem_biUnion.mpr ⟨r, hr, hy⟩

end ClusterTree

/-! ### Cluster tree elimination and stochastic backtracking -/

section Elimination

variable {n : ℕ} {σ : Type*} [Fintype σ] {K : Type*} {ι : Type*} [Fintype ι]

/-- **Weight of the functions at a node.** For a finite family of functions `w i` of the assignments
and an assignment `home i` of each function to a node (or to the root `none`), the product of the
values at `S` of the functions assigned to `o`: the product over `φ(o)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (the functions `φ(v)`). -/
def localWeight [CommMonoid K] (w : ι → (Fin n → σ) → K) (home : ι → Option (Fin n))
    (o : Option (Fin n)) (S : Fin n → σ) : K :=
  ∏ i ∈ univ.filter (fun i => home i = o), w i S

/-- **Number of functions at a node.** The number `|φ(o)|` of functions assigned to `o`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
proof of Proposition 3 (`|φ(u)|`). -/
def homeCount (home : ι → Option (Fin n)) (o : Option (Fin n)) : ℕ :=
  (univ.filter fun i => home i = o).card

/-- **Gated weight of a node.** The product of the functions assigned to `x` at `S` when `S` is
admissible at `x` (`adm x S`), and `0` otherwise. The admissibility test restricts the computation
to the admissible assignments of each bag; `adm := fun _ _ => true` is the unrestricted algorithm.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section J
(restriction to cc-valid partial sequences). -/
def gatedWeight [CommSemiring K] (w : ι → (Fin n → σ) → K) (home : ι → Option (Fin n))
    (adm : Fin n → (Fin n → σ) → Bool) (x : Fin n) (S : Fin n → σ) : K :=
  if adm x S then localWeight w home (some x) S else 0

namespace ClusterTree

variable (T : ClusterTree n)

section Semiring

variable [CommSemiring K] (w : ι → (Fin n → σ) → K) (home : ι → Option (Fin n))
  (adm : Fin n → (Fin n → σ) → Bool)

/-- **Message of a node to its parent (Algorithm 1).** The message `m_{x → parent x}` at an
assignment `S` sums, over the admissible values `a` of the position `x` introduced at `x`, the
product of the functions assigned to `x` and of the messages of the children of `x`, all evaluated
at `S` with `x` set to `a`. Under the locality hypotheses of `message_dependsOn`, it depends only
on the values of `S` at `sep x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 1 and Additional file
1, Section H, Eq. (2). -/
def message (x : Fin n) (S : Fin n → σ) : K :=
  ∑ a ∈ univ.filter (fun a => adm x (Function.update S x a) = true),
    localWeight w home (some x) (Function.update S x a) *
      ∏ c ∈ (T.children x).attach, message c.1 (Function.update S x a)
termination_by T.rank x
decreasing_by exact T.rank_lt _ _ (T.mem_children.mp c.2)

/-- **Value at the root.** The product of the functions assigned to the root and of the messages of
the children of the root: the output of Algorithm 1.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (product of the messages sent to the root). -/
def rootValue (S : Fin n → σ) : K :=
  localWeight w home none S * ∏ c ∈ T.roots, T.message w home adm c S

private theorem message_eq (x : Fin n) (S : Fin n → σ) :
    T.message w home adm x S = ∑ a, gatedWeight w home adm x (Function.update S x a) *
      ∏ c ∈ T.children x, T.message w home adm c (Function.update S x a) := by
  rw [message, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.prod_attach (f := fun c => T.message w home adm c (Function.update S x a))]
  unfold gatedWeight
  split_ifs <;> simp

variable {w home adm}

omit [Fintype σ] in
private theorem gatedWeight_dependsOn (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (x : Fin n) :
    DependsOn (gatedWeight w home adm x) (T.bag x : Set (Fin n)) := by
  intro S₁ S₂ h
  unfold gatedWeight localWeight
  rw [hadm x h]
  congr 1
  refine prod_congr rfl fun i hi => hw i fun j hj => h j ?_
  rw [(mem_filter.mp hi).2] at hj
  exact hj

omit [Fintype σ] in
private theorem localWeight_none_const
    (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n))) (S₁ S₂ : Fin n → σ) :
    localWeight w home none S₁ = localWeight w home none S₂ := by
  refine prod_congr rfl fun i hi => hw i fun j hj => ?_
  rw [(mem_filter.mp hi).2] at hj
  simp [bagOf] at hj

/-- **Correctness of the messages.** When every function `w i` depends only on the bag of its node
and every test `adm x` only on the bag `χ(x)`, the message of `x` at `S` is the partition function
of the subtree of `x`: the sum, over the assignments `S'` that agree with `S` outside the subtree
(that is, over the values of the positions introduced in the subtree), of the product of the gated
weights of the nodes of the subtree.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section H,
Theorem 2. -/
theorem message_eq_sum [DecidableEq σ] (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (x : Fin n) (S : Fin n → σ) :
    T.message w home adm x S = ∑ S' ∈ ext (T.subtree x) S,
      ∏ d ∈ T.subtree x, gatedWeight w home adm d S' := by
  induction x using T.induction_children generalizing S with
  | h x ih =>
    rw [message_eq, T.subtree_eq x, sum_ext_insert (T.not_mem_biUnion_children x)]
    refine sum_congr rfl fun a _ => ?_
    set U := Function.update S x a
    have hdisj : ∀ c ∈ T.children x, ∀ c' ∈ T.children x, c ≠ c' →
        Disjoint (T.subtree c) (T.subtree c') := fun c hc c' hc' hne =>
      T.disjoint_subtree ((T.mem_children.mp hc).trans (T.mem_children.mp hc').symm) hne
    have hign : ∀ c ∈ T.children x, Ignores (fun S' => ∏ d ∈ T.subtree c,
        gatedWeight w home adm d S') (((T.children x).erase c).biUnion T.subtree) := by
      intro c hc S₁ S₂ hS
      refine prod_congr rfl fun d hd => T.gatedWeight_dependsOn hw hadm d fun j hj => hS j ?_
      simp only [mem_biUnion, mem_erase, not_exists, not_and]
      intro c' ⟨hc'c, hc'⟩ hjc'
      exact Finset.disjoint_left.mp (T.disjoint_bag_subtree_sibling hd
        ((T.mem_children.mp hc).trans (T.mem_children.mp hc').symm) (Ne.symm hc'c)) hj hjc'
    have hx : Ignores (gatedWeight w home adm x) ((T.children x).biUnion T.subtree) :=
      ignores_of_dependsOn (T.gatedWeight_dependsOn hw hadm x)
        ((Finset.disjoint_biUnion_right _ _ _).mpr fun c hc =>
          T.disjoint_bag_subtree_child (T.mem_children.mp hc))
    calc gatedWeight w home adm x U * ∏ c ∈ T.children x, T.message w home adm c U
        = gatedWeight w home adm x U * ∏ c ∈ T.children x, ∑ S' ∈ ext (T.subtree c) U,
            ∏ d ∈ T.subtree c, gatedWeight w home adm d S' := by
          rw [prod_congr rfl fun c hc => ih c (T.mem_children.mp hc) U]
      _ = gatedWeight w home adm x U * ∑ S' ∈ ext ((T.children x).biUnion T.subtree) U,
            ∏ c ∈ T.children x, ∏ d ∈ T.subtree c, gatedWeight w home adm d S' := by
          rw [sum_ext_biUnion_prod _ _ _ hdisj hign]
      _ = ∑ S' ∈ ext ((T.children x).biUnion T.subtree) U,
            ∏ d ∈ insert x ((T.children x).biUnion T.subtree),
              gatedWeight w home adm d S' := by
          rw [mul_sum]
          refine sum_congr rfl fun S' hS' => ?_
          rw [prod_insert (T.not_mem_biUnion_children x), prod_biUnion hdisj,
            hx S' U (mem_ext.mp hS')]

omit [Fintype σ] in
private theorem prod_gatedWeight (S : Fin n → σ) :
    localWeight w home none S * ∏ d, gatedWeight w home adm d S =
      if ∀ x, adm x S = true then ∏ i, w i S else 0 := by
  classical
  split_ifs with h
  · simp only [gatedWeight, h, ite_true]
    rw [← Fintype.prod_option (fun o => localWeight w home o S)]
    exact Finset.prod_fiberwise univ home fun i => w i S
  · push Not at h
    obtain ⟨x, hx⟩ := h
    rw [Finset.prod_eq_zero (mem_univ x) (by simp [gatedWeight, hx]), mul_zero]

/-- **The root value is the partition function.** Under the locality hypotheses of `message_eq_sum`,
the value at the root (at any `S₀`) is the sum over all assignments `S` admissible at every node of
the product of all the functions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" and Additional file 1, Sections H and J. -/
theorem rootValue_eq (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (S₀ : Fin n → σ) :
    T.rootValue w home adm S₀ = ∑ S, if ∀ x, adm x S = true then ∏ i, w i S else 0 := by
  classical
  have hdisj : ∀ c ∈ T.roots, ∀ c' ∈ T.roots, c ≠ c' →
      Disjoint (T.subtree c) (T.subtree c') := fun c hc c' hc' hne =>
    T.disjoint_subtree ((T.mem_roots.mp hc).trans (T.mem_roots.mp hc').symm) hne
  have hign : ∀ c ∈ T.roots, Ignores (fun S' => ∏ d ∈ T.subtree c,
      gatedWeight w home adm d S') ((T.roots.erase c).biUnion T.subtree) := by
    intro c hc S₁ S₂ hS
    refine prod_congr rfl fun d hd => T.gatedWeight_dependsOn hw hadm d fun j hj => hS j ?_
    simp only [mem_biUnion, mem_erase, not_exists, not_and]
    intro c' ⟨hc'c, hc'⟩ hjc'
    exact Finset.disjoint_left.mp (T.disjoint_bag_subtree_sibling hd
      ((T.mem_roots.mp hc).trans (T.mem_roots.mp hc').symm) (Ne.symm hc'c)) hj hjc'
  unfold rootValue
  rw [prod_congr rfl fun c _ => T.message_eq_sum hw hadm c S₀,
    ← sum_ext_biUnion_prod _ _ _ hdisj hign, T.biUnion_roots_subtree, ext_univ, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← prod_biUnion hdisj, T.biUnion_roots_subtree, T.localWeight_none_const hw S₀ S]
  exact prod_gatedWeight S

/-- **Messages depend only on the separator.** Under the locality hypotheses of `message_eq_sum`,
the message of `x` depends only on the values at `sep x`: Algorithm 1 tabulates it on the
assignments of the separator.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 1 (messages on
`PS(sep(u, v))`). -/
theorem message_dependsOn (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (x : Fin n) :
    DependsOn (T.message w home adm x) (T.sep x : Set (Fin n)) := by
  induction x using T.induction_children with
  | h x ih =>
    intro S₁ S₂ h
    rw [message_eq, message_eq]
    refine sum_congr rfl fun a _ => ?_
    have hU : ∀ j ∈ (T.bag x : Set (Fin n)),
        Function.update S₁ x a j = Function.update S₂ x a j := by
      intro j hj
      have hj' : j = x ∨ j ∈ T.sep x := by simpa [bag] using hj
      rcases hj' with rfl | hj'
      · simp
      · have hjx : j ≠ x := fun h' => T.not_mem_sep x (h' ▸ hj')
        rw [Function.update_of_ne hjx, Function.update_of_ne hjx]
        exact h j hj'
    rw [T.gatedWeight_dependsOn hw hadm x hU]
    congr 1
    refine prod_congr rfl fun c hc => ih c (T.mem_children.mp hc) fun j hj => hU j ?_
    have := T.sep_subset c x (T.mem_children.mp hc) hj
    simpa [bag] using this

end Semiring

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (w : ι → (Fin n → σ) → K) (home : ι → Option (Fin n)) (adm : Fin n → (Fin n → σ) → Bool)

/-- **Choice probability at a node (Algorithm 2).** Stochastic backtracking visits the nodes from
the root down (by decreasing rank, so the separator of `x` is already assigned, by
`rank_lt_of_mem_sep`) and draws the value of the position `x` with probability proportional to its
term in the message of `x`: the value `S x` is drawn with probability
`gatedWeight x S * ∏_{c child of x} m_c(S) / m_x(S)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2. -/
def choiceProb (x : Fin n) (S : Fin n → σ) : K :=
  gatedWeight w home adm x S * (∏ c ∈ T.children x, T.message w home adm c S) /
    T.message w home adm x S

/-- **Probability of a backtracking run.** The probability that stochastic backtracking (Algorithm
2) returns the assignment `S`: the product over the nodes of the probabilities of the successive
choices `S x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2. -/
def backtrackProb (S : Fin n → σ) : K := ∏ x, T.choiceProb w home adm x S

variable {w home adm}

omit [Fintype σ] in
private theorem gatedWeight_nonneg (hw0 : ∀ i S, 0 ≤ w i S) (x : Fin n) (S : Fin n → σ) :
    0 ≤ gatedWeight w home adm x S := by
  unfold gatedWeight localWeight
  split_ifs
  · exact prod_nonneg fun i _ => hw0 i S
  · exact le_rfl

private theorem message_nonneg (hw0 : ∀ i S, 0 ≤ w i S) (x : Fin n) (S : Fin n → σ) :
    0 ≤ T.message w home adm x S := by
  induction x using T.induction_children generalizing S with
  | h x ih =>
    rw [message_eq]
    exact sum_nonneg fun a _ => mul_nonneg (gatedWeight_nonneg hw0 x _)
      (prod_nonneg fun c hc => ih c (T.mem_children.mp hc) _)

/-- **Choice probabilities are probabilities.** For nonnegative functions, every choice probability
is nonnegative.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2. -/
theorem choiceProb_nonneg (hw0 : ∀ i S, 0 ≤ w i S) (x : Fin n) (S : Fin n → σ) :
    0 ≤ T.choiceProb w home adm x S :=
  div_nonneg (mul_nonneg (gatedWeight_nonneg hw0 x S)
    (prod_nonneg fun c _ => T.message_nonneg hw0 c S)) (T.message_nonneg hw0 x S)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Each backtracking step draws from a probability distribution.** Under the locality hypotheses
of `message_eq_sum`, at a node `x` with a nonzero message at `S`, the choice probabilities of the
values `a` of the position `x` sum to one.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2. -/
theorem sum_choiceProb (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (x : Fin n) (S : Fin n → σ)
    (hm : T.message w home adm x S ≠ 0) :
    ∑ a, T.choiceProb w home adm x (Function.update S x a) = 1 := by
  unfold choiceProb
  have hconst : ∀ a, T.message w home adm x (Function.update S x a) =
      T.message w home adm x S := fun a =>
    T.message_dependsOn hw hadm x fun j hj => by
      have hj' : j ∈ T.sep x := Finset.mem_coe.mp hj
      exact Function.update_of_ne (fun h : j = x => T.not_mem_sep x (h ▸ hj')) a S
  simp_rw [hconst, ← sum_div]
  rw [← T.message_eq w home adm x S]
  exact div_self hm

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The choice at a node depends only on its bag.** Under the locality hypotheses of
`message_eq_sum`, the choice probability at `x` depends only on the values at the bag `χ(x)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2 and its caption. -/
theorem choiceProb_dependsOn (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (x : Fin n) :
    DependsOn (T.choiceProb w home adm x) (T.bag x : Set (Fin n)) := by
  intro S₁ S₂ h
  have hsep : ∀ j ∈ (T.sep x : Set (Fin n)), S₁ j = S₂ j := fun j hj =>
    h j (by simp only [bag, coe_insert, Set.mem_insert_iff]; exact Or.inr hj)
  unfold choiceProb
  rw [T.gatedWeight_dependsOn hw hadm x h, T.message_dependsOn hw hadm x hsep]
  congr 2
  refine prod_congr rfl fun c hc => T.message_dependsOn hw hadm c fun j hj => h j ?_
  have := T.sep_subset c x (T.mem_children.mp hc) hj
  simpa [bag] using this

private theorem prod_subtree_le_message
    (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (hw0 : ∀ i S, 0 ≤ w i S)
    (x : Fin n) (S : Fin n → σ) :
    ∏ d ∈ T.subtree x, gatedWeight w home adm d S ≤ T.message w home adm x S := by
  classical
  rw [T.message_eq_sum hw hadm]
  exact single_le_sum (f := fun S' => ∏ d ∈ T.subtree x, gatedWeight w home adm d S')
    (fun S' _ => prod_nonneg fun d _ => gatedWeight_nonneg hw0 d S')
    (mem_ext.mpr fun _ _ => rfl)

/-- **Stochastic backtracking samples exactly.** For nonnegative functions that depend only on the
bags of their nodes, admissibility tests that depend only on the bags, and a nonzero value `Z` at
the root, the probability that stochastic backtracking returns `S` is the product of all the
functions at `S`, if `S` is admissible at every node, divided by `Z`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking", Algorithm 2. -/
theorem backtrackProb_eq (hw : ∀ i, DependsOn (w i) (T.bagOf (home i) : Set (Fin n)))
    (hadm : ∀ x, DependsOn (adm x) (T.bag x : Set (Fin n))) (hw0 : ∀ i S, 0 ≤ w i S)
    (S : Fin n → σ) (hZ : T.rootValue w home adm S ≠ 0) :
    T.backtrackProb w home adm S =
      (if ∀ x, adm x S = true then ∏ i, w i S else 0) / T.rootValue w home adm S := by
  classical
  have hsplit : ∏ c, T.message w home adm c S = (∏ c ∈ T.roots, T.message w home adm c S) *
      ∏ x, ∏ c ∈ T.children x, T.message w home adm c S := by
    rw [← Finset.prod_fiberwise univ T.parent fun c => T.message w home adm c S,
      Fintype.prod_option]
    rfl
  have hroot : T.rootValue w home adm S =
      localWeight w home none S * ∏ c ∈ T.roots, T.message w home adm c S := rfl
  unfold backtrackProb choiceProb
  rw [prod_div_distrib, prod_mul_distrib, hsplit,
    ← prod_gatedWeight (w := w) (home := home) (adm := adm) S, hroot]
  rw [hroot] at hZ
  obtain ⟨hL, hR⟩ := mul_ne_zero_iff.mp hZ
  by_cases hQ : ∏ x, ∏ c ∈ T.children x, T.message w home adm c S = 0
  · obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.mp hQ
    obtain ⟨c, hc, hmc⟩ := Finset.prod_eq_zero_iff.mp hx
    have hle := T.prod_subtree_le_message hw hadm hw0 c S
    rw [hmc] at hle
    have h0 : ∏ d ∈ T.subtree c, gatedWeight w home adm d S = 0 :=
      le_antisymm hle (prod_nonneg fun d _ => gatedWeight_nonneg hw0 d S)
    obtain ⟨d, -, hd⟩ := Finset.prod_eq_zero_iff.mp h0
    have hG : ∏ d, gatedWeight w home adm d S = 0 := Finset.prod_eq_zero (mem_univ d) hd
    simp [hG]
  · field_simp

end Field

/-! ### Cost model -/

section Cost

variable (T : ClusterTree n)

/-- **Table entries of a node.** The number of assignments of the bag `χ(x)` that pass the
admissibility test `adm x`: the entries Algorithm 1 computes at `x`, one for each admissible
assignment of the separator together with a value of `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Sections I
and J. -/
def entryCount [DecidableEq σ] (adm : Fin n → (Fin n → σ) → Bool) (x : Fin n) : ℕ :=
  ((univ.filter fun S : Fin n → σ => adm x S = true).image fun S (i : T.bag x) => S i).card

/-- **Cost of the precomputation (Algorithm 1).** Each table entry at a node `x` combines the
`|φ(x)|` functions assigned to `x` and the messages of the children of `x`, at one unit per function
combined; the root combines its functions and the messages of its children once. The cost is the
total number of functions combined. Additions, the admissibility tests and the bookkeeping are free.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
Proposition 3 and its proof. -/
def precomputationCost [DecidableEq σ] (home : ι → Option (Fin n))
    (adm : Fin n → (Fin n → σ) → Bool) : ℕ :=
  ∑ x, T.entryCount adm x * (homeCount home (some x) + (T.children x).card) +
    (homeCount home none + T.roots.card)

/-- **Cost of one sample (Algorithm 2).** At each node `x` stochastic backtracking evaluates the
term of each of the `|σ|` values of `x`, combining the functions assigned to `x` and the messages of
its children, at one unit per function combined.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
Proposition 3 and its proof. -/
def sampleCost (σ : Type*) [Fintype σ] (home : ι → Option (Fin n)) : ℕ :=
  ∑ x, Fintype.card σ * (homeCount home (some x) + (T.children x).card)

/-- **Table size.** A node has at most `|σ| ^ |χ(x)|` table entries.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
proof of Proposition 3. -/
theorem entryCount_le [DecidableEq σ] (adm : Fin n → (Fin n → σ) → Bool) (x : Fin n) :
    T.entryCount adm x ≤ Fintype.card σ ^ (T.bag x).card := by
  unfold entryCount
  refine (card_le_univ _).trans ?_
  simp

omit [Fintype σ] in
private theorem homeCount_none_add_sum (home : ι → Option (Fin n)) :
    homeCount home none + ∑ x, homeCount home (some x) = Fintype.card ι := by
  unfold homeCount
  rw [← Fintype.sum_option (fun o => (univ.filter fun i => home i = o).card),
    ← card_eq_sum_card_fiberwise (fun i _ => mem_univ (home i)), card_univ]

omit [Fintype σ] in
private theorem card_roots_add_sum_card_children :
    T.roots.card + ∑ x, (T.children x).card = n := by
  unfold roots children
  rw [← Fintype.sum_option (fun o => (univ.filter fun c => T.parent c = o).card),
    ← card_eq_sum_card_fiberwise (fun c _ => mem_univ (T.parent c)), card_univ,
    Fintype.card_fin]

/-- **Precomputation bound.** If every node has at most `E ≥ 1` table entries, the precomputation
costs at most `E (|F| + n)`, where `|F|` is the number of functions and `n + 1` the number of nodes
of the cluster tree.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
Proposition 3 and its proof. -/
theorem precomputationCost_le [DecidableEq σ] (home : ι → Option (Fin n))
    (adm : Fin n → (Fin n → σ) → Bool) {E : ℕ} (hE : ∀ x, T.entryCount adm x ≤ E)
    (h1 : 1 ≤ E) : T.precomputationCost home adm ≤ E * (Fintype.card ι + n) := by
  unfold precomputationCost
  calc ∑ x, T.entryCount adm x * (homeCount home (some x) + (T.children x).card) +
        (homeCount home none + T.roots.card)
      ≤ ∑ x, E * (homeCount home (some x) + (T.children x).card) +
          E * (homeCount home none + T.roots.card) :=
        add_le_add (sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hE x))
          (Nat.le_mul_of_pos_left _ h1)
    _ = E * ((homeCount home none + ∑ x, homeCount home (some x)) +
          (T.roots.card + ∑ x, (T.children x).card)) := by
        rw [← mul_sum, ← mul_add, sum_add_distrib]
        ring
    _ = E * (Fintype.card ι + n) := by
        rw [homeCount_none_add_sum, card_roots_add_sum_card_children]

/-- **Precomputation bound in the width.** For a nonempty alphabet, if every bag has at most `w + 1`
positions, the precomputation costs at most `(|F| + n) |σ| ^ (w + 1)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
Proposition 3. -/
theorem precomputationCost_le_of_card_bag [DecidableEq σ] [Nonempty σ]
    (home : ι → Option (Fin n)) (adm : Fin n → (Fin n → σ) → Bool) {w : ℕ}
    (hbag : ∀ x, (T.bag x).card ≤ w + 1) :
    T.precomputationCost home adm ≤ Fintype.card σ ^ (w + 1) * (Fintype.card ι + n) :=
  T.precomputationCost_le home adm
    (fun x => (T.entryCount_le adm x).trans (Nat.pow_le_pow_right Fintype.card_pos (hbag x)))
    (Nat.one_le_pow _ _ Fintype.card_pos)

/-- **Sampling bound.** One sample costs at most `|σ| (|F| + n)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section I,
Proposition 3 (with `D = 1`). -/
theorem sampleCost_le (home : ι → Option (Fin n)) :
    T.sampleCost σ home ≤ Fintype.card σ * (Fintype.card ι + n) := by
  unfold sampleCost
  rw [← mul_sum, sum_add_distrib]
  have h1 := homeCount_none_add_sum home
  have h2 := T.card_roots_add_sum_card_children
  exact Nat.mul_le_mul_left _ (by omega)

end Cost

end ClusterTree

end Elimination

/-! ### Tree decompositions of a hypergraph and their elimination form -/

/-- **Tree decomposition of a hypergraph.** A tree decomposition `(T, χ)` of a hypergraph on the
positions `Fin n` with hyperedges `H` consists of a finite forest `T`, given by its nodes `Fin m`
and parent pointers (`parent t = none` at a root; the nodes are numbered so that every parent comes
after its children), and a bag `χ(t) ⊆ Fin n` at every node, such that every position lies in some
bag, the nodes whose bags contain a position `x` form a subtree of `T` (stated with the parent
pointers: exactly one of them has no parent whose bag contains `x`), and every hyperedge lies in
some bag.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1. -/
structure TreeDecomposition (n : ℕ) (H : Set (Finset (Fin n))) where
  /-- The number of nodes of the forest. -/
  m : ℕ
  /-- The parent of each node; `none` at a root. -/
  parent : Fin m → Option (Fin m)
  /-- Every parent is numbered after its children. -/
  parent_gt : ∀ t p, parent t = some p → t < p
  /-- The bag of each node. -/
  bag : Fin m → Finset (Fin n)
  /-- Every position lies in some bag. -/
  cover : ∀ x, ∃ t, x ∈ bag t
  /-- The nodes whose bags contain `x` form a subtree: only one of them has no parent whose bag
  contains `x`. -/
  connected : ∀ x t t', x ∈ bag t → x ∈ bag t' → (∀ p, parent t = some p → x ∉ bag p) →
    (∀ p, parent t' = some p → x ∉ bag p) → t = t'
  /-- Every hyperedge lies in some bag. -/
  hyperedge : ∀ e ∈ H, ∃ t, e ⊆ bag t

namespace TreeDecomposition

variable {n : ℕ} {H : Set (Finset (Fin n))} (D : TreeDecomposition n H)

/-- **Width at most `w`.** Every bag has at most `w + 1` positions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1. -/
def HasWidthAtMost (w : ℕ) : Prop := ∀ t, (D.bag t).card ≤ w + 1

/-- **Width of a tree decomposition.** The largest bag size minus one, `max_t |χ(t)| − 1`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1. -/
def width : ℕ := (univ.sup fun t => (D.bag t).card) - 1

/-- **The width bounds every bag.** Every bag has at most `width + 1` positions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1. -/
theorem hasWidthAtMost_width : D.HasWidthAtMost D.width := fun t => by
  have := le_sup (f := fun t => (D.bag t).card) (mem_univ t)
  unfold width
  omega

/-- **Arity bounds the width from below.** Every hyperedge lies in a bag, so a decomposition of
width at most `w` exists only if every hyperedge has at most `w + 1` positions: contributions of
large arity, such as loop energies of a loop-based energy model, raise the width.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" (the arity of contributions bounds the treewidth from below). -/
theorem card_le_of_mem {w : ℕ} (hw : D.HasWidthAtMost w) {e : Finset (Fin n)} (he : e ∈ H) :
    e.card ≤ w + 1 := by
  obtain ⟨t, ht⟩ := D.hyperedge e he
  exact (card_le_card ht).trans (hw t)

/-- **Top node of a position.** The node of the subtree of bags containing `x` that is closest to
the root: the largest node whose bag contains `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, Definition 1 (property
2) and Additional file 1, Section G. -/
def topNode (x : Fin n) : Fin D.m :=
  (univ.filter fun t => x ∈ D.bag t).max' (by
    obtain ⟨t, ht⟩ := D.cover x
    exact ⟨t, by simp [ht]⟩)

private theorem mem_bag_topNode (x : Fin n) : x ∈ D.bag (D.topNode x) := by
  unfold topNode
  exact (mem_filter.mp (max'_mem (univ.filter fun t => x ∈ D.bag t) _)).2

private theorem le_topNode {x : Fin n} {t : Fin D.m} (h : x ∈ D.bag t) : t ≤ D.topNode x :=
  le_max' _ t (by simp [h])

private theorem topNode_isTop (x : Fin n) :
    ∀ p, D.parent (D.topNode x) = some p → x ∉ D.bag p := fun p hp hx =>
  absurd (D.le_topNode hx) (not_le.mpr (D.parent_gt _ p hp))

/-- `Above D t v`: the node `v` is `t` or an ancestor of `t`. -/
private inductive Above (D : TreeDecomposition n H) : Fin D.m → Fin D.m → Prop
  | refl (t : Fin D.m) : Above D t t
  | step {t p v : Fin D.m} : D.parent t = some p → Above D p v → Above D t v

private theorem Above.le {t v : Fin D.m} (h : D.Above t v) : t ≤ v := by
  induction h with
  | refl => exact le_rfl
  | step hp _ ih => exact (D.parent_gt _ _ hp).le.trans ih

/-- A position `x` in the bag of `t` has its top node above `t`, and every node between `t` and
the top node contains `x`. -/
private theorem chain (x : Fin n) (t : Fin D.m) (h : x ∈ D.bag t) :
    D.Above t (D.topNode x) ∧ ∀ v, D.Above t v → v ≤ D.topNode x → x ∈ D.bag v := by
  induction hk : D.m - t.val using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    by_cases htop : ∀ p, D.parent t = some p → x ∉ D.bag p
    · have ht : t = D.topNode x :=
        D.connected x t _ h (D.mem_bag_topNode x) htop (D.topNode_isTop x)
      subst ht
      refine ⟨Above.refl _, fun v hv hle => ?_⟩
      rw [le_antisymm hle hv.le]
      exact h
    · push Not at htop
      obtain ⟨p, hp, hxp⟩ := htop
      have hlt := D.parent_gt t p hp
      have hlt' : p.val > t.val := hlt
      obtain ⟨h1, h2⟩ := ih (D.m - p.val) (by omega) p hxp rfl
      refine ⟨Above.step hp h1, fun v hv hle => ?_⟩
      cases hv with
      | refl => exact h
      | step hp' hv' =>
        rw [hp] at hp'
        cases hp'
        exact h2 v hv' hle

/-- **Elimination rank.** Positions are ranked by their top nodes, ties broken by position:
`rank(x) = topNode(x) · n + x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (singleton differences). -/
def elimRank (x : Fin n) : ℕ := (D.topNode x).val * n + x.val

private theorem elimRank_mod (x : Fin n) : D.elimRank x % n = x.val := by
  unfold elimRank
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem elimRank_injective : Function.Injective D.elimRank := fun x y h =>
  Fin.ext (by rw [← D.elimRank_mod x, h, D.elimRank_mod])

private theorem topNode_le_of_elimRank_lt {x y : Fin n} (h : D.elimRank x < D.elimRank y) :
    D.topNode x ≤ D.topNode y := by
  by_contra hc
  have hc' : (D.topNode y).val + 1 ≤ (D.topNode x).val := not_le.mp hc
  have h1 : ((D.topNode y).val + 1) * n ≤ (D.topNode x).val * n := Nat.mul_le_mul_right _ hc'
  unfold elimRank at h
  rw [Nat.add_mul, one_mul] at h1
  have := y.isLt
  omega

/-- **Position of smallest elimination rank** in a nonempty set of positions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (singleton differences). -/
def argminRank (s : Finset (Fin n)) (h : s.Nonempty) : Fin n :=
  ⟨(s.image D.elimRank).min' (h.image _) % n, Nat.mod_lt _ (by
    obtain ⟨y, -⟩ := h
    exact y.pos)⟩

private theorem argminRank_spec (s : Finset (Fin n)) (h : s.Nonempty) :
    D.argminRank s h ∈ s ∧ ∀ z ∈ s, D.elimRank (D.argminRank s h) ≤ D.elimRank z := by
  obtain ⟨y, hy, hyr⟩ := mem_image.mp (min'_mem (s.image D.elimRank) (h.image _))
  have hxy : D.argminRank s h = y := Fin.ext (by
    simp only [argminRank]
    rw [← hyr, D.elimRank_mod])
  rw [hxy]
  refine ⟨hy, fun z hz => ?_⟩
  rw [hyr]
  exact min'_le _ _ (mem_image_of_mem _ hz)

/-- **Separator in elimination form.** The positions of the bag of the top node of `x` with a larger
elimination rank than `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (singleton differences). -/
def normSep (x : Fin n) : Finset (Fin n) :=
  (D.bag (D.topNode x)).filter fun y => D.elimRank x < D.elimRank y

/-- **Parent in elimination form.** The position of smallest elimination rank in the separator, or
the root when the separator is empty.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (singleton differences). -/
def normParent (x : Fin n) : Option (Fin n) :=
  if h : (D.normSep x).Nonempty then some (D.argminRank _ h) else none

/-- **Parent in elimination form is the next position.** The parent of `x` lies in its separator and
has the smallest elimination rank there.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem normParent_spec {x p : Fin n} (hp : D.normParent x = some p) :
    p ∈ D.normSep x ∧ ∀ z ∈ D.normSep x, D.elimRank p ≤ D.elimRank z := by
  unfold normParent at hp
  split_ifs at hp with h
  cases hp
  exact D.argminRank_spec _ h

/-- **Children of the root have empty separators** in the elimination form.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem normSep_eq_empty {x : Fin n} (hx : D.normParent x = none) : D.normSep x = ∅ := by
  unfold normParent at hx
  split_ifs at hx with h
  exact Finset.not_nonempty_iff_eq_empty.mp h

/-- **Separators are inherited from the parent** in the elimination form:
`normSep x ⊆ {p} ∪ normSep p` for the parent `p` of `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem normSep_subset {x p : Fin n} (hp : D.normParent x = some p) :
    D.normSep x ⊆ insert p (D.normSep p) := by
  intro z hz
  obtain ⟨hpmem, hmin⟩ := D.normParent_spec hp
  by_cases hzp : z = p
  · rw [hzp]; exact mem_insert_self _ _
  · have hlt : D.elimRank p < D.elimRank z :=
      lt_of_le_of_ne (hmin z hz) fun h => hzp (D.elimRank_injective h).symm
    have hpu := (mem_filter.mp hpmem).1
    have hzu := (mem_filter.mp hz).1
    have hz' := (D.chain z _ hzu).2 (D.topNode p) (D.chain p _ hpu).1
      (D.topNode_le_of_elimRank_lt hlt)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hz', hlt⟩)

/-- **Elimination form of a tree decomposition.** The cluster tree on the positions in which `x` has
separator `normSep x` and parent `normParent x`, ranked by `elimRank`. Its bags lie in bags of `D`
(`normalize_bag_subset`), so its width is at most that of `D` (`card_normalize_bag_le`), and every
hyperedge lies in one of its bags (`subset_bagOf_normHome`).

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (an equivalent cluster tree with singleton differences). -/
def normalize : ClusterTree n where
  parent := D.normParent
  rank := D.elimRank
  rank_lt _ _ hp := (mem_filter.mp (D.normParent_spec hp).1).2
  sep := D.normSep
  sep_eq_empty _ hx := D.normSep_eq_empty hx
  sep_subset _ _ hp := D.normSep_subset hp

/-- **Bags of the elimination form lie in bags of the decomposition.** The bag of `x` in the
elimination form lies in the bag of the top node of `x`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking". -/
theorem normalize_bag_subset (x : Fin n) : D.normalize.bag x ⊆ D.bag (D.topNode x) :=
  insert_subset (D.mem_bag_topNode x) fun _ hy => (mem_filter.mp hy).1

/-- **The elimination form keeps the width.** If `D` has width at most `w`, every bag of its
elimination form has at most `w + 1` positions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" ("equivalent (in term of treewidth)"). -/
theorem card_normalize_bag_le {w : ℕ} (hw : D.HasWidthAtMost w) (x : Fin n) :
    (D.normalize.bag x).card ≤ w + 1 :=
  (card_le_card (D.normalize_bag_subset x)).trans (hw _)

/-- **Node of a hyperedge.** The position of smallest elimination rank of a nonempty set, or the
root for the empty set.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (each function assigned to a node containing its dependencies) and
Additional file 1, Section G. -/
def normHome (e : Finset (Fin n)) : Option (Fin n) :=
  if h : e.Nonempty then some (D.argminRank e h) else none

/-- **Every hyperedge lies in a bag of the elimination form**: in the bag of its position of
smallest elimination rank.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" and Additional file 1, Section G. -/
theorem subset_bagOf_normHome {e : Finset (Fin n)} (he : e ∈ H) :
    e ⊆ D.normalize.bagOf (D.normHome e) := by
  unfold normHome
  split_ifs with h
  · obtain ⟨hx, hmin⟩ := D.argminRank_spec e h
    obtain ⟨t, ht⟩ := D.hyperedge e he
    intro y hy
    change y ∈ insert (D.argminRank e h) (D.normSep (D.argminRank e h))
    by_cases hyx : y = D.argminRank e h
    · rw [hyx]; exact mem_insert_self _ _
    · have hlt : D.elimRank (D.argminRank e h) < D.elimRank y :=
        lt_of_le_of_ne (hmin y hy) fun h' => hyx (D.elimRank_injective h').symm
      have hy' := (D.chain y t (ht hy)).2 _ (D.chain _ t (ht hx)).1
        (D.topNode_le_of_elimRank_lt hlt)
      exact mem_insert_of_mem (mem_filter.mpr ⟨hy', hlt⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact empty_subset _

end TreeDecomposition

/-! ### Multi-target RNA design -/

/-- **RNA nucleotides** `A`, `C`, `G`, `U`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods (the alphabet
`Σ = {A, C, G, U}`). -/
inductive Nucleotide where
  /-- Adenine. -/
  | A
  /-- Cytosine. -/
  | C
  /-- Guanine. -/
  | G
  /-- Uracil. -/
  | U
  deriving DecidableEq, Repr

namespace Nucleotide

instance : Fintype Nucleotide :=
  ⟨{A, C, G, U}, fun x => by cases x <;> simp⟩

instance : Inhabited Nucleotide := ⟨A⟩

private theorem card_eq : Fintype.card Nucleotide = 4 := rfl

/-- **Canonical base pair.** `{a, b}` is one of `{A, U}`, `{G, C}` and `{G, U}`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features" (the set `ℬ`). -/
def IsCanonical (a b : Nucleotide) : Prop :=
  (a = A ∧ b = U) ∨ (a = U ∧ b = A) ∨ (a = G ∧ b = C) ∨ (a = C ∧ b = G) ∨
    (a = G ∧ b = U) ∨ (a = U ∧ b = G)

instance : DecidableRel IsCanonical := fun a b => by
  unfold IsCanonical
  infer_instance

/-- **Purine.** `A` and `G` are purines, `C` and `U` pyrimidines.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1, Section J
(the classes `{A, G}` and `{C, U}`). -/
def IsPurine (a : Nucleotide) : Prop := a = A ∨ a = G

instance : DecidablePred IsPurine := fun a => by
  unfold IsPurine
  infer_instance

/-- **G or C.** The nucleotides counted by the GC content.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def IsGC (a : Nucleotide) : Prop := a = G ∨ a = C

instance : DecidablePred IsGC := fun a => by
  unfold IsGC
  infer_instance

/-- Every canonical pair joins a purine and a pyrimidine. -/
private theorem isPurine_iff_not_of_isCanonical {a b : Nucleotide} (h : IsCanonical a b) :
    IsPurine a ↔ ¬ IsPurine b := by
  revert h
  cases a <;> cases b <;> decide

end Nucleotide

open Nucleotide

variable {n k : ℕ}

/-- **Valid design.** For target structures `R₁, …, R_k`, each a set of base pairs of positions, a
sequence `S` is a valid design if every pair `(i, j)` of every `R_ℓ` is canonical.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def IsValidDesign (R : Fin k → Finset (Fin n × Fin n)) (S : Fin n → Nucleotide) : Prop :=
  ∀ ℓ, ∀ p ∈ R ℓ, IsCanonical (S p.1) (S p.2)

instance (R : Fin k → Finset (Fin n × Fin n)) : DecidablePred (IsValidDesign R) := fun S => by
  unfold IsValidDesign
  infer_instance

/-- **Contribution.** A real value at each sequence together with its dependencies `dep(f)`, a
set of positions; it is local (`Contribution.IsLocal`) when its value depends only on the
nucleotides at `dep(f)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
structure Contribution (n : ℕ) where
  /-- The dependencies `dep(f)`. -/
  dep : Finset (Fin n)
  /-- The value at a sequence. -/
  value : (Fin n → Nucleotide) → ℝ

/-- **Local contribution.** The value of the contribution depends only on the nucleotides at its
dependencies.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def Contribution.IsLocal (f : Contribution n) : Prop :=
  DependsOn f.value (f.dep : Set (Fin n))

/-- **Feature.** A finite family of contributions (local when `Feature.IsLocal` holds); its value
at `S` is the sum of their values.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
structure Feature (n : ℕ) where
  /-- The index type of the contributions. -/
  ι : Type
  /-- The contributions are finitely many. -/
  [fintype : Fintype ι]
  /-- The contributions. -/
  contribution : ι → Contribution n

attribute [instance] Feature.fintype

/-- **Value of a feature.** `F(S) = ∑_f f(S)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def Feature.value (F : Feature n) (S : Fin n → Nucleotide) : ℝ :=
  ∑ j, (F.contribution j).value S

/-- **Local feature.** All contributions of the feature are local.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def Feature.IsLocal (F : Feature n) : Prop := ∀ j, (F.contribution j).IsLocal

/-- **Boltzmann weight of a sequence.** For features `F₀, …, F_k` and weights `π₀, …, π_k`, the
weight `∏_ℓ π_ℓ ^ (-F_ℓ(S))`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Problem statement",
Eq. (1). -/
noncomputable def boltzmannWeight (F : Fin (k + 1) → Feature n) (π : Fin (k + 1) → ℝ)
    (S : Fin n → Nucleotide) : ℝ :=
  ∏ ℓ, π ℓ ^ (-(F ℓ).value S)

/-- **Partition function.** `Z_π = ∑_S ∏_ℓ π_ℓ ^ (-F_ℓ(S))`, the sum running over the valid designs
`S` for the structures `R`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Problem statement",
Eq. (2). -/
noncomputable def partitionFunction (R : Fin k → Finset (Fin n × Fin n))
    (F : Fin (k + 1) → Feature n) (π : Fin (k + 1) → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (IsValidDesign R), boltzmannWeight F π S

/-- **Target distribution.** `ℙ(S ∣ π) = ∏_ℓ π_ℓ ^ (-F_ℓ(S)) / Z_π` for valid designs `S`, and `0`
for other sequences.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Problem statement",
Eq. (1), and "Extension to multidimensional Boltzmann sampling". -/
noncomputable def designProb (R : Fin k → Finset (Fin n × Fin n)) (F : Fin (k + 1) → Feature n)
    (π : Fin (k + 1) → ℝ) (S : Fin n → Nucleotide) : ℝ :=
  if IsValidDesign R S then boltzmannWeight F π S / partitionFunction R F π else 0

/-- **Dependency hypergraph `G_F`.** The hypergraph on the positions whose hyperedges are the
dependencies `dep(f)` of the contributions of the features, together with the base pairs `{i, j}` of
the structures (the dependencies of the validity constraint, the feature that is `0` on canonical
pairs and `+∞` otherwise).

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Dependency
(hyper)graph, tree decomposition and treewidth". -/
def dependencyHypergraph (R : Fin k → Finset (Fin n × Fin n)) (F : Fin (k + 1) → Feature n) :
    Set (Finset (Fin n)) :=
  {e | (∃ ℓ, ∃ p ∈ R ℓ, e = {p.1, p.2}) ∨ ∃ ℓ j, e = ((F ℓ).contribution j).dep}

/-- **Functions of the design cluster tree.** One validity function per base pair of each structure
and one Boltzmann factor per contribution of each feature.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Fixed-parameter
tractable (FPT) algorithm" (the set `F` of contributions). -/
abbrev DesignFactor (R : Fin k → Finset (Fin n × Fin n)) (F : Fin (k + 1) → Feature n) :=
  (Σ ℓ : Fin k, R ℓ) ⊕ (Σ ℓ : Fin (k + 1), (F ℓ).ι)

variable {R : Fin k → Finset (Fin n × Fin n)} {F : Fin (k + 1) → Feature n}

/-- **Dependencies of a design function.** `{i, j}` for the validity function of a pair `(i, j)`,
and `dep(f)` for the Boltzmann factor of a contribution `f`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Fixed-parameter
tractable (FPT) algorithm". -/
def designDep : DesignFactor R F → Finset (Fin n)
  | .inl ⟨_, p⟩ => {p.1.1, p.1.2}
  | .inr ⟨ℓ, j⟩ => ((F ℓ).contribution j).dep

/-- **Value of a design function.** The validity function of a pair `(i, j)` is `1` if `(S_i, S_j)`
is canonical and `0` otherwise; the Boltzmann factor of a contribution `f` of `F_ℓ` is
`π_ℓ ^ (-f(S))`, that is `exp(-ln(π_ℓ) f(S))`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Fixed-parameter
tractable (FPT) algorithm" (contributions transformed by `ln(π)`). -/
noncomputable def designWeight (π : Fin (k + 1) → ℝ) :
    DesignFactor R F → (Fin n → Nucleotide) → ℝ
  | .inl ⟨_, p⟩, S => if IsCanonical (S p.1.1) (S p.1.2) then 1 else 0
  | .inr ⟨ℓ, j⟩, S => π ℓ ^ (-((F ℓ).contribution j).value S)

private theorem designDep_mem (i : DesignFactor R F) : designDep i ∈ dependencyHypergraph R F := by
  rcases i with ⟨ℓ, p⟩ | ⟨ℓ, j⟩
  · exact Or.inl ⟨ℓ, p.1, p.2, rfl⟩
  · exact Or.inr ⟨ℓ, j, rfl⟩

private theorem designWeight_dependsOn (hF : ∀ ℓ, (F ℓ).IsLocal) (π : Fin (k + 1) → ℝ)
    (i : DesignFactor R F) : DependsOn (designWeight π i) (designDep i : Set (Fin n)) := by
  rcases i with ⟨ℓ, p⟩ | ⟨ℓ, j⟩
  · intro S₁ S₂ h
    simp only [designWeight]
    rw [h p.1.1 (by simp [designDep]), h p.1.2 (by simp [designDep])]
  · intro S₁ S₂ h
    simp only [designWeight]
    rw [hF ℓ j h]

private theorem designWeight_nonneg {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ) (i : DesignFactor R F)
    (S : Fin n → Nucleotide) : 0 ≤ designWeight π i S := by
  rcases i with ⟨ℓ, p⟩ | ⟨ℓ, j⟩
  · simp only [designWeight]
    split_ifs <;> norm_num
  · exact (Real.rpow_pos_of_pos (hπ ℓ) _).le

private theorem boltzmannWeight_pos {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (S : Fin n → Nucleotide) : 0 < boltzmannWeight F π S :=
  prod_pos fun ℓ _ => Real.rpow_pos_of_pos (hπ ℓ) _

/-- The product of the design functions is the Boltzmann weight of valid designs and `0`
otherwise. -/
private theorem prod_designWeight {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (S : Fin n → Nucleotide) :
    ∏ i : DesignFactor R F, designWeight π i S =
      if IsValidDesign R S then boltzmannWeight F π S else 0 := by
  rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
  have hB : ∏ ℓ, ∏ j : (F ℓ).ι, designWeight (R := R) π (.inr ⟨ℓ, j⟩) S =
      boltzmannWeight F π S := by
    unfold boltzmannWeight Feature.value
    refine prod_congr rfl fun ℓ _ => ?_
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (hπ ℓ)]
    rfl
  rw [hB]
  split_ifs with hv
  · rw [Finset.prod_eq_one, one_mul]
    intro ℓ _
    refine Finset.prod_eq_one fun p _ => ?_
    simp [designWeight, hv ℓ p.1 p.2]
  · simp only [IsValidDesign, not_forall] at hv
    obtain ⟨ℓ, p, hp, hnc⟩ := hv
    rw [Finset.prod_eq_zero (mem_univ ℓ), zero_mul]
    exact Finset.prod_eq_zero (i := ⟨p, hp⟩) (mem_univ _) (by simp [designWeight, hnc])

private theorem partitionFunction_pos {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) : 0 < partitionFunction R F π := by
  obtain ⟨S, hS⟩ := hS
  exact sum_pos (fun S _ => boltzmannWeight_pos hπ S) ⟨S, by simp [hS]⟩

/-- **The design probabilities sum to one** for positive weights when some valid design exists.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Problem statement",
Eq. (1). -/
theorem sum_designProb {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) : ∑ S, designProb R F π S = 1 := by
  have hZ := partitionFunction_pos (F := F) hπ hS
  unfold designProb
  rw [← sum_filter, ← sum_div]
  exact div_self hZ.ne'

/-- **The design cluster tree.** The elimination form of a tree decomposition of `G_F`, with each
design function assigned to the bag of its dependencies of smallest elimination rank.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function
and stochastic backtracking" (the assignment `φ`). -/
def designHome (D : TreeDecomposition n (dependencyHypergraph R F)) (i : DesignFactor R F) :
    Option (Fin n) :=
  D.normHome (designDep i)

private theorem designWeight_dependsOn_bag (hF : ∀ ℓ, (F ℓ).IsLocal)
    (D : TreeDecomposition n (dependencyHypergraph R F)) (π : Fin (k + 1) → ℝ)
    (i : DesignFactor R F) :
    DependsOn (designWeight π i) (D.normalize.bagOf (designHome D i) : Set (Fin n)) :=
  (designWeight_dependsOn hF π i).mono (by
    exact_mod_cast D.subset_bagOf_normHome (designDep_mem i))

/-- **Cluster tree elimination computes `Z_π`.** For local features and positive weights, given a
tree decomposition `D` of the dependency hypergraph `G_F`, Algorithm 1 on the elimination form of
`D` (`TreeDecomposition.normalize`) returns the partition function `Z_π` over the valid designs.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 1 and Additional file
1, Section H, Theorem 2. -/
theorem rootValue_design (hF : ∀ ℓ, (F ℓ).IsLocal) {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (D : TreeDecomposition n (dependencyHypergraph R F)) (S₀ : Fin n → Nucleotide) :
    D.normalize.rootValue (designWeight π) (designHome D) (fun _ _ => true) S₀ =
      partitionFunction R F π := by
  rw [ClusterTree.rootValue_eq _ (designWeight_dependsOn_bag hF D π)
    (fun _ => dependsOn_const _ |>.mono (Set.empty_subset _))]
  simp only [implies_true, ite_true]
  rw [partitionFunction, sum_filter]
  exact sum_congr rfl fun S _ => prod_designWeight hπ S

/-- **Stochastic backtracking samples exactly from `ℙ(· ∣ π)`.** For local features, positive
weights and structures with at least one valid design, given a tree decomposition `D` of `G_F`,
stochastic backtracking on the elimination form of `D` returns each sequence `S` with probability
`ℙ(S ∣ π)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Algorithm 2. -/
theorem backtrackProb_design (hF : ∀ ℓ, (F ℓ).IsLocal) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) (hS : ∃ S, IsValidDesign R S)
    (D : TreeDecomposition n (dependencyHypergraph R F)) (S : Fin n → Nucleotide) :
    D.normalize.backtrackProb (designWeight π) (designHome D) (fun _ _ => true) S =
      designProb R F π S := by
  have hZ := rootValue_design hF hπ D S
  rw [ClusterTree.backtrackProb_eq _ (designWeight_dependsOn_bag hF D π)
    (fun _ => dependsOn_const _ |>.mono (Set.empty_subset _))
    (designWeight_nonneg hπ) S (by rw [hZ]; exact (partitionFunction_pos hπ hS).ne'), hZ]
  simp only [implies_true, ite_true, prod_designWeight hπ S, designProb]
  split_ifs <;> simp

/-- **Number of design functions.** `∑_ℓ |R_ℓ| + ∑_ℓ |F_ℓ|`: one validity function per base pair and
one Boltzmann factor per contribution.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Complexity
considerations". -/
theorem card_designFactor :
    Fintype.card (DesignFactor R F) = ∑ ℓ, (R ℓ).card + ∑ ℓ, Fintype.card (F ℓ).ι := by
  simp [Fintype.card_sum, Fintype.card_sigma]

/-- **Complexity of sampling.** Given a tree decomposition `D` of `G_F` of width at most `w`, the
precomputation (Algorithm 1) on its elimination form costs at most `4 ^ (w + 1) (|F| + n)` and each
sample (Algorithm 2) at most `4 (|F| + n)`, where `|F|` is the number of design functions
(`card_designFactor`) and the cluster tree has `n + 1` nodes.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 and Additional file
1, Section I, Proposition 3. -/
theorem cost_design (D : TreeDecomposition n (dependencyHypergraph R F)) {w : ℕ}
    (hw : D.HasWidthAtMost w) :
    D.normalize.precomputationCost (σ := Nucleotide) (designHome D) (fun _ _ => true) ≤
        4 ^ (w + 1) * (Fintype.card (DesignFactor R F) + n) ∧
      D.normalize.sampleCost Nucleotide (designHome D) ≤
        4 * (Fintype.card (DesignFactor R F) + n) := by
  constructor
  · have := D.normalize.precomputationCost_le_of_card_bag (σ := Nucleotide) (designHome D)
      (fun _ _ => true) (D.card_normalize_bag_le hw)
    rwa [Nucleotide.card_eq] at this
  · have := D.normalize.sampleCost_le (σ := Nucleotide) (designHome D)
    rwa [Nucleotide.card_eq] at this

/-! ### The stacking energy model -/

/-- **Stacks of a structure.** The pairs `((i, j), (i + 1, j - 1))` of base pairs of `P`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" ("Exact energy models"). -/
def stackPairs (P : Finset (Fin n × Fin n)) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (P ×ˢ P).filter fun pq => pq.2.1.val = pq.1.1.val + 1 ∧ pq.2.2.val + 1 = pq.1.2.val

/-- **GC content.** The feature `F₀` with one contribution per position `i`, of dependencies `{i}`
and value `1` if `S_i` is `G` or `C` and `0` otherwise; its value is the number of `G` and `C` in
`S` (`gcFeature_value`).

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
def gcFeature : Feature n where
  ι := Fin n
  contribution i := ⟨{i}, fun S => if IsGC (S i) then 1 else 0⟩

/-- **Stacking energy of a structure.** The feature with one contribution per stack
`((i, j), (i + 1, j - 1))` of `P`, of dependencies `{i, i + 1, j - 1, j}` and value
`ΔG(S_i, S_j, S_{i+1}, S_{j-1})`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" ("Exact energy models"). -/
def stackFeature (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (P : Finset (Fin n × Fin n)) : Feature n where
  ι := stackPairs P
  contribution s := ⟨{s.1.1.1, s.1.2.1, s.1.2.2, s.1.1.2},
    fun S => ΔG (S s.1.1.1) (S s.1.1.2) (S s.1.2.1) (S s.1.2.2)⟩

/-- **The stacking model.** The features `F₀ = ` GC content and `F_ℓ = ` stacking energy of `R_ℓ`
for `ℓ = 1, …, k`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Fixed-parameter
tractable (FPT) algorithm" (the set `F` for the stacking model). -/
def stackingModel (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (R : Fin k → Finset (Fin n × Fin n)) : Fin (k + 1) → Feature n :=
  Fin.cases (motive := fun _ => Feature n) gcFeature fun ℓ => stackFeature ΔG (R ℓ)

/-- **The GC feature counts G and C.** Its value at `S` is the number of positions carrying `G` or
`C`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Expressing
GC%-content, sequence validity and energies as features". -/
theorem gcFeature_value (S : Fin n → Nucleotide) :
    (gcFeature : Feature n).value S = ((univ.filter fun i => IsGC (S i)).card : ℝ) := by
  simp only [Feature.value, gcFeature]
  rw [sum_boole]
  rfl

/-- **Value of the stacking energy.** The stacking energy of `P` at `S` is the sum of
`ΔG(S_i, S_j, S_{i+1}, S_{j-1})` over the stacks `((i, j), (i + 1, j - 1))` of `P`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" ("Exact energy models"). -/
theorem stackFeature_value (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (P : Finset (Fin n × Fin n)) (S : Fin n → Nucleotide) :
    (stackFeature ΔG P).value S =
      ∑ s ∈ stackPairs P, ΔG (S s.1.1) (S s.1.2) (S s.2.1) (S s.2.2) := by
  simp only [Feature.value, stackFeature]
  exact Finset.sum_coe_sort (stackPairs P) fun s => ΔG (S s.1.1) (S s.1.2) (S s.2.1) (S s.2.2)

private theorem stackingModel_zero (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (R : Fin k → Finset (Fin n × Fin n)) : stackingModel ΔG R 0 = gcFeature := rfl

private theorem stackingModel_succ (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (R : Fin k → Finset (Fin n × Fin n)) (ℓ : Fin k) :
    stackingModel ΔG R ℓ.succ = stackFeature ΔG (R ℓ) := rfl

private theorem gcFeature_isLocal : (gcFeature : Feature n).IsLocal := by
  intro i S₁ S₂ h
  change (if IsGC (S₁ i) then (1 : ℝ) else 0) = if IsGC (S₂ i) then 1 else 0
  rw [h i (Finset.mem_coe.mpr (Finset.mem_singleton_self _))]

private theorem stackFeature_isLocal (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (P : Finset (Fin n × Fin n)) : (stackFeature ΔG P).IsLocal := by
  intro s S₁ S₂ h
  change ΔG (S₁ s.1.1.1) (S₁ s.1.1.2) (S₁ s.1.2.1) (S₁ s.1.2.2) =
    ΔG (S₂ s.1.1.1) (S₂ s.1.1.2) (S₂ s.1.2.1) (S₂ s.1.2.2)
  have hd : ((stackFeature ΔG P).contribution s).dep = {s.1.1.1, s.1.2.1, s.1.2.2, s.1.1.2} :=
    rfl
  rw [h s.1.1.1 (by rw [hd]; simp), h s.1.1.2 (by rw [hd]; simp), h s.1.2.1 (by rw [hd]; simp),
    h s.1.2.2 (by rw [hd]; simp)]

/-- **The stacking model is local.** Every contribution of every feature of the stacking model
depends only on the nucleotides at its dependencies.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Fixed-parameter
tractable (FPT) algorithm". -/
theorem stackingModel_isLocal (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (R : Fin k → Finset (Fin n × Fin n)) (ℓ : Fin (k + 1)) :
    (stackingModel ΔG R ℓ).IsLocal := by
  refine Fin.cases ?_ (fun ℓ => ?_) ℓ
  · rw [stackingModel_zero]; exact gcFeature_isLocal
  · rw [stackingModel_succ]; exact stackFeature_isLocal ΔG (R ℓ)

private theorem card_stackPairs_le (P : Finset (Fin n × Fin n)) : (stackPairs P).card ≤ P.card := by
  refine card_le_card_of_injOn Prod.fst (fun pq hpq => ?_) ?_
  · exact (mem_product.mp (mem_filter.mp hpq).1).1
  · intro a ha b hb hab
    obtain ⟨-, ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨-, hb1, hb2⟩ := mem_filter.mp hb
    have h1 : a.2.1 = b.2.1 := Fin.ext (by rw [ha1, hb1, hab])
    have h12 : a.1.2.val = b.1.2.val := by rw [hab]
    have h2 : a.2.2 = b.2.2 := Fin.ext (by omega)
    exact Prod.ext hab (Prod.ext h1 h2)

private theorem card_le_of_fst_injOn {P : Finset (Fin n × Fin n)}
    (hP : ∀ p ∈ P, ∀ q ∈ P, p.1 = q.1 → p = q) : P.card ≤ n := by
  have := card_le_card_of_injOn Prod.fst (fun p _ => mem_univ p.1)
    fun p hp q hq h => hP p hp q hq h
  simpa using this

/-- **Number of design functions in the stacking model.** When distinct base pairs of each structure
have distinct left ends (as in a secondary structure), the stacking model has at most `(2k + 1) n`
design functions: `|R_ℓ| ≤ n` validity functions and at most `|R_ℓ|` stacks per structure, and `n`
GC contributions.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Complexity
considerations". -/
theorem card_designFactor_stackingModel
    (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (hR : ∀ ℓ, ∀ p ∈ R ℓ, ∀ q ∈ R ℓ, p.1 = q.1 → p = q) :
    Fintype.card (DesignFactor R (stackingModel ΔG R)) ≤ (2 * k + 1) * n := by
  rw [card_designFactor, Fin.sum_univ_succ]
  have hstack : ∀ ℓ : Fin k, Fintype.card (stackingModel ΔG R ℓ.succ).ι ≤ n := fun ℓ => by
    change Fintype.card (stackPairs (R ℓ)) ≤ n
    rw [Fintype.card_coe]
    exact (card_stackPairs_le _).trans (card_le_of_fst_injOn (hR ℓ))
  have h1 : ∑ ℓ, (R ℓ).card ≤ k * n := by
    simpa using sum_le_sum fun ℓ (_ : ℓ ∈ univ) => card_le_of_fst_injOn (hR ℓ)
  have h2 : ∑ ℓ : Fin k, Fintype.card (stackingModel ΔG R ℓ.succ).ι ≤ k * n := by
    simpa using sum_le_sum fun ℓ (_ : ℓ ∈ univ) => hstack ℓ
  have h0 : Fintype.card (stackingModel ΔG R 0).ι = n := by
    change Fintype.card (Fin n) = n
    exact Fintype.card_fin n
  rw [h0]
  nlinarith

/-- **Complexity of multi-target sampling in the stacking model.** In the stacking model for `k ≥ 1`
structures on `n` positions whose distinct base pairs have distinct left ends, given a tree
decomposition of the dependency hypergraph `G_F` of width at most `w`, the precomputation and `t`
samples cost at most `4 n k 4 ^ (w + 1) + 16 t n k`, that is `O(n k 4 ^ (w + 1) + t n k)`: sampling
is fixed-parameter tractable in the width. The partition function and the exactness of the samples
are `rootValue_design` and `backtrackProb_design`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 and Methods,
"Complexity considerations". -/
theorem sampling_cost_stackingModel
    (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (hR : ∀ ℓ, ∀ p ∈ R ℓ, ∀ q ∈ R ℓ, p.1 = q.1 → p = q) (hk : 1 ≤ k)
    (D : TreeDecomposition n (dependencyHypergraph R (stackingModel ΔG R))) {w : ℕ}
    (hw : D.HasWidthAtMost w) (t : ℕ) :
    D.normalize.precomputationCost (σ := Nucleotide) (designHome D) (fun _ _ => true) +
        t * D.normalize.sampleCost Nucleotide (designHome D) ≤
      4 * n * k * 4 ^ (w + 1) + 16 * t * n * k := by
  obtain ⟨h1, h2⟩ := cost_design D hw
  have hN := card_designFactor_stackingModel ΔG hR
  have hNk : Fintype.card (DesignFactor R (stackingModel ΔG R)) + n ≤ 4 * n * k := by
    nlinarith
  have hp : 4 ^ (w + 1) * (Fintype.card (DesignFactor R (stackingModel ΔG R)) + n) ≤
      4 * n * k * 4 ^ (w + 1) := by
    rw [mul_comm (4 * n * k)]
    exact Nat.mul_le_mul_left _ hNk
  have hs : t * (4 * (Fintype.card (DesignFactor R (stackingModel ΔG R)) + n)) ≤
      16 * t * n * k := by
    have := Nat.mul_le_mul_left (4 * t) hNk
    nlinarith
  calc _ ≤ 4 ^ (w + 1) * (Fintype.card (DesignFactor R (stackingModel ΔG R)) + n) +
        t * (4 * (Fintype.card (DesignFactor R (stackingModel ΔG R)) + n)) :=
        add_le_add h1 (Nat.mul_le_mul_left t h2)
    _ ≤ _ := add_le_add hp hs

/-! ### Restricting the precomputation to compatible assignments -/

/-- **Purine parity of a position.** Whether `S_y` is a purine, exclusive-or the side `side y` of
`y` in a 2-colouring of the base-pair dependency graph.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
def purineParity (side : Fin n → Bool) (S : Fin n → Nucleotide) (y : Fin n) : Bool :=
  xor (decide (IsPurine (S y))) (side y)

/-- **cc-valid assignment.** For a labelling `comp` of the positions by connected components of the
base-pair dependency graph and a 2-colouring `side`, an assignment is cc-valid on `X` if in each
component the positions of `X` carry purines exactly on one side of the colouring: the purine parity
is constant on the positions of `X` with the same label.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
def IsCCValidOn (side : Fin n → Bool) (comp : Fin n → Fin n) (X : Finset (Fin n))
    (S : Fin n → Nucleotide) : Prop :=
  ∀ y ∈ X, ∀ z ∈ X, comp y = comp z → purineParity side S y = purineParity side S z

instance (side : Fin n → Bool) (comp : Fin n → Fin n) (X : Finset (Fin n)) :
    DecidablePred (IsCCValidOn side comp X) := fun S => by
  unfold IsCCValidOn
  infer_instance

/-- **cc-validity test of a bag.**

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
def ccAdm (T : ClusterTree n) (side : Fin n → Bool) (comp : Fin n → Fin n) (x : Fin n)
    (S : Fin n → Nucleotide) : Bool :=
  decide (IsCCValidOn side comp (T.bag x) S)

/-- **Base-pair adjacency.** `y` and `z` are paired in some structure.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Dependency
(hyper)graph, tree decomposition and treewidth" (the base pair dependency graph `G_R`). -/
def PairRel (R : Fin k → Finset (Fin n × Fin n)) (y z : Fin n) : Prop :=
  ∃ ℓ, (y, z) ∈ R ℓ ∨ (z, y) ∈ R ℓ

instance (R : Fin k → Finset (Fin n × Fin n)) : DecidableRel (PairRel R) := fun y z => by
  unfold PairRel
  infer_instance

private theorem purineParity_eq_of_pair {side : Fin n → Bool} {S : Fin n → Nucleotide}
    {y z : Fin n} (hc : IsCanonical (S y) (S z)) (hs : side y ≠ side z) :
    purineParity side S y = purineParity side S z := by
  have h1 := isPurine_iff_not_of_isCanonical hc
  have hp : decide (IsPurine (S y)) = !decide (IsPurine (S z)) := by
    by_cases hz : IsPurine (S z) <;> simp [hz, h1]
  have hs' : side y = !side z := by
    cases hy : side y <;> cases hz : side z <;> simp_all
  unfold purineParity
  rw [hp, hs']
  cases decide (IsPurine (S z)) <;> cases side z <;> rfl

private theorem purineParity_eq_of_reflTransGen {side : Fin n → Bool}
    (hside : ∀ ℓ, ∀ p ∈ R ℓ, side p.1 ≠ side p.2) {S : Fin n → Nucleotide}
    (hS : IsValidDesign R S) {y z : Fin n} (h : Relation.ReflTransGen (PairRel R) y z) :
    purineParity side S y = purineParity side S z := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨ℓ, h | h⟩ := hbc
    · exact purineParity_eq_of_pair (hS ℓ _ h) (hside ℓ _ h)
    · exact (purineParity_eq_of_pair (hS ℓ _ h) (hside ℓ _ h)).symm

/-- **Valid designs are cc-valid.** If `side` properly 2-colours the base pairs and positions with
the same label `comp` are joined by a path of base pairs, every valid design is cc-valid on every
set of positions: canonical pairs join a purine and a pyrimidine.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
theorem isCCValidOn_of_isValidDesign {side : Fin n → Bool} {comp : Fin n → Fin n}
    (hside : ∀ ℓ, ∀ p ∈ R ℓ, side p.1 ≠ side p.2)
    (hcomp : ∀ y z, comp y = comp z → Relation.ReflTransGen (PairRel R) y z)
    {S : Fin n → Nucleotide} (hS : IsValidDesign R S) (X : Finset (Fin n)) :
    IsCCValidOn side comp X S := fun y _ z _ hyz =>
  purineParity_eq_of_reflTransGen hside hS (hcomp y z hyz)

private theorem ccAdm_dependsOn (T : ClusterTree n) (side : Fin n → Bool) (comp : Fin n → Fin n)
    (x : Fin n) : DependsOn (ccAdm T side comp x) (T.bag x : Set (Fin n)) := by
  intro S₁ S₂ h
  unfold ccAdm IsCCValidOn purineParity
  have : ∀ y ∈ T.bag x, S₁ y = S₂ y := fun y hy => h y hy
  congr 1
  apply propext
  constructor
  · intro H y hy z hz hc
    rw [← this y hy, ← this z hz]
    exact H y hy z hz hc
  · intro H y hy z hz hc
    rw [this y hy, this z hz]
    exact H y hy z hz hc

private theorem nucleotide_eq_of_decide {a b : Nucleotide}
    (h1 : decide (IsPurine a) = decide (IsPurine b))
    (h2 : decide (a = G ∨ a = U) = decide (b = G ∨ b = U)) : a = b := by
  revert h1 h2
  cases a <;> cases b <;> decide

/-- **Compatible table entries.** A bag whose positions carry `c` component labels has at most
`2 ^ c · 2 ^ |χ(x)|` cc-valid assignments: one purine side per component, and one of two nucleotides
per position.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
theorem entryCount_ccAdm_le (T : ClusterTree n) (side : Fin n → Bool) (comp : Fin n → Fin n)
    (x : Fin n) :
    T.entryCount (ccAdm T side comp) x ≤
      2 ^ ((T.bag x).image comp).card * 2 ^ (T.bag x).card := by
  classical
  set X := T.bag x
  let rep : {κ // κ ∈ X.image comp} → {y // y ∈ X} := fun κ =>
    ⟨(mem_image.mp κ.2).choose, (mem_image.mp κ.2).choose_spec.1⟩
  have hrep : ∀ κ, comp (rep κ).1 = κ.1 := fun κ => (mem_image.mp κ.2).choose_spec.2
  let Φ : ({y // y ∈ X} → Nucleotide) →
      ({κ // κ ∈ X.image comp} → Bool) × ({y // y ∈ X} → Bool) := fun s =>
    (fun κ => xor (decide (IsPurine (s (rep κ)))) (side (rep κ).1),
      fun y => decide (s y = G ∨ s y = U))
  unfold ClusterTree.entryCount
  refine (card_le_card_of_injOn Φ (fun _ _ => mem_univ _) ?_).trans ?_
  · intro s₁ hs₁ s₂ hs₂ hΦ
    obtain ⟨S₁, hS₁, rfl⟩ := mem_image.mp hs₁
    obtain ⟨S₂, hS₂, rfl⟩ := mem_image.mp hs₂
    have hv₁ : IsCCValidOn side comp X S₁ := by simpa [ccAdm] using (mem_filter.mp hS₁).2
    have hv₂ : IsCCValidOn side comp X S₂ := by simpa [ccAdm] using (mem_filter.mp hS₂).2
    have hΦ₁ := congrArg Prod.fst hΦ
    have hΦ₂ := congrArg Prod.snd hΦ
    funext y
    let κ : {κ // κ ∈ X.image comp} := ⟨comp y.1, mem_image_of_mem comp y.2⟩
    have e₁ := hv₁ y.1 y.2 (rep κ).1 (rep κ).2 (hrep κ).symm
    have e₂ := hv₂ y.1 y.2 (rep κ).1 (rep κ).2 (hrep κ).symm
    have eκ := congrFun hΦ₁ κ
    have ebit := congrFun hΦ₂ y
    simp only [Φ] at eκ ebit
    unfold purineParity at e₁ e₂
    rw [← e₁, ← e₂] at eκ
    refine nucleotide_eq_of_decide ?_ ebit
    cases h₁ : decide (IsPurine (S₁ y.1)) <;> cases h₂ : decide (IsPurine (S₂ y.1)) <;>
      cases side y.1 <;> simp_all
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, le_refl]

/-- **The restricted precomputation computes `Z_π`.** For local features, positive weights, a
2-colouring `side` that gives the two positions of every base pair different sides, and component
labels `comp` such that positions with the same label are joined by a path of base pairs, running
Algorithm 1 only on the cc-valid assignments of each bag of the elimination form of a tree
decomposition of `G_F` returns `Z_π`: valid designs are cc-valid on every bag
(`isCCValidOn_of_isValidDesign`), and other sequences have weight `0`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
theorem rootValue_design_ccAdm (hF : ∀ ℓ, (F ℓ).IsLocal) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) {side : Fin n → Bool} {comp : Fin n → Fin n}
    (hside : ∀ ℓ, ∀ p ∈ R ℓ, side p.1 ≠ side p.2)
    (hcomp : ∀ y z, comp y = comp z → Relation.ReflTransGen (PairRel R) y z)
    (D : TreeDecomposition n (dependencyHypergraph R F)) (S₀ : Fin n → Nucleotide) :
    D.normalize.rootValue (designWeight π) (designHome D) (ccAdm D.normalize side comp) S₀ =
      partitionFunction R F π := by
  rw [ClusterTree.rootValue_eq _ (designWeight_dependsOn_bag hF D π)
    (ccAdm_dependsOn D.normalize side comp), partitionFunction, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_designWeight hπ S]
  by_cases hS : IsValidDesign R S
  · have : ∀ x, ccAdm D.normalize side comp x S = true := fun x => by
      simpa [ccAdm] using isCCValidOn_of_isValidDesign hside hcomp hS (D.normalize.bag x)
    simp [this, hS]
  · simp [hS]

/-- **The restricted sampling is exact.** Under the hypotheses of `rootValue_design_ccAdm`, for
structures with at least one valid design, stochastic backtracking restricted to the cc-valid
assignments of each bag returns each sequence `S` with probability `ℙ(S ∣ π)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section J. -/
theorem backtrackProb_design_ccAdm (hF : ∀ ℓ, (F ℓ).IsLocal) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) (hS : ∃ S, IsValidDesign R S) {side : Fin n → Bool}
    {comp : Fin n → Fin n} (hside : ∀ ℓ, ∀ p ∈ R ℓ, side p.1 ≠ side p.2)
    (hcomp : ∀ y z, comp y = comp z → Relation.ReflTransGen (PairRel R) y z)
    (D : TreeDecomposition n (dependencyHypergraph R F)) (S : Fin n → Nucleotide) :
    D.normalize.backtrackProb (designWeight π) (designHome D) (ccAdm D.normalize side comp) S =
      designProb R F π S := by
  have hZ := rootValue_design_ccAdm hF hπ hside hcomp D S
  rw [ClusterTree.backtrackProb_eq _ (designWeight_dependsOn_bag hF D π)
    (ccAdm_dependsOn D.normalize side comp) (designWeight_nonneg hπ) S
    (by rw [hZ]; exact (partitionFunction_pos hπ hS).ne'), hZ, prod_designWeight hπ S,
    designProb]
  by_cases hv : IsValidDesign R S
  · have : ∀ x, ccAdm D.normalize side comp x S = true := fun x => by
      simpa [ccAdm] using isCCValidOn_of_isValidDesign hside hcomp hv (D.normalize.bag x)
    simp [this, hv]
  · simp [hv]

/-- **Improved precomputation bound.** For a tree decomposition `D` of `G_F` of width at most
`w` whose elimination-form bags each carry at most `c` component labels, the restricted
precomputation costs at most `2 ^ (w + 1) 2 ^ c (|F| + n)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 (remark after it) and
Additional file 1, Section J. -/
theorem precomputationCost_ccAdm_le (D : TreeDecomposition n (dependencyHypergraph R F))
    {w c : ℕ} (hw : D.HasWidthAtMost w) (side : Fin n → Bool) (comp : Fin n → Fin n)
    (hc : ∀ x, ((D.normalize.bag x).image comp).card ≤ c) :
    D.normalize.precomputationCost (designHome D) (ccAdm D.normalize side comp) ≤
      2 ^ (w + 1) * 2 ^ c * (Fintype.card (DesignFactor R F) + n) := by
  refine D.normalize.precomputationCost_le _ _ (fun x => ?_) (Nat.one_le_iff_ne_zero.mpr
    (by positivity))
  refine (entryCount_ccAdm_le _ side comp x).trans ?_
  rw [mul_comm (2 ^ (w + 1))]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (hc x))
    (Nat.pow_le_pow_right (by norm_num) (D.card_normalize_bag_le hw x))


/-- **At most `w + 1` component labels per bag.** For a tree decomposition of width at most `w`,
every bag of the elimination form carries at most `w + 1` component labels, so
`precomputationCost_ccAdm_le` applies with `c = w + 1`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 (remark after it:
`c ≤ w + 1`). -/
theorem card_image_comp_normalize_bag_le (D : TreeDecomposition n (dependencyHypergraph R F))
    {w : ℕ} (hw : D.HasWidthAtMost w) (comp : Fin n → Fin n) (x : Fin n) :
    ((D.normalize.bag x).image comp).card ≤ w + 1 :=
  card_image_le.trans (D.card_normalize_bag_le hw x)

/-- **Improved precomputation bound in the stacking model.** In the stacking model with `k ≥ 1`
structures whose distinct base pairs have distinct left ends, for a tree decomposition of `G_F`
of width at most `w` whose elimination-form bags each carry at most `c` component labels, the
restricted precomputation costs at most `4 n k 2 ^ (w + 1) 2 ^ c`, that is
`O(n k 2 ^ (w + 1) 2 ^ c)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 (remark after it) and
Additional file 1, Section J. -/
theorem precomputationCost_ccAdm_stackingModel
    (ΔG : Nucleotide → Nucleotide → Nucleotide → Nucleotide → ℝ)
    (hR : ∀ ℓ, ∀ p ∈ R ℓ, ∀ q ∈ R ℓ, p.1 = q.1 → p = q) (hk : 1 ≤ k)
    (D : TreeDecomposition n (dependencyHypergraph R (stackingModel ΔG R))) {w c : ℕ}
    (hw : D.HasWidthAtMost w) (side : Fin n → Bool) (comp : Fin n → Fin n)
    (hc : ∀ x, ((D.normalize.bag x).image comp).card ≤ c) :
    D.normalize.precomputationCost (designHome D) (ccAdm D.normalize side comp) ≤
      4 * n * k * 2 ^ (w + 1) * 2 ^ c := by
  have h := precomputationCost_ccAdm_le D hw side comp hc
  have hN := card_designFactor_stackingModel ΔG hR
  have hNk : Fintype.card (DesignFactor R (stackingModel ΔG R)) + n ≤ 4 * n * k := by
    nlinarith
  calc _ ≤ 2 ^ (w + 1) * 2 ^ c * (Fintype.card (DesignFactor R (stackingModel ΔG R)) + n) := h
    _ ≤ 2 ^ (w + 1) * 2 ^ c * (4 * n * k) := Nat.mul_le_mul_left _ hNk
    _ = 4 * n * k * 2 ^ (w + 1) * 2 ^ c := by ring

/-! ### Weight calibration -/

/-- **Expected value of a feature** `𝔼(F_ℓ ∣ π) = ∑_S ℙ(S ∣ π) F_ℓ(S)`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
noncomputable def expectedFeature (R : Fin k → Finset (Fin n × Fin n))
    (F : Fin (k + 1) → Feature n) (π : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) : ℝ :=
  ∑ S, designProb R F π S * (F ℓ).value S

/-- **Variance of a feature** `∑_S ℙ(S ∣ π) (F_ℓ(S) − 𝔼(F_ℓ ∣ π))²`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section K. -/
noncomputable def featureVariance (R : Fin k → Finset (Fin n × Fin n))
    (F : Fin (k + 1) → Feature n) (π : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) : ℝ :=
  ∑ S, designProb R F π S * ((F ℓ).value S - expectedFeature R F π ℓ) ^ 2

/-- **Calibration objective.** In the log-weights `θ_ℓ = ln π_ℓ`, the function
`Φ(θ) = ln Z_{exp θ} + ∑_ℓ θ_ℓ E⋆_ℓ` of the targets `E⋆`, an exponential-family log-partition
function plus a linear term (`calibrationObjective_eq_logPartition`); it is convex
(`convexOn_calibrationObjective`), and its minimizers are exactly the log-weights with
`𝔼(F_ℓ ∣ π) = E⋆_ℓ` for every `ℓ` (`expectedFeature_eq_iff_isMinOn`).

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" (restatement as a convex optimization problem). -/
noncomputable def calibrationObjective (R : Fin k → Finset (Fin n × Fin n))
    (F : Fin (k + 1) → Feature n) (E θ : Fin (k + 1) → ℝ) : ℝ :=
  Real.log (partitionFunction R F fun ℓ => Real.exp (θ ℓ)) + ∑ ℓ, θ ℓ * E ℓ

private theorem boltzmannWeight_exp (θ : Fin (k + 1) → ℝ) (S : Fin n → Nucleotide) :
    boltzmannWeight F (fun ℓ => Real.exp (θ ℓ)) S =
      Real.exp (-∑ ℓ, θ ℓ * (F ℓ).value S) := by
  unfold boltzmannWeight
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine prod_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  ring_nf

private theorem designProb_nonneg {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) (S : Fin n → Nucleotide) : 0 ≤ designProb R F π S := by
  unfold designProb
  split_ifs
  · exact div_nonneg (boltzmannWeight_pos hπ S).le (partitionFunction_pos hπ hS).le
  · exact le_rfl

private theorem dotProduct_negFeatures (θ : Fin (k + 1) → ℝ) (S : Fin n → Nucleotide) :
    (θ ⬝ᵥ fun ℓ => -(F ℓ).value S) = -∑ ℓ, θ ℓ * (F ℓ).value S := by
  simp [dotProduct, mul_neg, sum_neg_distrib]

private theorem partitionFunction_exp_eq_sum (θ : Fin (k + 1) → ℝ) :
    partitionFunction R F (fun ℓ => Real.exp (θ ℓ)) =
      ∑ S, (if IsValidDesign R S then (1 : ℝ) else 0) *
        Real.exp (θ ⬝ᵥ fun ℓ => -(F ℓ).value S) := by
  unfold partitionFunction
  rw [sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs
  · rw [one_mul, boltzmannWeight_exp, dotProduct_negFeatures]
  · rw [zero_mul]

private theorem validMass_nonneg (S : Fin n → Nucleotide) :
    0 ≤ (if IsValidDesign R S then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

private theorem validMass_pos (hS : ∃ S, IsValidDesign R S) :
    0 < ∑ S, (if IsValidDesign R S then (1 : ℝ) else 0) := by
  obtain ⟨S, hS⟩ := hS
  exact lt_of_lt_of_le (by simp [hS])
    (single_le_sum (fun T _ => validMass_nonneg (R := R) T) (mem_univ S))

/-- **The calibration objective is an exponential-family log-partition function.** In the
log-weights `θ`, `Φ(θ)` is the log-partition function `ExponentialFamily.logPartition h T θ` of
`CSLibExt/MachineLearning/Discriminative/ExponentialFamily.lean` on the sequences, with base measure
`h` equal to `1` on the valid designs and `0` elsewhere and sufficient statistic `T(S) = −F(S)`,
plus `θ ⬝ᵥ E⋆`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" (restatement as a convex
optimization problem). -/
theorem calibrationObjective_eq_logPartition (E θ : Fin (k + 1) → ℝ) :
    calibrationObjective R F E θ =
      Cslib.MachineLearning.ExponentialFamily.logPartition
        (fun S => if IsValidDesign R S then (1 : ℝ) else 0) (fun S ℓ => -(F ℓ).value S) θ +
        θ ⬝ᵥ E := by
  unfold calibrationObjective Cslib.MachineLearning.ExponentialFamily.logPartition
  rw [partitionFunction_exp_eq_sum]
  rfl

/-- **The design distribution is the exponential-family density.** When some valid design exists,
`ℙ(S ∣ exp θ)` is the density `ExponentialFamily.density h T θ S` of the family of
`calibrationObjective_eq_logPartition`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem designProb_exp_eq_density (hS : ∃ S, IsValidDesign R S) (θ : Fin (k + 1) → ℝ)
    (S : Fin n → Nucleotide) :
    designProb R F (fun ℓ => Real.exp (θ ℓ)) S =
      Cslib.MachineLearning.ExponentialFamily.density
        (fun S => if IsValidDesign R S then (1 : ℝ) else 0) (fun S ℓ => -(F ℓ).value S) θ S := by
  rw [Cslib.MachineLearning.ExponentialFamily.density_eq (fun T => validMass_nonneg (R := R) T)
    (validMass_pos hS), ← partitionFunction_exp_eq_sum]
  unfold designProb
  split_ifs
  · rw [one_mul, boltzmannWeight_exp, dotProduct_negFeatures]
  · rw [zero_mul, zero_div]

/-- **Expected features are minus the exponential-family mean.** When some valid design exists,
`𝔼(F_ℓ ∣ exp θ)` is minus the coordinate `ℓ` of the mean `ExponentialFamily.mean h T θ` of the
statistic `T = −F` of `calibrationObjective_eq_logPartition`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem expectedFeature_exp_eq_neg_mean (hS : ∃ S, IsValidDesign R S) (θ : Fin (k + 1) → ℝ)
    (ℓ : Fin (k + 1)) :
    expectedFeature R F (fun ℓ => Real.exp (θ ℓ)) ℓ =
      -Cslib.MachineLearning.ExponentialFamily.mean
        (fun S => if IsValidDesign R S then (1 : ℝ) else 0) (fun S ℓ => -(F ℓ).value S) θ ℓ := by
  unfold expectedFeature Cslib.MachineLearning.ExponentialFamily.mean
  rw [Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [designProb_exp_eq_density hS θ S, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Gibbs inequality** (first-order convexity of the calibration objective). When some valid
design exists, for all log-weights `θ` and `μ`,
`Φ(μ) ≥ Φ(θ) + ∑_ℓ (μ_ℓ − θ_ℓ) (E⋆_ℓ − 𝔼(F_ℓ ∣ exp θ))`: the supporting-hyperplane inequality
`ExponentialFamily.logPartition_sub_ge` through `calibrationObjective_eq_logPartition`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem calibrationObjective_ge (hS : ∃ S, IsValidDesign R S) (E θ μ : Fin (k + 1) → ℝ) :
    calibrationObjective R F E θ + ∑ ℓ, (μ ℓ - θ ℓ) *
        (E ℓ - expectedFeature R F (fun ℓ => Real.exp (θ ℓ)) ℓ) ≤
      calibrationObjective R F E μ := by
  have key := Cslib.MachineLearning.ExponentialFamily.logPartition_sub_ge
    (fun T => validMass_nonneg (R := R) T) (validMass_pos hS) (fun S ℓ => -(F ℓ).value S) θ μ
  rw [calibrationObjective_eq_logPartition, calibrationObjective_eq_logPartition]
  simp only [expectedFeature_exp_eq_neg_mean hS θ, sub_neg_eq_add, mul_add, sum_add_distrib]
  simp only [dotProduct, Pi.sub_apply] at key ⊢
  have h1 : ∑ ℓ, (μ ℓ - θ ℓ) * E ℓ = ∑ ℓ, μ ℓ * E ℓ - ∑ ℓ, θ ℓ * E ℓ := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  linarith

/-- **The calibration problem is convex.** When some valid design exists, the calibration objective
is convex in the log-weights: `ExponentialFamily.convexOn_logPartition` plus a linear term.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem convexOn_calibrationObjective (hS : ∃ S, IsValidDesign R S) (E : Fin (k + 1) → ℝ) :
    ConvexOn ℝ Set.univ (calibrationObjective R F E) := by
  have hlin : ConvexOn ℝ Set.univ fun θ : Fin (k + 1) → ℝ => θ ⬝ᵥ E :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp [add_dotProduct, smul_dotProduct])⟩
  have h := (Cslib.MachineLearning.ExponentialFamily.convexOn_logPartition
    (fun T => validMass_nonneg (R := R) T) (validMass_pos hS) (fun S ℓ => -(F ℓ).value S)).add hlin
  convert h using 1
  funext θ
  rw [Pi.add_apply]
  exact calibrationObjective_eq_logPartition E θ

private theorem sum_line (θ c : Fin (k + 1) → ℝ) (t : ℝ) (ℓ : Fin (k + 1)) :
    ∑ ℓ', (θ + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ)) ℓ' * c ℓ' = ∑ ℓ', θ ℓ' * c ℓ' + t * c ℓ := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single ℓ (fun b _ hb => by simp [hb]) (by simp)]
  simp

private theorem partitionFunction_exp (θ : Fin (k + 1) → ℝ) :
    partitionFunction R F (fun ℓ => Real.exp (θ ℓ)) =
      ∑ S ∈ univ.filter (IsValidDesign R), Real.exp (-∑ ℓ, θ ℓ * (F ℓ).value S) :=
  sum_congr rfl fun S _ => boltzmannWeight_exp θ S

private theorem expectedFeature_exp (θ : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) :
    expectedFeature R F (fun ℓ => Real.exp (θ ℓ)) ℓ =
      (∑ S ∈ univ.filter (IsValidDesign R),
        Real.exp (-∑ ℓ', θ ℓ' * (F ℓ').value S) * (F ℓ).value S) /
        partitionFunction R F (fun ℓ => Real.exp (θ ℓ)) := by
  unfold expectedFeature designProb
  rw [sum_div, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp [boltzmannWeight_exp, div_mul_eq_mul_div]

private theorem featureVariance_exp (θ : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) :
    featureVariance R F (fun ℓ => Real.exp (θ ℓ)) ℓ =
      (∑ S ∈ univ.filter (IsValidDesign R), Real.exp (-∑ ℓ', θ ℓ' * (F ℓ').value S) *
        ((F ℓ).value S - expectedFeature R F (fun ℓ => Real.exp (θ ℓ)) ℓ) ^ 2) /
        partitionFunction R F (fun ℓ => Real.exp (θ ℓ)) := by
  unfold featureVariance
  conv_lhs => unfold designProb
  rw [sum_div, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> simp [boltzmannWeight_exp, div_mul_eq_mul_div]

/-- **Gradient of the calibration objective.** When some valid design exists, along the coordinate
line `θ + t eₗ` the calibration objective has derivative `E⋆_ℓ − 𝔼(F_ℓ ∣ exp θ)` at `t = 0`: the
gradient `ExponentialFamily.hasDerivAt_logPartition_line` of the log-partition function is its mean.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem hasDerivAt_calibrationObjective (hS : ∃ S, IsValidDesign R S)
    (E θ : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) :
    HasDerivAt (fun t : ℝ => calibrationObjective R F E (θ + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ)))
      (E ℓ - expectedFeature R F (fun ℓ => Real.exp (θ ℓ)) ℓ) 0 := by
  have hA := Cslib.MachineLearning.ExponentialFamily.hasDerivAt_logPartition_line
    (fun T => validMass_nonneg (R := R) T) (validMass_pos hS) (fun S ℓ => -(F ℓ).value S) θ
    (Pi.single ℓ 1)
  have hlin : HasDerivAt (fun t : ℝ => ∑ ℓ', θ ℓ' * E ℓ' + t * E ℓ) (1 * E ℓ) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (E ℓ)).const_add _
  have hfun : (fun t : ℝ => calibrationObjective R F E
      (θ + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ))) = fun t =>
      Cslib.MachineLearning.ExponentialFamily.logPartition
        (fun S => if IsValidDesign R S then (1 : ℝ) else 0) (fun S ℓ => -(F ℓ).value S)
        (θ + t • Pi.single ℓ 1) + (∑ ℓ', θ ℓ' * E ℓ' + t * E ℓ) := by
    funext t
    rw [calibrationObjective_eq_logPartition]
    exact congrArg _ (sum_line θ E t ℓ)
  rw [hfun, expectedFeature_exp_eq_neg_mean hS θ ℓ]
  convert hA.add hlin using 1
  rw [single_dotProduct]
  ring

/-- **Calibration is a convex optimization.** For positive weights `π` and structures with a valid
design, `𝔼(F_ℓ ∣ π) = E⋆_ℓ` holds for every `ℓ` exactly when the log-weights `ln π` minimize the
convex calibration objective.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling". -/
theorem expectedFeature_eq_iff_isMinOn (hS : ∃ S, IsValidDesign R S) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) (E : Fin (k + 1) → ℝ) :
    (∀ ℓ, expectedFeature R F π ℓ = E ℓ) ↔
      IsMinOn (calibrationObjective R F E) Set.univ (fun ℓ => Real.log (π ℓ)) := by
  have hπe : (fun ℓ => Real.exp (Real.log (π ℓ))) = π := funext fun ℓ => Real.exp_log (hπ ℓ)
  constructor
  · intro h
    refine isMinOn_iff.mpr fun μ _ => ?_
    have := calibrationObjective_ge (F := F) hS E (fun ℓ => Real.log (π ℓ)) μ
    rw [hπe] at this
    simpa [h] using this
  · intro hmin ℓ
    have hd := hasDerivAt_calibrationObjective (F := F) hS E (fun ℓ => Real.log (π ℓ)) ℓ
    rw [hπe] at hd
    have hloc : IsLocalMin (fun t : ℝ => calibrationObjective R F E
        ((fun ℓ => Real.log (π ℓ)) + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ))) 0 := by
      refine IsMinOn.isLocalMin (s := Set.univ) (isMinOn_iff.mpr fun t _ => ?_) Filter.univ_mem
      simpa using isMinOn_iff.mp hmin _ (Set.mem_univ ((fun ℓ => Real.log (π ℓ)) +
        t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ)))
    have := hloc.hasDerivAt_eq_zero hd
    linarith

private theorem hasDerivAt_expectedFeature_line (hS : ∃ S, IsValidDesign R S)
    (θ : Fin (k + 1) → ℝ) (ℓ : Fin (k + 1)) :
    HasDerivAt (fun t : ℝ =>
        expectedFeature R F (fun ℓ' => Real.exp ((θ + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ)) ℓ')) ℓ)
      (-featureVariance R F (fun ℓ' => Real.exp (θ ℓ')) ℓ) 0 := by
  set V := univ.filter (IsValidDesign R) with hV
  set a : (Fin n → Nucleotide) → ℝ := fun S => ∑ ℓ', θ ℓ' * (F ℓ').value S with ha
  set b : (Fin n → Nucleotide) → ℝ := fun S => (F ℓ).value S with hb
  have hfun : (fun t : ℝ => expectedFeature R F
      (fun ℓ' => Real.exp ((θ + t • (Pi.single ℓ 1 : Fin (k + 1) → ℝ)) ℓ')) ℓ) = fun t =>
      (∑ S ∈ V, Real.exp (-(a S + t * b S)) * b S) / ∑ S ∈ V, Real.exp (-(a S + t * b S)) := by
    funext t
    rw [expectedFeature_exp, partitionFunction_exp]
    congr 1
    · refine sum_congr rfl fun S _ => ?_
      rw [sum_line]
    · refine sum_congr rfl fun S _ => ?_
      rw [sum_line]
  have hZ := partitionFunction_pos (F := F) (fun ℓ => Real.exp_pos (θ ℓ)) hS
  rw [partitionFunction_exp] at hZ
  have he : ∀ S, HasDerivAt (fun t => Real.exp (-(a S + t * b S)))
      (Real.exp (-(a S + 0 * b S)) * -(1 * b S)) 0 := fun S =>
    (((hasDerivAt_id (0 : ℝ)).mul_const (b S)).const_add (a S)).neg.exp
  have hN : HasDerivAt (fun t => ∑ S ∈ V, Real.exp (-(a S + t * b S)) * b S)
      (∑ S ∈ V, Real.exp (-(a S + 0 * b S)) * -(1 * b S) * b S) 0 :=
    HasDerivAt.fun_sum fun S _ => (he S).mul_const (b S)
  have hD : HasDerivAt (fun t => ∑ S ∈ V, Real.exp (-(a S + t * b S)))
      (∑ S ∈ V, Real.exp (-(a S + 0 * b S)) * -(1 * b S)) 0 :=
    HasDerivAt.fun_sum fun S _ => he S
  have hD0 : (∑ S ∈ V, Real.exp (-(a S + 0 * b S))) ≠ 0 := by simpa using hZ.ne'
  rw [hfun]
  convert hN.div hD hD0 using 1
  rw [featureVariance_exp, expectedFeature_exp, partitionFunction_exp]
  simp only [zero_mul, add_zero, one_mul, mul_neg, sum_neg_distrib, neg_mul]
  set Z := ∑ S ∈ V, Real.exp (-a S)
  set N := ∑ S ∈ V, Real.exp (-a S) * b S
  set M := ∑ S ∈ V, Real.exp (-a S) * b S * b S
  have hZ0 : Z ≠ 0 := by simpa using hZ.ne'
  have hexp : ∑ S ∈ V, Real.exp (-a S) * (b S - N / Z) ^ 2 = M - 2 * (N / Z) * N +
      (N / Z) ^ 2 * Z := by
    have : ∀ S, Real.exp (-a S) * (b S - N / Z) ^ 2 = Real.exp (-a S) * b S * b S -
        2 * (N / Z) * (Real.exp (-a S) * b S) + (N / Z) ^ 2 * Real.exp (-a S) := fun S => by
      ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  rw [hexp]
  field_simp
  ring

/-- **Derivative of an expected feature in its weight.** For positive weights and structures with a
valid design, `∂ 𝔼(F_ℓ ∣ π) / ∂ π_ℓ = −Var(F_ℓ ∣ π) / π_ℓ` at every `π_ℓ = p > 0`, the other weights
fixed.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section K. -/
theorem hasDerivAt_expectedFeature (hS : ∃ S, IsValidDesign R S) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) (ℓ : Fin (k + 1)) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun q => expectedFeature R F (Function.update π ℓ q) ℓ)
      (-featureVariance R F (Function.update π ℓ p) ℓ / p) p := by
  set θ : Fin (k + 1) → ℝ := fun ℓ' => Real.log (Function.update π ℓ p ℓ') with hθ
  have hpos : ∀ q, 0 < q → ∀ ℓ', 0 < Function.update π ℓ q ℓ' := fun q hq ℓ' => by
    by_cases h : ℓ' = ℓ
    · subst h; simpa using hq
    · simpa [h] using hπ ℓ'
  have hθe : (fun ℓ' => Real.exp (θ ℓ')) = Function.update π ℓ p :=
    funext fun ℓ' => Real.exp_log (hpos p hp ℓ')
  have hG := hasDerivAt_expectedFeature_line (F := F) hS θ ℓ
  rw [hθe] at hG
  have hlog : HasDerivAt (fun q => Real.log q - Real.log p) p⁻¹ p :=
    (Real.hasDerivAt_log hp.ne').sub_const _
  have hG' := hG
  rw [← sub_self (Real.log p)] at hG'
  have hcomp := hG'.comp p hlog
  rw [div_eq_mul_inv]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with q hq
  simp only [Function.comp]
  congr 1
  funext ℓ'
  by_cases h : ℓ' = ℓ
  · subst h
    simp [hθ, Real.exp_log (show (0 : ℝ) < q from hq)]
  · simp [hθ, h, Real.exp_log (hπ ℓ')]

private theorem featureVariance_nonneg {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) (ℓ : Fin (k + 1)) : 0 ≤ featureVariance R F π ℓ :=
  sum_nonneg fun S _ => mul_nonneg (designProb_nonneg hπ hS S) (sq_nonneg _)

/-- **Variance of a nonconstant feature is positive.** For positive weights, if `F_ℓ` takes two
different values on valid designs, its variance under `ℙ(· ∣ π)` is positive.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section K. -/
theorem featureVariance_pos {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ) (ℓ : Fin (k + 1))
    (hne : ∃ S S', IsValidDesign R S ∧ IsValidDesign R S' ∧ (F ℓ).value S ≠ (F ℓ).value S') :
    0 < featureVariance R F π ℓ := by
  obtain ⟨S, S', hS, hS', hne⟩ := hne
  have hex : ∃ S, IsValidDesign R S := ⟨S, hS⟩
  refine lt_of_le_of_ne (featureVariance_nonneg hπ hex ℓ) fun h0 => hne ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun T _ =>
    mul_nonneg (designProb_nonneg (F := F) hπ hex T) (sq_nonneg _)).mp h0.symm
  have hp : ∀ T, IsValidDesign R T → 0 < designProb R F π T := fun T hT => by
    simp only [designProb, hT, ite_true]
    exact div_pos (boltzmannWeight_pos hπ T) (partitionFunction_pos hπ hex)
  have e₁ := hz S (mem_univ _)
  have e₂ := hz S' (mem_univ _)
  rw [mul_eq_zero, or_iff_right (hp S hS).ne', sq_eq_zero_iff, sub_eq_zero] at e₁
  rw [mul_eq_zero, or_iff_right (hp S' hS').ne', sq_eq_zero_iff, sub_eq_zero] at e₂
  rw [e₁, e₂]

/-- **𝔼(F_ℓ ∣ π) decreases in π_ℓ.** For positive weights and structures with a valid design, the
expected value of `F_ℓ` is antitone in its weight `π_ℓ > 0`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" and Additional file 1, Section K. -/
theorem antitoneOn_expectedFeature (hS : ∃ S, IsValidDesign R S) {π : Fin (k + 1) → ℝ}
    (hπ : ∀ ℓ, 0 < π ℓ) (ℓ : Fin (k + 1)) :
    AntitoneOn (fun q => expectedFeature R F (Function.update π ℓ q) ℓ) (Set.Ioi 0) := by
  have hd := fun p (hp : p ∈ Set.Ioi (0 : ℝ)) => hasDerivAt_expectedFeature (F := F) hS hπ ℓ hp
  have hpos : ∀ p, 0 < p → ∀ ℓ', 0 < Function.update π ℓ p ℓ' := fun p hp ℓ' => by
    by_cases h : ℓ' = ℓ
    · subst h; simpa using hp
    · simpa [h] using hπ ℓ'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun p hp => (hd p hp).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro p hp
    rw [(hd p hp).deriv]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (featureVariance_nonneg (hpos p hp) hS ℓ)) (le_of_lt hp)

/-- **Strict decrease.** For positive weights, if `F_ℓ` takes two different values on valid designs,
`𝔼(F_ℓ ∣ π)` is strictly decreasing in `π_ℓ > 0`, the other weights fixed.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA
design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Additional file 1,
Section K. -/
theorem strictAntiOn_expectedFeature {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (ℓ : Fin (k + 1))
    (hne : ∃ S S', IsValidDesign R S ∧ IsValidDesign R S' ∧ (F ℓ).value S ≠ (F ℓ).value S') :
    StrictAntiOn (fun q => expectedFeature R F (Function.update π ℓ q) ℓ) (Set.Ioi 0) := by
  have hS : ∃ S, IsValidDesign R S := by
    obtain ⟨S₀, -, hS₀, -, -⟩ := hne
    exact ⟨S₀, hS₀⟩
  have hd := fun p (hp : p ∈ Set.Ioi (0 : ℝ)) => hasDerivAt_expectedFeature (F := F) hS hπ ℓ hp
  have hpos : ∀ p, 0 < p → ∀ ℓ', 0 < Function.update π ℓ p ℓ' := fun p hp ℓ' => by
    by_cases h : ℓ' = ℓ
    · subst h; simpa using hp
    · simpa [h] using hπ ℓ'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun p hp => (hd p hp).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro p hp
  rw [(hd p hp).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (featureVariance_pos (hpos p hp) ℓ hne)) hp

/-! ### Rejection step and affine energy targets -/

/-- **Within tolerance.** A sequence `S` is accepted for the targets `E⋆` with tolerance `ε ≥ 0` if
every feature satisfies `|F_ℓ(S) − E⋆_ℓ| ≤ ε |E⋆_ℓ|`, that is, lies between `E⋆_ℓ (1 − ε)` and
`E⋆_ℓ (1 + ε)`. The source states the window for the energies `F₁, …, F_k` of the structures;
this predicate bounds `F₀` as well.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" (rejection step). -/
def WithinTolerance (F : Fin (k + 1) → Feature n) (E : Fin (k + 1) → ℝ) (ε : ℝ)
    (S : Fin n → Nucleotide) : Prop :=
  ∀ ℓ, |(F ℓ).value S - E ℓ| ≤ ε * |E ℓ|

/-- **Rejection sampling.** If each round draws `x` with probability `P x` (nonnegative, summing to
one) and keeps it when `A x` holds, with `P(A) > 0`, the probability that the first kept draw is
`x`, summed over the number `r` of rejected rounds before it, is `P x / P(A)` for `x ∈ A` and `0`
otherwise: the law of `P` conditioned on `A`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" (rejection step). -/
theorem tsum_rejection {X : Type*} [Fintype X] (P : X → ℝ) (A : X → Prop) [DecidablePred A]
    (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1) (hA : 0 < ∑ x ∈ univ.filter A, P x) (x : X) :
    ∑' r : ℕ, (1 - ∑ y ∈ univ.filter A, P y) ^ r * (if A x then P x else 0) =
      (if A x then P x else 0) / ∑ y ∈ univ.filter A, P y := by
  set q := ∑ y ∈ univ.filter A, P y
  have hq1 : q ≤ 1 := h1 ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun y _ _ => hP y
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel,
    div_eq_inv_mul]

/-- **Final rejection step of multidimensional Boltzmann sampling.** For positive weights,
structures with a valid design and a positive probability of being within tolerance, sampling from
`ℙ(· ∣ π)` until a sequence within tolerance of the targets appears returns `S` with probability
`ℙ(S ∣ π) / ℙ(within tolerance ∣ π)` if `S` is within tolerance and `0` otherwise.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Extension to
multidimensional Boltzmann sampling" (rejection step). -/
theorem tsum_rejection_design {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) (E : Fin (k + 1) → ℝ) (ε : ℝ)
    [DecidablePred (WithinTolerance F E ε)]
    (hA : 0 < ∑ S ∈ univ.filter (WithinTolerance F E ε), designProb R F π S)
    (S : Fin n → Nucleotide) :
    ∑' r : ℕ, (1 - ∑ T ∈ univ.filter (WithinTolerance F E ε), designProb R F π T) ^ r *
        (if WithinTolerance F E ε S then designProb R F π S else 0) =
      (if WithinTolerance F E ε S then designProb R F π S else 0) /
        ∑ T ∈ univ.filter (WithinTolerance F E ε), designProb R F π T :=
  tsum_rejection _ _ (designProb_nonneg hπ hS) (sum_designProb hπ hS) hA S

/-- **Expectations of affinely related energies.** For positive weights and structures with a valid
design, if an energy `g` is the affine function `γ h + δ` of an energy `h` on the valid designs,
then `𝔼(g ∣ π) = γ 𝔼(h ∣ π) + δ`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" ("Approximating Turner energy using simpler energy models"). -/
theorem expected_affine {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) {g h : (Fin n → Nucleotide) → ℝ} {γ δ : ℝ}
    (hgh : ∀ S, IsValidDesign R S → g S = γ * h S + δ) :
    ∑ S, designProb R F π S * g S = γ * ∑ S, designProb R F π S * h S + δ := by
  have : ∀ S, designProb R F π S * g S = γ * (designProb R F π S * h S) +
      δ * designProb R F π S := fun S => by
    by_cases hv : IsValidDesign R S
    · rw [hgh S hv]; ring
    · simp [designProb, hv]
  rw [sum_congr rfl fun S _ => this S, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_designProb hπ hS, mul_one]

/-- **Targeting realistic energies through a fitted model.** For positive weights and structures
with a valid design, if the realistic energy is the affine function `γ E_st + δ` (`γ ≠ 0`) of the
stacking energy on the valid designs, weights that give the stacking energy the mean
`(E⋆_T − δ) / γ` give the realistic energy the mean `E⋆_T`.

Source: S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design
with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Design within
expressive energy models" ("Approximating Turner energy using simpler energy models"). -/
theorem expected_eq_of_affine_target {π : Fin (k + 1) → ℝ} (hπ : ∀ ℓ, 0 < π ℓ)
    (hS : ∃ S, IsValidDesign R S) {eT est : (Fin n → Nucleotide) → ℝ} {γ δ ET : ℝ}
    (hγ : γ ≠ 0) (hfit : ∀ S, IsValidDesign R S → eT S = γ * est S + δ)
    (htarget : ∑ S, designProb R F π S * est S = (ET - δ) / γ) :
    ∑ S, designProb R F π S * eT S = ET := by
  rw [expected_affine hπ hS hfit, htarget]
  field_simp
  ring

end Cslib.Bioinformatics.RNA.MultiTargetDesign
