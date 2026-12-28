/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import CSLibExt.Computability.Decidability.RAMMachines
public import Domains.Biology.PopulationGenetics.TaxonDeletion
public import WantedExt.Biology.SubsplitDAGPruningWanted

/-!
# Maximum triplet consistency for rooted species trees

The objective counts agreements directly. The dynamic program instead scores each internal
vertex by intersecting its two child clusters with those of each gene-tree vertex. Both trees
and gene-tree observations are represented by cluster families, so exchanging children never
changes the topology. Gene indices distinguish repeated observations.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Problem, Counting lemmas,
Dynamic program, Theorem and Expansion), in *Rooted triplet consistency optimization*.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.TripletConsistency

open Finset Filter Topology
open Cslib.Bioinformatics.Phylogenetics.Splits (Triplet DisplaysTriplet)
open Cslib.Decidability (RAMInstr RAMState ramInit ramExecN)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (SpeciesTree geneTreeProb)
open Domains.Biology.PopulationGenetics.TaxonDeletion (Admissible)
open WantedExt.Biology.SubsplitDAGPruningWanted (Subsplit IsValidSubsplit)

noncomputable section

variable {n k : ℕ}

/-- A family of clusters on the taxon labels `Fin n`. A rooted binary tree on `A` is
represented by a family `H` satisfying `IsBinaryHierarchy A H`. -/
abbrev Clusters (n : ℕ) := Finset (Finset (Fin n))

/-- An internal split has two disjoint nonempty sides, with the least label on the left.
The nonempty right side rules out the leaf case of `IsValidSubsplit`. -/
def Internal (x : Subsplit (Fin n)) : Prop := IsValidSubsplit x ∧ x.2.Nonempty

open Classical in
/-- In a binary hierarchy the two children and their union are all clusters. Recording the
children in canonical order gives one subtree-bipartition per internal vertex. -/
def splits (H : Clusters n) : Finset (Subsplit (Fin n)) :=
  (H ×ˢ H).filter fun x => Internal x ∧ x.1 ∪ x.2 ∈ H

open Classical in
/-- All resolutions `ab|c` of three distinct members of `A`, counting `ab|c` and `ba|c` once. -/
def triplets (A : Finset (Fin n)) : Finset (Triplet (Fin n)) :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.1 < p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1).image
    fun p => ⟨p.1, p.2.1, p.2.2⟩

/-- Resolutions assigned to a split: the cherry lies on one side and the outgroup on the other. -/
def mapped (x : Subsplit (Fin n)) : Finset (Triplet (Fin n)) :=
  (triplets (x.1 ∪ x.2)).filter fun t =>
    (t.x ∈ x.1 ∧ t.y ∈ x.1 ∧ t.z ∈ x.2) ∨ (t.x ∈ x.2 ∧ t.y ∈ x.2 ∧ t.z ∈ x.1)

/-- Each three-element subset of the leaves of a binary tree has a unique displayed resolution,
and each displayed resolution belongs to exactly one internal split.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Counting lemmas,
introductory paragraph), in *Rooted triplet consistency optimization*. -/
theorem_wanted unique_resolution_and_split (A : Finset (Fin n)) (H : Clusters n)
    (hH : IsBinaryHierarchy A H) :
    (∀ r ⊆ A, r.card = 3 → ∃! t : Triplet (Fin n),
      t ∈ triplets A ∧ {t.x, t.y, t.z} = r ∧ DisplaysTriplet H t) ∧
    (∀ t ∈ triplets A, DisplaysTriplet H t →
      ∃! x : Subsplit (Fin n), x ∈ splits H ∧ t ∈ mapped x)

/-- Choose the two cherry labels on either side and the outgroup on the opposite side. -/
def splitCount (a b : ℕ) : ℕ := a.choose 2 * b + b.choose 2 * a

/-- For side sizes `a,b`, the number of assigned resolutions is the sum of the two binomial
terms, equivalently `a b (a + b - 2) / 2`. Both operations here are on natural numbers.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Counting lemmas,
item 1), in *Rooted triplet consistency optimization*. -/
theorem_wanted card_mapped (x : Subsplit (Fin n)) (hx : Internal x) :
    (mapped x).card = splitCount x.1.card x.2.card ∧
    splitCount x.1.card x.2.card = x.1.card * x.2.card * (x.1.card + x.2.card - 2) / 2

/-- Sum the counts for the two ways of pairing opposite intersection blocks. -/
def overlap (x y : Subsplit (Fin n)) : ℕ :=
  splitCount (x.1 ∩ y.1).card (x.2 ∩ y.2).card +
  splitCount (x.1 ∩ y.2).card (x.2 ∩ y.1).card

open Classical in
/-- The resolutions common to two internal splits are counted by the two opposite-block
terms, even when one or more intersection blocks are empty.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Counting lemmas,
item 2), in *Rooted triplet consistency optimization*. -/
theorem_wanted card_mapped_inter (x y : Subsplit (Fin n)) (hx : Internal x) (hy : Internal y) :
    (mapped x ∩ mapped y).card = overlap x y

open Classical in
/-- Number of genes displaying `t`. -/
def weight (G : Fin k → Clusters n) (t : Triplet (Fin n)) : ℕ :=
  (univ.filter fun i => DisplaysTriplet (G i) t).card

open Classical in
/-- For a candidate on `A`, sum the gene weights of its displayed resolutions on `A` only. -/
def score (G : Fin k → Clusters n) (A : Finset (Fin n)) (H : Clusters n) : ℕ :=
  ∑ t ∈ triplets A with DisplaysTriplet H t, weight G t

/-- The local triplet consistency score sums overlaps with all gene-tree internal vertices. -/
def splitScore (G : Fin k → Clusters n) (x : Subsplit (Fin n)) : ℕ :=
  ∑ i, ∑ y ∈ splits (G i), overlap x y

/-- On binary input trees, summing the local scores over a binary candidate on `A` gives its
number of gene agreements on triples in `A`.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Problem and Counting
lemmas, local score paragraph following item 2), in *Rooted triplet consistency optimization*. -/
theorem_wanted score_eq_sum_splitScore (G : Fin k → Clusters n)
    (hG : ∀ i, IsBinaryHierarchy univ (G i)) (A : Finset (Fin n)) (H : Clusters n)
    (hH : IsBinaryHierarchy A H) : score G A H = ∑ x ∈ splits H, splitScore G x

open Classical in
/-- Maximum agreement score among binary trees on `A` using only splits in `B`. An infeasible
cluster has value `⊥`, distinct from a feasible score of zero. -/
def value (G : Fin k → Clusters n) (B : Finset (Subsplit (Fin n))) (A : Finset (Fin n)) :
    WithBot ℕ :=
  (univ.filter fun H => IsBinaryHierarchy A H ∧ splits H ⊆ B).sup
    fun H => (score G A H : WithBot ℕ)

/-- For binary gene trees and any allowed set of internal splits, a singleton scores zero.
Otherwise maximize the sum of the two child optima and the local score over splits covering
`A`. An infeasible child excludes the split; an empty maximum is infeasible. At the full
leaf set this computes the optimum over the allowed species trees.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Dynamic program),
in *Rooted triplet consistency optimization*. -/
theorem_wanted value_recurrence (G : Fin k → Clusters n) (hG : ∀ i, IsBinaryHierarchy univ (G i))
    (B : Finset (Subsplit (Fin n))) (hB : ∀ x ∈ B, Internal x) (A : Finset (Fin n)) :
    value G B A = if A.card = 1 then 0 else
      (B.filter fun x => x.1 ∪ x.2 = A).sup fun x =>
        value G B x.1 + value G B x.2 + (splitScore G x : WithBot ℕ)

/-! ### Unit-cost evaluation -/

/-- Incidence row in taxon order: left, right and absent have codes one, two and zero. -/
def row (x : Subsplit (Fin n)) : List ℕ :=
  List.ofFn fun i : Fin n => if i ∈ x.1 then 1 else if i ∈ x.2 then 2 else 0

/-- The RAM receives `n`, `k`, the number of allowed splits, then the internal split rows of
one gene tree at a time and finally the allowed rows. No intersection sizes or scores are given. -/
def input (R : Fin k → List (Subsplit (Fin n))) (B : List (Subsplit (Fin n))) : List ℕ :=
  [n, k, B.length] ++ (List.ofFn R).flatten.flatMap row ++ B.flatMap row

/-- The code zero indicates infeasibility; a positive code is one more than the score. -/
def decodeValue (a : ℕ) : WithBot ℕ := if a = 0 then ⊥ else ↑(a - 1)

/-- The accumulator reports the optimum. For each allowed row the first two registers give
its local score and its parent cluster's optimal value. When feasible, the third registers
mark the rows of a single optimal species tree. -/
def Outputs (G : Fin k → Clusters n) (B : List (Subsplit (Fin n))) (s : RAMState) : Prop :=
  decodeValue s.acc = value G B.toFinset univ ∧
  (∀ j : Fin B.length, s.regs (3 * j.val) = splitScore G (B.get j) ∧
    decodeValue (s.regs (3 * j.val + 1)) = value G B.toFinset ((B.get j).1 ∪ (B.get j).2)) ∧
  (s.acc ≠ 0 → ∃ H : Clusters n, IsBinaryHierarchy univ H ∧ splits H ⊆ B.toFinset ∧
    s.acc = score G univ H + 1 ∧ ∀ j : Fin B.length,
      s.regs (3 * j.val + 2) = if B.get j ∈ splits H then 1 else 0)

/-- One unit-cost natural-number RAM program computes the local scores, the dynamic program's
values for the allowed parent clusters and an optimum tree when feasible. For `n` taxa, `k`
binary gene trees and `m` allowed splits the bound is `O(n² k m²)` steps. Taking just one
allowed row gives `O(n² k)` for its local score. Each size counts as at least one for empty
inputs. The rows for each gene tree and the allowed rows can be in any order, without repetition
within a list. This is an instruction bound, not a bit bound.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Counting lemmas and
Dynamic program). The RAM, incidence encoding and output layout specify the cost convention. -/
theorem_wanted exists_bounded_program :
    ∃ (p : List RAMInstr) (C : ℕ), ∀ (n k : ℕ) (G : Fin k → Clusters n),
      (∀ i, IsBinaryHierarchy univ (G i)) → ∀ (R : Fin k → List (Subsplit (Fin n))),
      (∀ i, (R i).Nodup ∧ (R i).toFinset = splits (G i)) → ∀ B : List (Subsplit (Fin n)),
      B.Nodup → (∀ x ∈ B, Internal x) →
      let steps := C * (max 1 n) ^ 2 * max 1 k * (max 1 B.length) ^ 2
      let s := ramExecN p steps (ramInit (input R B))
      p.length ≤ s.pc ∧ Outputs G B s

/-! ### Consistency under the multispecies coalescent -/

open Classical in
/-- The exact search allows every internal split. The constrained search allows a split
precisely when some observed gene tree contains it. -/
def allowed (G : Fin k → Clusters n) (constrained : Bool) : Finset (Subsplit (Fin n)) :=
  if constrained then univ.biUnion fun i => splits (G i) else univ.filter Internal

/-- The true rooted topology is feasible and every different feasible topology scores strictly
less. Thus recovery does not depend on how ties among maximizers are resolved. -/
def Recovers (G : Fin k → Clusters n) (constrained : Bool) (H : Clusters n) : Prop :=
  IsBinaryHierarchy univ H ∧ splits H ⊆ allowed G constrained ∧
    ∀ U : Clusters n, IsBinaryHierarchy univ U → splits U ⊆ allowed G constrained →
      U ≠ H → score G univ U < score G univ H

open Classical in
/-- Weight of the profiles of `k` independent gene trees for which the true topology uniquely
maximizes the score. For an admissible species tree the product weights are probabilities. -/
def recoveryProb (T : SpeciesTree n) (constrained : Bool) (k : ℕ) : ℝ :=
  ∑ G : Fin k → Clusters n with Recovers G constrained T.clusters,
    ∏ i, geneTreeProb T (· = G i)

/-- **Statistical consistency of maximum triplet consistency.** Let a rooted binary species
tree have each taxon exactly once and positive internal lengths below the root in coalescent
units. Sample true rooted gene trees independently under the multispecies coalescent with one
lineage per taxon. As the number of genes tends to infinity, the probability that the true
rooted topology is the unique maximizer of triplet agreements tends to one, both in the full
search and when all its subtree-bipartitions must occur in the sample.

Source: ATLAS, *Maximum triplet consistency species tree estimator* (Problem, Theorem and
Expansion), in *Rooted triplet consistency optimization*. -/
theorem_wanted tendsto_recoveryProb (T : SpeciesTree n) (hT : Admissible T) :
    Tendsto (recoveryProb T false) atTop (𝓝 1) ∧ Tendsto (recoveryProb T true) atTop (𝓝 1)

end

end WantedExt.Biology.Phylogenetics.TripletConsistency
