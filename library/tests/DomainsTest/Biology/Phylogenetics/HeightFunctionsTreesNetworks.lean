/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HeightFunctionsTreesNetworks
import Domains.Biology.Phylogenetics.AhoTreeCharacterization
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset

/-! # Small networks for checking the pair-height and IP criteria -/

open Domains.Biology.Phylogenetics.TripNet Finset Relation

-- Definition 2 has no diagonal value, including when there is just one taxon.
example (h g : HeightFunction (Fin 1)) : h = g := by
  funext p
  have hle := Finset.card_le_one_of_subsingleton p.1
  have heq := p.2
  omega

-- A finite rooted DAG cannot realize an empty leaf set.
example {V : Type} [Fintype V] (G : Digraph V) (r : V) (acyclic : G.IsAcyclic)
    (rooted : ∀ v, ReflTransGen G.Adj r v) : ¬ ∀ v, ∃ w, G.Adj v w := by
  obtain ⟨v, sink, _⟩ := exists_leaf_max_depth acyclic rooted
  intro h
  obtain ⟨w,e⟩ := h v
  exact sink w e

private abbrev Rows (n : ℕ) := Array (List (Fin n))

variable {n : ℕ}
private def graph (parents : Rows n) : Digraph (Fin n) := ⟨fun a b => a ∈ parents[b.val]!⟩
private def anc (rows : Rows n) (a b : Fin n) : Prop := a ∈ rows[b.val]!
private instance (rows : Rows n) : DecidableRel (anc rows) := fun a b =>
  inferInstanceAs (Decidable (a ∈ rows[b.val]!))
private instance (rows : Rows n) : DecidableRel (graph rows).Adj := fun a b =>
  inferInstanceAs (Decidable (a ∈ rows[b.val]!))
private def level (rows : Array ℕ) (a : Fin n) := rows[a.val]!

-- Tables are checked against the actual edges: every positive-length path has a last edge.
private theorem reaches {P A : Rows n} {g : Fin n → ℕ}
    (inc : ∀ a b, (graph P).Adj a b → g a < g b)
    (step : ∀ a b, anc A a b ↔ b = a ∨ ∃ c, anc A a c ∧ (graph P).Adj c b) (a b : Fin n) :
    ReflTransGen (graph P).Adj a b ↔ anc A a b := by
  induction b using (measure g).wf.induction with
  | h b ih =>
    rw [step, Relation.ReflTransGen.cases_tail_iff]
    apply or_congr_right
    constructor <;> rintro ⟨c, hc, e⟩
    · exact ⟨c, (ih c (inc _ _ e)).mp hc, e⟩
    · exact ⟨c, (ih c (inc _ _ e)).mpr hc, e⟩

private def tableHeight (A : Rows n) (g : Fin n → ℕ) (i j : Fin n) : ℕ :=
  univ.sup g - (univ.filter (fun c => anc A c i ∧ anc A c j)).sup g

private theorem actual_height [NeZero n] {P A : Rows n} {g : Fin n → ℕ} (zero : g 0 = 0)
    (inc : ∀ a b, (graph P).Adj a b → g a < g b)
    (par : ∀ v, v ≠ 0 → ∃ a, (graph P).Adj a v ∧ g v = g a + 1)
    (step : ∀ a b, anc A a b ↔ b = a ∨ ∃ c, anc A a c ∧ (graph P).Adj c b) (i j : Fin n) :
    height (graph P) 0 {i,j} = tableHeight A g i j := by
  have d := funext (rootDepth_eq_of_levels g zero inc par)
  have cs : commonAncestors (graph P) {i,j} = univ.filter (fun c => anc A c i ∧ anc A c j) := by
    ext c
    simp [commonAncestors, reaches inc step]
  rw [height, cs, d, tableHeight]

private abbrev Vertex := Fin 7

-- Figure 7: vertex 3 has parents 0 and 2. Removing 2 → 3 displays 45|6;
-- the deepest common ancestors in the original network have depths 1,1,2 respectively.
private def net : Rows 7 := #[[],[0],[1],[0,2],[1],[2],[3]]
private def netAnc : Rows 7 := #[[0],[0,1],[0,1,2],[0,1,2,3],[0,1,4],[0,1,2,5],[0,1,2,3,6]]
private def netLevel : Vertex → ℕ := level #[0,1,2,3,2,3,4]
private def kept : Rows 7 := #[[],[0],[1],[0],[1],[2],[3]]
private def keptAnc : Rows 7 := #[[0],[0,1],[0,1,2],[0,3],[0,1,4],[0,1,2,5],[0,3,6]]

private theorem net_height (i j : Vertex) :
    height (graph net) 0 {i,j} = tableHeight netAnc netLevel i j :=
  actual_height (by decide) (by decide) (by decide) (by decide) i j

example : Displays (graph net) 0 4 5 6 ∧ height (graph net) 0 {4,5} = 3 ∧
    height (graph net) 0 {4,6} = 3 ∧ height (graph net) 0 {5,6} = 2 := by
  have hr := reaches (P := kept) (A := keptAnc) (g := netLevel) (by decide) (by decide)
  have tr : (graph kept).IsRootedTree 0 := Digraph.isRootedTree_iff.mpr
    ⟨by decide, by unfold ExistsUnique; decide,
      fun v => (hr 0 v).mpr ((by decide : ∀ w, anc keptAnc 0 w) v)⟩
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    graph kept, by decide, tr, 1, (hr 1 4).mpr (by decide), (hr 1 5).mpr (by decide),
    fun h => (by decide : ¬ anc keptAnc 1 6) ((hr 1 6).mp h)⟩, ?_⟩
  simp only [net_height]
  decide

-- Query the same height through the public function on unordered pairs of genuine sinks.
example : ∃ p, networkHeight (graph net) 0 p = 3 := by
  classical
  let i : {v : Vertex // ∀ w, ¬ (graph net).Adj v w} := ⟨4, by decide⟩
  let k : {v : Vertex // ∀ w, ¬ (graph net).Adj v w} := ⟨6, by decide⟩
  have ne : i ≠ k := fun eq => (by decide : (4 : Vertex) ≠ 6) (congrArg Subtype.val eq)
  refine ⟨⟨{i,k}, card_pair ne⟩, ?_⟩
  simp only [networkHeight, map_insert, map_singleton]
  change height (graph net) 0 {4,6} = 3
  rw [net_height]
  decide

-- For ab|c and ac|d, BUILD splits d from abc, then c from ab, then a from b.
-- Compute the resulting tree's heights from its edges, not from the IP constraints.
private def tree : Rows 7 := #[[],[0],[1],[2],[2],[1],[0]]
private def treeAnc : Rows 7 := #[[0],[0,1],[0,1,2],[0,1,2,3],[0,1,2,4],[0,1,5],[0,6]]
private def treeLevel : Vertex → ℕ := level #[0,1,2,3,3,2,1]
private abbrev Taxon := Fin 4
private abbrev TaxonPair := {s : Finset Taxon // s.card = 2}
private def taxonT (x : Taxon) : Vertex := ⟨x.val + 3, by omega⟩

-- One input for both algorithms. The taxa 0,1,2,3 denote a,b,c,d.
private abbrev input (i j k : Taxon) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 3)

open Cslib.Bioinformatics.Phylogenetics.Splits (Triplet)
open WantedExt.Biology.AhoTreeCharacterizationWanted (ahoTree build ahoGraph ahoComponents)

private def trips : Set (Triplet Taxon) := {t | input t.x t.y t.z}

-- Give Mathlib's finite reachability algorithm the cherry edges of these two triplets.
private abbrev cherry (C : Finset Taxon) (x y : Taxon) : Prop :=
  x ∈ C ∧ y ∈ C ∧ x = 0 ∧ ((y = 1 ∧ 2 ∈ C) ∨ (y = 2 ∧ 3 ∈ C))

private abbrev cherries (C : Finset Taxon) := SimpleGraph.fromRel (cherry C)

private instance (C : Finset Taxon) : DecidableRel (cherries C).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (cherry C x y ∨ cherry C y x)))

private theorem aho_eq (C : Finset Taxon) : ahoGraph trips C = cherries C := by
  apply congrArg SimpleGraph.fromRel
  funext x y
  apply propext
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]
  constructor
  · rintro ⟨hx, hy, ⟨i,j,k⟩, ht, rfl, rfl, hk⟩
    change input i j k at ht
    rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hx, hy, rfl, Or.inl ⟨rfl, hk⟩⟩
    · exact ⟨hx, hy, rfl, Or.inr ⟨rfl, hk⟩⟩
  · rintro ⟨hx, hy, rfl, ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩
    · exact ⟨hx, hy, ⟨0,1,2⟩, Or.inl ⟨rfl,rfl,rfl⟩, rfl, rfl, hk⟩
    · exact ⟨hx, hy, ⟨0,2,3⟩, Or.inr ⟨rfl,rfl,rfl⟩, rfl, rfl, hk⟩

private def parts (C : Finset Taxon) := C.image fun x => C.filter ((cherries C).Reachable x)

private theorem parts_eq (C : Finset Taxon) : ahoComponents trips C = parts C := by
  apply Finset.image_congr
  intro x _
  ext y
  simp only [Finset.mem_filter, aho_eq]

private theorem singleton_build (k : ℕ) (a : Taxon) : build (k+1) trips {a} = some {{a}} := by
  rw [build]
  simp

private theorem split_build (k : ℕ) (C D E : Finset Taxon) (A B : Finset (Finset Taxon))
    (non : C.Nonempty) (big : C.card ≠ 1) (diff : D ≠ E) (split : parts C = {D,E})
    (hd : build k trips D = some A) (he : build k trips E = some B) :
    build (k+1) trips C = some (insert C (A ∪ B)) := by
  rw [build]
  simp [non, big, parts_eq, split, Finset.card_pair diff, hd, he]

private def treeClusters : Finset (Finset Taxon) :=
  univ.image fun c : Vertex => univ.filter fun x : Taxon => anc treeAnc c (taxonT x)

-- The production BUILD returns exactly the descendant leaf sets of the tested seven-vertex tree.
example : ahoTree trips = some treeClusters := by
  let ab : Finset Taxon := {0,1}
  let abc : Finset Taxon := {0,1,2}
  have h₁ := split_build 1 ab {0} {1} {{0}} {{1}} (by decide) (by decide) (by decide)
    (by decide) (singleton_build 0 0) (singleton_build 0 1)
  have h₂ := split_build 2 abc ab {2} _ {{2}} (by decide) (by decide) (by decide)
    (by decide) h₁ (singleton_build 1 2)
  have h₃ := split_build 3 univ abc {3} _ {{3}} (by decide) (by decide) (by decide)
    (by decide) h₂ (singleton_build 2 3)
  change build 4 trips univ = some treeClusters
  rw [h₃]
  decide

private def treeValues (p : TaxonPair) : ℕ :=
  univ.sup treeLevel - (univ.filter fun c => ∀ x ∈ p.1, anc treeAnc c (taxonT x)).sup treeLevel

example (i j : Taxon) (ne : i ≠ j) :
    height (graph tree) 0 {taxonT i,taxonT j} = treeValues ⟨{i,j}, card_pair ne⟩ := by
  rw [actual_height (A := treeAnc) (g := treeLevel) (by decide) (by decide) (by decide) (by decide)]
  simp [treeValues, tableHeight]

private def competitor (p : TaxonPair) : ℕ := if p.1 = {1,2} then 3 else treeValues p

-- Decide adjacency once on these six unordered pairs using the production arc definition.
private instance : DecidableRel (precedence input).Adj := fun p q => by
  change Decidable (∃ i j k : Taxon, input i j k ∧ p.1 = {i,j} ∧ (q.1 = {i,k} ∨ q.1 = {j,k}))
  unfold input
  infer_instance

-- In the production IP, both assignments are feasible. Only bc changes, from 2 to 3.
set_option maxRecDepth 8192 in
example : Feasible (precedence input) 3 treeValues ∧ Feasible (precedence input) 3 competitor ∧
    (∑ p, treeValues p) = 14 ∧ (∑ p, competitor p) = 15 := by
  unfold Feasible
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide

-- Figure 6: the network has nine vertices (one reticulation), the tree seven. On their
-- four labelled leaves all six pair heights nevertheless agree. Labels 0,1,2,3 are j,k,i,l.
private def figSix : Rows 9 := #[[],[0],[1],[2],[0,2],[3],[3],[4],[1]]
private def figSixAnc : Rows 9 := #[[0],[0,1],[0,1,2],[0,1,2,3],[0,1,2,4],
  [0,1,2,3,5],[0,1,2,3,6],[0,1,2,4,7],[0,1,8]]
private def figSixLevel : Fin 9 → ℕ := level #[0,1,2,3,3,4,4,4,2]
private def taxonN (x : Fin 4) : Fin 9 := ⟨x.val + 5, by omega⟩

example : ¬ Nonempty (Fin 7 ≃ Fin 9) ∧ ∀ i j : Fin 4, i ≠ j →
    height (graph tree) 0 {taxonT i, taxonT j} = height (graph figSix) 0 {taxonN i, taxonN j} := by
  constructor
  · rintro ⟨e⟩
    have h := Fintype.card_congr e
    simp at h
  · have ht := actual_height (P := tree) (A := treeAnc) (g := treeLevel)
      (by decide) (by decide) (by decide) (by decide)
    have hn := actual_height (P := figSix) (A := figSixAnc) (g := figSixLevel)
      (by decide) (by decide) (by decide) (by decide)
    simp only [ht, hn]
    decide
