/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Selective false discovery rate and TreeBH

A `HypothesisTree` has a single root, possibly tested, and arbitrary finite families of
children. We keep the realized rejections as one set of vertices. This lets the same
`selectiveError` and `selectiveFDR` describe TreeBH and other hierarchical procedures.
The law of the rejection set suffices: the sample space of p-values need not be finite.

`selectiveError_eq_sum` gives the weighted sum of the selected families' false discovery
proportions. A branch that ends early contributes zero; weights are not renormalized.
`treeBH` uses a different path product: each ancestor contributes the fraction of its
children that were rejected, rather than the reciprocal of the rejection count.

## References

The ATLAS page *Selective false discovery rate and the TreeBH procedure* credits
[M. Bogomolov, C. B. Peterson, Y. Benjamini and C. Sabatti, *Hypotheses on a tree: new
error rates and testing strategies*
(§§2–4.1, equations (1)–(2))][bogomolov2021tree] (not read; unverified).
-/

public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory

/-- A rooted tree of `m` hypotheses, numbered independently of their levels. Edges point
from parent to child and increase the level by one from level zero at the root. The true
nulls are closed under descent; the converse is not required. -/
structure HypothesisTree (m : ℕ) where
  graph : Digraph (Fin m)
  root : Fin m
  rooted : graph.IsRootedTree root
  level : Fin m → ℕ
  level_root : level root = 0
  level_child : ∀ ⦃i j⦄, graph.Adj i j → level j = level i + 1
  nulls : Finset (Fin m)
  null_child : ∀ ⦃i j⦄, graph.Adj i j → i ∈ nulls → j ∈ nulls

namespace HypothesisTree

variable {m : ℕ} (T : HypothesisTree m)

/-- The family indexed by `i`: all its immediate children. -/
noncomputable def family (i : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (T.graph.Adj i)

/-- The strict ancestors of `i`, including the root unless `i` itself is the root. -/
noncomputable def ancestors (i : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun j => Relation.TransGen T.graph.Adj j i

/-- A hierarchical rejection set contains the parent of every rejected nonroot hypothesis. -/
def IsHierarchical (R : Finset (Fin m)) : Prop :=
  ∀ ⦃i j⦄, T.graph.Adj i j → j ∈ R → i ∈ R

/-- The hypotheses rejected at level `n` in the realization `R`. -/
def selected (R : Finset (Fin m)) (n : ℕ) : Finset (Fin m) :=
  R.filter fun i => T.level i = n

/-- The selective error at `i` for a target `d` levels below it. A rejected node at the
target contributes its true-null indicator. Above the target, average over rejected
children, assigning zero to an empty average. Unrejected nodes contribute zero. -/
noncomputable def selectiveError (R : Finset (Fin m)) : ℕ → Fin m → ℝ
  | 0, i => if i ∈ R ∧ i ∈ T.nulls then 1 else 0
  | d + 1, i =>
    let S := R ∩ T.family i
    if i ∈ R then (∑ j ∈ S, selectiveError R d j) / S.card else 0

/-- Selective FDR at level `ℓ` is the expected root error under a probability law on
hierarchical rejection sets. At level zero it is the probability of falsely rejecting the
root. If the root is rejected almost surely, the level-one value is the ordinary FDR of
its children.

Source: ATLAS, *Selective false discovery rate and the TreeBH procedure*, selective error rate. -/
noncomputable def selectiveFDR (μ : ProbabilityMeasure {R // T.IsHierarchical R}) (ℓ : ℕ) : ℝ :=
  ∫ R, T.selectiveError R.val ℓ T.root ∂(μ : Measure {R // T.IsHierarchical R})

/-- For any rejection set `R`, the weight of the family indexed by `i` is the reciprocal
of the product, over the strict ancestors of `i`, of the number of children each has in
`R`. The weight is zero if the product is zero and one at the root (empty product). -/
noncomputable def familyWeight (R : Finset (Fin m)) (i : Fin m) : ℝ :=
  1 / ∏ j ∈ T.ancestors i, ((R ∩ T.family j).card : ℝ)

/-! ### Public equations for family membership, selection and selective error -/

@[simp] theorem mem_family {i j : Fin m} : j ∈ T.family i ↔ T.graph.Adj i j := by
  simp [family]

theorem mem_ancestors {i j : Fin m} : j ∈ T.ancestors i ↔ Relation.TransGen T.graph.Adj j i := by
  simp [ancestors]

theorem isHierarchical_iff (R : Finset (Fin m)) : T.IsHierarchical R ↔
    ∀ ⦃i j⦄, T.graph.Adj i j → j ∈ R → i ∈ R := Iff.rfl

theorem selected_eq_filter (R : Finset (Fin m)) (n : ℕ) :
    T.selected R n = R.filter fun i => T.level i = n := by
  rw [selected]

theorem selectiveError_zero (R : Finset (Fin m)) (i : Fin m) :
    T.selectiveError R 0 i = if i ∈ R ∧ i ∈ T.nulls then 1 else 0 := by
  rw [selectiveError]

theorem selectiveError_succ (R : Finset (Fin m)) (d : ℕ) (i : Fin m) :
    T.selectiveError R (d + 1) i = if i ∈ R then
      (∑ j ∈ R ∩ T.family i, T.selectiveError R d j) / (R ∩ T.family i).card else 0 := by
  rw [selectiveError]

theorem selectiveFDR_eq_integral (μ : ProbabilityMeasure {R // T.IsHierarchical R}) (ℓ : ℕ) :
    T.selectiveFDR μ ℓ =
      ∫ R, T.selectiveError R.val ℓ T.root ∂(μ : Measure {R // T.IsHierarchical R}) := by
  rw [selectiveFDR]

theorem familyWeight_eq (R : Finset (Fin m)) (i : Fin m) :
    T.familyWeight R i = 1 / ∏ j ∈ T.ancestors i, ((R ∩ T.family j).card : ℝ) := by
  rw [familyWeight]

/-! ### False discovery proportions and the weighted sum -/

/-- One generation of selective error at a rejected parent is its family's ordinary FDP. -/
theorem selectiveError_one (R : Finset (Fin m)) {i : Fin m} (hi : i ∈ R) :
    T.selectiveError R 1 i = falseDiscoveryProportion T.nulls (R ∩ T.family i) := by
  rw [selectiveError, falseDiscoveryProportion]
  simp only [hi, ite_true]
  let S := R ∩ T.family i
  have hsum : ∑ j ∈ S, T.selectiveError R 0 j = ((S ∩ T.nulls).card : ℝ) := by
    simp only [selectiveError, Finset.sum_boole]
    rw [Finset.filter_congr (q := fun j => j ∈ T.nulls) (fun j hj =>
      and_iff_right (Finset.mem_inter.mp hj).1), Finset.filter_mem_eq_inter]
  rw [hsum]
  change ((S ∩ T.nulls).card : ℝ) / S.card = ((S ∩ T.nulls).card : ℝ) / max (S.card : ℝ) 1
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr h
    rw [max_eq_left hc]

/-- Let `μ` be a probability law on hierarchical rejection sets of the hypothesis tree
`T`. If the root is rejected almost surely under `μ`, the level-one selective FDR equals
the expected false discovery proportion among rejected children of the root, with
proportion zero when no child is rejected. -/
theorem selectiveFDR_one (μ : ProbabilityMeasure {R // T.IsHierarchical R})
    (hroot : ∀ᵐ R ∂(μ : Measure {R // T.IsHierarchical R}), T.root ∈ R.val) :
    T.selectiveFDR μ 1 = ∫ R, falseDiscoveryProportion T.nulls (R.val ∩ T.family T.root)
      ∂(μ : Measure {R // T.IsHierarchical R}) := by
  apply integral_congr_ae
  filter_upwards [hroot] with R hR using T.selectiveError_one R.val hR

private theorem parent_unique {i j k : Fin m} (hi : T.graph.Adj i k) (hj : T.graph.Adj j k) :
    i = j := by
  have hk : k ≠ T.root := fun h => T.rooted.2.1 i (h ▸ hi)
  exact (T.rooted.2.2.1 k hk).unique hi hj

/-- The root has no strict ancestors. -/
@[simp] theorem ancestors_root : T.ancestors T.root = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, _, hj⟩ := Relation.TransGen.tail'_iff.mp (Finset.mem_filter.mp hi).2
  exact T.rooted.2.1 j hj

/-- The strict ancestors of a child are its parent and the parent's strict ancestors. -/
theorem ancestors_child {i j : Fin m} (h : T.graph.Adj i j) :
    T.ancestors j = insert i (T.ancestors i) := by
  ext k
  simp only [ancestors, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hkj⟩ | ⟨hku, huj⟩)
    · exact Or.inl (T.parent_unique hkj h)
    · exact Or.inr (T.parent_unique huj h ▸ hku)
  · rintro (rfl | hki)
    · exact .single h
    · exact hki.tail h

private theorem weight_child (R : Finset (Fin m)) {i j : Fin m} (h : T.graph.Adj i j) :
    T.familyWeight R j = T.familyWeight R i / (R ∩ T.family i).card := by
  classical
  have hi : i ∉ T.ancestors i := fun hi => T.rooted.1 i (Finset.mem_filter.mp hi).2
  rw [familyWeight, T.ancestors_child h, Finset.prod_insert hi, familyWeight, div_div, mul_comm]

private theorem selected_succ (R : Finset (Fin m)) (hR : T.IsHierarchical R) (n : ℕ) :
    T.selected R (n + 1) = (T.selected R n).biUnion fun i => R ∩ T.family i := by
  ext j
  simp only [selected, family, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hn⟩
    have hjr : j ≠ T.root := by rintro rfl; simp [T.level_root] at hn
    obtain ⟨i, hij, _⟩ := T.rooted.2.2.1 j hjr
    exact ⟨i, ⟨hR hij hj, Nat.succ.inj ((T.level_child hij).symm.trans hn)⟩, hj, hij⟩
  · rintro ⟨i, ⟨_, hi⟩, hj, hij⟩
    exact ⟨hj, by rw [T.level_child hij, hi]⟩

private theorem error_at_level (R : Finset (Fin m)) (hR : T.IsHierarchical R) (n d : ℕ) :
    T.selectiveError R (n + d) T.root =
      ∑ i ∈ T.selected R n, T.familyWeight R i * T.selectiveError R d i := by
  induction n generalizing d with
  | zero =>
    have hs : T.selected R 0 = if T.root ∈ R then {T.root} else ∅ := by
      have hr (i : Fin m) : T.level i = 0 ↔ i = T.root := by
        refine ⟨fun hi => by_contra fun h => ?_, fun h => h ▸ T.level_root⟩
        obtain ⟨j, hj, _⟩ := T.rooted.2.2.1 i h
        simp [T.level_child hj] at hi
      ext i
      by_cases h : T.root ∈ R <;> simp [selected, hr, h] <;> grind
    rw [Nat.zero_add, hs]
    by_cases h : T.root ∈ R
    · simp [h, familyWeight]
    · cases d <;> simp [selectiveError, h]
  | succ n ih =>
    classical
    have hd : (↑(T.selected R n) : Set (Fin m)).PairwiseDisjoint (fun i => R ∩ T.family i) := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      exact fun k hki hkj => hij (T.parent_unique
        (Finset.mem_filter.mp (Finset.mem_inter.mp hki).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hkj).2).2)
    rw [Nat.succ_add, ← Nat.add_succ, ih, T.selected_succ R hR, Finset.sum_biUnion hd]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [selectiveError, (Finset.mem_filter.mp hi).1, ite_true, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [T.weight_child R (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2,
      div_mul_eq_mul_div, mul_div_assoc]

/-- Suppose the rejection set `R` is hierarchical: the parent of each rejected nonroot
hypothesis is also rejected. At target level `n + 1`, the root error is the sum over
parents rejected at level `n` of each family's FDP divided by the product of the
rejected-child counts of that parent's strict ancestors. The empty sum is zero.

Source: ATLAS, *Selective false discovery rate and the TreeBH procedure*, weighted identity. -/
theorem selectiveError_eq_sum (R : Finset (Fin m)) (hR : T.IsHierarchical R) (n : ℕ) :
    T.selectiveError R (n + 1) T.root = ∑ i ∈ T.selected R n,
      T.familyWeight R i * falseDiscoveryProportion T.nulls (R ∩ T.family i) := by
  rw [T.error_at_level R hR n 1]
  exact Finset.sum_congr rfl fun _ hi => by rw [T.selectiveError_one R (Finset.mem_filter.mp hi).1]

/-- The optional Simes parent p-value for a nonempty family: the minimum of the ordered
child p-values multiplied by family size and divided by one-based rank. -/
noncomputable def simesPValue (p : Fin m → ℝ) (i : Fin m) (h : (T.family i).Nonempty) : ℝ :=
  let F := T.family i
  let v := p ∘ F.orderEmbOfFin rfl
  Finset.univ.inf' ⟨⟨0, Finset.card_pos.mpr h⟩, Finset.mem_univ _⟩ fun j : Fin F.card =>
    v (Tuple.sort v j) * F.card / ((j.val : ℝ) + 1)

/-- Working level for testing the children of `i` at target `q`: multiply `q` by the
fraction of children rejected at each strict ancestor of `i`. At the root this is `q`. -/
noncomputable def workingLevel (R : Finset (Fin m)) (q : ℝ) (i : Fin m) : ℝ :=
  (∏ j ∈ T.ancestors i, ((R ∩ T.family j).card : ℝ) / (T.family j).card) * q

/-- TreeBH rejections through level `L`, with p-values `p` and targets `q`. The root is
rejected automatically unless `testRoot` is true, in which case it must pass `q 0`.
For each rejected level-`n` parent run Benjamini–Hochberg on its children at the working
level for `q (n + 1)`, mapping local ranks back to vertices. An empty selected level
generates no further tests. Simes combination is optional, not imposed on `p`.

Source: ATLAS, *Selective false discovery rate and the TreeBH procedure*, steps 1–2. -/
noncomputable def treeBH (p : Fin m → ℝ) (q : ℕ → ℝ) (testRoot : Bool) : ℕ → Finset (Fin m)
  | 0 => if testRoot = false ∨ p T.root ≤ q 0 then {T.root} else ∅
  | n + 1 =>
    let R := treeBH p q testRoot n
    R ∪ (T.selected R n).biUnion fun i =>
      let e := (T.family i).orderEmbOfFin rfl
      (bhRejections (T.workingLevel R (q (n + 1)) i) (p ∘ e)).image e

/-! ### Public equations for the Simes combination and TreeBH -/

theorem simesPValue_eq (p : Fin m → ℝ) (i : Fin m) (h : (T.family i).Nonempty) :
    T.simesPValue p i h =
      let F := T.family i
      let v := p ∘ F.orderEmbOfFin rfl
      Finset.univ.inf' ⟨⟨0, Finset.card_pos.mpr h⟩, Finset.mem_univ _⟩ fun j : Fin F.card =>
        v (Tuple.sort v j) * F.card / ((j.val : ℝ) + 1) := by
  rw [simesPValue]

theorem workingLevel_eq (R : Finset (Fin m)) (q : ℝ) (i : Fin m) :
    T.workingLevel R q i =
      (∏ j ∈ T.ancestors i, ((R ∩ T.family j).card : ℝ) / (T.family j).card) * q := by
  rw [workingLevel]

theorem treeBH_zero (p : Fin m → ℝ) (q : ℕ → ℝ) (testRoot : Bool) :
    T.treeBH p q testRoot 0 = if testRoot = false ∨ p T.root ≤ q 0 then {T.root} else ∅ := by
  rw [treeBH]

theorem treeBH_succ (p : Fin m → ℝ) (q : ℕ → ℝ) (testRoot : Bool) (n : ℕ) :
    T.treeBH p q testRoot (n + 1) =
      let R := T.treeBH p q testRoot n
      R ∪ (T.selected R n).biUnion fun i =>
        let e := (T.family i).orderEmbOfFin rfl
        (bhRejections (T.workingLevel R (q (n + 1)) i) (p ∘ e)).image e := by
  rw [treeBH]

/-- TreeBH rejects a nonroot hypothesis only if it rejected the parent. -/
theorem isHierarchical_treeBH (p : Fin m → ℝ) (q : ℕ → ℝ) (testRoot : Bool) (L : ℕ) :
    T.IsHierarchical (T.treeBH p q testRoot L) := by
  induction L with
  | zero =>
    intro i j hij hj
    rw [treeBH] at hj
    split at hj
    · exact (T.rooted.2.1 i (Finset.mem_singleton.mp hj ▸ hij)).elim
    · contradiction
  | succ n ih =>
    intro i j hij hj
    rw [treeBH] at hj ⊢
    apply Finset.mem_union_left
    rcases Finset.mem_union.mp hj with hj | hj
    · exact ih hij hj
    obtain ⟨k, hk, hj⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    classical
    have hka := (T.family k).orderEmbOfFin_mem rfl a
    rw [T.parent_unique hij (Finset.mem_filter.mp hka).2]
    exact (Finset.mem_filter.mp hk).1

end HypothesisTree

end MathlibExt.Probability.Statistics.MultipleTesting
