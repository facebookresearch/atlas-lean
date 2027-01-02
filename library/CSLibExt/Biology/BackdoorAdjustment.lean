/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.JointBackdoorAdjustment

/-!
# Joint back-door adjustment with node-specific state spaces

A causal DAG whose nodes have their own finite nonempty state spaces `α k` is encoded as a
causal Bayesian network on the tagged disjoint union `Σ k, α k` (`taggedBayesNet`). Every table
of that network puts all its mass on states tagged by its own node, so incorrectly tagged
configurations have probability zero, observationally and under interventions at correctly tagged
values. Sums over the typed configurations `(k : Fin n) → α k` are therefore the marginals of the
tagged network, and `joint_backdoor_adjustment` follows from the back-door formula for sets
`Cslib.MachineLearning.GraphicalModels.BayesNet.backdoor_adjustment_finset`, summed over the
strata of the adjustment set.

## Main results

* `taggedBayesNet`: the tagged encoding of a network with node-specific state spaces.
* `joint_backdoor_adjustment`: the back-door formula for joint treatment and outcome
  assignments.

## References

* J. Pearl, *Causal diagrams for empirical research*, Biometrika 82(4) (1995), 669–688.
-/

@[expose] public section

namespace WantedExt.Biology.BackdoorAdjustmentWanted

open Cslib.MachineLearning.GraphicalModels Convexity Finset

open Classical in
/-- Embed node-specific state spaces in their tagged disjoint union. At correctly tagged
parent tuples the table is pushed forward by the node's inclusion; at other tuples it is
a point mass at a fixed state of that node. The parent lists are unchanged. -/
noncomputable def taggedBayesNet {n : ℕ} (α : Fin n → Type*)
    [∀ k, Nonempty (α k)] (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k)) : BayesNet (Σ k, α k) n where
  pa := pa
  cpt k u :=
    if h : ∀ j : pa k, (u j).1 = Fin.castLE k.2.le j.1 then
      (cpt k (fun j => (h j) ▸ (u j).2)).map (Sigma.mk k)
    else StdSimplex.single ⟨k, Classical.arbitrary (α k)⟩

section Tagged

variable {n : ℕ} {α : Fin n → Type*}

/-- The tagged configuration of a typed configuration. -/
private def tag (x : (k : Fin n) → α k) : Fin n → Σ k, α k := fun k => ⟨k, x k⟩

private lemma tag_apply_eq_iff {x y : (k : Fin n) → α k} {i : Fin n} :
    tag x i = tag y i ↔ x i = y i := by
  simp [tag]

private lemma tag_injective : Function.Injective (tag (α := α)) := fun _ _ h =>
  funext fun k => tag_apply_eq_iff.1 (congrFun h k)

/-- Every table of the tagged network gives weight zero to states tagged by another node. -/
private lemma cpt_weights_eq_zero [∀ k, Nonempty (α k)] {pa : (k : Fin n) → Finset (Fin k)}
    {cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) → StdSimplex ℝ (α k)}
    (k : Fin n) (u) {y : Σ k, α k} (hy : y.1 ≠ k) :
    ((taggedBayesNet α pa cpt).cpt k u).weights y = 0 := by
  classical
  simp only [taggedBayesNet]
  split_ifs with h
  · rw [StdSimplex.weights_map]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨i, hi⟩
    exact hy (by rw [← hi])
  · rw [StdSimplex.weights_single]
    exact Finsupp.single_eq_of_ne fun h' => hy (by rw [h'])

private lemma joint_eq_zero [∀ k, Nonempty (α k)] {pa : (k : Fin n) → Finset (Fin k)}
    {cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) → StdSimplex ℝ (α k)}
    [Nonempty (Σ k, α k)] {y : Fin n → Σ k, α k} (hy : ∃ k, (y k).1 ≠ k) :
    (taggedBayesNet α pa cpt).joint y = 0 := by
  obtain ⟨k, hk⟩ := hy
  rw [BayesNet.joint_eq_prod]
  exact prod_eq_zero (mem_univ k) (cpt_weights_eq_zero k _ hk)

private lemma joint_mutilateSet_eq_zero [∀ k, Nonempty (α k)]
    {pa : (k : Fin n) → Finset (Fin k)}
    {cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) → StdSimplex ℝ (α k)}
    [Nonempty (Σ k, α k)] (A : Finset (Fin n)) {w : Fin n → Σ k, α k} (hw : ∀ k, (w k).1 = k)
    {y : Fin n → Σ k, α k} (hy : ∃ k, (y k).1 ≠ k) :
    ((taggedBayesNet α pa cpt).mutilateSet A w).joint y = 0 := by
  classical
  obtain ⟨k, hk⟩ := hy
  rw [BayesNet.joint_mutilateSet]
  refine prod_eq_zero (mem_univ k) ?_
  split_ifs with hkA hyw
  · exact absurd (by rw [hyw, hw]) hk
  · rfl
  · exact cpt_weights_eq_zero k _ hk

/-- A sum over tagged configurations of a function vanishing at incorrectly tagged ones is the sum
over typed configurations. -/
private lemma sum_tag [∀ k, Fintype (α k)] (L : (Fin n → Σ k, α k) → ℝ)
    (hL : ∀ y, (∃ k, (y k).1 ≠ k) → L y = 0) (p : (Fin n → Σ k, α k) → Prop)
    [DecidablePred p] :
    ∑ y with p y, L y = ∑ x : (k : Fin n) → α k with p (tag x), L (tag x) := by
  classical
  let e : ((k : Fin n) → α k) ↪ (Fin n → Σ k, α k) := ⟨tag, tag_injective⟩
  rw [show (∑ x : (k : Fin n) → α k with p (tag x), L (tag x)) =
      ∑ y ∈ (univ.filter fun x => p (tag x)).map e, L y from (sum_map _ e L).symm]
  symm
  refine sum_subset (fun y hy => ?_) (fun y hy hny => hL y ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
  · by_contra hall
    push Not at hall
    have htag : tag (fun k => cast (congrArg α (hall k)) (y k).2) = y := funext fun k =>
      Sigma.ext (hall k).symm (cast_heq _ _)
    refine hny (mem_map.2 ⟨fun k => cast (congrArg α (hall k)) (y k).2,
      mem_filter.2 ⟨mem_univ _, ?_⟩, htag⟩)
    rw [htag]
    exact (mem_filter.1 hy).2

open Classical in
/-- The marginal of such a function at a tagged configuration is a sum over typed
configurations. -/
private lemma marginal_tag [∀ k, Fintype (α k)] (L : (Fin n → Σ k, α k) → ℝ)
    (hL : ∀ y, (∃ k, (y k).1 ≠ k) → L y = 0) (S : Finset (Fin n)) (x₀ : (k : Fin n) → α k) :
    MetaMathlibExt.FiniteWeight.marginal L ↑S (tag x₀) =
      ∑ x : (k : Fin n) → α k with ∀ i ∈ S, x i = x₀ i, L (tag x) := by
  classical
  rw [marginal_coe, sum_tag L hL]
  exact sum_congr (filter_congr fun x _ => forall₂_congr fun i _ => tag_apply_eq_iff) fun _ _ =>
    rfl

end Tagged

set_option linter.unusedVariables false in
open Classical in
/-- **Joint back-door adjustment.** In a finite causal DAG with finite nonempty
node-specific state spaces, `cpt` gives a normalized nonnegative table for every parent
assignment, including unsupported ones. Observations have the product law `G.joint`;
the causal intervention is `G.mutilateSet A w`, whose truncated product law is
`BayesNet.joint_mutilateSet`.

For pairwise disjoint `A`, `B`, `Z` with `A` and `B` nonempty, assume the existing
back-door criterion for every treatment–outcome pair. It excludes descendants of treatments
from `Z` and blocks every incoming-first simple skeleton path, using collider/descendant
blocking. For the chosen joint treatment assignment `a`, require positivity of its joint
cell with each supported `z`. Then every joint outcome assignment `b` satisfies
`Pᵈᵒ(A=a)(B=b) = ∑_{z : P(Z=z)>0} P(Z=z) P(A=a,B=b,Z=z) / P(A=a,Z=z)`.
Zero-mass strata are omitted; empty `Z` has its single empty assignment of mass one.

The tagged encoding assigns zero probability to incorrectly tagged configurations, both
observationally and under interventions at original states, so the sums over typed
configurations recover the original heterogeneous-state probabilities without full support.
The action/observation test uses outgoing-arrow deletion (`BayesNet.cutOut`) and
d-separation (`BayesNet.DSeparated`), as in `BayesNet.doCalculus_rule2`.

Source: J. Pearl, "Causal diagrams for empirical research", Biometrika 82(4) (1995),
669–688, §3.1, Definition 3 (extension to sets), Theorem 1 and equation (6);
§4.3, Theorem 3, Rule 2, https://doi.org/10.1093/biomet/82.4.669. -/
public theorem joint_backdoor_adjustment {n : ℕ} (α : Fin n → Type*)
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (A B Z : Finset (Fin n)) (hAB : Disjoint A B) (hAZ : Disjoint A Z)
    (hBZ : Disjoint B Z) (hA : A.Nonempty) (hB : B.Nonempty)
    (a : (k : A) → α k.1) :
    letI : Nonempty (Σ k, α k) :=
      ⟨⟨hA.choose, Classical.arbitrary (α hA.choose)⟩⟩
    let G := taggedBayesNet α pa cpt
    let P := fun x : (k : Fin n) → α k => G.joint (fun k => ⟨k, x k⟩)
    ∀ (hbackdoor : ∀ i ∈ A, ∀ j ∈ B, G.BackdoorCriterion i j Z)
      (hpos : ∀ z : (k : Z) → α k.1,
        0 < (∑ x with (fun k : Z => x k.1) = z, P x) →
          0 < (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)),
    ∀ b : (k : B) → α k.1,
      let w : Fin n → (Σ k, α k) := fun k =>
        ⟨k, if h : k ∈ A then a ⟨k, h⟩ else Classical.arbitrary (α k)⟩
      (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b,
        (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) =
        ∑ z : (k : Z) → α k.1 with
            0 < (∑ x with (fun k : Z => x k.1) = z, P x),
          (∑ x with (fun k : Z => x k.1) = z, P x) *
            ((∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
                (fun k : Z => x k.1) = z, P x) /
              (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x)) := by
  intro G P hbackdoor hpos b w
  classical
  have : Nonempty (Σ k, α k) := ⟨⟨hA.choose, Classical.arbitrary (α hA.choose)⟩⟩
  -- the typed configuration with treatment `a`, outcome `b` and stratum `z`
  let x₀ : ((k : Z) → α k.1) → (k : Fin n) → α k := fun z k =>
    if h : k ∈ A then a ⟨k, h⟩ else if h : k ∈ B then b ⟨k, h⟩ else if h : k ∈ Z then z ⟨k, h⟩
      else Classical.arbitrary (α k)
  have hxA : ∀ z, ∀ i (hi : i ∈ A), x₀ z i = a ⟨i, hi⟩ := fun z i hi => by simp [x₀, hi]
  have hxB : ∀ z, ∀ i (hi : i ∈ B), x₀ z i = b ⟨i, hi⟩ := fun z i hi => by
    simp [x₀, hi, disjoint_right.1 hAB hi]
  have hxZ : ∀ z, ∀ i (hi : i ∈ Z), x₀ z i = z ⟨i, hi⟩ := fun z i hi => by
    simp [x₀, hi, disjoint_right.1 hAZ hi, disjoint_right.1 hBZ hi]
  have pA : ∀ z (x : (k : Fin n) → α k), (fun k : A => x k.1) = a ↔ ∀ i ∈ A, x i = x₀ z i :=
    fun z x => by
      simp only [funext_iff, Subtype.forall]
      exact forall₂_congr fun i hi => by rw [hxA z i hi]
  have pB : ∀ z (x : (k : Fin n) → α k), (fun k : B => x k.1) = b ↔ ∀ i ∈ B, x i = x₀ z i :=
    fun z x => by
      simp only [funext_iff, Subtype.forall]
      exact forall₂_congr fun i hi => by rw [hxB z i hi]
  have pZ : ∀ z (x : (k : Fin n) → α k), (fun k : Z => x k.1) = z ↔ ∀ i ∈ Z, x i = x₀ z i :=
    fun z x => by
      simp only [funext_iff, Subtype.forall]
      exact forall₂_congr fun i hi => by rw [hxZ z i hi]
  have hPvan : ∀ y : Fin n → Σ k, α k, (∃ k, (y k).1 ≠ k) → G.joint y = 0 := fun y hy =>
    joint_eq_zero hy
  have hwtag : ∀ k, (w k).1 = k := fun _ => rfl
  have hQvan : ∀ y : Fin n → Σ k, α k, (∃ k, (y k).1 ≠ k) → (G.mutilateSet A w).joint y = 0 :=
    fun y hy => joint_mutilateSet_eq_zero A hwtag hy
  have hP0 : ∀ x, 0 ≤ P x := fun x => G.toChain.joint_nonneg n _
  -- the sums of the statement as marginals of the tagged network
  have mZ : ∀ z, (∑ x with (fun k : Z => x k.1) = z, P x) =
      MetaMathlibExt.FiniteWeight.marginal G.joint ↑Z (tag (x₀ z)) := fun z => by
    rw [marginal_tag _ hPvan]
    exact sum_congr (filter_congr fun x _ => pZ z x) fun _ _ => rfl
  have mAZ : ∀ z, (∑ x with (fun k : A => x k.1) = a ∧ (fun k : Z => x k.1) = z, P x) =
      MetaMathlibExt.FiniteWeight.marginal G.joint ↑(A ∪ Z) (tag (x₀ z)) := fun z => by
    rw [marginal_tag _ hPvan]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [pA z, pZ z, ← forall_mem_union]
  have mABZ : ∀ z, (∑ x with (fun k : A => x k.1) = a ∧ (fun k : B => x k.1) = b ∧
      (fun k : Z => x k.1) = z, P x) =
      MetaMathlibExt.FiniteWeight.marginal G.joint ↑(B ∪ A ∪ Z) (tag (x₀ z)) := fun z => by
    rw [marginal_tag _ hPvan]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [pA z, pB z, pZ z]
    simp only [mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩ i ((hi | hi) | hi)
      exacts [h2 i hi, h1 i hi, h3 i hi]
    · intro h
      exact ⟨fun i hi => h i (Or.inl (Or.inr hi)), fun i hi => h i (Or.inl (Or.inl hi)),
        fun i hi => h i (Or.inr hi)⟩
  have hwx : ∀ z, G.mutilateSet A w = G.mutilateSet A (tag (x₀ z)) := fun z => by
    simp only [BayesNet.mutilateSet]
    congr 1
    funext j u
    split_ifs with hj
    · simp [w, tag, hj, hxA z j hj]
    · rfl
  have mBZ : ∀ z, (∑ x : (k : Fin n) → α k with (fun k : B => x k.1) = b ∧
      (fun k : Z => x k.1) = z, (G.mutilateSet A w).joint (fun k => ⟨k, x k⟩)) =
      MetaMathlibExt.FiniteWeight.marginal (G.mutilateSet A (tag (x₀ z))).joint ↑(B ∪ Z)
        (tag (x₀ z)) := fun z => by
    rw [← hwx z, marginal_tag _ hQvan]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [pB z, pZ z, ← forall_mem_union]
  -- split the left side over the strata and apply the formula in each
  rw [← sum_fiberwise (univ.filter fun x : (k : Fin n) → α k => (fun k : B => x k.1) = b)
    (fun (x : (k : Fin n) → α k) (k : Z) => x k.1)]
  rw [sum_filter_of_ne fun z _ hz => ?pos]
  case pos =>
    rw [mZ z] at hz ⊢
    refine lt_of_le_of_ne (MetaMathlibExt.FiniteWeight.marginal_nonneg
      (fun y => G.toChain.joint_nonneg n y) _ _) fun h0 => hz ?_
    rw [← h0, zero_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [filter_filter, mBZ z, mZ z, mABZ z, mAZ z]
  refine BayesNet.backdoor_adjustment_finset G hAB hAZ hBZ hB hbackdoor (tag (x₀ z)) fun h0 => ?_
  have h1 := hpos z (by
    rw [mZ z]
    exact lt_of_le_of_ne (MetaMathlibExt.FiniteWeight.marginal_nonneg
      (fun y => G.toChain.joint_nonneg n y) _ _) (Ne.symm h0))
  rw [mAZ z] at h1
  exact h1.ne'

end WantedExt.Biology.BackdoorAdjustmentWanted
