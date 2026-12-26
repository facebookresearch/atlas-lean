/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.GraphicalModels.MarkovFactorization
public import CSLibExt.MachineLearning.GraphicalModels.PCSkeleton
public import Mathlib.Data.List.MinMax

/-!
# Forward–backward Markov blanket search for disease SNPs

The vertices other than disease status `T` represent SNPs. The oracle decides which SNPs
are dependent on `T`; a score ranks those SNPs at each forward step. The score need not
separate parents from false positives: the backward phase does that by testing subsets.

`MarkovBlanketSearch.correct` uses only the graph of the Bayesian network. The nonnegative
weight `J` on assignments need not be given as a product of conditional probabilities.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.MarkovBlanketSearch

open Cslib.MachineLearning.GraphicalModels MetaMathlibExt.FiniteWeight Finset

variable {n : ℕ} {γ : Type*} [LinearOrder γ]

/-- Starting at `S`, add a highest-scoring remaining SNP dependent on `T` given the
current set, breaking ties by least index. Stop when none qualifies or after `fuel` additions. -/
def forward (O : CIOracle n) (T : Fin n) (score : Finset (Fin n) → Fin n → γ) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | fuel + 1, S =>
    let eligible := (List.finRange n).filter fun X =>
      decide (X ≠ T ∧ X ∉ S ∧ ¬ O.Indep T X S)
    match eligible.argmax (score S) with
    | none => S
    | some X => forward O T score fuel (insert X S)

/-- Grow from the empty set, then discard every candidate `X` for which some subset of
its fellow candidates makes `T` and `X` independent according to `O`. -/
def search (O : CIOracle n) (T : Fin n) (score : Finset (Fin n) → Fin n → γ) :
    Finset (Fin n) :=
  let S := forward O T score n ∅
  S.filter fun X => ∀ Z ∈ (S.erase X).powerset, ¬ O.Indep T X Z

private theorem forward_stops (O : CIOracle n) (T : Fin n)
    (score : Finset (Fin n) → Fin n → γ) (fuel : ℕ) (S : Finset (Fin n))
    (hT : T ∉ S) (hsize : n ≤ S.card + fuel) :
    T ∉ forward O T score fuel S ∧
      ∀ X, X ≠ T → X ∉ forward O T score fuel S → O.Indep T X (forward O T score fuel S) := by
  induction fuel generalizing S with
  | zero =>
    have hlt := card_lt_univ_of_notMem hT
    rw [Fintype.card_fin] at hlt
    omega
  | succ fuel ih =>
    rw [forward]
    dsimp only
    split
    · rename_i hnone
      refine ⟨hT, ?_⟩
      intro X hXT hX
      by_contra hdep
      have hempty := List.argmax_eq_none.mp hnone
      exact List.not_mem_nil (a := X) (hempty ▸ List.mem_filter.mpr
        ⟨List.mem_finRange X, decide_eq_true ⟨hXT, hX, hdep⟩⟩)
    · rename_i X hsome
      have hx := List.argmax_mem hsome
      obtain ⟨hne, hnew, -⟩ := of_decide_eq_true (List.mem_filter.mp hx).2
      apply ih (insert X S) (by simp [hne.symm, hT])
      rw [card_insert_of_notMem hnew]
      omega

variable {α β : Type*} [Fintype β] {b : BayesNet α n} {J : (Fin n → β) → ℝ}

private theorem shielding (hJ : ∀ x, 0 ≤ J x) (hf : b.Faithful J) (T X : Fin n)
    (hXT : X ≠ T) (S : Finset (Fin n)) (hsub : b.markovBlanket T ⊆ S)
    (hout : X ∉ S) : CondIndep J {T} {X} ↑S := by
  have hX : X ∉ b.markovBlanket T := fun hx => hout (hsub hx)
  by_cases hT : T ∈ S
  · intro x
    rw [Set.union_assoc, Set.singleton_union, Set.insert_eq_of_mem (Set.mem_union_right _
      (mem_coe.mpr hT)), Set.singleton_union (a := T), Set.insert_eq_of_mem (mem_coe.mpr hT),
      mul_comm]
  let W := S \ b.markovBlanket T
  have hd : Disjoint ({X} ∪ W) {T} := by
    simp [disjoint_singleton_right, W, hXT.symm, hT]
  have hdM : Disjoint ({X} ∪ W) (b.markovBlanket T) := by
    rw [Finset.disjoint_union_left, disjoint_singleton_left]
    exact ⟨hX, Finset.disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2⟩
  have hjoint := (hf {T} ({X} ∪ W) (b.markovBlanket T) hd.symm
    (disjoint_singleton_left.mpr (b.not_mem_markovBlanket_self T)) hdM).mpr (by
      rw [coe_singleton]
      intro i hi j hj p hp
      apply b.dSeparated_markovBlanket T i hi j _ p hp
      have hjT : j ≠ T := fun e => disjoint_singleton_right.mp hd (e ▸ mem_coe.mp hj)
      have hjM := Finset.disjoint_left.mp hdM (mem_coe.mp hj)
      simp [hjT, hjM])
  have h := condIndep_symm (condIndep_weak_union hJ (condIndep_symm hjoint) hd)
  simpa only [W, union_sdiff_of_subset hsub, coe_singleton] using h

/-- For any nonnegative weight `J` on finite discrete assignments faithful to the DAG of `b`:

* Two distinct vertices are adjacent iff they are dependent given every set excluding both.
* If the blanket of `T` contains only parents, every member is dependent on `T` given any
  set excluding the pair.
* Every SNP outside the blanket is independent of `T` given any superset of the blanket
  that excludes the SNP.
* If `T` has no children, its blanket is its parent set, and for every dependence ranking
  and every oracle correct on endpoint-free queries about `T`, `search` returns that set.

Source: [B. Han, X.-W. Chen and Z. Talebizadeh,
*FEPI-MB: identifying SNPs-disease association using a Markov Blanket-based approach*
(Definition 1 and Theorems 1–5)][han2011fepimb] (not read; unverified). -/
theorem correct (hJ : ∀ x, 0 ≤ J x) (hf : b.Faithful J) (T : Fin n) :
    (∀ X Y, X ≠ Y → (b.Adj X Y ↔
      ∀ S : Finset (Fin n), X ∉ S → Y ∉ S → ¬ CondIndep J {X} {Y} ↑S)) ∧
    (b.markovBlanket T ⊆ parentSet b.pa T → ∀ X ∈ b.markovBlanket T,
      ∀ S : Finset (Fin n), T ∉ S → X ∉ S → ¬ CondIndep J {T} {X} ↑S) ∧
    (∀ X, X ≠ T → ∀ S : Finset (Fin n),
      b.markovBlanket T ⊆ S → X ∉ S → CondIndep J {T} {X} ↑S) ∧
    ((∀ X, ¬ b.Edge T X) → b.markovBlanket T = parentSet b.pa T ∧
      ∀ (O : CIOracle n) (score : Finset (Fin n) → Fin n → γ),
        (∀ X, X ≠ T → ∀ S : Finset (Fin n), T ∉ S → X ∉ S →
          (O.Indep T X S ↔ CondIndep J {T} {X} ↑S)) → search O T score = parentSet b.pa T) := by
  refine ⟨?_, ?_, shielding hJ hf T, ?_⟩
  · intro X Y hne
    refine ⟨fun hadj S => hf.adjacencyFaithful X Y S hadj, ?_⟩
    intro hall
    by_contra hn
    have hmiss : ¬ (pcAdjacency (lawOracle J)).skeleton.Adj X Y := by
      rwa [pcAdjacency_skeleton_eq hf.markovOracle hf.adjacencyFaithful, b.skeleton_adj]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hi, hx, hy⟩ := pcAdjacency_sepset _ hlt hmiss
      exact hall _ hx hy hi
    · obtain ⟨hi, hy, hx⟩ := pcAdjacency_sepset _ hgt (fun h => hmiss h.symm)
      exact hall _ hx hy (symmetric_lawOracle J Y X _ hi)
  · intro hpa X hX S
    exact hf.adjacencyFaithful T X S (Or.inr (mem_parentSet.mp (hpa hX)))
  · intro hsink
    have heq : b.markovBlanket T = parentSet b.pa T := by
      ext X
      rw [b.mem_markovBlanket, mem_parentSet]
      change (X ≠ T ∧ (b.Edge X T ∨ _)) ↔ b.Edge X T
      simp only [hsink, false_and, exists_false, or_false]
      exact and_iff_right_of_imp fun h => ne_of_lt (h.lt b)
    refine ⟨heq, ?_⟩
    intro O score htest
    let S := forward O T score n ∅
    obtain ⟨hT, hstop⟩ := forward_stops O T score n ∅ (by simp) (by simp)
    have hparent : ∀ X ∈ parentSet b.pa T, ∀ Z : Finset (Fin n),
        T ∉ Z → X ∉ Z → ¬ O.Indep T X Z := by
      intro X hX Z ht hx hi
      exact hf.adjacencyFaithful T X Z (Or.inr (mem_parentSet.mp hX)) ht hx
        ((htest X (ne_of_lt (lt_of_mem_parentSet hX)) Z ht hx).mp hi)
    have hsub : parentSet b.pa T ⊆ S := by
      intro X hX
      by_contra hout
      exact hparent X hX S hT hout (hstop X (ne_of_lt (lt_of_mem_parentSet hX)) hout)
    ext X
    rw [search, mem_filter]
    constructor
    · rintro ⟨hx, hkeep⟩
      by_contra hfalse
      have hne : X ≠ T := fun e => hT (e ▸ hx)
      have hm : X ∉ b.markovBlanket T := by rwa [heq]
      have hms : b.markovBlanket T ⊆ S := heq ▸ hsub
      apply hkeep _ (mem_powerset.mpr (subset_erase.mpr ⟨hms, hm⟩))
      exact (htest X hne _ (b.not_mem_markovBlanket_self T) hm).mpr
        (shielding hJ hf T X hne _ (Subset.refl _) hm)
    · intro hp
      refine ⟨hsub hp, ?_⟩
      intro Z hZ
      obtain ⟨hz, hx⟩ := subset_erase.mp (mem_powerset.mp hZ)
      exact hparent X hp Z (fun ht => hT (hz ht)) hx

end Domains.Biology.StatisticalGenetics.MarkovBlanketSearch
