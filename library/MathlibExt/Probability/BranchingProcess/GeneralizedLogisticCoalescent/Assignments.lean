/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Families
import MathlibExt.Probability.Distributions.MultinomialFactorialMoment

/-!
# Counting lifts of a partition

Suppose the initial and later labels form prefix antichains and each later label has
a unique initial ancestor. Given a sample assignment to the initial labels inducing
`γ` and a refinement `β ≤ γ`, a lift inducing `β` chooses distinct descendants for the
blocks over each parent. Unchosen labels carry a common weight.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace ProbabilityTheory.SizeDependentBranching.Splitting

variable {I J K : Type}

private lemma count_lifts [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (p : J → I) (q : K → I) :
    Nat.card {e : K ↪ J // ∀ k, p (e k) = q k} =
      ∏ i, (univ.filter (fun j ↦ p j = i)).card.descFactorial
        (univ.filter (fun k ↦ q k = i)).card := by
  classical
  let a := (Fintype.equivFin J).symm
  let b := (Fintype.equivFin K).symm
  have h := card_embedding_comp_eq_prod_descFactorial (p ∘ a) (q ∘ b)
  have hc {A : Type} [Fintype A] {n : ℕ} (e : Fin n ≃ A) (f : A → I) (i : I) :
      (univ.filter fun j ↦ (f ∘ e) j = i).card = (univ.filter fun j ↦ f j = i).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquivOfSubtype (p := fun j ↦ f j = i))
  simp_rw [hc a p, hc b q] at h
  rw [← h, Nat.card_eq_fintype_card]
  symm
  refine Fintype.card_congr ((b.embeddingCongr a).subtypeEquiv fun e ↦ ?_)
  rw [← b.forall_congr_right]
  simp

private lemma weighted_lifts [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (p : J → I) (q : K → I) (z : ℝ≥0∞) :
    (Nat.card {e : K ↪ J // ∀ k, p (e k) = q k} : ℝ≥0∞) *
      z ^ (Fintype.card J - Fintype.card K) =
      ∏ i, ((univ.filter (fun j ↦ p j = i)).card.descFactorial
        (univ.filter (fun k ↦ q k = i)).card : ℝ≥0∞) *
        z ^ ((univ.filter (fun j ↦ p j = i)).card - (univ.filter (fun k ↦ q k = i)).card) := by
  rw [count_lifts, Nat.cast_prod, prod_mul_distrib, prod_pow_eq_pow_sum]
  by_cases he : ∀ i ∈ (univ : Finset I), (univ.filter (fun k ↦ q k = i)).card ≤
      (univ.filter (fun j ↦ p j = i)).card
  · rw [sum_tsub_distrib _ he, sum_card_fiberwise_eq_card_filter,
      sum_card_fiberwise_eq_card_filter]
    simp
  · push Not at he
    obtain ⟨i, hi, he⟩ := he
    rw [prod_eq_zero hi (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr he, Nat.cast_zero]),
      zero_mul, zero_mul]

local notation "Pop" => Finset (List ℕ)
local notation "Part" m => Finpartition (Finset.univ : Finset (Fin m))
variable {m : ℕ} {A Z : Pop} {γ β : Part m}

private noncomputable def block (γ : Part m) (i : Fin m) : γ.parts :=
  ⟨γ.part i, γ.part_mem.mpr (mem_univ _)⟩

private noncomputable def rep (γ : Part m) (b : γ.parts) : Fin m :=
  (γ.nonempty_of_mem_parts b.2).choose

private lemma rep_mem (γ : Part m) (b : γ.parts) : rep γ b ∈ b.val :=
  (γ.nonempty_of_mem_parts b.2).choose_spec

private lemma block_rep (γ : Part m) (b : γ.parts) : block γ (rep γ b) = b :=
  Subtype.ext (γ.part_eq_of_mem b.2 (rep_mem γ b))

private lemma same_block {x : Fin m → A} (ha : IsAntichain (@List.IsPrefix ℕ) ↑A) :
    ancestralPartition A (fun i ↦ (x i).val) = γ ↔
      ∀ i j, block γ i = block γ j ↔ x i = x j := by
  let δ := ancestralPartition A (fun i ↦ (x i).val)
  have hu (i) : ∃! a, a ∈ A ∧ a <+: (x i).val :=
    ⟨_, ⟨(x i).2, List.prefix_refl _⟩, fun _ h ↦ ha.eq h.1 (x i).2 h.2⟩
  have he (i j) : i ∈ δ.part j ↔ x i = x j := by
    rw [show δ = _ from rfl, mem_part_ancestralPartition_iff_of_unique hu]
    constructor
    · rintro ⟨a, h, hj, hi⟩
      exact Subtype.ext ((ha.eq h (x i).2 hi).symm.trans (ha.eq h (x j).2 hj))
    · intro e
      exact ⟨_, (x i).2, by rw [e], List.prefix_refl _⟩
  have hb (i j) : i ∈ γ.part j ↔ block γ i = block γ j := by
    rw [Subtype.ext_iff]
    exact γ.mem_part_iff_part_eq_part (mem_univ _) (mem_univ _)
  constructor
  · intro h i j
    rw [← hb, ← he]
    exact h ▸ Iff.rfl
  · intro h
    have eq (i) : δ.part i = γ.part i := by
      ext j
      rw [he, hb, h]
    apply Finpartition.ext
    change δ.parts = γ.parts
    ext b
    constructor
    · intro h
      obtain ⟨i, hi⟩ := δ.nonempty_of_mem_parts h
      rw [← δ.part_eq_of_mem h hi, eq, γ.part_mem]
      exact mem_univ _
    · intro h
      obtain ⟨i, hi⟩ := γ.nonempty_of_mem_parts h
      rw [← γ.part_eq_of_mem h hi, ← eq, δ.part_mem]
      exact mem_univ _


private def group (x : Fin m → A) (a : A) := univ.filter fun i ↦ x i = a

/-- Let `A` be a prefix antichain and `x : Fin m → A` an assignment inducing the ancestral
partition `γ`. For any extended nonnegative function `f` on sets of sample indices, the product
of `f` over the fibers of `x` equals the product over the blocks of `γ` times `f ∅` raised to
`A.card - γ.parts.card`. -/
lemma prod_blocks (ha : IsAntichain (@List.IsPrefix ℕ) ↑A) {x : Fin m → A}
    (hx : ancestralPartition A (fun i ↦ (x i).val) = γ) (f : Finset (Fin m) → ℝ≥0∞) :
    ∏ a : A, f (univ.filter (fun i ↦ x i = a)) =
      f ∅ ^ (A.card - γ.parts.card) * ∏ b ∈ γ.parts, f b := by
  have he := (same_block ha).mp hx
  let e := fun b : γ.parts ↦ x (rep γ b)
  have hi : Function.Injective e := by
    intro b c h
    simpa only [block_rep] using (he (rep γ b) (rep γ c)).mpr h
  have hg (b : γ.parts) : group x (e b) = b.val := by
    ext i
    rw [group, mem_filter, and_iff_right (mem_univ _), ← he i (rep γ b),
      block_rep, Subtype.ext_iff]
    exact γ.part_eq_iff_mem b.2
  have hu : univ.image e ⊆ (univ : Finset A) := subset_univ _
  change (∏ a : A, f (group x a)) = _
  rw [← prod_sdiff hu, prod_image hi.injOn, ← prod_coe_sort γ.parts f]
  simp_rw [hg]
  have hzero (a : A) (ha : a ∈ univ \ univ.image e) : group x a = ∅ := by
    refine filter_false_of_mem fun i _ hx ↦ (mem_sdiff.mp ha).2 ?_
    exact mem_image.mpr ⟨block γ i, mem_univ _,
      ((he _ _).mp (block_rep γ (block γ i))).trans hx⟩
  rw [prod_congr rfl (fun a ha ↦ congrArg f (hzero a ha)), prod_const,
    card_sdiff_of_subset hu, card_image_of_injective _ hi]
  simp

private lemma refinement (hβ : β ≤ γ) {x : Fin m → A}
    (hx : ∀ i j, block γ i = block γ j ↔ x i = x j) (b : β.parts) (i : Fin m) (hi : i ∈ b.val) :
    x i = x (rep β b) := by
  obtain ⟨c, hc, hb⟩ := hβ b.2
  exact (hx _ _).mp (Subtype.ext ((γ.part_eq_of_mem hc (hb hi)).trans
    (γ.part_eq_of_mem hc (hb (rep_mem β b))).symm))

private lemma child_blocks (hβ : β ≤ γ) {x : Fin m → A}
    (hx : ∀ i j, block γ i = block γ j ↔ x i = x j) (a : A) :
    (univ.filter (fun b : β.parts ↦ x (rep β b) = a)).card = blockCount β (group x a) := by
  have he (b : β.parts) : x (rep β b) = a ↔ b.val ⊆ group x a :=
    ⟨fun h i hi ↦ mem_filter.mpr ⟨mem_univ _, (refinement hβ hx b i hi).trans h⟩,
      fun h ↦ (mem_filter.mp (h (rep_mem β b))).2⟩
  simp_rw [he]
  have hs := sum_coe_sort β.parts (fun b ↦ if b ⊆ group x a then (1 : ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id, blockCount] using hs

private noncomputable def choiceEquiv (p : Z → A) (hz : IsAntichain (@List.IsPrefix ℕ) ↑Z)
    (hβ : β ≤ γ) {x : Fin m → A} (hx : ∀ i j, block γ i = block γ j ↔ x i = x j) :
    {y : Fin m → Z // p ∘ y = x ∧ ancestralPartition Z (fun i ↦ (y i).val) = β} ≃
      {e : β.parts ↪ Z // ∀ b, p (e b) = x (rep β b)} where
  toFun y := by
    have hy := (same_block hz).mp y.2.2
    refine ⟨⟨fun b ↦ y.val (rep β b), fun b c h ↦ ?_⟩, fun b ↦ congrFun y.2.1 (rep β b)⟩
    simpa only [block_rep] using (hy _ _).mpr h
  invFun e := by
    refine ⟨fun i ↦ e.val (block β i), funext fun i ↦ ?_, (same_block hz).mpr fun i j ↦ ?_⟩
    · exact (e.property _).trans
        (refinement hβ hx (block β i) i (β.mem_part_self.mpr (mem_univ _))).symm
    · exact ⟨congrArg e.val, fun h ↦ e.val.injective h⟩
  left_inv y := Subtype.ext (funext fun i ↦ ((same_block hz).mp y.2.2 _ _).mp (block_rep _ _))
  right_inv e := Subtype.ext (Function.Embedding.ext fun b ↦ congrArg e.val (block_rep _ _))

/-- Suppose `A` and `Z` are prefix antichains and each label in `Z` has a unique prefix
in `A`. For a sample assignment `x` to `A` inducing `γ` and a refinement `β ≤ γ`, the count
of lifts inducing `β`, weighted by `z` per unselected label in `Z`, factors over `A`. -/
theorem weighted_choices (ha : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (hz : IsAntichain (@List.IsPrefix ℕ) ↑Z) (H : HasAncestors A Z)
    (hβ : β ≤ γ) {x : Fin m → A} (hx : ancestralPartition A (fun i ↦ (x i).val) = γ)
    (z : ℝ≥0∞) :
    (Nat.card {y : Fin m → Z // H.ancestor ∘ y = x ∧
      ancestralPartition Z (fun i ↦ (y i).val) = β} : ℝ≥0∞) * z ^ (Z.card - β.parts.card) =
      ∏ a : A, ((descendantCount a Z).descFactorial
        (blockCount β (univ.filter (fun i ↦ x i = a))) : ℝ≥0∞) *
        z ^ (descendantCount a Z - blockCount β (univ.filter (fun i ↦ x i = a))) := by
  have he := (same_block ha).mp hx
  rw [Nat.card_congr (choiceEquiv H.ancestor hz hβ he)]
  simpa only [Fintype.card_coe, H.fiber, child_blocks hβ he, group] using
    weighted_lifts H.ancestor (fun b ↦ x (rep β b)) z

end ProbabilityTheory.SizeDependentBranching.Splitting
