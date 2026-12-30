/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GeneralizedLogisticCoalescent.Renewal
import MathlibExt.Probability.Process.PoissonProcess

/-!
# Descendant counts

Assume `IsGeneralizedLogistic Λ ρ T` and a nonempty, prefix-free initial population.
Under the intrinsic step law, the descendant counts of its members at a deterministic
nonnegative time have the joint law of independent one-founder sizes.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped NNReal ENNReal

namespace ProbabilityTheory.SizeDependentBranching

local notation "Pop" => Finset (List ℕ)
variable {Λ : ℕ → ℕ → ℕ → ℝ≥0} {ρ : ℕ → ℝ≥0} {T : ℕ → Steps → ℝ≥0}
variable {A B Z : Pop}
local notation "L" => (fun _ : ℕ ↦ ρ)
local notation "μ" => stepLaw L

/-- Number of members of a population with the given label as prefix. -/
def descendantCount (v : List ℕ) (Z : Pop) := (Z.filter (v <+: ·)).card

/-- Given that each label in `Z` has a unique prefix in `A`, select that prefix for `z`. -/
noncomputable def HasAncestors.ancestor (hz : HasAncestors A Z) (z : Z) : A :=
  ⟨(hz _ z.2).choose, (hz _ z.2).choose_spec.1.1⟩

/-- If every label in `Z` has a unique prefix in `A`, then for each `z ∈ Z` its selected
ancestor in `A` is a prefix of `z`. -/
lemma HasAncestors.prefix (hz : HasAncestors A Z) (z : Z) : (hz.ancestor z).val <+: z.val :=
  (hz _ z.2).choose_spec.1.2

/-- If every label in `Z` has a unique prefix in `A`, then for each `a ∈ A` the number of labels
in `Z` assigned to `a` by the ancestor map equals `descendantCount a Z`. -/
lemma HasAncestors.fiber (hz : HasAncestors A Z) (a : A) :
    (univ.filter (fun z : Z ↦ hz.ancestor z = a)).card = descendantCount a Z := by
  have he (z : Z) : hz.ancestor z = a ↔ a.val <+: z.val :=
    ⟨fun h ↦ h ▸ hz.prefix z, fun hp ↦ Subtype.ext ((hz _ z.2).unique
      ⟨(hz.ancestor z).2, hz.prefix z⟩ ⟨a.2, hp⟩)⟩
  simp_rw [he]
  have hs := sum_coe_sort Z (fun z ↦ if a.val <+: z then (1 : ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id, descendantCount] using hs

/-- If every label in `Z` has a unique prefix in `A`, the descendant counts in `Z` summed over
`A` equal the size of `Z`. -/
lemma HasAncestors.sum_counts (hz : HasAncestors A Z) :
    ∑ a : A, descendantCount a Z = Z.card := by
  simp_rw [← hz.fiber]
  rw [← card_eq_sum_card_fiberwise (by intro z _; exact mem_univ (hz.ancestor z))]
  simp

/-- Suppose each label in `B` has a unique prefix in `A` and each label in `Z` has a unique
prefix in `B`. If `A` is a prefix antichain, each label in `Z` has a unique prefix in `A`. -/
lemma HasAncestors.trans (hab : HasAncestors A B) (hbz : HasAncestors B Z)
    (ha : IsAntichain (@List.IsPrefix ℕ) ↑A) : HasAncestors A Z := by
  intro z hz
  obtain ⟨b, ⟨hb, hp⟩, _⟩ := hbz z hz
  obtain ⟨a, ⟨ha', hp'⟩, _⟩ := hab b hb
  have hf := hp'.trans hp
  exact ⟨a, ⟨ha', hf⟩, fun _ hc ↦ (List.prefix_or_prefix_of_prefix hc.2 hf).elim
    (ha.eq hc.1 ha') (ha.eq' hc.1 ha')⟩

namespace Splitting

variable (h : IsGeneralizedLogistic Λ ρ T)
include h

/-- Assume `IsGeneralizedLogistic Λ ρ T` and let `A` be a nonempty prefix antichain. Under the
intrinsic step law with rates `ρ`, almost surely for every real `t` the population `atTime` from
`A` is a nonempty prefix antichain and each of its labels has a unique prefix in `A`. -/
lemma ae_frontier (ha : A.Nonempty) (hc : IsAntichain (@List.IsPrefix ℕ) ↑A) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, (atTime L A ω t).Nonempty ∧
      IsAntichain (@List.IsPrefix ℕ) ↑(atTime L A ω t) ∧ HasAncestors A (atTime L A ω t) := by
  filter_upwards [JumpHold.ae_step_mem_support (jumpPMF L), h.intrinsic_nonexplosion A,
    PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hw hn hp
  intro t
  obtain ⟨i, hz, hi, hi'⟩ := hn.exists_le_lt_succ (a := 0) (x := (t.toNNReal : ℝ))
    (by simp [JumpHold.jumpTime])
  rw [atTime, JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) hi hi']
  clear hi hi' hz
  have unique {z a b : List ℕ} (hx : a ∈ A ∧ a <+: z) (hy : b ∈ A ∧ b <+: z) : a = b :=
    (List.prefix_or_prefix_of_prefix hx.2 hy.2).elim (hc.eq hx.1 hy.1) (hc.eq' hx.1 hy.1)
  induction i with
  | zero => exact ⟨ha, hc, fun z hz ↦ ⟨z, ⟨hz, List.prefix_refl _⟩,
      fun _ hx ↦ unique hx ⟨hz, List.prefix_refl _⟩⟩⟩
  | succ i ih =>
    rw [ctmcJumpChain]
    rcases eq_or_replace_of_mem_support (hw i (ctmcJumpChain A ω i)) with e | ⟨a, ha', j, hj, e⟩
    · rwa [e]
    rw [← e]
    have hj' : j ≠ 0 := fun he ↦ hj (he.symm ▸ h.deathRate_eq_zero)
    refine ⟨⟨a ++ [0], mem_union.mpr (.inr (mem_image.mpr
      ⟨0, mem_range.mpr (Nat.pos_of_ne_zero hj'), rfl⟩))⟩, isAntichain_replace ih.2.1 ha' j, ?_⟩
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ih.2.2 v (mem_erase.mp hv).2
    obtain ⟨k, _, rfl⟩ := mem_image.mp hv
    obtain ⟨u, ⟨hu, hu'⟩, _⟩ := ih.2.2 _ ha'
    have he := hu'.trans (List.prefix_append a [k])
    exact ⟨u, ⟨hu, he⟩, fun _ hx ↦ unique hx ⟨hu, he⟩⟩

/-- Assume `IsGeneralizedLogistic Λ ρ T`. Under the intrinsic step law with rates `ρ`, almost
surely for all `0 ≤ s ≤ t` each label in the population at `t` has a unique prefix in the
population at `s`. -/
lemma ae_history :
    ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, s ≤ t → HasAncestors (population L ω s) (population L ω t) := by
  filter_upwards [ae_unique_ancestor L, h.intrinsic_nonexplosion {[]},
    PoissonProcess.ae_interarrival_pos (r := 1) one_pos (clock_law L)] with ω hw hn hp
  intro s t hst
  obtain ⟨i, _, hi, hi'⟩ := hn.exists_le_lt_succ (a := 0) (x := (s : ℝ))
    (by simp [JumpHold.jumpTime])
  obtain ⟨j, hij, hj, hj'⟩ := hn.exists_le_lt_succ (hi.trans (show (s : ℝ) ≤ t from hst))
  unfold population
  rw [JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) hi hi',
    JumpHold.path_eq_ctmcJumpChain (holdRate_pos L) (fun k ↦ (hp k).le) hj hj']
  exact hw i j hij

omit h in
private lemma count_union {W : Pop} (hd : Disjoint A B)
    (hc : IsAntichain (@List.IsPrefix ℕ) ↑(A ∪ B)) (hw : HasAncestors B W)
    {a : List ℕ} (ha : a ∈ A) (Z : Pop) :
    descendantCount a (Z ∪ W) = descendantCount a Z := by
  have he : ∀ w ∈ W, ¬a <+: w := by
    intro w hw' hp
    obtain ⟨b, ⟨hb, hb'⟩, _⟩ := hw w hw'
    have h₁ := mem_union_left B ha
    have h₂ := mem_union_right A hb
    have e := (List.prefix_or_prefix_of_prefix hp hb').elim (hc.eq h₁ h₂) (hc.eq' h₁ h₂)
    exact disjoint_left.mp hd ha (e.symm ▸ hb)
  rw [descendantCount, filter_union, filter_false_of_mem he, union_empty, descendantCount]


private lemma one_family (a : List ℕ) (t : ℝ≥0) (g : ℕ → ℝ≥0∞) :
    value L {a} t (fun Z ↦ g (descendantCount a Z)) = ∫⁻ ω, g (size L ω t) ∂μ := by
  have hs : IsAntichain (@List.IsPrefix ℕ) ↑({a} : Pop) := by simp [IsAntichain]
  refine Eq.trans (b := value L {a} t (g ∘ card)) ?_ ?_
  · refine lintegral_congr_ae ?_
    filter_upwards [ae_frontier h (singleton_nonempty a) hs] with ω hw
    have hp : ∀ z ∈ atTime L {a} ω t, a <+: z := by
      intro z hz
      obtain ⟨b, ⟨hb, hp⟩, _⟩ := (hw t).2.2 z hz
      rwa [mem_singleton.mp hb] at hp
    rw [descendantCount, filter_true_of_mem hp]
    rfl
  rw [value_card h (singleton_nonempty a) (singleton_nonempty []) hs
    (by simp [IsAntichain]) (by simp) t.coe_nonneg]
  simp [value, atTime, size, population]

private lemma value_prod (ha : A.Nonempty) (hc : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (t : ℝ≥0) (g : List ℕ → ℕ → ℝ≥0∞) :
    value L A t (fun Z ↦ ∏ a ∈ A, g a (descendantCount a Z)) =
      ∏ a ∈ A, ∫⁻ ω, g a (size L ω t) ∂μ := by
  induction A using Finset.induction_on with
  | empty => simp at ha
  | @insert a B hab ih =>
    by_cases hB : B.Nonempty
    · have hcB := hc.subset (coe_subset.mpr (subset_insert a B))
      have hcA : IsAntichain (@List.IsPrefix ℕ) ↑({a} : Pop) := by simp [IsAntichain]
      have hd := disjoint_singleton_left.mpr hab
      have hU : IsAntichain (@List.IsPrefix ℕ) ↑(({a} : Pop) ∪ B) := by
        rwa [singleton_union]
      rw [prod_insert hab, ← ih hB hcB, ← one_family h a t (g a)]
      simp_rw [prod_insert hab]
      rw [← singleton_union, value_union h (singleton_nonempty _) hB hd hU t.coe_nonneg]
      unfold value
      have hm : Measurable (fun ω ↦ g a (descendantCount a (atTime L {a} ω t))) :=
        (measurable_of_countable (fun Z : Pop ↦ g a (descendantCount a Z))).comp
          (measurable_atTime L {a} measurable_const measurable_id)
      rw [← lintegral_mul_const _ hm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_frontier h (singleton_nonempty a) hcA] with ω hw
      have hm' : Measurable (fun η ↦ ∏ b ∈ B, g b (descendantCount b (atTime L B η t))) :=
        (measurable_of_countable (fun Z : Pop ↦ ∏ b ∈ B, g b (descendantCount b Z))).comp
          (measurable_atTime L B measurable_const measurable_id)
      rw [← lintegral_const_mul _ hm']
      refine lintegral_congr_ae ?_
      filter_upwards [ae_frontier h hB hcB] with η he
      rw [count_union hd hU (he t).2.2 (mem_singleton_self _)]
      refine congrArg (_ * ·) (prod_congr rfl fun b hb ↦ ?_)
      rw [union_comm, count_union hd.symm (by rwa [union_comm]) (hw t).2.2 hb]
    · rw [not_nonempty_iff_eq_empty.mp hB]
      simpa using one_family h a t (g a)

/-- Under `IsGeneralizedLogistic Λ ρ T`, start the intrinsic process from a nonempty
prefix antichain `A`. At any nonnegative time, the expected product of nonnegative tests
of the descendant counts equals the product of their one-founder expectations. -/
theorem value_counts (ha : A.Nonempty) (hc : IsAntichain (@List.IsPrefix ℕ) ↑A)
    (t : ℝ≥0) (g : A → ℕ → ℝ≥0∞) :
    value L A t (fun Z ↦ ∏ a : A, g a (descendantCount a Z)) =
      ∏ a : A, ∫⁻ ω, g a (size L ω t) ∂μ := by
  let G := fun a ↦ if ha : a ∈ A then g ⟨a, ha⟩ else 0
  have he (Z : Pop) :
      ∏ a ∈ A, G a (descendantCount a Z) = ∏ a : A, g a (descendantCount a Z) := by
    rw [← prod_coe_sort A (fun a ↦ G a (descendantCount a Z))]
    simp [G]
  have hv := value_prod h ha hc t G
  simp_rw [he] at hv
  rw [← prod_coe_sort A (fun a ↦ ∫⁻ ω, G a (size L ω t) ∂μ)] at hv
  simpa [G] using hv

/-- Under `IsGeneralizedLogistic Λ ρ T`, start the intrinsic process from a nonempty
prefix antichain `A`. At any nonnegative time, the vector of descendant counts has the
law of independent one-founder sizes indexed by `A`. -/
theorem map_counts (ha : A.Nonempty) (hc : IsAntichain (@List.IsPrefix ℕ) ↑A) (t : ℝ≥0) :
    (μ).map (fun ω (a : A) ↦ descendantCount a (atTime L A ω t)) =
      (Measure.pi fun _ : A ↦ μ).map (fun ω a ↦ size L (ω a) t) := by
  have hm : Measurable (fun ω (a : A) ↦ descendantCount a (atTime L A ω t)) :=
    (measurable_of_countable (fun Z : Pop ↦ fun a : A ↦ descendantCount a Z)).comp
      (measurable_atTime L A measurable_const measurable_id)
  have hs : Measurable (fun ω ↦ size L ω t) :=
    (measurable_of_countable card).comp (measurable_population L measurable_const)
  rw [Measure.pi_map_pi (f := fun _ _ ↦ _) (fun _ ↦ hs.aemeasurable)]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.pi_singleton, Measure.map_apply hm (measurableSet_singleton _),
    ← lintegral_indicator_one ((measurableSet_singleton _).preimage hm)]
  refine Eq.trans ?_ ((value_counts h ha hc t (fun a n ↦ if n = x a then 1 else 0)).trans ?_)
  · apply lintegral_congr
    intro ω
    simp [Set.indicator, prod_ite_zero, funext_iff]
  · refine prod_congr rfl fun a _ ↦ ?_
    rw [Measure.map_apply hs (measurableSet_singleton _),
      ← lintegral_indicator_one ((measurableSet_singleton _).preimage hs)]
    simp [Set.indicator]

end Splitting

end ProbabilityTheory.SizeDependentBranching
