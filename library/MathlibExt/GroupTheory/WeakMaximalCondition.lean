/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Free
import MathlibExt.GroupTheory.MinimumConditionCountable

/-!
# The weak maximal condition on subgroups

A group satisfies the weak maximal condition on subgroups when it has no infinite ascending chain
of subgroups in which each member has infinite index in the next. There is a group that satisfies
the minimal condition on subgroups but fails the weak maximal condition. This result is credited
to V. N. Obraztsov (1990); its formalization here makes no claim of independence or priority.

The minimal condition is `WellFoundedLT (Subgroup G)`, and an infinite index is `relIndex = 0`.

## References

* V. N. Obraztsov, *An imbedding theorem for groups and its corollaries*, Math. USSR-Sb. 66,
  no. 2 (1990), 541-553.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14Wanted

/-- **Weak maximal condition on subgroups.** A group $G$ satisfies the weak maximal condition on
subgroups when there is no infinite ascending chain $H_0 \le H_1 \le \cdots$ of subgroups of $G$
in which every index $|H_{i+1} : H_i|$ is infinite. -/
def WeakMaximalCondition (G : Type*) [Group G] : Prop :=
  ¬ ∃ H : ℕ → Subgroup G, ∀ i, H i ≤ H (i + 1) ∧ (H i).relIndex (H (i + 1)) = 0

/-- Kourovka 10.14(a) (D. I. Zaitsev): every group with the minimal condition on subgroups
satisfies the weak maximal condition on subgroups. -/
def minimalImpliesWeakMaximal : Prop :=
  ∀ (G : Type) [Group G], WellFoundedLT (Subgroup G) → WeakMaximalCondition G

-- In an uncountable group, each countable subgroup has infinite index in some countable subgroup
-- that contains it.
private theorem exists_countable_relIndex_eq_zero {G : Type*} [Group G] [Uncountable G]
    (K : Subgroup G) [Countable K] :
    ∃ L : Subgroup G, Countable L ∧ K ≤ L ∧ K.relIndex L = 0 := by
  have : Infinite (G ⧸ K) := not_finite_iff_infinite.mp fun _ ↦
    not_countable (Countable.of_equiv _ K.groupEquivQuotientProdSubgroup.symm)
  let f := Infinite.natEmbedding (G ⧸ K)
  let s : Set G := K ∪ Set.range fun n ↦ (f n).out
  have : Countable s := ((Set.to_countable _).union (Set.countable_range _)).to_subtype
  refine ⟨Subgroup.closure s, ?_, fun x hx ↦ Subgroup.subset_closure (.inl hx), ?_⟩
  · rw [FreeGroup.closure_eq_range]
    exact (MonoidHom.rangeRestrict_surjective _).countable
  · rw [Subgroup.relIndex, Subgroup.index_eq_zero_iff_infinite]
    refine .of_injective (fun n ↦ QuotientGroup.mk
      ⟨(f n).out, Subgroup.subset_closure (.inr ⟨n, rfl⟩)⟩) fun m n h ↦ f.injective ?_
    rw [← QuotientGroup.out_eq' (f m), ← QuotientGroup.out_eq' (f n), QuotientGroup.eq]
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)

-- An uncountable group has an ascending chain of countable subgroups with infinite indices.
private theorem not_weakMaximalCondition_of_uncountable (G : Type*) [Group G] [Uncountable G] :
    ¬ WeakMaximalCondition G := by
  choose next hc hn using fun K : {K : Subgroup G // Countable K} ↦
    have := K.2
    exists_countable_relIndex_eq_zero K.1
  let step (K : {K : Subgroup G // Countable K}) : {K : Subgroup G // Countable K} :=
    ⟨next K, hc K⟩
  refine not_not_intro ⟨fun n ↦ (step^[n] ⟨⊥, inferInstance⟩).1, fun n ↦ ?_⟩
  simpa only [Function.iterate_succ_apply'] using hn _

/--
**A group with the minimal condition can fail the weak maximal condition.** There is a group $G$
satisfying the minimal condition on subgroups (there is no infinite strictly descending chain of
subgroups of $G$) that has an infinite ascending chain $H_0 \le H_1 \le \cdots$ of subgroups in
which every index $|H_{i+1} : H_i|$ is infinite. This answers Kourovka Problem 10.14(a) negatively.

The Kourovka Archive answers 10.14(a) "No, not always", citing Obraztsov (1990).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems
in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved
Problems, Problem 10.14 (D. I. Zaitsev); resolution: V. N. Obraztsov, Math. USSR-Sb. 66, no. 2
(1990), 541-553 (a); V. N. Obraztsov, Siberian Math. J. 32, no. 1 (1991), 79-84 (b), Kourovka
Archive, Problem 10.14 (both parts "No, not always").
-/
theorem minimalImpliesWeakMaximal_refuted : ¬ minimalImpliesWeakMaximal := by
  refine fun h ↦
    MinimumConditionCountableKourovka9Problem79Wanted.minConditionCountable_refuted fun G _ hG ↦ ?_
  by_contra hc
  rw [not_countable_iff] at hc
  exact not_weakMaximalCondition_of_uncountable G (h G hG)

end MathlibExt.GroupTheory.WeakChainConditionsKourovka10Problem14Wanted
