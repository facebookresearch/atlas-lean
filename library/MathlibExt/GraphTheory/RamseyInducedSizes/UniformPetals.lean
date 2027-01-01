/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.SunflowerLemma
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Uniform, equally weighted petals

Removing the common kernel of a uniform sunflower preserves equality of the vertex-weight sums.
This applies in particular to tuples of degrees into several distinguished sets.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset MathlibExt.Combinatorics.SetFamily.SunflowerLemma

/-- In a `K`-uniform family of more than `K! (p-1)^K` sets, where `p ≥ 2` and every set has
the same sum of weights in an additive cancellative commutative monoid, there are `p` disjoint
nonempty petals of the same size and weight. Adjoining one fixed, disjoint kernel to each petal
recovers a member of the original family. -/
public theorem equal_weight_petals {V A : Type*} [DecidableEq V] [AddCancelCommMonoid A]
    (F : Finset (Finset V)) (w : V → A) (z : A) {K p : ℕ} (hp : 2 ≤ p)
    (hF : ∀ U ∈ F, U.card = K ∧ ∑ v ∈ U, w v = z) (hsize : K.factorial * (p - 1) ^ K < F.card) :
    ∃ C : Finset V, ∃ M : Finset (Finset V), ∃ k : ℕ, ∃ z' : A, 0 < k ∧ k ≤ K ∧ M.card = p ∧
      (M : Set (Finset V)).Pairwise Disjoint ∧ ∀ P ∈ M,
        P.card = k ∧ ∑ v ∈ P, w v = z' ∧ Disjoint P C ∧ P ∪ C ∈ F := by
  obtain ⟨S, hSF, hSp, C, hC⟩ := exists_isDeltaSystem K p F (fun U hU => (hF U hU).1) hsize
  have hS2 : 1 < S.card := by omega
  have hsub (U : Finset V) (hU : U ∈ S) : C ⊆ U := by
    obtain ⟨B, hB, hne⟩ := exists_mem_ne hS2 U
    rw [← hC U hU B hB hne.symm]
    exact inter_subset_left
  obtain ⟨U, hU, B, hB, hUB⟩ := one_lt_card.mp hS2
  have hcK : C.card < K := by
    by_contra! hn
    have he (T : Finset V) (ht : T ∈ S) : C = T := eq_of_subset_of_card_le (hsub T ht)
      ((hF T (hSF ht)).1.trans_le hn)
    exact hUB ((he U hU).symm.trans (he B hB))
  have hi : Set.InjOn (fun T : Finset V => T \ C) (S : Set (Finset V)) := by
    intro T hT Y hY he
    simpa only [sdiff_union_of_subset (hsub T hT), sdiff_union_of_subset (hsub Y hY)] using
      congrArg (· ∪ C) he
  refine ⟨C, S.image (· \ C), K - C.card, ∑ v ∈ U \ C, w v, by omega, Nat.sub_le _ _,
    (card_image_of_injOn hi).trans hSp, ?_, ?_⟩
  · intro P hP Q hQ hpq
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hP
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hQ
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨hvX, hn⟩ := mem_sdiff.mp hv
    exact hn (hC X hX Y hY (fun h => hpq (congrArg (· \ C) h)) ▸
      mem_inter.mpr ⟨hvX, (mem_sdiff.mp hv').1⟩)
  · intro P hP
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hP
    refine ⟨by rw [card_sdiff_of_subset (hsub Y hY), (hF Y (hSF hY)).1], ?_,
      disjoint_sdiff_self_left, by rw [sdiff_union_of_subset (hsub Y hY)]; exact hSF hY⟩
    apply add_right_cancel (b := ∑ v ∈ C, w v)
    rw [sum_sdiff (hsub Y hY), sum_sdiff (hsub U hU), (hF Y (hSF hY)).2, (hF U (hSF hU)).2]

end MathlibExt.GraphTheory.RamseyInducedSizes
