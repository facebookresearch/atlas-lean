/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupETiling

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Order.Zorn

/-!
# Existence of E-tilings

A maximal separated family of left translates of a finite nonempty shape `E` covers the group
with covering shape `E * E⁻¹`. In fact, every separated set of centers extends to such a tiling.
The argument works for any group, with no countability assumption.

## References

* Tullio Ceccherini-Silberstein and Michel Coornaert, *The Garden of Eden theorem: old and new*,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.3, p. 22, the maximal-family
  argument following Example 5.14.
-/

@[expose] public section

open scoped Pointwise

namespace MetaMathlibExt

variable {G : Type*} [Group G] {E : Finset G}

/-- **Extend a separated set of centers to an E-tiling.** Let `E` be a finite nonempty subset of
`G`. If the left translates `tE` with `t ∈ T₀` are pairwise disjoint, there is an E-tiling with
centers `T ⊇ T₀` and covering shape `E * E⁻¹`: `T * (E * E⁻¹)` is the whole group. -/
theorem exists_isETiling_superset (hE : E.Nonempty) {T₀ : Set G}
    (hT₀ : T₀.PairwiseDisjoint fun t => t • (E : Set G)) :
    ∃ T : Set G, T₀ ⊆ T ∧ IsETiling E T ∧
      T * ((E : Set G) * (E : Set G)⁻¹) = Set.univ := by
  classical
  let separated : Set (Set G) := {T | T.PairwiseDisjoint fun t => t • (E : Set G)}
  have upper : ∀ C ⊆ separated, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ T ∈ separated, ∀ U ∈ C, U ⊆ T := by
    intro C hC hchain _
    refine ⟨⋃₀ C, ?_, fun U hU => Set.subset_sUnion_of_mem hU⟩
    intro s hs t ht hst
    obtain ⟨U, hU, hsU⟩ := Set.mem_sUnion.mp hs
    obtain ⟨V, hV, htV⟩ := Set.mem_sUnion.mp ht
    rcases hchain.total hU hV with hUV | hVU
    · exact hC hV (hUV hsU) htV hst
    · exact hC hU hsU (hVU htV) hst
  obtain ⟨T, hsub, hmax⟩ := zorn_subset_nonempty separated upper T₀ hT₀
  have hsep : T.PairwiseDisjoint (fun t => t • (E : Set G)) := hmax.1
  have hcover : T * ((E : Set G) * (E : Set G)⁻¹) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g => ?_
    have meet : ∃ t ∈ T, ∃ x, x ∈ g • (E : Set G) ∧ x ∈ t • (E : Set G) := by
      by_contra! hn
      have hdisj (t : G) (ht : t ∈ T) : Disjoint (g • (E : Set G)) (t • (E : Set G)) :=
        Set.disjoint_left.mpr fun x hx => hn t ht x hx
      have hinsert : insert g T ∈ separated := hsep.insert fun t ht _ => hdisj t ht
      have hg : g ∈ T := hmax.2 hinsert (Set.subset_insert g T) (Set.mem_insert g T)
      obtain ⟨e, he⟩ := hE
      have hge : g * e ∈ g • (E : Set G) := Set.mem_smul_set.mpr ⟨e, he, rfl⟩
      exact Set.disjoint_left.mp (hdisj g hg) hge hge
    obtain ⟨t, ht, x, hxg, hxt⟩ := meet
    obtain ⟨e, he, hed⟩ := Set.mem_smul_set.mp hxg
    obtain ⟨f, hf, hfd⟩ := Set.mem_smul_set.mp hxt
    have heq : t * f = g * e := hfd.trans hed.symm
    refine Set.mem_mul.mpr ⟨t, ht, f * e⁻¹, Set.mul_mem_mul hf (Set.inv_mem_inv.mpr he), ?_⟩
    calc
      t * (f * e⁻¹) = (t * f) * e⁻¹ := (mul_assoc _ _ _).symm
      _ = (g * e) * e⁻¹ := congrArg (· * e⁻¹) heq
      _ = g := by simp [mul_assoc]
  refine ⟨T, hsub, ⟨hE, hsep, E * E⁻¹, ?_⟩, hcover⟩
  simpa only [Finset.coe_mul, Finset.coe_inv] using hcover

/-- **Existence of an E-tiling.** Every finite nonempty shape admits an E-tiling whose translates
by the covering shape `E * E⁻¹` cover the group. -/
theorem exists_isETiling (hE : E.Nonempty) :
    ∃ T : Set G, IsETiling E T ∧ T * ((E : Set G) * (E : Set G)⁻¹) = Set.univ := by
  obtain ⟨T, _, hT, hcover⟩ := exists_isETiling_superset hE (T₀ := ∅) (by simp)
  exact ⟨T, hT, hcover⟩

end MetaMathlibExt
