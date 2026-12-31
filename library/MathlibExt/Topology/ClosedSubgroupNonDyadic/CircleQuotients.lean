/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.ClosedSubgroupNonDyadic.LargeFamily
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import MathlibExt.Topology.CoarserCompleteness.Characters

/-!
# Circle interpolation for compact abelian groups

Continuous homomorphisms to the circle separate the points of a compact Hausdorff abelian
topological group, and the classification of closed subgroups of the line controls the proper
closed subgroups of the circle.
-/

open Cardinal Set TopologicalSpace
open scoped Real

namespace ClosedSubgroupNonDyadic

private lemma circle_subgroup (D : Subgroup Circle) (hc : IsClosed (D : Set Circle))
    (hne : D ≠ ⊤) : (D : Set Circle).Finite ∧
      ∃ n : ℤ, D = Subgroup.zpowers (Circle.exp (2 * π / n)) := by
  let K := (Subgroup.toAddSubgroup D).comap Circle.expHom
  have hK : IsClosed (K : Set ℝ) := hc.preimage Circle.exp.continuous
  have hnd : ¬ Dense (K : Set ℝ) := by
    intro hd
    apply hne
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    change x ∈ K
    rw [← SetLike.mem_coe, ← hK.closure_eq, hd.closure_eq]
    exact mem_univ _
  obtain ⟨r, hr⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq K).mp
    ((AddSubgroup.dense_or_isCyclic K).resolve_left hnd)
  have hperiod : 2 * π ∈ K := by
    change Circle.exp (2 * π) ∈ D
    rw [Circle.exp_two_pi]
    exact D.one_mem
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr.symm ▸ hperiod :
    2 * π ∈ AddSubgroup.zmultiples r)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hn
    exact (by positivity : (0 : ℝ) < 2 * π).ne hn
  have hpow : Circle.exp r ^ n = 1 := by rw [← Circle.exp_zsmul, hn, Circle.exp_two_pi]
  have he : D = Subgroup.zpowers (Circle.exp r) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      have hx : x ∈ K := hz
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hr.symm ▸ hx :
        x ∈ AddSubgroup.zmultiples r)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, (Circle.exp_zsmul _ _).symm⟩
    · apply Subgroup.zpowers_le.mpr
      change r ∈ K
      rw [← hr]
      exact AddSubgroup.mem_zmultiples _
  constructor
  · rw [he]
    exact finite_coe_iff.mp (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn0, hpow⟩).finite_zpowers
  · have heq : r = 2 * π / n := by
      rw [eq_div_iff (by exact_mod_cast hn0), mul_comm]
      simpa only [zsmul_eq_mul] using hn
    exact ⟨n, heq ▸ he⟩

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  [T2Space G]

private lemma character_separates (hcomm : ∀ a b : G, a * b = b * a) (x : G) (hx : x ≠ 1) :
    ∃ f : G →ₜ* Circle, f x ≠ 1 := by
  let : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have : CompactSpace (Additive G) := ‹CompactSpace G›
  have : T2Space (Additive G) := ‹T2Space G›
  obtain ⟨χ, hχ⟩ := CoarserCompleteness.compact_character (show Additive.ofMul x ≠ 0 from hx)
  refine ⟨⟨MonoidHom.mk' (fun g => (χ (.ofMul g)).toCircle) fun a b => ?_,
    AddCircle.continuous_toCircle.comp χ.continuous_toFun⟩, fun h => hχ ?_⟩
  · rw [ofMul_mul, map_add, AddCircle.toCircle_add]
  · exact AddCircle.injective_toCircle one_ne_zero (h.trans AddCircle.toCircle_zero.symm)

/-- **Circle interpolation.** If a compact Hausdorff abelian group has weight greater than
an infinite cardinal `c`, it has continuous characters indexed by any well-ordered set of
size at most `c` whose joint image contains the full power of a nontrivial circle subgroup. -/
public theorem circle_interpolation {I : Type} [LinearOrder I] [WellFoundedLT I] {c : Cardinal.{0}}
    (hc : ℵ₀ ≤ c) (hi : #I ≤ c) (hw : ∀ B : Set (Set G), IsTopologicalBasis B → c < #B)
    (hcomm : ∀ a b : G, a * b = b * a) :
    ∃ D : Subgroup Circle, Nontrivial D ∧
      ∃ χ : I → G →ₜ* Circle, ∀ d : I → D, ∃ x, ∀ i, χ i x = (d i).val := by
  have hcnt : {D : Subgroup Circle | IsClosed (D : Set Circle) ∧ D ≠ ⊤}.Countable := by
    refine Set.Countable.mono ?_ (countable_range fun n : ℤ =>
      Subgroup.zpowers (Circle.exp (2 * π / n)))
    intro D hD
    obtain ⟨n, hn⟩ := (circle_subgroup D hD.1 hD.2).2
    exact ⟨n, hn.symm⟩
  obtain ⟨_, h⟩ := exists_interpolating_family (fun _ => Circle) hc hi hw
    (fun x hx => ⟨0, character_separates hcomm x hx⟩) (fun _ => hcnt)
    (fun _ D hD hne => (circle_subgroup D hD hne).1)
  exact h

end ClosedSubgroupNonDyadic
