/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.GroupTheory.FrobeniusGroupShared
import MathlibExt.GroupTheory.FreeLinearCyclicModule
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Infinite finitely generated Frobenius groups (Kourovka Notebook Problem 6.54)

The free group action of `FreeLinearAction.exists_action` gives a semidirect product with a
unique kernel conjugator for each element outside the kernel. The four free generators and one
vector generate the product.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FinitelyGeneratedFrobeniusGroupKourovka6Problem54Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.54 (V. P.
Shunkov). UnsolvedMath record UM-00700396 (`KOU-6.54`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Frobenius groups are `IsFrobeniusGroup F H` of `FrobeniusGroupShared`, the definition of Problem
6.53: `G = F ⋊ H` with `H ∩ Hᵍ = 1` for `g ∉ H` and `F \ {1} = G \ ⋃ Hᵍ`, plus non-trivial `F` and
`H` (with `H = 1` every group would be the kernel of the Frobenius group `G ⋊ 1`).
-/

open MathlibExt.GroupTheory.FrobeniusGroupShared (IsFrobeniusGroup)

/-- Kourovka 6.54 (V. P. Shunkov): there is an infinite finitely generated Frobenius group. -/
def existsInfiniteFGFrobeniusGroup : Prop :=
  ∃ (G : Type) (_ : Group G) (F H : Subgroup G), IsFrobeniusGroup F H ∧ Group.FG G ∧ Infinite G

open FreeLinearAction SemidirectProduct
open scoped Pointwise

noncomputable section

private abbrev H := FreeGroup (Fin 4)

private def action (A : H →* (V ≃ₗ[K] V)) : H →* MulAut (Multiplicative V) where
  toFun g := AddEquiv.toMultiplicative (A g).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

private abbrev ProductGroup (A : H →* (V ≃ₗ[K] V)) := Multiplicative V ⋊[action A] H

private theorem frobenius (A : H →* (V ≃ₗ[K] V))
    (hb : ∀ g, g ≠ 1 → Function.Bijective fun x => A g x - x) :
    IsFrobeniusGroup (rightHom : ProductGroup A →* H).ker (inr : H →* ProductGroup A).range := by
  let F := (rightHom : ProductGroup A →* H).ker
  let J := (inr : H →* ProductGroup A).range
  have mem (x : ProductGroup A) : x ∈ J ↔ x.left = 1 := by
    constructor
    · rintro ⟨g, rfl⟩
      rfl
    · exact fun hx => ⟨x.right, SemidirectProduct.ext hx.symm rfl⟩
  let f (v : V) : F := ⟨inl (Multiplicative.ofAdd v), rightHom_inl _⟩
  have repr (y : F) : f y.val.left.toAdd = y := by
    apply Subtype.ext
    exact SemidirectProduct.ext rfl (show (1 : H) = y.val.right from Eq.symm y.property)
  apply IsFrobeniusGroup.of_unique_kernel_conjugator (MonoidHom.normal_ker _)
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · exact disjoint_iff_inf_le.mpr fun x hx =>
        Subgroup.mem_bot.mpr (SemidirectProduct.ext ((mem x).mp hx.2) hx.1)
    · apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_mul.mpr ⟨inl x.left, rightHom_inl _, inr x.right, ⟨x.right, rfl⟩,
        inl_left_mul_inr_right x⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨f v, fun he =>
      hv (congrArg (fun y : F => y.val.left.toAdd) he)⟩
  · obtain ⟨g, hg⟩ := exists_ne (1 : H)
    exact Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨inr g, g, rfl⟩, fun he =>
      hg (congrArg (fun y : J => y.val.right) he)⟩
  · intro x hx
    have diff := hb x.right hx
    have conj (v : V) : (f v : ProductGroup A)⁻¹ * x * f v ∈ J ↔
        A x.right v - v = -x.left.toAdd := by
      rw [mem]
      change ((inl (Multiplicative.ofAdd v))⁻¹ * x * inl (Multiplicative.ofAdd v) :
        ProductGroup A).left = 1 ↔ _
      rw [← map_inv, mul_left, mul_left, mul_right, right_inl, one_mul, map_one,
        MulAut.one_apply, left_inl, left_inl]
      change -v + x.left.toAdd + A x.right v = 0 ↔ _
      rw [← add_eq_zero_iff_eq_neg, show -v + x.left.toAdd + A x.right v =
        A x.right v - v + x.left.toAdd by abel]
    obtain ⟨v, hv⟩ := diff.2 (-x.left.toAdd)
    refine ⟨f v, (conj v).mpr hv, fun y hy => ?_⟩
    rw [← repr y] at hy ⊢
    exact congrArg f (diff.1 (((conj _).mp hy).trans hv.symm))

private theorem finite_generation (A : H →* (V ≃ₗ[K] V))
    (hc : ∀ U : AddSubgroup V, seed ∈ U → (∀ g x, x ∈ U → A g x ∈ U) → ∀ x, x ∈ U) :
    Group.FG (ProductGroup A) := by
  let s : Set (ProductGroup A) := insert (inl (Multiplicative.ofAdd seed))
    (Set.range fun i : Fin 4 => inr (FreeGroup.of i))
  let S := Subgroup.closure s
  have right_mem (g : H) : inr g ∈ S := by
    induction g using FreeGroup.induction_on with
    | one => rw [map_one]; exact S.one_mem
    | of i => exact Subgroup.subset_closure (.inr ⟨i, rfl⟩)
    | inv_of i hi => rw [map_inv]; exact S.inv_mem hi
    | mul _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  let U : AddSubgroup V := (S.comap inl).toAddSubgroup
  have hs : seed ∈ U := Subgroup.subset_closure (Set.mem_insert ..)
  have stable (g : H) (x : V) (hx : x ∈ U) : A g x ∈ U := by
    change inl (action A g (Multiplicative.ofAdd x)) ∈ S
    rw [inl_aut]
    exact S.mul_mem (S.mul_mem (right_mem g) hx) (right_mem g⁻¹)
  refine Group.fg_iff.mpr ⟨s, S.eq_top_iff'.mpr ?_, (Set.finite_range _).insert _⟩
  intro x
  have hl : inl x.left ∈ S := hc U hs stable x.left.toAdd
  simpa using S.mul_mem hl (right_mem x.right)

end

/--
Resolved true: the Kourovka Archive answers 6.54 "Yes, such groups exist", citing Sozutov (1994):
some infinite finitely generated group is a Frobenius group. Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 6.54 (V. P. Shunkov); resolution: A. I. Sozutov, On the
structure of the noninvariant factor in some Frobenius groups, Siberian Math. J. 35, no. 4 (1994),
795-801, zbMATH review Zbl 0851.20039: the article constructs a periodic, not locally finite
Frobenius group, solving Problem 6.54; Kourovka Archive, Problem 6.54: Yes, such groups exist
(Sozutov), https://doi.org/10.1007/BF02106623.
-/
public theorem existsInfiniteFGFrobeniusGroup_holds : existsInfiniteFGFrobeniusGroup := by
  obtain ⟨A, hb, hc⟩ := exists_action
  exact ⟨ProductGroup A, inferInstance, rightHom.ker, inr.range, frobenius A hb,
    finite_generation A hc, Infinite.of_injective inl inl_injective⟩

end MathlibExt.GroupTheory.FinitelyGeneratedFrobeniusGroupKourovka6Problem54Wanted
