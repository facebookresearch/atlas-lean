/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianWeakMinNormalDefs
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RepresentationTheory.Basic
import MathlibExt.GroupTheory.CountableWeakMinModule

/-!
# Countability of metabelian groups with the weak minimal condition on normal subgroups

Apply the countability criterion for modules first to the abelianization over the integers,
then to the commutator subgroup over the integral group ring of the abelianization.
-/

open scoped IsMulCommutative

namespace MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted

variable {G : Type} [Group G]

private theorem countable_abelianization (h : HasWeakMinNormal G) :
    Countable (Group.Abelianization G) := by
  change Countable (Additive (Group.Abelianization G))
  apply Submodule.countable_of_weakMin (R := ℤ)
  intro U hU
  let K (n : ℕ) : Subgroup (Group.Abelianization G) := (U n).toAddSubgroup.toSubgroup
  have hk (n : ℕ) : K (n + 1) ≤ K n := fun _ hx => hU n hx
  obtain ⟨n, hn⟩ := h (fun n => (K n).comap Group.Abelianization.of)
    (fun n => by infer_instance) (fun n => Subgroup.comap_mono (hk n))
  rw [Subgroup.relIndex_comap,
    Subgroup.map_comap_eq_self_of_surjective (Group.Abelianization.surjective_of G)] at hn
  exact ⟨n, hn⟩

/-- Conjugation on the abelian commutator subgroup factors through the abelianization. -/
private noncomputable def conjugation (G : Type) [Group G] [IsMulCommutative (commutator G)] :
    Representation ℤ (Group.Abelianization G) (Additive (commutator G)) := by
  let φ : Group.Abelianization G →* MulAut (commutator G) :=
    QuotientGroup.lift (commutator G) MulAut.conjNormal (by
      intro g hg
      let d : commutator G := ⟨g, hg⟩
      change MulAut.conjNormal (H := commutator G) (d : G) = 1
      rw [MulAut.conjNormal_val]
      ext x : 1
      change d * x * d⁻¹ = x
      rw [mul_comm d, mul_inv_cancel_right])
  exact {
    toFun := fun q => (MulEquiv.toAdditive (φ q)).toIntLinearEquiv.toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := by intro a b; rw [map_mul]; rfl }

private theorem countable_commutator [IsMulCommutative (commutator G)]
    [Countable (Group.Abelianization G)] (h : HasWeakMinNormal G) : Countable (commutator G) := by
  let ρ := conjugation G
  let e := AddEquiv.toMultiplicativeLeft ρ.asModuleEquiv.toAddEquiv
  let f := (commutator G).subtype.comp e.toMonoidHom
  suffices Countable ρ.asModule from
    (ρ.asModuleEquiv.symm.injective.comp Additive.ofMul.injective).countable
  apply Submodule.countable_of_weakMin (R := MonoidAlgebra ℤ (Group.Abelianization G))
  intro U hU
  let K (n : ℕ) := (U n).toAddSubgroup.toSubgroup
  have hk (n : ℕ) : K (n + 1) ≤ K n := fun _ hx => hU n hx
  have hn (n : ℕ) : ((K n).map f).Normal := by
    constructor
    rintro _ ⟨v, hv, rfl⟩ g
    -- The basis element indexed by the class of g acts by conjugation by g.
    let r := MonoidAlgebra.of ℤ (Group.Abelianization G) (Group.Abelianization.of g)
    refine ⟨Multiplicative.ofAdd (r • v.toAdd), (U n).smul_mem r hv, ?_⟩
    change ((ρ.asModuleEquiv (r • v.toAdd)).toMul : G) = g * (e v : G) * g⁻¹
    rw [ρ.asModuleEquiv_map_smul, show ρ.asAlgebraHom r = ρ (Group.Abelianization.of g) from
      ρ.asAlgebraHom_of _]
    exact MulAut.conjNormal_apply g (e v)
  obtain ⟨n, hi⟩ := h (fun n => (K n).map f) hn (fun n => Subgroup.map_mono (hk n))
  have hf : Function.Injective f := (commutator G).subtype_injective.comp e.injective
  rw [Subgroup.relIndex_map_map_of_injective _ _ hf] at hi
  exact ⟨n, hi⟩

/--
Resolved true: the Kourovka Archive answers 6.12 "Yes, it is, in both cases", citing Zaitsev,
Kurdachenko and Tushev (1985); for part (a), every metabelian group satisfying the weak minimal
condition for normal subgroups is countable. Source: E. I. Khukhro and V. D. Mazurov (eds.),
Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026),
Archive of Solved Problems, Problem 6.12 (D. I. Zaitsev); resolution: D. I. Zaitsev, L. A.
Kurdachenko and A. V. Tushev, Modules over nilpotent groups of finite rank, Algebra and Logic 24
(1985), 412-436, Corollary to Theorem 4.2 (every metabelian group with Min-∞-n is countable) and
Theorem 4.3 (torsion-free metabelian groups with Min-∞-n are minimax), as summarized in the zbMATH
review Zbl 0604.20037, which defines Min-∞-n: in every descending chain of normal subgroups the
indices are finite beyond some point; Kourovka Archive, Problem 6.12: Yes, it is, in both cases,
https://doi.org/10.1007/BF01978845.
-/
public theorem metabelianWeakMinNormalCountable_holds : metabelianWeakMinNormalCountable := by
  intro G _ hG h
  have : IsMulCommutative (commutator G) := Subgroup.commutator_self_eq_bot_iff.mp hG
  have hQ := countable_abelianization h
  have := countable_commutator h
  have : Countable (G ⧸ commutator G) := hQ
  exact (Subgroup.groupEquivQuotientProdSubgroup (s := commutator G)).injective.countable

end MathlibExt.GroupTheory.MetabelianWeakMinNormalKourovka6Problem12Wanted
