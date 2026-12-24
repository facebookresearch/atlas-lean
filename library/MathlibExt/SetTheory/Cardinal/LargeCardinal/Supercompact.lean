/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Cardinal.LargeCardinal.Measurable
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.NormalFineUltrafilter
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Supercompact cardinals

An uncountable cardinal $\kappa$ is supercompact if, for every cardinal $\lambda \ge \kappa$,
some ultrafilter on $P_\kappa(\lambda)$ is normal and fine. This module defines the predicate
and shows that a supercompact cardinal is measurable.

## Main definitions

* `MetaMathlibExt.IsSupercompact`: the supercompactness predicate, bundled with its defining
  property.

## Main results

* `MetaMathlibExt.isMeasurable_of_isSupercompact`: a supercompact cardinal is measurable.

## References

* P. Schlicht, *Lecture notes: Advanced topics in mathematical logic*, version of May 4, 2016,
  §1.1, Definition 1.1.19 and Lemma 1.1.20 (not read; unverified).
* J. D. Monk, *Notes on Set Theory*, edition of July 22, 2024, Chapter 26, item 16 of the list
  of large cardinals (not read; unverified).
-/

@[expose] public section

open Cardinal

namespace MetaMathlibExt

/-- **Supercompact cardinal.** The supercompactness predicate holds of a cardinal `κ` exactly
when `κ` is uncountable and, for every cardinal `lam ≥ κ`, there is a normal fine ultrafilter
on `powersetCardLT κ lam`. This uses the initial ordinal of `lam` and the existing convention
that fineness includes `κ`-completeness.

See P. Schlicht, *Lecture notes: Advanced topics in mathematical logic*, May 4, 2016,
§1.1, Definition 1.1.19 and Lemma 1.1.20; J. D. Monk, *Notes on Set Theory*, July 22, 2024,
Chapter 26, item 16 of the list of large cardinals. -/
def IsSupercompact.{u} :
    {P : Cardinal.{u} → Prop // ∀ κ : Cardinal.{u},
      P κ ↔ ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam →
        ∃ U : Ultrafilter (powersetCardLT κ lam), IsNormalFineUltrafilter U} :=
  ⟨fun κ ↦ ℵ₀ < κ ∧ ∀ lam : Cardinal.{u}, κ ≤ lam →
      ∃ U : Ultrafilter (powersetCardLT κ lam), IsNormalFineUltrafilter U,
    fun _ ↦ Iff.rfl⟩

-- Supercompact cardinals are measurable. Only the case `lam = κ` and the fineness of the
-- ultrafilter are used. Every member of `P_κ(κ)` omits some ordinal below `κ`. Choosing one for
-- each member and pushing the fine ultrafilter forward along this choice gives an ultrafilter on
-- the ordinals below `κ`. It is `κ`-complete because preimages preserve intersections, and it is
-- nonprincipal because no ordinal `α` is chosen on the cone above `{α}`, which lies in the fine
-- ultrafilter. The planned page on `κ`-supercompactness and measurability states this as a
-- consequence, so the lemma carries no docstring and no page of its own.
theorem isMeasurable_of_isSupercompact.{u} {κ : Cardinal.{u}} (h : IsSupercompact.1 κ) :
    IsMeasurable κ := by
  obtain ⟨hκ, hU⟩ := (IsSupercompact.2 κ).1 h
  obtain ⟨U, hUnf⟩ := hU κ le_rfl
  have hfine := hUnf.fine
  -- Every member of `P_κ(κ)` omits an ordinal below `κ`.
  have hmiss (x : powersetCardLT κ κ) : ∃ a : Set.Iio κ.ord, a ∉ x.val := by
    by_contra! hall
    have hx := mem_powersetCardLT.mp x.property
    rw [Set.eq_univ_of_forall hall, mk_univ, Ordinal.cardinalMk_Iio, card_ord] at hx
    exact lt_irrefl _ hx
  choose g hg using hmiss
  let f : powersetCardLT κ κ → κ.ord.ToType := fun x ↦ Ordinal.ToType.mk (g x)
  refine ⟨hκ, κ.ord.ToType, mk_ord_toType κ, U.map f, ⟨fun S hS hSU ↦ ?_⟩, ?_⟩
  · -- Completeness: the preimages of the members of `S` are fewer than `κ` members of `U`.
    have hcard : #(Set.preimage f '' S) < lift.{u + 1} κ :=
      calc #(Set.preimage f '' S) = lift.{u} #(Set.preimage f '' S) := (lift_id'.{u, u + 1} _).symm
        _ ≤ lift.{u + 1} #S := mk_image_le_lift
        _ < lift.{u + 1} κ := lift_lt.mpr hS
    have hmem := hfine.complete.cardinal_sInter_mem _ hcard (by
      rintro _ ⟨s, hs, rfl⟩
      exact Ultrafilter.mem_map.mp (hSU s hs))
    rw [Set.sInter_image] at hmem
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map, Set.preimage_sInter]
    exact hmem
  · -- Nonprincipality: a principal image would put a whole fiber of `f` in `U`.
    rcases (U.map f).le_cofinite_or_eq_pure with hle | ⟨a, ha⟩
    · exact hle
    · exfalso
      let a' : Set.Iio κ.ord := Ordinal.ToType.mk.symm a
      have hsingle : ({a'} : Set (Set.Iio κ.ord)) ∈ powersetCardLT κ κ := by
        have h1 : (1 : Cardinal.{u}) < κ := one_lt_aleph0.trans hκ
        rw [mem_powersetCardLT, mk_singleton]
        exact one_lt_lift_iff.mpr h1
      have hfiber : f ⁻¹' {a} ∈ U := by
        rw [← Ultrafilter.mem_map, ha]
        exact Ultrafilter.mem_pure.mpr rfl
      obtain ⟨y, hcone, hya⟩ :=
        U.nonempty_of_mem (Filter.inter_mem (hfine.cone_mem ⟨_, hsingle⟩) hfiber)
      have hgy : g y = a' := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hya
        simp [a', ← hya]
      exact hg y (hgy ▸ hcone rfl)

end MetaMathlibExt

end
