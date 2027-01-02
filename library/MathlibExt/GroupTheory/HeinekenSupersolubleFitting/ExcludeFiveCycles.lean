/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.CycleAmbient
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# A moved full preimage supplies five mutually commuting quotient axes
-/

@[expose] public section

namespace HeinekenWitness.Orbit

open Key Remak Select
open Subgroup hiding commutator
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

private theorem injective_cycle {M X : Type*} [Group M] [MulAction M X] (a :
    M) (x : X) (h : a ^ 5 = 1)
    (hm : a • x ≠ x) : Function.Injective (fun i : Fin 5 => a ^ i.val • x) := by
  have hd := MulAction.pow_smul_eq_iff_period_dvd.mp (show a ^ 5 • x = x by rw [h, one_smul])
  have hp := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
    (fun he => hm (Function.minimalPeriod_eq_one_iff_isFixedPt.mp he))
  intro i j hh; apply Fin.ext
  have bound (k : Fin 5) : k.val < Function.minimalPeriod (fun y : X => a • y) x := by
    change k.val < MulAction.period a x; rw [hp]; exact k.isLt
  apply Function.iterate_injOn_Iio_minimalPeriod (f := (a • ·)) (x := x) (bound i) (bound j)
  simpa only [smul_iterate_apply] using hh

/-- Every full preimage of a coordinate factor lies in the derived group. -/
theorem full_le {n : ℕ} (F : V (Fin n) ≃* bar G) (i : Fin n) : full F i ≤ Key.R G := by
  rintro x ⟨v, _, hv⟩
  have hh : x ∈ ((Key.R G).map pr).comap pr := by change pr x ∈ bar G; rw [← hv]; exact v.property
  have hk : (pr (G := G)).ker ≤ Key.R G := (QuotientGroup.ker_mk' (J G)).le.trans inf_le_left
  rwa [comap_map_eq_self hk] at hh

/-- Distinct full preimages commute modulo the center of the derived group. -/
theorem full_cross {n : ℕ} (F : V (Fin n) ≃* bar G) {i j : Fin n} (h : i ≠ j) :
    ⁅full F i, full F j⁆ ≤ J G := by
  apply commutator_le.mpr
  rintro x ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, hx⟩ y ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hy⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change pr ⁅x, y⁆ = 1; rw [map_commutatorElement, ← hx, ← hy]
  have hcomm : Commute (embed i u) (embed j v) := Pi.mulSingle_commute (f :=
    fun _ : Fin n => PQ) h u v
  exact commutatorElement_eq_one_iff_commute.mpr ((hcomm.map F.toMonoidHom).map (bar G).subtype)

/-- An operator of order dividing five in a normal key subgroup cannot move a lifted factor of
another normal key subgroup if all five translates are full coordinate factors. -/
theorem no_move {A B : Subgroup G} [A.Normal] [B.Normal] (ha : Member A) (hb : Member B)
    {n : ℕ} (F : V (Fin n) ≃* bar A) (g : B) (hg : g ^ 5 = 1) (i : Fin n) (l : P →* A)
    (il : Function.Injective l) (hl : l.range ≤ full F i)
    (perm : ∀ k : Fin 5, ∃ j, (full F i).map ((quoConj A g.val) ^ k.val).toMonoidHom = full F j) :
    (full F i).map (quoConj A g.val).toMonoidHom = full F i := by
  let a := quoConj A g.val
  have h5 : a ^ 5 = 1 := by change (MulAut.conjNormal (H :=
          A) g.val) ^ 5 = 1; rw [← map_pow, ← B.coe_pow, hg, coe_one, map_one]
  by_contra hm
  have hi := injective_cycle a (full F i) h5 hm
  choose t ht using perm
  have hs (k : Fin 5) : (copyAt a l k).range ≤ full F (t k) := by
    rw [← ht k, copyAt, MonoidHom.range_comp]; exact map_mono hl
  have hc (k m : Fin 5) (hh : k ≠ m) : ⁅(copyAt a l k).range, (copyAt a l m).range⁆ ≤ J A := by
    apply (commutator_mono (hs k) (hs m)).trans (full_cross F ?_)
    intro he; apply hh; apply hi; exact (ht k).trans ((congrArg (full F) he).trans (ht m).symm)
  have hr (k : Fin 5) := (hs k).trans (full_le F _)
  have hn := five_cycle_nonzero (Z := J A) (D := Key.R A) inf_le_right a h5 l il hr hc
  let x := shiftSeed a (l b); let y := shiftSeed a (l c); let w := shiftSeed a ((a ^ 4) (l c))
  have hx : x.val ∈ der B := seed_mem ha hb g (hr 0 ⟨b, rfl⟩)
  have hy : y.val ∈ der B := seed_mem ha hb g (hr 0 ⟨c, rfl⟩)
  have hw : w.val ∈ der B := seed_mem ha hb g (hr 4 ⟨c, rfl⟩)
  apply hn; apply A.subtype_injective
  change A.subtype ⁅⁅⁅word a x, word a y⁆, y⁆, w⁆ = A.subtype 1
  rw [map_one, map_commutatorElement, map_commutatorElement, map_commutatorElement,
    map_word A.subtype a (MulAut.conj g.val) (fun _ => rfl),
      map_word A.subtype a (MulAut.conj g.val) (fun _ => rfl)]
  exact external_vanish hb g hg hx hy hy hw

end HeinekenWitness.Orbit
