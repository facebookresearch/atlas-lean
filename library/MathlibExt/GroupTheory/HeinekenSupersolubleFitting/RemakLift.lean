/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.RemakColumn

/-!
# Lifting sheared axes in the key group's actual derived group
-/

@[expose] public section

namespace HeinekenWitness.Remak

open Key
open Subgroup hiding commutator
open scoped commutatorElement
variable {G : Type*} [Group G] (c : Chart (Key.R G))

private theorem cross {i j : Fin c.n} (hij : i ≠ j) :
    ⁅(c.lift i).range, (c.lift j).range⁆ ≤ J G := by
  apply commutator_le.mpr
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change pr ⁅_, _⁆ = 1
  rw [map_commutatorElement, ← c.lift_axis, ← c.lift_axis, commutatorElement_eq_one_iff_commute]
  exact (Pi.mulSingle_commute hij (toPQ x) (toPQ y)).map c.f

private theorem strong_cross {i j : Fin c.n} (hij : i ≠ j) :
    Commuting ⁅(c.lift i).range, (c.lift i).range⁆ (c.lift j).range := by
  have hr : ⁅⁅(c.lift i).range, (c.lift j).range⁆, (c.lift i).range⁆ = ⊥ :=
    commutator_eq_bot_iff_le_centralizer.mpr (((cross c hij).trans inf_le_right).trans
      (Set.centralizer_subset (c.le_lift i)))
  exact commuting_iff.mpr (commutator_commutator_eq_bot_of_rotate hr
    (by rwa [commutator_comm (c.lift j).range (c.lift i).range]))

private noncomputable abbrev lin (j : Fin c.n) : center PQ →* G := (c.lift j).comp liftCentral
private theorem lin_mem (j : Fin c.n) (z : center PQ) :
    lin c j z ∈ ⁅(c.lift j).range, (c.lift j).range⁆ :=
  (map_commutator_eq (c.lift j)) ▸ (mem_map_of_mem (c.lift j) (liftCentral_derived z))

private theorem crosslin : Pairwise fun i j : Fin c.n => ∀ x y, Commute (lin c i x) (lin c j y) :=
  fun _ _ hij x y => strong_cross c hij _ (lin_mem c _ x) _ ⟨liftCentral y, rfl⟩

private noncomputable def pack := MonoidHom.noncommPiCoprod (lin c) (crosslin c)

private theorem pack_mod (z : Fin c.n → center PQ) : pr (pack c z) = c.f (fun j => (z j).val) := by
  let p := MonoidHom.pi (fun j => (center PQ).subtype.comp (Pi.evalMonoidHom (fun _ :
    Fin c.n => center PQ) j))
  suffices pr.comp (pack c) = c.f.comp p from DFunLike.congr_fun this z
  apply MonoidHom.pi_ext
  intro j v
  change pr (MonoidHom.noncommPiCoprod (lin c) _ (Pi.mulSingle j v)) = c.f (p (Pi.mulSingle j v))
  rw [MonoidHom.noncommPiCoprod_mulSingle]
  change pr (c.lift j (liftCentral v)) = _
  rw [← c.lift_axis, liftCentral_spec]
  apply congrArg c.f; funext i
  change Pi.mulSingle (M := fun _ => PQ) j v.val i = (Pi.mulSingle (M :=
    fun _ => center PQ) j v i).val
  by_cases he : i = j
  · subst i; simp
  · rw [Pi.mulSingle_eq_of_ne he, Pi.mulSingle_eq_of_ne he]; rfl

private theorem pack_comm (i : Fin c.n) (z : Fin c.n → center PQ) (hz : z i = 1) (x : P) :
    Commute (c.lift i x) (pack c z) := by
  unfold pack
  rw [MonoidHom.noncommPiCoprod_apply]
  apply Finset.noncommProd_induction
  · exact fun a b => Commute.mul_right
  · exact Commute.one_right _
  · intro j _
    by_cases he : j = i
    · subst j; rw [hz, map_one]; exact Commute.one_right _
    · exact (strong_cross c he _ (lin_mem c j _) _ ⟨x, rfl⟩).symm

private noncomputable def adjust (e : shears (Fin c.n)) (i : Fin c.n) :
    PQ →* (Fin c.n → center PQ) :=
  MonoidHom.pi fun j => if h : j = i then 1 else
    (((Pi.evalMonoidHom (fun _ : Fin c.n => PQ) j).comp (column e i)).codRestrict _
      (column_other e h))

private theorem adjust_diag (e : shears (Fin c.n)) (i : Fin c.n) (x : PQ) :
    adjust c e i x i = 1 := by simp [adjust]

/-- Each member of the invariant unordered decomposition has an actual embedded copy of `P` above
it. The new lift agrees with the original lift on the center and has the prescribed quotient map. -/
theorem lift_sheared_axis (e : shears (Fin c.n)) (i : Fin c.n) : ∃ l :
    P →* G, Function.Injective l ∧
    l.range ≤ Key.R G ∧ (∀ x : P, pr (l x) = c.f (column e i (toPQ x))) ∧
    ∀ x ∈ center P, l x = c.lift i x := by
  let K := (pack c).comp ((adjust c e i).comp toPQ)
  let L := ((c.lift i).noncommCoprod K (fun x t =>
    pack_comm c i _ (adjust_diag c e i (toPQ t)) x)).comp
    ((MonoidHom.id P).prod (MonoidHom.id P))
  have hval (x : P) : L x = c.lift i x * pack c (adjust c e i (toPQ x)) := rfl
  have hmod (x : P) : pr (L x) = c.f (column e i (toPQ x)) := by
    rw [hval, map_mul, ← c.lift_axis, pack_mod, ← map_mul]
    apply congrArg c.f; funext j
    by_cases he : j = i
    · subst j; rw [column_same]; simp [embed, adjust]
    · simp [embed, adjust, he]; rfl
  have hstay (x : P) (hx : x ∈ center P) : L x = c.lift i x := by
    rw [hval, show toPQ x = 1 from (QuotientGroup.eq_one_iff _).mpr hx, map_one, map_one, mul_one]
  refine ⟨L, (injective_iff_map_eq_one L).mpr (fun x hx => ?_), ?_, hmod, hstay⟩
  · have h := hmod x; rw [hx, map_one, ← map_one c.f] at h
    have hc := congrFun (c.inj h) i
    change 1 = column e i (toPQ x) i at hc
    rw [column_same] at hc
    exact (c.inj_lift i) ((hstay x ((QuotientGroup.eq_one_iff _).mp hc.symm)).symm.trans
      (hx.trans (map_one _).symm))
  · have hpack : (pack c).range ≤ Key.R G := by
      rw [pack, MonoidHom.noncommPiCoprod_range]
      apply iSup_le; intro j; rintro _ ⟨v, rfl⟩; exact c.le_lift j ⟨liftCentral v, rfl⟩
    rintro _ ⟨x, rfl⟩; rw [hval]; exact (Key.R G).mul_mem (c.le_lift i ⟨x, rfl⟩) (hpack ⟨_, rfl⟩)

end HeinekenWitness.Remak
