/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Minimal

/-!
# Finite images that persist under coloring

For a permutation group with finite orbits, suppose that fixing a suitable finite
set outside any forbidden finite region forces fixation on a prescribed finite set.
Consider finite images of groups acting through this group, with the image determined
by finitely many coordinates. An image persists if every finite black set outside
some forbidden region leaves the image unchanged on its setwise stabilizer.

Minimizing an image under further colorings gives a persistent image. By first
choosing fresh coordinates that detect the kernel, we obtain finite permutation
witnesses for the class of persistent groups.
-/

namespace DistinguishingSet

variable {Ω H F : Type} [Group H] [Group F] {J : Subgroup (Equiv.Perm Ω)}

private def cells (J : Subgroup (Equiv.Perm Ω)) (B : Set Ω) : Set Ω :=
  ⋃ x ∈ B, MulAction.orbit J x

private lemma cells_finite (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    {B : Set Ω} (hB : B.Finite) : (cells J B).Finite :=
  hB.biUnion fun x _ => hJ x

private lemma subset_cells (J : Subgroup (Equiv.Perm Ω)) (B : Set Ω) :
    B ⊆ cells J B :=
  fun x hx => Set.mem_iUnion₂.mpr ⟨x, hx, MulAction.mem_orbit_self x⟩

private lemma cells_image (g : Equiv.Perm Ω) (hg : g ∈ J) (B : Set Ω) :
    g '' cells J B = cells J B := by
  unfold cells
  rw [Set.image_iUnion₂]
  refine Set.iUnion_congr fun x => Set.iUnion_congr fun _ => ?_
  exact MulAction.smul_orbit (⟨g, hg⟩ : J) x

private lemma cells_disjoint {B D : Set Ω} (hd : Disjoint B (cells J D)) :
    Disjoint (cells J B) D := by
  refine Set.disjoint_left.mpr fun x hx hxD => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  exact Set.disjoint_left.mp hd hy
    (Set.mem_iUnion₂.mpr ⟨x, hxD, MulAction.mem_orbit_symm.mp hxy⟩)

-- Split a coloring along an invariant set, even if neither color is used on one side.
private lemma split_colors {g : Equiv.Perm Ω} {S B U : Set Ω}
    (hs : g '' S = S) (hb : B ⊆ S) (hu : Disjoint U S)
    (he : g '' (B ∪ U) = B ∪ U) : g '' B = B ∧ g '' U = U := by
  have h : (B ∪ U) ∩ S = B := by
    rw [Set.union_inter_distrib_right, Set.inter_eq_self_of_subset_left hb,
      Set.disjoint_iff_inter_eq_empty.mp hu, Set.union_empty]
  have h₁ : g '' B = B := by
    calc
      g '' B = g '' ((B ∪ U) ∩ S) := by rw [h]
      _ = B := by rw [Set.image_inter g.injective, he, hs, h]
  have h₂ : (B ∪ U) \ B = U := by
    rw [Set.union_comm]
    exact Set.union_sdiff_cancel_right (Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_of_subset_right hb hu)).le
  refine ⟨h₁, ?_⟩
  calc
    g '' U = g '' ((B ∪ U) \ B) := by rw [h₂]
    _ = U := by rw [Set.image_sdiff g.injective, he, h₁, h₂]

private def keep (r : H →* Equiv.Perm Ω) (B : Set Ω) : Subgroup H :=
  (@MulAction.stabilizer (Equiv.Perm Ω) (Set Ω) _ Set.mulActionSet B).comap r

-- An element fixing the specified coordinates acts trivially in the quotient.
private def Detected (r : H →* Equiv.Perm Ω) (π : H →* F) : Prop :=
  ∃ E : Set Ω, E.Finite ∧ ∀ g, (∀ x ∈ E, r g x = x) → π g = 1

private def Persistent (J : Subgroup (Equiv.Perm Ω)) (F : Type) [Group F] : Prop :=
  ∃ (H : Type) (_ : Group H) (r : H →* Equiv.Perm Ω) (π : H →* F),
    (∀ g, r g ∈ J) ∧ Detected r π ∧
    ∃ D : Set Ω, D.Finite ∧ ∀ B : Set Ω, B.Finite → Disjoint B D →
      ∀ t : F, ∃ g : H, r g '' B = B ∧ π g = t

private lemma persistent_subgroup (hp : Persistent J F) (L : Subgroup F) :
    Persistent J L := by
  obtain ⟨H, hH, r, π, hr, ⟨E, hE, he⟩, D, hD, hp⟩ := hp
  let K := L.comap π
  let q := (π.comp K.subtype).codRestrict L (fun x => x.property)
  refine ⟨K, inferInstance, r.comp K.subtype, q, fun g => hr g,
    ⟨E, hE, fun g h => Subtype.ext (he g h)⟩, D, hD, ?_⟩
  intro B hB hd t
  obtain ⟨g, hg, hgt⟩ := hp B hB hd t
  exact ⟨⟨g, show π g ∈ L from hgt.symm ▸ t.property⟩, hg, Subtype.ext hgt⟩

private lemma persistent_image {F' : Type} [Group F'] (hp : Persistent J F)
    (f : F →* F') (hf : Function.Surjective f) : Persistent J F' := by
  obtain ⟨H, hH, r, π, hr, ⟨E, hE, he⟩, D, hD, hp⟩ := hp
  refine ⟨H, hH, r, f.comp π, hr, ⟨E, hE, ?_⟩, D, hD, ?_⟩
  · intro g h
    rw [MonoidHom.comp_apply, he g h, map_one]
  · intro B hB hd t
    obtain ⟨s, rfl⟩ := hf t
    obtain ⟨g, hg, hgs⟩ := hp B hB hd s
    exact ⟨g, hg, congrArg f hgs⟩

-- Minimize by inclusion in the finite power set. No comparison of cardinalities
-- of the (possibly infinite) acting subgroups is needed.
private lemma minimize [Finite F] (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (r : H →* Equiv.Perm Ω) (hr : ∀ g, r g ∈ J)
    (π : H →* F) (hπ : Detected r π) {D : Set Ω} (hD : D.Finite) :
    ∃ B : Set Ω, B.Finite ∧ Disjoint B D ∧
      Persistent J (π.comp (keep r B).subtype).range := by
  let image (B : Set Ω) : Set F := ↑(π.comp (keep r B).subtype).range
  obtain ⟨B, ⟨hB, hd⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun B : Set Ω => B.Finite ∧ Disjoint B D) image
    ⟨∅, Set.finite_empty, Set.empty_disjoint _⟩
  let K := keep r B
  let q := π.comp K.subtype
  obtain ⟨E, hE, he⟩ := hπ
  refine ⟨B, hB, hd, K, inferInstance, r.comp K.subtype, q.rangeRestrict,
    fun g => hr g, ⟨E, hE, fun g h => Subtype.ext (he g h)⟩,
    D ∪ cells J B, hD.union (cells_finite hJ hB), ?_⟩
  intro U hU hu t
  obtain ⟨hud, hub⟩ := Set.disjoint_union_right.mp hu
  have split (g : keep r (B ∪ U)) : r g '' B = B ∧ r g '' U = U :=
    split_colors (cells_image _ (hr g) B) (subset_cells J B) hub g.property
  have sub : image (B ∪ U) ⊆ image B := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨g, (split g).1⟩, rfl⟩
  have ht := hmin ⟨hB.union hU, Set.disjoint_union_left.mpr ⟨hd, hud⟩⟩ sub t.property
  obtain ⟨g, hg⟩ := ht
  exact ⟨⟨g, (split g).1⟩, (split g).2, Subtype.ext hg⟩

-- Restriction to a finite invariant set has a detected kernel.
private lemma restrict_action (r : H →* Equiv.Perm Ω) (Y : Set Ω) (hY : Y.Finite)
    (hy : ∀ g, r g '' Y = Y) :
    ∃ ρ : H →* Equiv.Perm Y, Detected r ρ ∧ ∀ g (x : Y), (ρ g x).val = r g x := by
  have stable (g : H) (x : Ω) : r g x ∈ Y ↔ x ∈ Y := by
    constructor
    · intro hx
      rw [← hy g] at hx
      obtain ⟨y, hy', he⟩ := hx
      exact (r g).injective he ▸ hy'
    · intro hx
      exact hy g ▸ Set.mem_image_of_mem (r g) hx
  let ρ : H →* Equiv.Perm Y :=
    { toFun := fun g => (r g).subtypePerm (p := fun x => x ∈ Y) (stable g)
      map_one' := by
        ext x
        change r 1 x.val = x.val
        rw [map_one]
        rfl
      map_mul' := by
        intro g k
        ext x
        change r (g * k) x.val = r g (r k x.val)
        rw [map_mul]
        rfl }
  refine ⟨ρ, ⟨Y, hY, ?_⟩, fun _ _ => rfl⟩
  intro g h
  exact Equiv.ext fun x => Subtype.ext (h x x.property)

private def FreshDetection (J : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ D E : Set Ω, D.Finite → E.Finite →
    ∃ T : Set Ω, T.Finite ∧ Disjoint T D ∧
      ∀ g ∈ J, (∀ x ∈ T, g x = x) → ∀ x ∈ E, g x = x

-- Detect the original quotient on new coordinates Y. The group obtained by
-- minimizing the action on Y is the witness, not the group left after coloring Y.
private lemma persistent_witness (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (hf : FreshDetection J) (hp : Persistent J F) :
    ∃ (Y : Type) (_ : Finite Y) (P : Subgroup (Equiv.Perm Y)), Persistent J P ∧
      ∃ π : P →* F, ∀ B : Set Y, ∀ t : F, ∃ g : P, g.val '' B = B ∧ π g = t := by
  obtain ⟨H, hH, r, π, hr, ⟨E, hE, he⟩, D, hD, hp⟩ := hp
  obtain ⟨T, hT, ht, force⟩ := hf (cells J D) E (cells_finite hJ hD) hE
  let Y := cells J T
  have hY : Y.Finite := cells_finite hJ hT
  have hd : Disjoint Y D := cells_disjoint ht
  have hy (g : H) : r g '' Y = Y := cells_image _ (hr g) T
  obtain ⟨ρ, hρ, act⟩ := restrict_action r Y hY hy
  have : Finite Y := hY
  obtain ⟨B, hB, hb, pers⟩ := minimize hJ r hr ρ hρ (hD.union hY)
  let K := keep r B
  let q := ρ.comp K.subtype
  let p := π.comp K.subtype
  have ker : q.ker ≤ p.ker := by
    intro g hg
    have h : ρ g.val = 1 := MonoidHom.mem_ker.mp hg
    apply MonoidHom.mem_ker.mpr
    apply he
    apply force _ (hr g)
    intro x hx
    let y : Y := ⟨x, subset_cells J T hx⟩
    change r g.val y.val = y.val
    rw [← act, h]
    rfl
  let e := QuotientGroup.quotientKerEquivRange q
  let f := (QuotientGroup.lift _ p ker).comp e.symm.toMonoidHom
  have factor (g : K) : f (q.rangeRestrict g) = π g.val := by
    change QuotientGroup.lift _ p ker (e.symm (e (QuotientGroup.mk g))) = p g
    rw [e.symm_apply_apply, QuotientGroup.lift_mk']
  refine ⟨Y, inferInstance, q.range, pers, f, ?_⟩
  intro U t
  let V := Subtype.val '' U
  have hv : V ⊆ Y := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨hbd, hby⟩ := Set.disjoint_union_right.mp hb
  obtain ⟨g, hg, hgt⟩ := hp (V ∪ B) ((hY.subset hv).union hB)
    (Set.disjoint_union_left.mpr ⟨Set.disjoint_of_subset_left hv hd, hbd⟩) t
  obtain ⟨hgV, hgB⟩ := split_colors (hy g) hv hby hg
  let k : K := ⟨g, hgB⟩
  refine ⟨q.rangeRestrict k, ?_, (factor k).trans hgt⟩
  apply (Set.image_injective.mpr (Subtype.val_injective (p := fun x => x ∈ Y)))
  change Subtype.val '' (ρ g '' U) = V
  rw [Set.image_image]
  unfold V at hgV
  rw [Set.image_image] at hgV
  simpa only [act] using hgV

private lemma persistent_hasWitnesses (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (hf : FreshDetection J) : HasWitnesses (Persistent J) where
  subgroup hp L := persistent_subgroup hp L
  image hp f hf' := persistent_image hp f hf'
  witness hp := persistent_witness hJ hf hp

/-- Let `J` have finite orbits and suppose that fixing some finite set outside any
finite forbidden region forces pointwise fixation of any given finite target.
Assume also that the finite members of every class with witnesses are trivial.
For any point `a` and finite forbidden set `D`, there is a finite invariant set
outside `D` and a subset of it whose setwise stabilizer in `J` fixes `a`. -/
public theorem force_point
    (h : ∀ C : (G : Type) → [Group G] → Prop, HasWitnesses C →
      ∀ (F : Type) [Group F] [Finite F], C F → Subsingleton F)
    (hJ : ∀ x : Ω, (MulAction.orbit J x).Finite)
    (hf : ∀ D E : Set Ω, D.Finite → E.Finite →
      ∃ T : Set Ω, T.Finite ∧ Disjoint T D ∧
        ∀ g ∈ J, (∀ x ∈ T, g x = x) → ∀ x ∈ E, g x = x)
    (a : Ω) (D : Set Ω) (hD : D.Finite) :
    ∃ S B : Set Ω, S.Finite ∧ Disjoint S D ∧ B ⊆ S ∧
      (∀ g ∈ J, g '' S = S) ∧ ∀ g ∈ J, g '' B = B → g a = a := by
  let Y := cells J {a}
  have hY : Y.Finite := cells_finite hJ (Set.finite_singleton _)
  have : Finite Y := hY
  obtain ⟨ρ, hρ, act⟩ := restrict_action J.subtype Y hY
    (fun g => cells_image _ g.property {a})
  obtain ⟨B, hB, hb, pers⟩ := minimize hJ J.subtype (fun g => g.property)
    ρ hρ (cells_finite hJ hD)
  let q := ρ.comp (keep J.subtype B).subtype
  have sub : Subsingleton q.range := h _ (persistent_hasWitnesses hJ hf) _ pers
  refine ⟨cells J B, B, cells_finite hJ hB, cells_disjoint hb, subset_cells J B,
    fun g hg => cells_image g hg B, ?_⟩
  intro g hg he
  let k : keep J.subtype B := ⟨⟨g, hg⟩, he⟩
  have e : ρ k.val = 1 := congrArg Subtype.val (sub.elim (q.rangeRestrict k) 1)
  let y : Y := ⟨a, subset_cells J {a} rfl⟩
  change J.subtype k.val y.val = y.val
  rw [← act, e]
  rfl

end DistinguishingSet
