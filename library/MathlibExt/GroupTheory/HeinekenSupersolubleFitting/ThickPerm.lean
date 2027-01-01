/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.AmbientCoords
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.SliceMoved
public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.MixedNormalization

/-!
# Every ambient element permutes the factors after adjoining the second center
-/

@[expose] public section

namespace HeinekenWitness.Copies

open Key Remak Select
open Subgroup hiding commutator
open scoped Pointwise
variable {G : Type*} [Group G] {n : ℕ}

private abbrev thick (i : Fin n) := axis i ⊔ center (V (Fin n))

private theorem thick_perm (a : MulAut (V (Fin n))) (i : Fin n) :
    ∃ j, (thick i).map a.toMonoidHom = thick j := by
  obtain ⟨m, hm, h⟩ := monomial_mod_center a
  have hmi : (axis i).map m.toMonoidHom ∈ axes (Fin n) := hm ▸ (show (axis i).map m.toMonoidHom ∈
    Set.image (fun K : Subgroup (V (Fin n)) => K.map m.toMonoidHom) (axes (Fin n)) from ⟨axis i,
      ⟨i, rfl⟩, rfl⟩)
  obtain ⟨j, hj⟩ := hmi
  let Z := center (V (Fin n)); let q := QuotientGroup.mk' Z
  have he : q.comp a.toMonoidHom = q.comp m.toMonoidHom := MonoidHom.ext (fun x => by
    change q (a x) = q (m x)
    apply inv_mul_eq_one.mp
    rw [← map_inv, ← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    change (a x)⁻¹ * m x ∈ center (V (Fin n))
    rw [Subgroup.center_pi]; intro k _
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (center PQ) ((a x k)⁻¹ * m x k) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel])
  refine ⟨j, ?_⟩
  have hv := congrArg (fun t => (axis i).map t) he
  change (axis i).map (q.comp _) = (axis i).map (q.comp _) at hv
  rw [← Subgroup.map_map, ← Subgroup.map_map, ← hj] at hv
  have hc := congrArg (Subgroup.comap q) hv
  rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at hc
  rw [thick, Subgroup.map_sup, show (center (V (Fin n))).map a.toMonoidHom =
    Z from map_center_eq a]; exact hc

private theorem transport {X : Type*} [Group X] (S : Subgroup G) [S.Normal] (f : S →* X)
    (hf : Function.Surjective f) (hk : f.ker = center S) (g : G) :
    ∃ a : MulAut X, ∀ K : Subgroup X, (pre S f K).map (MulAut.conj g).toMonoidHom =
      pre S f (K.map a.toMonoidHom) := by
  let b := MulAut.conjNormal (H := S) g
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  let d := QuotientGroup.congr f.ker f.ker b (by rw [hk]; exact map_center_eq b)
  let a := (e.symm.trans d).trans e
  have ha (x : S) : a (f x) = f (b x) := by
    change e (d (e.symm (f x))) = _
    rw [show e.symm (f x) = QuotientGroup.mk' _ x from e.injective (e.apply_symm_apply _)]
    rfl
  refine ⟨a, fun K => ?_⟩
  ext x; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨b v, ⟨f v, hv, ha _⟩, rfl⟩
  · rintro ⟨v, ⟨y, hy, he⟩, rfl⟩
    have ht : f (b.symm v) = y := a.injective (by rw [ha, b.apply_symm_apply]; exact he.symm)
    exact ⟨(b.symm v).val, ⟨b.symm v, (show f (b.symm v) ∈ K from ht.symm ▸ hy),
      rfl⟩, congrArg Subtype.val (b.apply_symm_apply v)⟩

private theorem pre_sup {X : Type*} [Group X] (S : Subgroup G) (f : S →* X) (hf :
    Function.Surjective f)
    (K L : Subgroup X) : pre S f (K ⊔ L) = pre S f K ⊔ pre S f L := by
  rw [pre, pre, pre, ← Subgroup.map_sup]; apply congrArg (Subgroup.map S.subtype)
  let Y := K.comap f ⊔ L.comap f
  have hk : f.ker ≤ Y := (K.ker_le_comap f).trans le_sup_left
  have hm : Y.map f = K ⊔ L := by rw [Subgroup.map_sup, map_comap_eq_self_of_surjective hf,
    map_comap_eq_self_of_surjective hf]
  exact (congrArg (Subgroup.comap f) hm).symm.trans (comap_map_eq_self hk)

/-- The family of thickened full preimages is permuted by all of the ambient group, not just
by its Sylow subgroup. -/
theorem thick_family (A : Subgroup G) [A.Normal] (F : V (Fin n) ≃* bar A) :
    let K := fun i => (full F i).map A.subtype ⊔ secondInside (der A)
    ∀ g : G, ∀ i, ∃ j, (K i).map (MulAut.conj g).toMonoidHom = K j := by
  obtain ⟨f, hf, hk, hi⟩ := quotient_coords A F
  let K := fun i => (full F i).map A.subtype ⊔ secondInside (der A)
  have he (i : Fin n) : pre (der A) f (thick i) = K i :=
    (pre_sup _ _ hf _ _).trans (congrArg₂ (· ⊔ ·) (hi i) (second_pre _ _ hf hk))
  change ∀ g : G, ∀ i, ∃ j, (K i).map (MulAut.conj g).toMonoidHom = K j
  intro g i; obtain ⟨a, ha⟩ := transport _ f hf hk g
  obtain ⟨j, hj⟩ := thick_perm a i
  refine ⟨j, ?_⟩; rw [← he i, ha, hj, he j]

end HeinekenWitness.Copies
