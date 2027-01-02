/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.SectionExt

import MathlibExt.AlgebraicGeometry.Modules.FlasqueAcyclic
import Mathlib.Tactic

/-!
# Čech cocycles of degree one for sheaves of modules on a scheme

Let `F` be a sheaf of modules on a scheme and `U` a family of open subsets. This file defines the
condition that every Čech 1-cocycle of `F` for the family `U` is a coboundary, and relates it to
the lifting of sections along the surjections with kernel `F`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restr`: the restriction of sections of a sheaf of modules.
* `AlgebraicGeometry.Scheme.Modules.CechVanishes`: every 1-cocycle is a coboundary.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_app_eq_of_cechVanishes`: for a short exact sequence
  `F ⟶ G ⟶ H`, if the 1-cocycles of `F` are coboundaries, then a section of `H` over the union of
  the family that lifts to `G` over the members of the family lifts to `G`.
* `AlgebraicGeometry.Scheme.Modules.cechVanishes_of_surjective_app`: conversely, for a finite family
  and `G` flasque, if `G ⟶ H` is surjective on the sections over the union of the family, then the
  1-cocycles of `F` are coboundaries.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The restriction of the sections of a sheaf of modules to a smaller open subset. -/
@[expose] noncomputable def restr (F : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Γ(F, V) →+ Γ(F, U) :=
  (F.presheaf.map (homOfLE h).op).hom

/-- The restriction to `U` of a section over `U` of a sheaf of modules is this section. -/
@[simp]
theorem restr_self (F : X.Modules) {U : X.Opens} (h : U ≤ U) (s : Γ(F, U)) : F.restr h s = s :=
  congr($(F.presheaf.map_id _) s)

/-- For open subsets `U ≤ V ≤ W`, the restriction to `U` of the restriction to `V` of a section over
`W` of a sheaf of modules is its restriction to `U`. -/
@[simp]
theorem restr_restr (F : X.Modules) {U V W : X.Opens} (h : U ≤ V) (h' : V ≤ W) (s : Γ(F, W)) :
    F.restr h (F.restr h' s) = F.restr (h.trans h') s :=
  (congr($(F.presheaf.map_comp (homOfLE h').op (homOfLE h).op) s)).symm

/-- The restriction of sections of a sheaf of modules is compatible with the multiplication by
functions: the restriction of `r • s` is the product of the restriction of `r` with that of `s`. -/
@[simp]
theorem restr_smul (F : X.Modules) {U V : X.Opens} (h : U ≤ V) (r : Γ(X, V)) (s : Γ(F, V)) :
    F.restr h (r • s) = X.presheaf.map (homOfLE h).op r • F.restr h s :=
  map_smul F (homOfLE h) r s

/-- A morphism of sheaves of modules commutes with the restriction of sections. -/
theorem app_restr {F G : X.Modules} (φ : F ⟶ G) {U V : X.Opens} (h : U ≤ V) (s : Γ(F, V)) :
    φ.app U (F.restr h s) = G.restr h (φ.app V s) :=
  congr($(φ.mapPresheaf.naturality (homOfLE h).op) s)

section Glue

variable (F : X.Modules) {ι : Type u} (U : ι → X.Opens) {W : X.Opens}

/-- Two sections of a sheaf of modules are equal if their restrictions to the members of an open
cover are. -/
theorem eq_of_restr_eq (hW : W ≤ ⨆ i, U i) {s t : Γ(F, W)} (hU : ∀ i, U i ≤ W)
    (h : ∀ i, F.restr (hU i) s = F.restr (hU i) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U W
    (fun i ↦ homOfLE (hU i)) hW s t h

/-- Sections of a sheaf of modules over the members of an open cover that agree on the
intersections glue. -/
theorem exists_restr_eq (hU : ∀ i, U i ≤ W) (hW : W ≤ ⨆ i, U i) (s : ∀ i, Γ(F, U i))
    (h : ∀ i j, F.restr (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      F.restr (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃ t : Γ(F, W), ∀ i, F.restr (hU i) t = s i :=
  (TopCat.Sheaf.existsUnique_gluing' (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U W
    (fun i ↦ homOfLE (hU i)) hW s h).exists

end Glue

section Cech

variable (F : X.Modules) {ι : Type*} (U : ι → X.Opens)

/-- The condition that a family `m` of sections of `F` over the intersections `U i ⊓ U j` is a Čech
1-cocycle: `m i j + m j k = m i k` over `U i ⊓ U j ⊓ U k`. -/
@[expose] def IsCechCocycle (m : ∀ i j, Γ(F, U i ⊓ U j)) : Prop :=
  ∀ i j k, F.restr (inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U j) (m i j) +
      F.restr (inf_le_inf_right (U k) inf_le_right : U i ⊓ U j ⊓ U k ≤ U j ⊓ U k) (m j k) =
    F.restr (inf_le_inf_right (U k) inf_le_left : U i ⊓ U j ⊓ U k ≤ U i ⊓ U k) (m i k)

/-- The condition that every Čech 1-cocycle of `F` for the family `U` is a coboundary, that is, of
the form `m i j = y i - y j` for sections `y i` of `F` over `U i`. -/
@[expose] def CechVanishes : Prop :=
  ∀ m : ∀ i j, Γ(F, U i ⊓ U j), F.IsCechCocycle U m → ∃ y : ∀ i, Γ(F, U i), ∀ i j,
    m i j = F.restr inf_le_left (y i) - F.restr inf_le_right (y j)

variable {F U}

/-- A Čech 1-cocycle `m` of a sheaf of modules, for a family of open subsets, satisfies
`m i i = 0`. -/
theorem IsCechCocycle.self {m : ∀ i j, Γ(F, U i ⊓ U j)} (hm : F.IsCechCocycle U m) (i : ι) :
    m i i = 0 := by
  have h := congrArg (F.restr (le_inf le_rfl inf_le_left : U i ⊓ U i ≤ U i ⊓ U i ⊓ U i)) (hm i i i)
  simpa using h

/-- A Čech 1-cocycle `m` of a sheaf of modules, for a family `U` of open subsets, satisfies
`m i j = -m j i` over `U j ⊓ U i`. -/
theorem IsCechCocycle.symm {m : ∀ i j, Γ(F, U i ⊓ U j)} (hm : F.IsCechCocycle U m) (i j : ι) :
    F.restr (le_inf inf_le_right inf_le_left : U j ⊓ U i ≤ U i ⊓ U j) (m i j) = - m j i := by
  have h := congrArg (F.restr (le_inf le_rfl inf_le_left : U j ⊓ U i ≤ U j ⊓ U i ⊓ U j)) (hm j i j)
  simp only [map_add, restr_restr, hm.self, map_zero, restr_self] at h
  exact eq_neg_of_add_eq_zero_right h

end Cech

section Flasque

open MathlibExt.AlgebraicGeometry.FlasqueModules (flq)

/-- On a flasque sheaf of modules, every Čech 1-cocycle for a finite family of open subsets is a
coboundary. -/
theorem cechVanishes_of_flq {F : X.Modules} (hF : flq X F) {ι : Type u} [Finite ι]
    (U : ι → X.Opens) : F.CechVanishes U := by
  classical
  intro m hm
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ y : ∀ i, Γ(F, U i), ∀ i ∈ s, ∀ j ∈ s,
      m i j = F.restr inf_le_left (y i) - F.restr inf_le_right (y j) by
    obtain ⟨y, hy⟩ := h Finset.univ
    exact ⟨y, fun i j ↦ hy i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert n s hn ih =>
    obtain ⟨y, hy⟩ := ih
    -- the sections `y i - m i n` glue and extend to a section over `U n`
    let V : s → X.Opens := fun i ↦ U i ⊓ U n
    obtain ⟨z, hz⟩ := F.exists_restr_eq V (W := ⨆ i, V i) (le_iSup V) le_rfl
      (fun i ↦ F.restr inf_le_left (y i) - m i n) (by
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        have h1 := congrArg (F.restr (le_inf (le_inf (inf_le_left.trans inf_le_left)
          (inf_le_right.trans inf_le_left)) (inf_le_left.trans inf_le_right) :
            U i ⊓ U n ⊓ (U j ⊓ U n) ≤ U i ⊓ U j ⊓ U n)) (hm i j n)
        simp only [hy i hi j hj, map_add, map_sub, restr_restr] at h1
        simp only [map_sub, restr_restr]
        rw [← h1]
        abel)
    have hV : ⨆ i, V i ≤ U n := iSup_le fun i ↦ inf_le_right
    obtain ⟨w, hw⟩ := hF hV z
    replace hw : F.restr hV w = z := hw
    have hin : ∀ i ∈ s, m i n = F.restr inf_le_left (y i) - F.restr inf_le_right w := by
      intro i hi
      have h1 := hz ⟨i, hi⟩
      rw [← hw, restr_restr] at h1
      rw [h1, sub_sub_cancel]
    refine ⟨Function.update y n w, fun i hi j hj ↦ ?_⟩
    obtain rfl | hi := Finset.mem_insert.mp hi
    · obtain rfl | hj := Finset.mem_insert.mp hj
      · rw [hm.self, sub_self]
      · have hji : j ≠ i := fun h ↦ hn (h ▸ hj)
        rw [Function.update_self, Function.update_of_ne hji, ← neg_eq_iff_eq_neg.mpr (hm.symm j i),
          hin j hj]
        simp
    · clear * - hin hy hn hi hj
      have hin' : i ≠ n := fun h ↦ hn (h ▸ hi)
      obtain rfl | hj := Finset.mem_insert.mp hj
      · rw [Function.update_self, Function.update_of_ne hin', hin i hi]
      · have hjn : j ≠ n := fun h ↦ hn (h ▸ hj)
        rw [Function.update_of_ne hin', Function.update_of_ne hjn, hy i hi j hj]

end Flasque

section ShortExact

open MathlibExt.AlgebraicGeometry.FlasqueModules (flq)

variable {S : ShortComplex X.Modules} (hS : S.ShortExact) {ι : Type u} {U : ι → X.Opens}
  {W : X.Opens} (hW : ⨆ i, U i = W)
include hS hW

/-- Let `F ⟶ G ⟶ H` be a short exact sequence of sheaves of modules, and let `U` be a family of
open subsets with union `W`. If every Čech 1-cocycle of `F` for `U` is a coboundary, then a section
of `H` over `W` whose restriction to each `U i` lifts to `G` lifts to `G`. -/
theorem exists_app_eq_of_cechVanishes (h : S.X₁.CechVanishes U) (s : Γ(S.X₃, W))
    (hs : ∀ i, ∃ x, S.g.app (U i) x = S.X₃.restr (hW ▸ le_iSup U i) s) :
    ∃ t, S.g.app W t = s := by
  have := hS.mono_f
  have hf : ∀ V, Function.Injective (S.f.app V) :=
    MathlibExt.AlgebraicGeometry.SectionExt.injective_app_of_mono S.f
  have hUW : ∀ i, U i ≤ W := fun i ↦ hW ▸ le_iSup U i
  choose x hx using hs
  have h0 : ∀ i j, S.g.app (U i ⊓ U j) (S.X₂.restr inf_le_left (x i) -
      S.X₂.restr inf_le_right (x j)) = 0 := fun i j ↦ by
    rw [map_sub, app_restr, app_restr, hx, hx, restr_restr, restr_restr, sub_self]
  choose m hm using fun i j ↦ exists_app_eq_of_shortExact hS _ _ (h0 i j)
  obtain ⟨y, hy⟩ := h m fun i j k ↦ hf _ (by
    rw [map_add, app_restr, app_restr, app_restr, hm, hm, hm]
    simp)
  obtain ⟨t, ht⟩ := S.X₂.exists_restr_eq U hUW hW.ge (fun i ↦ x i - S.f.app _ (y i)) fun i j ↦ by
    have h1 := congrArg (S.f.app _) (hy i j)
    rw [hm, map_sub, app_restr, app_restr] at h1
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h1
  refine ⟨t, S.X₃.eq_of_restr_eq U hW.ge hUW fun i ↦ ?_⟩
  rw [← app_restr, ht, map_sub, hx]
  have h2 : S.g.app (U i) (S.f.app (U i) (y i)) = 0 :=
    congr($(congrArg (fun φ ↦ Hom.app φ (U i)) S.zero) (y i))
  rw [h2, sub_zero]

/-- Let `F ⟶ G ⟶ H` be a short exact sequence of sheaves of modules, and let `U` be a family of
open subsets with union `W`. If every Čech 1-cocycle of `F` for `U` is a coboundary and the sections
of `H` over each `U i` lift to `G`, then the sections of `H` over `W` lift to `G`. -/
theorem surjective_app_of_cechVanishes (hU : ∀ i, Function.Surjective (S.g.app (U i)))
    (h : S.X₁.CechVanishes U) : Function.Surjective (S.g.app W) :=
  fun s ↦ exists_app_eq_of_cechVanishes hS hW h s fun i ↦ hU i _

/-- Let `F ⟶ G ⟶ H` be a short exact sequence of sheaves of modules with `G` flasque, and let `U` be
a finite family of open subsets with union `W`. If the sections of `H` over `W` lift to `G`, then
every Čech 1-cocycle of `F` for `U` is a coboundary. -/
theorem cechVanishes_of_surjective_app [Finite ι] (hG : flq X S.X₂)
    (h : Function.Surjective (S.g.app W)) : S.X₁.CechVanishes U := by
  have := hS.mono_f
  have hf : ∀ V, Function.Injective (S.f.app V) :=
    MathlibExt.AlgebraicGeometry.SectionExt.injective_app_of_mono S.f
  have hUW : ∀ i, U i ≤ W := fun i ↦ hW ▸ le_iSup U i
  have hgf : ∀ V (y : Γ(S.X₁, V)), S.g.app V (S.f.app V y) = 0 := fun V y ↦
    congr($(congrArg (fun φ ↦ Hom.app φ V) S.zero) y)
  intro m hm
  obtain ⟨x, hx⟩ := cechVanishes_of_flq hG U (fun i j ↦ S.f.app _ (m i j)) fun i j k ↦ by
    rw [← app_restr, ← app_restr, ← app_restr, ← map_add, hm i j k]
  obtain ⟨r, hr⟩ := S.X₃.exists_restr_eq U hUW hW.ge (fun i ↦ S.g.app _ (x i)) fun i j ↦ by
    rw [← sub_eq_zero, ← app_restr, ← app_restr, ← map_sub, ← hx, hgf]
  obtain ⟨t, rfl⟩ := h r
  have h0 : ∀ i, S.g.app (U i) (x i - S.X₂.restr (hUW i) t) = 0 := fun i ↦ by
    rw [map_sub, app_restr, hr, sub_self]
  choose y hy using fun i ↦ exists_app_eq_of_shortExact hS _ _ (h0 i)
  refine ⟨y, fun i j ↦ hf _ ?_⟩
  rw [hx, map_sub, app_restr, app_restr, hy, hy, map_sub, map_sub, restr_restr, restr_restr,
    sub_sub_sub_cancel_right]

end ShortExact

end AlgebraicGeometry.Scheme.Modules
