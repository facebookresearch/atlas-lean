/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders

/-!
# The germ of a local frame generates the stalk freely

Let `M` be a sheaf of modules on a scheme `X`, and `e` a section of `M` over an open `V` such that
for every open `W ≤ V` each section of `M` over `W` is uniquely a multiple of the restriction of
`e` (a frame of `M` on `V`, as a line bundle has around every point). Then for every `x ∈ V`, each
element of the stalk `M_x` is uniquely `r • e_x` with `r ∈ 𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq`).
-/

@[expose] public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- **The germ of a frame is a basis of the stalk.** Let `M` be a sheaf of modules on a scheme `X`
and `e` a section of `M` over an open `V` such that, for every open `W ≤ V`, each section of `M`
over `W` is `a • e|_W` for a unique `a ∈ Γ(X, W)`. Then for every point `x` of `V`, each element of
the stalk `M_x` is `r • e_x` for a unique `r` in the local ring `𝒪_{X,x}`. -/
theorem Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq (M : X.Modules)
    {V : X.Opens} (e : M.presheaf.obj (Opposite.op V))
    (he : ∀ (W : X.Opens) (hW : W ≤ V) (m : M.presheaf.obj (Opposite.op W)),
      ∃! a : X.presheaf.obj (Opposite.op W), a • M.presheaf.map (homOfLE hW).op e = m)
    {x : X} (hx : x ∈ V) (m : M.presheaf.stalk x) :
    ∃! r : X.presheaf.stalk x, r • M.presheaf.germ V x hx e = m := by
  -- the germ of a restriction of `e` is the germ of `e`
  have hres : ∀ (W : X.Opens) (hW : W ≤ V) (hxW : x ∈ W),
      M.presheaf.germ W x hxW (M.presheaf.map (homOfLE hW).op e) = M.presheaf.germ V x hx e :=
    fun W hW hxW => TopCat.Presheaf.germ_res_apply _ _ _ _ _
  refine existsUnique_of_exists_of_unique ?_ fun r r' hr hr' => ?_
  · obtain ⟨W, hxW, n, rfl⟩ := M.presheaf.exists_germ_eq m
    obtain ⟨a, ha, -⟩ := he (W ⊓ V) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op n)
    refine ⟨X.presheaf.germ (W ⊓ V) x ⟨hxW, hx⟩ a, ?_⟩
    have h := (Scheme.Modules.germ_smul M x (W ⊓ V) ⟨hxW, hx⟩ a
      (M.presheaf.map (homOfLE inf_le_right).op e)).symm.trans
        (congrArg (M.presheaf.germ (W ⊓ V) x ⟨hxW, hx⟩) ha)
    convert h using 2
    · exact (hres _ inf_le_right _).symm
    · exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  -- `c • e_x = 0` forces `c = 0`
  suffices H : ∀ c : X.presheaf.stalk x, c • M.presheaf.germ V x hx e = 0 → c = 0 from
    sub_eq_zero.mp (H _ (by rw [sub_smul, hr, hr', sub_self]))
  intro c hc
  obtain ⟨W, hxW, c', rfl⟩ := X.presheaf.exists_germ_eq c
  have hxWV : x ∈ W ⊓ V := ⟨hxW, hx⟩
  obtain ⟨W', hxW', i, i', h⟩ := TopCat.Presheaf.germ_eq M.presheaf x hxWV hxWV
    (X.presheaf.map (homOfLE inf_le_left).op c' • M.presheaf.map (homOfLE inf_le_right).op e) 0
    (by rw [Scheme.Modules.germ_smul, TopCat.Presheaf.germ_res_apply, hres, hc, map_zero])
  have hW' : W' ≤ V := (leOfHom i).trans inf_le_right
  obtain ⟨a, -, ha⟩ := he W' hW' 0
  have h0 : X.presheaf.map (homOfLE ((leOfHom i).trans inf_le_left)).op c' = 0 := by
    refine (ha _ ?_).trans (ha 0 (zero_smul _ _)).symm
    rw [map_zero, Scheme.Modules.map_smul] at h
    rw [← h, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  rw [← TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE ((leOfHom i).trans inf_le_left)) x hxW',
    h0, map_zero]

end AlgebraicGeometry
