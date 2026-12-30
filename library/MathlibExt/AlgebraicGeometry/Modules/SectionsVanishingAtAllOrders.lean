/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Filtration
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank

/-!
# Sections vanishing to all orders at a point of an integral scheme

Let `X` be an integral scheme, `x` a point of `X` whose local ring `𝒪_{X,x}` is noetherian and
`E` a sheaf of modules on `X` that is locally free of rank `r`. The restriction of a global
section `s` of `E` to the `n`-th infinitesimal neighbourhood `Spec 𝒪_{X,x}/𝔪_x^{n+1}` of `x` is
the image of its germ in `E_x / 𝔪_x^{n+1} E_x`. If it vanishes for every `n`, then `s = 0`
(`AlgebraicGeometry.Scheme.Modules.eq_zero_of_forall_germ_mem_maximalIdeal_pow_smul_top`).

The stalk `E_x` is a finitely generated module over the noetherian local ring `𝒪_{X,x}`, so
Krull's intersection theorem puts the germ of `s` in `⋂ₙ 𝔪_x^n E_x = 0`. Only the local ring at
`x` needs to be noetherian; an integral locally noetherian scheme, the setting of the cited
source, is the special case in which this holds at every point. A section with a zero
germ vanishes on a neighbourhood of `x`; on an open where `E` has a basis its coordinates are
functions on an integral scheme vanishing on a nonempty open subset, hence zero.

## Main statements

* `AlgebraicGeometry.Scheme.Modules.instModuleStalk`: the stalk `E_x` as an `𝒪_{X,x}`-module.
* `MathlibExt.AlgebraicGeometry.CurveVectorBundles.IsVectorBundle.finite_stalk`: the stalks of a
  locally free sheaf of finite rank are finitely generated.
* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_germ_eq_zero`: on an integral scheme, a section of a
  locally free sheaf of finite rank whose germ at one point vanishes is zero.
* `AlgebraicGeometry.Scheme.Modules.eq_zero_of_forall_germ_mem_maximalIdeal_pow_smul_top`: the
  statement above.

## References

* The Stacks project, Lemma 10.51.4 (Krull's intersection theorem), Tag 00IP.
* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985), proof of Lemme 1.4.2
  of the chapter « L'image directe », p. 129: the injectivity of the restriction of the sections
  of a line bundle to the infinitesimal neighbourhoods of the unit section, of which the
  statement here is the form at a point of an integral scheme. The integral locally noetherian
  setting is the special case in which every local ring is noetherian.
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CurveVectorBundles (IsVectorBundle)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The stalk `E_x` of a sheaf of modules `E` on a scheme `X` is a module over the local ring
`𝒪_{X,x}`. -/
noncomputable instance instModuleStalk (E : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (E.presheaf.stalk x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) E.val x

/-- Taking germs at `x` is semilinear over the germ map of the structure sheaf. -/
theorem germ_smul (E : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U) (a : Γ(X, U))
    (m : Γ(E, U)) :
    E.presheaf.germ U x hx (a • m) = X.presheaf.germ U x hx a • E.presheaf.germ U x hx m :=
  PresheafOfModules.germ_smul (R := X.presheaf) E.val x U hx a m

/-- Two sections of a sheaf of modules with the same germs at every point are equal. -/
@[deprecated "Use `TopCat.Presheaf.section_ext`." (since := "2026-12-15")]
theorem section_ext (E : X.Modules) {U : X.Opens} (s t : Γ(E, U))
    (h : ∀ x (hx : x ∈ U), E.presheaf.germ U x hx s = E.presheaf.germ U x hx t) : s = t :=
  TopCat.Presheaf.section_ext (⟨E.presheaf, E.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U s t h

/-- The stalks of a sheaf of modules that is locally free of rank `r` are finitely generated
modules over the local rings: around `x` the sheaf has sections `e₁, …, e_r` that restrict to a
basis over every smaller open, and their germs generate the stalk. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.IsVectorBundle.finite_stalk
    {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r) (x : X) :
    Module.Finite (X.presheaf.stalk x) (E.presheaf.stalk x) := by
  classical
  obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
  refine ⟨⟨Finset.univ.image fun i => E.presheaf.germ V x hxV (e i), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
  rintro t -
  obtain ⟨U, hxU, t', rfl⟩ := E.presheaf.exists_germ_eq t
  obtain ⟨b, hb⟩ := he (U ⊓ V) inf_le_right
  have hx : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  rw [← E.presheaf.germ_res_apply (homOfLE inf_le_left) x hx t',
    ← b.sum_repr (E.presheaf.map (homOfLE inf_le_left).op t'), map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [germ_smul, hb i, E.presheaf.germ_res_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- On an integral scheme, a section of a sheaf of modules that is locally free of rank `r`
whose germ at one point vanishes is zero. -/
theorem eq_zero_of_germ_eq_zero [IsIntegral X] {E : X.Modules} {r : ℕ} (hE : IsVectorBundle E r)
    {U : X.Opens} (s : Γ(E, U)) {x : X} (hx : x ∈ U) (h : E.presheaf.germ U x hx s = 0) :
    s = 0 := by
  obtain ⟨W₀, hxW₀, iU, _iV, hW₀⟩ :=
    E.presheaf.germ_eq x hx hx s 0 (by rw [h, map_zero])
  rw [map_zero] at hW₀
  refine TopCat.Presheaf.section_ext (⟨E.presheaf, E.isSheaf⟩ : TopCat.Sheaf Ab.{u} X)
    U s 0 fun y hy => ?_
  rw [map_zero]
  obtain ⟨V, hyV, e, he⟩ := hE.exists_basis y
  obtain ⟨b, hb⟩ := he (U ⊓ V) inf_le_right
  obtain ⟨b', hb'⟩ := he (W₀ ⊓ (U ⊓ V)) (inf_le_right.trans inf_le_right)
  obtain ⟨z, hzW₀, hz⟩ : ((W₀ : Set X) ∩ (U ⊓ V : X.Opens)).Nonempty :=
    nonempty_preirreducible_inter W₀.isOpen (U ⊓ V).isOpen ⟨x, hxW₀⟩ ⟨y, hy, hyV⟩
  -- the coordinates of `s` on `U ⊓ V` vanish on the nonempty open `W₀ ⊓ (U ⊓ V)`
  set c := b.repr (E.presheaf.map (homOfLE inf_le_left).op s) with hc
  have hres : ∀ i,
      X.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ (U ⊓ V) ≤ U ⊓ V)).op (c i) = 0 := by
    intro i
    have h0 : E.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ (U ⊓ V) ≤ U ⊓ V)).op
        (E.presheaf.map (homOfLE inf_le_left).op s) = 0 := by
      rw [← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
        show homOfLE (inf_le_right : W₀ ⊓ (U ⊓ V) ≤ U ⊓ V) ≫ homOfLE inf_le_left =
          homOfLE inf_le_left ≫ iU from Subsingleton.elim _ _,
        op_comp, Functor.map_comp, CategoryTheory.comp_apply, hW₀, map_zero]
    rw [← b.sum_repr (E.presheaf.map (homOfLE inf_le_left).op s), map_sum] at h0
    have h1 : ∑ j, X.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ (U ⊓ V) ≤ U ⊓ V)).op (c j) •
        b' j = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hb j, hb' j, ← CategoryTheory.comp_apply, ← Functor.map_comp]
      rfl
    exact Fintype.linearIndependent_iff.mp b'.linearIndependent _ h1 i
  have hci : ∀ i, c i = 0 := fun i =>
    germ_injective_of_isIntegral X z hz (by
      rw [← X.presheaf.germ_res_apply (homOfLE inf_le_right) z ⟨hzW₀, hz⟩, hres i, map_zero,
        map_zero])
  have hsUV : E.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s = 0 := by
    rw [← b.sum_repr (E.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s)]
    simp [← hc, hci]
  rw [← E.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ V ≤ U)) y ⟨hy, hyV⟩, hsUV,
    map_zero]

/-- Let `X` be an integral scheme, `x` a point of `X` whose local ring `𝒪_{X,x}` is noetherian,
with maximal ideal `𝔪_x`, and `E` a sheaf of modules on `X` that is locally free of rank `r`.
Let `s` be a global section of `E` whose germ `s_x` lies in `𝔪_x^{n+1} E_x` for every `n`:
its restriction to every infinitesimal neighbourhood `Spec 𝒪_{X,x}/𝔪_x^{n+1}` of `x`, the image
of `s_x` in `E_x / 𝔪_x^{n+1} E_x`, is zero. Then `s = 0`.

The proof applies Krull's intersection theorem (Stacks, Lemma 10.51.4, Tag 00IP) to the finitely
generated `𝒪_{X,x}`-module `E_x`. It is the form, at a point of an integral scheme, of the
injectivity of the restriction to the infinitesimal neighbourhoods of the unit section in the
proof of Lemme 1.4.2 of the chapter « L'image directe » of Moret-Bailly, *Pinceaux de variétés
abéliennes*, Astérisque 129 (1985), p. 129. -/
theorem eq_zero_of_forall_germ_mem_maximalIdeal_pow_smul_top [IsIntegral X]
    (x : X) [IsNoetherianRing (X.presheaf.stalk x)] {E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r)
    (s : Γ(E, ⊤))
    (hs : ∀ n : ℕ, E.presheaf.germ ⊤ x trivial s ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ (n + 1) •
        (⊤ : Submodule (X.presheaf.stalk x) (E.presheaf.stalk x))) :
    s = 0 := by
  have := hE.finite_stalk x
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := E.presheaf.stalk x)
    (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  refine eq_zero_of_germ_eq_zero hE s (x := x) trivial ?_
  have hmem : E.presheaf.germ ⊤ x trivial s ∈ ⨅ i : ℕ,
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ i •
        (⊤ : Submodule (X.presheaf.stalk x) (E.presheaf.stalk x)) :=
    Submodule.mem_iInf _ |>.2 fun i =>
      Submodule.smul_mono_left (Ideal.pow_le_pow_right i.le_succ) (hs i)
  rwa [hK, Submodule.mem_bot] at hmem

end AlgebraicGeometry.Scheme.Modules
