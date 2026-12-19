/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import MathlibExt.CategoryTheory.Sites.SheafTorsor

/-!
# Morphisms of torsors and trivial torsors

Let `M` be a sheaf of `R`-modules on a site and consider `M`-torsors
(`CategoryTheory.SheafTorsor M`).

* `CategoryTheory.SheafTorsor.isIso_of_hom`: every morphism of `M`-torsors is an isomorphism. A
  morphism is injective on sections, by simple transitivity, and locally surjective, since the
  torsors are locally nonempty; so it is an isomorphism of sheaves, whose inverse is equivariant.
* `CategoryTheory.SheafTorsor.nonempty_iso_trivial_iff`: an `M`-torsor is isomorphic to the trivial
  torsor `M` exactly when it has a global section.
* `CategoryTheory.SheafTorsor.isIso_and_nonempty_iso_trivial_iff`: the two statements above
  together.

## References

* The Stacks Project, Section 21.4 (Tag 03AG): the remark after Definition 21.4.1 (Tag 03AH) that a
  morphism of torsors is an isomorphism, and Lemma 21.4.2 (Tag 03AI),
  <https://stacks.math.columbia.edu/tag/03AG>.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]
  {M : Sheaf J (ModuleCat.{w} R)}

namespace SheafTorsor

-- A morphism of torsors is injective on sections: if `f p = f p'`, write `p' = p · m`; then
-- `f p · m = f p`, so `m = 0`.
lemma hom_app_injective {T T' : SheafTorsor M} (f : T ⟶ T') (U : Cᵒᵖ) :
    Function.Injective (f.hom.hom.app U) := by
  intro p p' h
  obtain ⟨m, rfl⟩ := (T.bijective U p).2 p'
  have hm : T'.act U (f.hom.hom.app U p) m = T'.act U (f.hom.hom.app U p) 0 := by
    rw [← hom_act, ← h, T'.act_zero]
  rw [(T'.bijective U _).1 hm, T.act_zero]

-- A morphism of torsors is locally surjective: over the objects where the source has a section
-- `p`, every section of the target is `f p · m = f (p · m)`.
instance isLocallySurjective_hom {T T' : SheafTorsor M} (f : T ⟶ T') :
    Sheaf.IsLocallySurjective f.hom := by
  refine ⟨fun {U} s ↦ J.superset_covering ?_ (T.locallyNonempty U)⟩
  rintro V g ⟨p⟩
  obtain ⟨m, hm⟩ := (T'.bijective _ (f.hom.hom.app _ p)).2 (T'.P.obj.map g.op s)
  exact ⟨T.act _ p m, (hom_act f _ p m).trans hm⟩

/-- **A morphism of torsors is an isomorphism.** Let `M` be a sheaf of `R`-modules on a site. Every
morphism of `M`-torsors, an equivariant morphism of their sheaves of sets, is an isomorphism of
`M`-torsors.

Source: the Stacks Project, Section 21.4 (Tag 03AG), the remark after Definition 21.4.1
(Tag 03AH). -/
instance isIso_of_hom {T T' : SheafTorsor M} (f : T ⟶ T') : IsIso f := by
  have : Sheaf.IsLocallyInjective f.hom :=
    Presheaf.isLocallyInjective_of_injective J _ (hom_app_injective f)
  have : IsIso f.hom :=
    (Sheaf.isLocallyBijective_iff_isIso f.hom).1 ⟨inferInstance, inferInstance⟩
  have h (U : Cᵒᵖ) (x : T'.P.obj.obj U) : f.hom.hom.app U ((inv f.hom).hom.app U x) = x :=
    congrArg (fun φ : T'.P ⟶ T'.P ↦ φ.hom.app U x) (IsIso.inv_hom_id f.hom)
  refine ⟨⟨⟨inv f.hom, fun U p m ↦ hom_app_injective f U ?_⟩, ?_, ?_⟩⟩
  · rw [h, hom_act, h]
  · ext1
    exact IsIso.hom_inv_id f.hom
  · ext1
    exact IsIso.inv_hom_id f.hom

-- The morphism `m ↦ s · m` from the trivial torsor to a torsor with a global section `s`.
private noncomputable def ofSection [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    (T : SheafTorsor M) (s : T.P.obj.sections) : trivial M ⟶ T where
  hom := ⟨{
    app U := TypeCat.ofHom fun m ↦ T.act U (s.1 U) m
    naturality U V g := by
      ext (x : M.obj.obj U)
      exact (congrArg (fun q ↦ T.act V q ((M.obj.map g).hom x)) (s.2 g)).symm.trans
        (T.act_map g (s.1 U) x).symm }⟩
  comm U p m := (T.act_add U (s.1 U) (show M.obj.obj U from p) m)

/-- **A torsor is trivial exactly when it has a global section.** Let `M` be a sheaf of
`R`-modules on a site on which sheaves of `R`-modules stay sheaves after forgetting to sets
(`J.HasSheafCompose (forget (ModuleCat R))`), so that the trivial torsor `M` is defined. An
`M`-torsor `T` is isomorphic to the trivial torsor `M` if and only if its sheaf of sets has a global
section: a family of sections over all objects compatible with the restriction maps.

Source: the Stacks Project, Lemma 21.4.2 (Tag 03AI). -/
theorem nonempty_iso_trivial_iff [J.HasSheafCompose (forget (ModuleCat.{w} R))]
    (T : SheafTorsor M) : Nonempty (T ≅ trivial M) ↔ Nonempty T.P.obj.sections := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨fun U ↦ e.inv.hom.hom.app U (show (trivial M).P.obj.obj U from (0 : M.obj.obj U)),
      fun {U V} g ↦ ?_⟩⟩
    exact (congrArg (fun a ↦ a (show (trivial M).P.obj.obj U from (0 : M.obj.obj U)))
      (e.inv.hom.hom.naturality g)).symm.trans
      (congrArg (fun x : M.obj.obj V ↦ e.inv.hom.hom.app V x) (map_zero (M.obj.map g).hom))
  · rintro ⟨s⟩
    exact ⟨(asIso (ofSection T s)).symm⟩

/-- **Morphisms of torsors and trivial torsors.** Let $(\mathcal{C}, J)$ be a site, $R$ a ring and
$M$ a sheaf of $R$-modules on $\mathcal{C}$.

1. Every morphism of $M$-torsors is an isomorphism.
2. Suppose that the sheaves of sets underlying sheaves of $R$-modules on $(\mathcal{C}, J)$ are
   sheaves, so that $M$, acting on itself, is an $M$-torsor: the trivial torsor. Then an $M$-torsor
   $P$ is isomorphic to the trivial torsor exactly when $P$ has a global section, a family of
   sections $s_U \in P(U)$ over all objects $U$ of $\mathcal{C}$, compatible with the restriction
   maps.

Source: the Stacks Project, Section 21.4 (Tag 03AG): the remark after Definition 21.4.1
(Tag 03AH), that a morphism of torsors is an isomorphism, for item 1, and Lemma 21.4.2 (Tag 03AI),
that a torsor is trivial exactly when it has a global section, for item 2. The source states these
for sheaves of groups; the assumption of item 2 is not the source's. -/
theorem isIso_and_nonempty_iso_trivial_iff :
    (∀ {T T' : SheafTorsor M} (f : T ⟶ T'), IsIso f) ∧
      ∀ [J.HasSheafCompose (forget (ModuleCat.{w} R))] (T : SheafTorsor M),
        Nonempty (T ≅ trivial M) ↔ Nonempty T.P.obj.sections :=
  ⟨fun f ↦ isIso_of_hom f, fun T ↦ nonempty_iso_trivial_iff T⟩

end SheafTorsor

end CategoryTheory
