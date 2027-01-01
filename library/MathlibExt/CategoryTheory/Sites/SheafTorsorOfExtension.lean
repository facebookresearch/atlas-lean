/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.Subsheaf
public import MathlibExt.CategoryTheory.Sites.SheafTorsorClass
public import MathlibExt.CategoryTheory.Sites.SheafTorsorIso

/-!
# The torsor of an extension

Let `0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact sequence of sheaves of `R`-modules on a site and
`q` a global section of `S.X₃`. The sections of `S.X₂` that map to `q` form a sheaf of sets on which
`S.X₁` acts by addition, and it is an `S.X₁`-torsor (`CategoryTheory.SheafTorsor.ofShortExact`):
simple transitivity comes from exactness on sections, and local nonemptiness from the local
surjectivity of `S.X₂ ⟶ S.X₃`.

* `CategoryTheory.SheafTorsor.ofShortExact`: the torsor of the sections of `S.X₂` over `q`;
* `CategoryTheory.SheafTorsor.oneSection`: the global section `1` of a sheaf identified with the
  constant sheaf `R`.

Its class, and the comparison of a torsor with the torsor of its own extension, are in
`MathlibExt.CategoryTheory.Sites.SheafTorsorOfExtensionClass`.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 03AJ)][stacks-project], its proof: the
  converse construction of a torsor from a short exact sequence and a global section of its
  quotient.
-/

@[expose] public section

universe t v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]

namespace SheafTorsor

section Construction

variable {S : ShortComplex (Sheaf J (ModuleCat.{max u v} R))}

-- On sections, `S.X₁ ⟶ S.X₂` is injective (`ModuleCat.mono_iff_injective`).
private lemma f_app_injective (hS : S.ShortExact) (U : Cᵒᵖ) :
    Function.Injective (S.f.hom.app U).hom := by
  have := hS.mono_f
  exact (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ _).obj U).map S.f)))

-- On sections, the composite `S.X₁ ⟶ S.X₂ ⟶ S.X₃` is zero (`ShortComplex.moduleCat_zero_apply`).
private lemma g_app_f_app (U : Cᵒᵖ) (m : S.X₁.obj.obj U) :
    (S.g.hom.app U).hom ((S.f.hom.app U).hom m) = 0 :=
  ShortComplex.moduleCat_zero_apply
    (S.map (sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{max u v} R)).obj U)) m

-- On sections, the kernel of `S.X₂ ⟶ S.X₃` is the image of `S.X₁`: exactness on the sections over
-- `U` (`ShortComplex.Exact.map_of_mono_of_preservesKernel`) and `ShortComplex.moduleCat_exact_iff`.
private lemma exists_f_app_eq [HasSheafify J (ModuleCat.{max u v} R)] (hS : S.ShortExact)
    (U : Cᵒᵖ) (e : S.X₂.obj.obj U) (he : (S.g.hom.app U).hom e = 0) :
    ∃ m, (S.f.hom.app U).hom m = e :=
  (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map_of_mono_of_preservesKernel
      (sheafToPresheaf J _ ⋙ (evaluation Cᵒᵖ (ModuleCat.{max u v} R)).obj U) hS.mono_f
      inferInstance) e he

-- The subfunctor of the sections of `S.X₂` that map to `q`.
def fibre (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) :
    Subfunctor (S.X₂.obj ⋙ forget (ModuleCat.{max u v} R)) where
  obj U := {e | (S.g.hom.app U).hom e = q.1 U}
  map {U V} f e he := by
    have he' : (S.g.hom.app U).hom e = q.1 U := he
    change (S.g.hom.app V).hom ((S.X₂.obj.map f).hom e) = q.1 V
    rw [← q.2 f, ← he']
    exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ e) (S.g.hom.naturality f)

-- The sections of `S.X₂` over `q` form a sheaf, as `S.X₃` is separated.
lemma fibre_isSheaf [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) :
    Presieve.IsSheaf J (fibre q).toFunctor := by
  have h₂ := (isSheaf_iff_isSheaf_of_type J _).1 ((sheafCompose J (forget _)).obj S.X₂).property
  have h₃ := (isSheaf_iff_isSheaf_of_type J _).1 ((sheafCompose J (forget _)).obj S.X₃).property
  refine ((fibre q).isSheaf_iff h₂).2 fun U e he ↦ ?_
  refine (h₃.isSeparated _ he).ext fun V f hf ↦ ?_
  have hf' : (S.g.hom.app (op V)).hom ((S.X₂.obj.map f.op).hom e) = q.1 (op V) := hf
  exact (congrArg (fun φ ↦ ModuleCat.Hom.hom φ e) (S.g.hom.naturality f.op)).symm.trans
    (hf'.trans (q.2 f.op).symm)

/-- **The torsor of the sections of an extension over a global section.** Let
`0 → S.X₁ → S.X₂ → S.X₃ → 0` be a short exact sequence of sheaves of `R`-modules on a site and `q` a
global section of `S.X₃`. The sheaf of the sections of `S.X₂` that map to `q`, on which `S.X₁` acts
by `e ↦ e + S.f m`, is an `S.X₁`-torsor.

Source: the proof of [The Stacks project authors, *The Stacks Project* (Tag 03AJ)][stacks-project].
-/
noncomputable def ofShortExact [HasSheafify J (ModuleCat.{max u v} R)]
    [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [J.PreservesSheafification (forget (ModuleCat.{max u v} R))] (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) : SheafTorsor S.X₁ where
  P := ⟨(fibre q).toFunctor, (isSheaf_iff_isSheaf_of_type J _).2 (fibre_isSheaf q)⟩
  act U e m := ⟨@Subtype.val (S.X₂.obj.obj U) _ e + (S.f.hom.app U).hom m, by
    change (S.g.hom.app U).hom (_ + _) = q.1 U
    rw [map_add, g_app_f_app, add_zero]
    exact e.2⟩
  act_zero U e := Subtype.ext (by simp)
  act_add U e m m' := Subtype.ext (by simp [add_assoc])
  act_map {U V} g e m := by
    apply Subtype.ext
    change (S.X₂.obj.map g).hom (@Subtype.val (S.X₂.obj.obj U) _ e + (S.f.hom.app U).hom m) =
      (S.X₂.obj.map g).hom e.1 + (S.f.hom.app V).hom ((S.X₁.obj.map g).hom m)
    rw [map_add]
    congr 1
    exact (congrArg (fun φ ↦ ModuleCat.Hom.hom φ m) (S.f.hom.naturality g)).symm
  bijective U e := by
    refine ⟨fun m m' h ↦ f_app_injective hS U (add_left_cancel (congrArg Subtype.val h)), ?_⟩
    intro e'
    obtain ⟨m, hm⟩ := exists_f_app_eq hS U
        (@Subtype.val (S.X₂.obj.obj U) _ e' - @Subtype.val (S.X₂.obj.obj U) _ e) (by
      have he : (S.g.hom.app U).hom e.1 = q.1 U := e.2
      have he' : (S.g.hom.app U).hom e'.1 = q.1 U := e'.2
      rw [map_sub, he, he', sub_self])
    exact ⟨m, Subtype.ext ((congrArg _ hm).trans (add_sub_cancel _ _))⟩
  locallyNonempty X := by
    have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' _ S.g).2 hS.epi_g
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J S.g.hom (q.1 (op X)))
    rintro Y g ⟨t, ht⟩
    exact ⟨⟨t, ht.trans (q.2 g.op)⟩⟩

/-- The sections of `ofShortExact hS q` over `U` are the sections of `S.X₂` that map to `q`. -/
lemma ofShortExact_P_obj_obj [HasSheafify J (ModuleCat.{max u v} R)]
    [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [J.PreservesSheafification (forget (ModuleCat.{max u v} R))] (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ) :
    (ofShortExact hS q).P.obj.obj U = {e : S.X₂.obj.obj U // (S.g.hom.app U).hom e = q.1 U} :=
  rfl

/-- In `ofShortExact hS q`, a section `m` of `S.X₁` acts by `e ↦ e + S.f m`. -/
lemma ofShortExact_act_val [HasSheafify J (ModuleCat.{max u v} R)]
    [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]
    [J.PreservesSheafification (forget (ModuleCat.{max u v} R))] (hS : S.ShortExact)
    (q : (S.X₃.obj ⋙ forget (ModuleCat.{max u v} R)).sections) (U : Cᵒᵖ)
    (e : (ofShortExact hS q).P.obj.obj U) (m : S.X₁.obj.obj U) :
    @Subtype.val (S.X₂.obj.obj U) _ ((ofShortExact hS q).act U e m) =
      @Subtype.val (S.X₂.obj.obj U) _ e + (S.f.hom.app U).hom m :=
  rfl

end Construction

/-- **The global section `1` of the constant sheaf**, transported along an isomorphism
`e : Q ≅ R` from a sheaf of `R`-modules `Q` to the constant sheaf `R`: over `U`, the image under
`e⁻¹` of the image of `1 ∈ R` in the sheafification. -/
noncomputable def oneSection [HasSheafify J (ModuleCat.{max u v} R)]
    {Q : Sheaf J (ModuleCat.{max u v} R)}
    (e : Q ≅ (constantSheaf J (ModuleCat.{max u v} R)).obj (ModuleCat.of R R)) :
    (Q.obj ⋙ forget (ModuleCat.{max u v} R)).sections :=
  ⟨fun U ↦ (e.inv.hom.app U).hom
      (((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).app U).hom (1 : R)),
    fun {U V} f ↦ by
      have h₁ := congrArg (fun φ ↦ ModuleCat.Hom.hom φ (1 : R))
        ((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).naturality f)
      have h₂ := congrArg (fun φ ↦ ModuleCat.Hom.hom φ
          (((toSheafify J ((Functor.const Cᵒᵖ).obj (ModuleCat.of R R))).app U).hom (1 : R)))
        (e.inv.hom.naturality f)
      exact h₂.symm.trans (congrArg (e.inv.hom.app V).hom h₁.symm)⟩

end SheafTorsor

end CategoryTheory
