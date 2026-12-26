/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Topology.Sheaves.Flasque

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.AB

/-!
# Flasque sheaves are acyclic

Mathlib's `CategoryTheory.Sheaf.H F n` is the sheaf cohomology `Ext^n` from the constant sheaf
`ℤ`, and `TopCat.Sheaf.IsFlasque F` says that every restriction map of `F` between open sets is
surjective. This file proves that a flasque sheaf of abelian groups on a topological space has
vanishing cohomology in positive degrees, in exactly that sense of cohomology.

The argument is the classical one. A short exact sequence whose middle term is acyclic in every
positive degree has bijective connecting maps `Hⁿ(X₃) → Hⁿ⁺¹(X₁)` for `n ≥ 1`, and in degree
zero `H¹(X₁)` is the quotient of the sections of `X₃` by the image of the sections of `X₂`.
Embedding a sheaf `F` into an injective sheaf `I` and applying this to `F ↪ I ↠ I/F` turns the
vanishing of `H¹(F)` into surjectivity on global sections. An injective sheaf is flasque, because
restriction along an inclusion of open
sets is a monomorphism of the free sheaves representing sections. Dimension shifting along a
flasque resolution then gives the vanishing in every positive degree.

## Main definitions

* `MathlibExt.Topology.Sheaves.injectiveShortComplex`: the embedding of a sheaf into an injective
  one, as a short complex.
* `MathlibExt.Topology.Sheaves.FlasqueShiftResolution`: the dimension-shifting data along a
  flasque middle term.

## Main results

* `MathlibExt.Topology.Sheaves.deltaAddEquivOfAcyclicMiddle` and
  `sheafHOneAddEquivQuotientSections`: the connecting isomorphism for a middle term acyclic in
  positive degrees, and `H¹` as a quotient of sections.
* `MathlibExt.Topology.Sheaves.injective_isFlasque`: an injective sheaf is flasque.
* `MathlibExt.Topology.Sheaves.subsingleton_sheafH_one_of_isFlasque`: a flasque sheaf has
  vanishing `H¹`.
* `MathlibExt.Topology.Sheaves.subsingleton_sheafH_succ_of_isFlasque`: **a flasque sheaf is
  acyclic in every positive degree**, with no further hypothesis.
* `MathlibExt.Topology.Sheaves.subsingleton_sheafH_of_flasqueShiftResolution`: the same for any
  sheaf admitting a flasque shift resolution.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Chapter II, §3 and §4.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open CategoryTheory Limits Opposite TopCat TopologicalSpace

universe w' w v u

namespace MathlibExt.Topology.Sheaves

-- Open sets form an essentially small site; use the corresponding native Grothendieck instance.
local instance {X : TopCat.{u}} :
    IsGrothendieckAbelian.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  CategoryTheory.Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

section Abstract

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}

private theorem delta_apply_map_zero (hS : S.ShortExact) (y : Sheaf.H S.X₂ 0) :
    Sheaf.H.δ hS 0 1 rfl (Sheaf.H.map S.g 0 y) = 0 := by
  have hz : AddCommGrpCat.ofHom (Sheaf.H.map S.g 0) ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hS 0 1 rfl) = 0 :=
    (Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1
  have hy := CategoryTheory.ConcreteCategory.congr_hom hz y
  simpa using hy

/-- If the middle sheaf of a short exact sequence is acyclic in every positive degree, then for
`n ≥ 1` the connecting map `Hⁿ(X₃) → Hⁿ⁺¹(X₁)` is bijective. -/
theorem delta_bijective_of_acyclic_middle (hS : S.ShortExact) {n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ k : ℕ, Subsingleton (Sheaf.H S.X₂ (k + 1))) :
    Function.Bijective (Sheaf.H.δ hS n (n + 1) rfl) := by
  have hzero : ∀ x : Sheaf.H S.X₃ n, Sheaf.H.δ hS n (n + 1) rfl x = 0 → x = 0 := by
    intro x hx
    obtain ⟨x₂, hx₂⟩ := Sheaf.H.longSequence_exact₃ hS x rfl hx
    have hsub : Subsingleton (Sheaf.H S.X₂ n) := by
      obtain ⟨m, hm⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
      rw [← hm]; exact hA m
    have hx₂0 : x₂ = 0 := Subsingleton.elim x₂ 0
    rw [← hx₂, hx₂0, map_zero]
  constructor
  · intro x y hxy
    have h : Sheaf.H.δ hS n (n + 1) rfl (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hzero _ h)
  · intro y
    have hy : Sheaf.H.map S.f (n + 1) y = 0 := Subsingleton.elim _ _
    obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hS y hy rfl
    exact ⟨x₃, hx₃⟩

/-- The connecting isomorphism `Hⁿ(X₃) ≃+ Hⁿ⁺¹(X₁)`, for `n ≥ 1` and a short exact sequence whose
middle term is acyclic in every positive degree. -/
noncomputable def deltaAddEquivOfAcyclicMiddle (hS : S.ShortExact) {n : ℕ} (hn : 1 ≤ n)
    (hA : ∀ k : ℕ, Subsingleton (Sheaf.H S.X₂ (k + 1))) :
    Sheaf.H S.X₃ n ≃+ Sheaf.H S.X₁ (n + 1) :=
  AddEquiv.ofBijective _ (delta_bijective_of_acyclic_middle hS hn hA)

/-- **Dimension shifting.** Let `X₁ ⟶ X₂ ⟶ X₃` be a short exact sequence of abelian sheaves on a
site with `HasSheafify` and `HasExt` for abelian sheaves. If `X₂` is acyclic in every positive
degree and `Hⁿ⁺¹(X₃)` is trivial for `n : ℕ`, then `Hⁿ⁺²(X₁)` is trivial. -/
private theorem subsingleton_sheafH_add_two_of_acyclic_middle (hS : S.ShortExact) (n : ℕ)
    (hA : ∀ k : ℕ, Subsingleton (Sheaf.H S.X₂ (k + 1)))
    (h₃ : Subsingleton (Sheaf.H S.X₃ (n + 1))) :
    Subsingleton (Sheaf.H S.X₁ (n + 1 + 1)) :=
  let e := deltaAddEquivOfAcyclicMiddle hS (show 1 ≤ n + 1 by omega) hA
  e.symm.injective.subsingleton

variable {T : C}

/-- The degree-zero connecting map: the sections of `X₃` over a terminal object `T`, identified with
`H⁰(X₃)`, mapped to `H¹(X₁)`. -/
noncomputable def deltaZero (hS : S.ShortExact) (hT : Limits.IsTerminal T) :
    ↥(S.X₃.obj.obj (Opposite.op T)) →+ Sheaf.H S.X₁ 1 :=
  (Sheaf.H.δ hS 0 1 rfl).comp (Sheaf.H.equiv₀ S.X₃ hT).symm.toAddMonoidHom

/-- With the middle term acyclic in degree `1`, the degree-zero connecting map onto `H¹(X₁)` is
surjective. -/
theorem deltaZero_surjective (hS : S.ShortExact) (hT : Limits.IsTerminal T)
    (hA : Subsingleton (Sheaf.H S.X₂ 1)) :
    Function.Surjective (deltaZero hS hT) := by
  intro y
  have hy : Sheaf.H.map S.f 1 y = 0 := Subsingleton.elim _ _
  obtain ⟨x₃, hx₃⟩ := Sheaf.H.longSequence_exact₁ hS y hy rfl
  refine ⟨(Sheaf.H.equiv₀ S.X₃ hT) x₃, ?_⟩
  change Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ S.X₃ hT).symm ((Sheaf.H.equiv₀ S.X₃ hT) x₃)) = y
  rw [AddEquiv.symm_apply_apply]; exact hx₃

/-- A section of `X₃` over a terminal object `T` is killed by the connecting map exactly when it is
the image of a section of `X₂`. -/
theorem mem_ker_deltaZero_iff (hS : S.ShortExact) (hT : Limits.IsTerminal T)
    (x : ↥(S.X₃.obj.obj (Opposite.op T))) :
    deltaZero hS hT x = 0 ↔
      ∃ a : ↥(S.X₂.obj.obj (Opposite.op T)), S.g.hom.app (Opposite.op T) a = x := by
  constructor
  · intro hx
    have hx' : Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ S.X₃ hT).symm x) = 0 := hx
    exact Sheaf.H.longSequence_equiv₀_exact₃ hS hT x hx'
  · rintro ⟨a, rfl⟩
    have key := Sheaf.H.equiv₀_naturality hT S.g ((Sheaf.H.equiv₀ S.X₂ hT).symm a)
    rw [AddEquiv.apply_symm_apply] at key
    have ha : (Sheaf.H.equiv₀ S.X₃ hT).symm (S.g.hom.app (Opposite.op T) a) =
        Sheaf.H.map S.g 0 ((Sheaf.H.equiv₀ S.X₂ hT).symm a) := by
      apply (Sheaf.H.equiv₀ S.X₃ hT).injective
      rw [AddEquiv.apply_symm_apply]
      exact key
    change Sheaf.H.δ hS 0 1 rfl ((Sheaf.H.equiv₀ S.X₃ hT).symm (S.g.hom.app (Opposite.op T) a)) = 0
    rw [ha]
    exact delta_apply_map_zero hS _

/-- With the middle term acyclic in degree `1`, `H¹(X₁)` is the quotient of the sections of `X₃`
over a terminal object `T` by the kernel of the connecting map, which by `mem_ker_deltaZero_iff` is
the range of `S.g` on those sections. -/
noncomputable def sheafHOneAddEquivQuotientSections (hS : S.ShortExact)
    (hT : Limits.IsTerminal T) (hA : Subsingleton (Sheaf.H S.X₂ 1)) :
    ↥(S.X₃.obj.obj (Opposite.op T)) ⧸ AddMonoidHom.ker (deltaZero hS hT) ≃+
      Sheaf.H S.X₁ 1 :=
  QuotientAddGroup.quotientKerEquivOfSurjective _ (deltaZero_surjective hS hT hA)

end Abstract

section AbstractFlasque

variable {X : TopCat.{u}}

/-- The short complex `F ↪ I ↠ I/F` embedding a sheaf into an injective one, from the enough
injectives of the category of abelian sheaves. -/
noncomputable def injectiveShortComplex
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

private theorem injectiveShortComplex_X₁
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (injectiveShortComplex F).X₁ = F :=
  rfl

private theorem injectiveShortComplex_X₂
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (injectiveShortComplex F).X₂ = Injective.under F :=
  rfl

/-- The short complex `injectiveShortComplex F`, `F ↪ I ↠ I/F`, is short exact. -/
theorem injectiveShortComplex_shortExact
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (injectiveShortComplex F).ShortExact := by
  have : Mono (injectiveShortComplex F).f := inferInstanceAs (Mono (Injective.ι F))
  have : Epi (injectiveShortComplex F).g :=
    inferInstanceAs (Epi (cokernel.π (Injective.ι F)))
  exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }

/-- **Vanishing of `H¹` from surjectivity on sections.** For a short exact sequence whose middle
term has vanishing `H¹` and whose second map is surjective on global sections, `H¹` of the first
term vanishes. -/
theorem subsingleton_sheafH_one_of_gammaSurjective
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact)
    (hA : Subsingleton (CategoryTheory.Sheaf.H S.X₂ 1))
    (hΓ : Function.Surjective (S.g.hom.app (Opposite.op (⊤ : TopologicalSpace.Opens X)))) :
    Subsingleton (CategoryTheory.Sheaf.H S.X₁ 1) := by
  apply subsingleton_of_forall_eq (0 : CategoryTheory.Sheaf.H S.X₁ 1)
  intro y
  obtain ⟨x, hx⟩ := deltaZero_surjective
    hS Limits.isTerminalTop hA y
  have hx0 : deltaZero hS Limits.isTerminalTop x = 0 := by
    rw [mem_ker_deltaZero_iff hS Limits.isTerminalTop x]
    exact hΓ x
  rw [← hx, hx0]

/-- **A flasque sheaf has vanishing `H¹`.** -/
theorem subsingleton_sheafH_one_of_isFlasque
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque F] :
    Subsingleton (CategoryTheory.Sheaf.H F 1) := by
  let S := injectiveShortComplex F
  have hS : S.ShortExact := injectiveShortComplex_shortExact F
  have : TopCat.Sheaf.IsFlasque S.X₁ := inferInstanceAs (TopCat.Sheaf.IsFlasque F)
  have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
  have hΓ : Function.Surjective (S.g.hom.app (Opposite.op (⊤ : TopologicalSpace.Opens X))) := by
    have hepi : Epi (S.g.hom.app (Opposite.op (⊤ : TopologicalSpace.Opens X))) :=
      TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := (⊤ : TopologicalSpace.Opens X)) hS
    exact (AddCommGrpCat.epi_iff_surjective _).mp hepi
  have h := subsingleton_sheafH_one_of_gammaSurjective (S := S) hS inferInstance hΓ
  exact h

section FreeSheaf

variable (W : TopologicalSpace.Opens X) (G : (TopologicalSpace.Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})

/-- The sheafification `ℤ_W` of the free abelian presheaf on `yoneda.obj W`, for an open set `W`;
morphisms out of it represent sections over `W` (`repHomEquiv`). -/
noncomputable def repSheaf (W : TopologicalSpace.Opens X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    ((yoneda.obj W) ⋙ AddCommGrpCat.free)

/-- The morphism of presheaves out of the representing object determined by a section. -/
noncomputable def presheafHomFromSection (s : ↥(G.obj (Opposite.op W))) :
    ((yoneda.obj W) ⋙ AddCommGrpCat.free) ⟶ G where
  app := fun V => AddCommGrpCat.ofHom
    (FreeAddCommGroup.lift (fun f : (V.unop ⟶ W) => G.map f.op s))
  naturality := by
    intro V V' h
    apply AddCommGrpCat.hom_ext
    change (FreeAddCommGroup.lift (fun f : (V'.unop ⟶ W) => G.map f.op s)).comp
        (FreeAddCommGroup.map ((yoneda.obj W).map h)) =
      (AddCommGrpCat.Hom.hom (G.map h)).comp
        (FreeAddCommGroup.lift (fun f : (V.unop ⟶ W) => G.map f.op s))
    apply FreeAddCommGroup.lift_ext
    intro g
    simp only [AddMonoidHom.comp_apply, FreeAddCommGroup.map, FreeAddCommGroup.lift_apply_of,
      yoneda_obj_map, Function.comp_apply]
    change (ConcreteCategory.hom (G.map (h.unop ≫ g).op)) s =
      (AddCommGrpCat.Hom.hom (G.map h)) ((ConcreteCategory.hom (G.map g.op)) s)
    rw [CategoryTheory.op_comp, Functor.map_comp]
    rfl

private theorem freeYoneda_map_of_id {V W : TopologicalSpace.Opens X} (f : V ⟶ W) :
    (ConcreteCategory.hom (((yoneda.obj W) ⋙ AddCommGrpCat.free).map f.op))
        (FreeAddCommGroup.of (𝟙 W)) = FreeAddCommGroup.of f := by
  simp only [Functor.comp_map, AddCommGrpCat.free_map]
  change FreeAddCommGroup.lift (FreeAddCommGroup.of ∘ ((yoneda.obj W).map f.op))
      (FreeAddCommGroup.of (𝟙 W)) = _
  rw [FreeAddCommGroup.lift_apply_of]
  simp

private theorem freeYoneda_map_of_id' {V W : TopologicalSpace.Opens X} (f : V ⟶ W) :
    FreeAddCommGroup.map ((yoneda.obj W).map f.op) (FreeAddCommGroup.of (𝟙 W)) =
      FreeAddCommGroup.of f := by
  change FreeAddCommGroup.lift (FreeAddCommGroup.of ∘ ((yoneda.obj W).map f.op))
      (FreeAddCommGroup.of (𝟙 W)) = _
  rw [FreeAddCommGroup.lift_apply_of]
  simp

/-- Morphisms of presheaves from the free abelian presheaf on `yoneda.obj W` (the representing
object) to `G` correspond to sections of `G` over `W`. -/
noncomputable def presheafSectionEquiv :
    (((yoneda.obj W) ⋙ AddCommGrpCat.free) ⟶ G) ≃ ↥(G.obj (Opposite.op W)) where
  toFun α := α.app (Opposite.op W) (FreeAddCommGroup.of (𝟙 W))
  invFun s := presheafHomFromSection W G s
  left_inv α := by
    refine NatTrans.ext (funext fun V => ?_)
    apply AddCommGrpCat.hom_ext
    change (FreeAddCommGroup.lift (fun f : (V.unop ⟶ W) =>
        G.map f.op (α.app (Opposite.op W) (FreeAddCommGroup.of (𝟙 W))))) =
      AddCommGrpCat.Hom.hom (α.app V)
    apply FreeAddCommGroup.lift_ext
    intro f
    simp only [FreeAddCommGroup.lift_apply_of]
    rw [← freeYoneda_map_of_id f]
    exact (CategoryTheory.ConcreteCategory.congr_hom (α.naturality f.op)
      (FreeAddCommGroup.of (𝟙 W))).symm
  right_inv s := by
    change FreeAddCommGroup.lift (fun f : (W ⟶ W) => G.map f.op s)
        (FreeAddCommGroup.of (𝟙 W)) = s
    rw [FreeAddCommGroup.lift_apply_of]
    simp

variable (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Sections of `F` over `W` correspond to morphisms from the representing sheaf `repSheaf W`
into `F`. -/
noncomputable def repHomEquiv (W : TopologicalSpace.Opens X) :
    (repSheaf (X := X) W ⟶ F) ≃ ↥(F.obj.obj (Opposite.op W)) :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
    ((yoneda.obj W) ⋙ AddCommGrpCat.free) F).trans (presheafSectionEquiv W F.obj)

/-- The morphism of representing sheaves induced by an inclusion of open sets. -/
noncomputable def repMap {V W : TopologicalSpace.Opens X} (f : V ⟶ W) :
    repSheaf (X := X) V ⟶ repSheaf (X := X) W :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free)

private theorem presheafSectionEquiv_naturality {V W : TopologicalSpace.Opens X} (f : V ⟶ W)
    (β : ((yoneda.obj W) ⋙ AddCommGrpCat.free) ⟶ F.obj) :
    presheafSectionEquiv V F.obj (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free ≫ β) =
      F.obj.map f.op (presheafSectionEquiv W F.obj β) := by
  change ((Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free ≫ β).app (Opposite.op V))
      (FreeAddCommGroup.of (𝟙 V)) = _
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, AddCommGrpCat.free_map]
  change (β.app (Opposite.op V)) (FreeAddCommGroup.map ((yoneda.map f).app (Opposite.op V))
      (FreeAddCommGroup.of (𝟙 V))) = _
  have hmap : FreeAddCommGroup.map ((yoneda.map f).app (Opposite.op V))
        (FreeAddCommGroup.of (𝟙 V)) = FreeAddCommGroup.of f := by
    change FreeAddCommGroup.lift (FreeAddCommGroup.of ∘ ((yoneda.map f).app (Opposite.op V)))
        (FreeAddCommGroup.of (𝟙 V)) = _
    rw [FreeAddCommGroup.lift_apply_of]
    simp
  rw [hmap]
  change (β.app (Opposite.op V)) (FreeAddCommGroup.of f) =
    (F.obj.map f.op) (β.app (Opposite.op W) (FreeAddCommGroup.of (𝟙 W)))
  have hnat : (AddCommGrpCat.Hom.hom (β.app (Opposite.op V))).comp
        (FreeAddCommGroup.map ((yoneda.obj W).map f.op)) =
      (AddCommGrpCat.Hom.hom (F.obj.map f.op)).comp
        (AddCommGrpCat.Hom.hom (β.app (Opposite.op W))) :=
    congrArg AddCommGrpCat.Hom.hom (β.naturality f.op)
  have h2 := DFunLike.congr_fun hnat (FreeAddCommGroup.of (𝟙 W))
  rw [← freeYoneda_map_of_id' f]
  exact h2

private theorem repHomEquiv_naturality {V W : TopologicalSpace.Opens X} (f : V ⟶ W)
    (α : repSheaf (X := X) W ⟶ F) :
    repHomEquiv F V (repMap (X := X) f ≫ α) = F.obj.map f.op (repHomEquiv F W α) := by
  have hn : (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
        _ _ (repMap (X := X) f ≫ α) =
      (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free) ≫
        (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
          _ _ α :=
    Adjunction.homEquiv_naturality_left _ _ α
  change presheafSectionEquiv V F.obj
      ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
        _ _ (repMap (X := X) f ≫ α)) = _
  rw [hn]
  exact presheafSectionEquiv_naturality F f _

private theorem toFinsupp_map {α β : Type u} (φ : α → β) (x : FreeAddCommGroup α) :
    FreeAddCommGroup.toFinsupp (FreeAddCommGroup.map φ x) =
      Finsupp.mapDomain φ (FreeAddCommGroup.toFinsupp x) := by
  have h : FreeAddCommGroup.toFinsupp.comp (FreeAddCommGroup.map φ) =
      (Finsupp.mapDomain.addMonoidHom φ).comp FreeAddCommGroup.toFinsupp := by
    apply FreeAddCommGroup.lift_ext
    intro a
    simp [FreeAddCommGroup.map, FreeAddCommGroup.lift_apply_of]
  exact DFunLike.congr_fun h x

private theorem freeAbelianGroup_map_injective {α β : Type u} {φ : α → β}
    (hφ : Function.Injective φ) : Function.Injective (FreeAddCommGroup.map φ) := by
  intro x y hxy
  have h2 : Finsupp.mapDomain φ (FreeAddCommGroup.toFinsupp x) =
      Finsupp.mapDomain φ (FreeAddCommGroup.toFinsupp y) := by
    simpa only [toFinsupp_map] using congrArg FreeAddCommGroup.toFinsupp hxy
  have h3 : FreeAddCommGroup.toFinsupp x = FreeAddCommGroup.toFinsupp y := by
    apply Finsupp.ext
    intro a
    have ha := DFunLike.congr_fun h2 (φ a)
    rwa [Finsupp.mapDomain_apply_of_injective hφ, Finsupp.mapDomain_apply_of_injective hφ] at ha
  exact (FreeAddCommGroup.equivFinsupp α).injective h3

/-- The morphism `repMap f` of representing sheaves induced by an inclusion of open sets is a
monomorphism. -/
theorem repMap_mono {V W : TopologicalSpace.Opens X} (f : V ⟶ W) :
    Mono (repMap (X := X) f) := by
  have hcomp : ∀ (A : (TopologicalSpace.Opens X)ᵒᵖ),
      Mono ((Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free).app A) := by
    intro A
    rw [AddCommGrpCat.mono_iff_injective]
    change Function.Injective (FreeAddCommGroup.map ((yoneda.map f).app A))
    apply freeAbelianGroup_map_injective
    have : Subsingleton ((yoneda.obj V).obj A) := inferInstanceAs (Subsingleton (A.unop ⟶ V))
    intro a b _
    exact Subsingleton.elim a b
  have : ∀ (A : (TopologicalSpace.Opens X)ᵒᵖ),
      Mono ((Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free).app A) := hcomp
  have hmono : Mono (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free) :=
    NatTrans.mono_of_mono_app _
  have : Mono (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free) := hmono
  change Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map _)
  infer_instance

/-- **An injective sheaf is flasque**: restriction of sections to a smaller open set is surjective,
because the restriction of representing sheaves is a monomorphism. -/
theorem injective_isFlasque [Injective F] : TopCat.Sheaf.IsFlasque F where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let αA := (repHomEquiv F V.unop).symm s
    have : Mono (repMap (X := X) i.unop) := repMap_mono i.unop
    let αB := Injective.factorThru αA (repMap (X := X) i.unop)
    refine ⟨repHomEquiv F U.unop αB, ?_⟩
    have hn := repHomEquiv_naturality (F := F) i.unop αB
    have hcomp : repMap (X := X) i.unop ≫ αB = αA :=
      Injective.comp_factorThru αA (repMap (X := X) i.unop)
    have hn2 : (repHomEquiv F V.unop) (repMap (X := X) i.unop ≫ αB) =
        F.obj.map i (repHomEquiv F U.unop αB) := hn
    change F.obj.map i (repHomEquiv F U.unop αB) = s
    rw [← hn2, hcomp]
    exact Equiv.apply_symm_apply (repHomEquiv F V.unop) s

end FreeSheaf

/-- **Flasque sheaves are acyclic.** For every flasque sheaf `F` of abelian groups on a
topological space and every `n`, `CategoryTheory.Sheaf.H F (n + 1)` is trivial. -/
theorem subsingleton_sheafH_succ_of_isFlasque :
    ∀ (n : ℕ) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      [TopCat.Sheaf.IsFlasque F], Subsingleton (CategoryTheory.Sheaf.H F (n + 1)) := by
  intro n
  induction n with
  | zero => intro F _; exact subsingleton_sheafH_one_of_isFlasque F
  | succ n ih =>
    intro F _
    let S := injectiveShortComplex F
    have hS : S.ShortExact := injectiveShortComplex_shortExact F
    have : TopCat.Sheaf.IsFlasque S.X₁ := inferInstanceAs (TopCat.Sheaf.IsFlasque F)
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    have : TopCat.Sheaf.IsFlasque S.X₂ := injective_isFlasque S.X₂
    have : TopCat.Sheaf.IsFlasque S.X₃ := TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS
    have hIH : Subsingleton (CategoryTheory.Sheaf.H S.X₃ (n + 1)) := ih S.X₃
    exact subsingleton_sheafH_add_two_of_acyclic_middle (S := S) hS n
      (fun k => inferInstance) hIH

/-- A *flasque shift resolution* of `F`: a sequence of short exact sequences starting at `F`, each
with flasque middle term and surjective on global sections, with the cokernel of one step the
subobject of the next. -/
def FlasqueShiftResolution
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : Prop :=
  ∃ S : ℕ → ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
    (∀ n, (S n).ShortExact) ∧ (S 0).X₁ = F ∧ (∀ n, (S (n + 1)).X₁ = (S n).X₃) ∧
    (∀ n, TopCat.Sheaf.IsFlasque (S n).X₂) ∧
    (∀ n, Function.Surjective ((S n).g.hom.app (Opposite.op (⊤ : TopologicalSpace.Opens X))))

/-- A sheaf admitting a flasque shift resolution — short exact steps with flasque middle terms,
each surjective on global sections — is acyclic in positive degrees. -/
theorem subsingleton_sheafH_of_flasqueShiftResolution :
    ∀ (k : ℕ) (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
      FlasqueShiftResolution (X := X) F → Subsingleton (CategoryTheory.Sheaf.H F (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hRes
    obtain ⟨S, hExact, h0, -, hFlasque, hSurj⟩ := hRes
    have : TopCat.Sheaf.IsFlasque (S 0).X₂ := hFlasque 0
    have hA : Subsingleton (CategoryTheory.Sheaf.H (S 0).X₂ 1) :=
      subsingleton_sheafH_succ_of_isFlasque 0 (S 0).X₂
    have h := subsingleton_sheafH_one_of_gammaSurjective (hS := hExact 0) hA (hSurj 0)
    rwa [h0] at h
  | succ k ih =>
    intro F hRes
    obtain ⟨S, hExact, h0, hLink, hFlasque, hSurj⟩ := hRes
    have : TopCat.Sheaf.IsFlasque (S 0).X₂ := hFlasque 0
    have hTail : FlasqueShiftResolution (X := X) (S 0).X₃ :=
      ⟨fun n => S (n + 1), fun n => hExact (n + 1), hLink 0, fun n => hLink (n + 1),
        fun n => hFlasque (n + 1), fun n => hSurj (n + 1)⟩
    have hIH : Subsingleton (CategoryTheory.Sheaf.H (S 0).X₃ (k + 1)) := ih (S 0).X₃ hTail
    have hGoal := subsingleton_sheafH_add_two_of_acyclic_middle (S := S 0) (hExact 0) k
      (fun j => subsingleton_sheafH_succ_of_isFlasque j (S 0).X₂) hIH
    rwa [h0] at hGoal

end AbstractFlasque

end MathlibExt.Topology.Sheaves
