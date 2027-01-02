/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.ColimitMarking
import MathlibExt.AlgebraicTopology.SimplicialSet.Marked.SelectedEdges
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Presentability of actual sources with selected edges

A native simplicial source that is κ-presentable remains κ-presentable
after adjoining any set of original edge markings; the finite case is a
special case. No finiteness assumption is needed, because a κ-presentable
simplicial set already has fewer than κ edges. Underlying maps factor
through a stage. Each selected marked image comes from an original marked
stage edge, and filtered equality moves the factor to a further stage. One
κ-filtered step (a common upper bound followed by a coequalizer over the
fewer than κ selected edges) retains all marks and the entire original map.
Equality detection uses the original underlying presentability.
-/

noncomputable section
universe u
open CategoryTheory Limits Opposite
open scoped Simplicial

namespace SSet.Marked

/-- A κ-presentable simplicial set has fewer than κ edges: evaluation at `⦋1⦌` is left adjoint
to a κ-accessible functor (objectwise a finite power). -/
private theorem edges_hasCardinalLT (X : SSet.{u}) (κ : Cardinal.{u}) [Fact κ.IsRegular]
    [IsCardinalPresentable X κ] : HasCardinalLT (X _⦋1⦌) κ := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have : ∀ a b : SimplexCategoryᵒᵖ, HasProductsOfShape (a ⟶ b) (Type u) :=
    fun _ _ => inferInstance
  let R := evaluationRightAdjoint (C := SimplexCategoryᵒᵖ) (Type u) (op ⦋1⦌)
  let adj := evaluationAdjunctionLeft (C := SimplexCategoryᵒᵖ) (Type u) (op ⦋1⦌)
  have hR : R.IsCardinalAccessible κ := by
    constructor
    intro J _ _
    apply preservesColimitsOfShape_of_evaluation
    intro t
    let K := t ⟶ op ⦋1⦌
    have : Finite K := Finite.of_equiv _ (opEquiv t (op ⦋1⦌)).symm
    have hK : IsCardinalPresentable (ULift.{u} K) κ :=
      HasCardinalLT.isCardinalPresentable (hasCardinalLT_of_finite _ _ hκ)
    have := preservesColimitsOfShape_of_isCardinalPresentable (ULift.{u} K) κ J
    let e : coyoneda.obj (op (ULift.{u} K)) ≅ R ⋙ (evaluation _ _).obj t :=
      NatIso.ofComponents
        (fun A => Equiv.toIso
          ((TypeCat.homEquiv.trans (Equiv.arrowCongr Equiv.ulift (Equiv.refl A))).trans
            (Types.productIso.{0, u} (fun _ : K => A)).toEquiv.symm))
        (by
          intro A B f
          ext (x : ULift.{u} K ⟶ A)
          apply Types.limit_ext
          rintro ⟨k⟩
          have h1 : ∀ (C : Type u) (y : K → C),
              Pi.π (fun _ : K => C) k ((Types.productIso.{0, u} (fun _ : K => C)).inv y) = y k :=
            fun C y => Types.productIso_inv_comp_π_apply _ _ _
          change Pi.π (fun _ : K => B) k
              ((Types.productIso.{0, u} (fun _ : K => B)).inv (fun k' => f (x ⟨k'⟩))) =
            Pi.π (fun _ : K => B) k ((Pi.lift fun g => Pi.π (fun _ : K => A) g ≫ f)
              ((Types.productIso.{0, u} (fun _ : K => A)).inv (fun k' => x ⟨k'⟩)))
          rw [h1, ← ConcreteCategory.comp_apply (Pi.lift _) (Pi.π _ k)]
          simp)
    exact preservesColimitsOfShape_of_natIso e
  have h1 : IsCardinalPresentable (X.obj (op ⦋1⦌)) κ :=
    adj.isCardinalPresentable_leftAdjoint_obj κ X
  exact (Types.isCardinalPresentable_iff κ).1 h1

/-- Any collection of actual marked images can be realized by one original stage factorization.
No finiteness of the selected edges is assumed (the finite case is a special case), since a
κ-presentable simplicial set has fewer than κ edges. -/
theorem exists_hom_of_isColimit_with_finite_marking {X : SSet.{u}} (E : Set (X _⦋1⦌))
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalPresentable X κ]
    {J : Type u} [SmallCategory J] [IsCardinalFiltered J κ]
    {F : J ⥤ Marked.{u}} {c : Cocone F} (hc : IsColimit c)
    (g : X ⟶ c.pt.toSSet) (hg : ∀ e ∈ E, g.app (op ⦋1⦌) e ∈ c.pt.marking) :
    ∃ (j : J) (f : X ⟶ (F.obj j).toSSet),
      f ≫ (c.ι.app j).hom = g ∧ ∀ e ∈ E, f.app (op ⦋1⦌) e ∈ (F.obj j).marking := by
  classical
  let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let _ : PreservesColimitsOfSize.{u, u} forget.{u} := forgetPreservesColimits
  let U := F ⋙ forget
  let cU := forget.mapCocone c
  have hcU : IsColimit cU := isColimitOfPreserves forget hc
  let _ : PreservesColimitsOfShape J (coyoneda.obj (op X)) :=
    preservesColimitsOfShape_of_isCardinalPresentable X κ J
  obtain ⟨j, f, hf⟩ := exists_hom_of_preservesColimit_coyoneda hcU g
  let ev := (evaluation (SimplexCategoryᵒᵖ) (Type u)).obj (op ⦋1⦌)
  have hc₁ := isColimitOfPreserves ev hcU
  have key : ∀ e : E, ∃ (l : J) (a : j ⟶ l),
      (F.map a).hom.app (op ⦋1⦌) (f.app (op ⦋1⦌) e.1) ∈ (F.obj l).marking := by
    rintro ⟨e, he⟩
    obtain ⟨k, b, hb, hbg⟩ := (mem_marking_of_isColimit_iff hc _).mp (hg e he)
    have hfg : (c.ι.app j).hom.app (op ⦋1⦌) (f.app (op ⦋1⦌) e) =
        (c.ι.app k).hom.app (op ⦋1⦌) b :=
      (ConcreteCategory.congr_hom (congr_app hf (op ⦋1⦌)) e).trans hbg.symm
    obtain ⟨l, a, b', hab⟩ := (Types.FilteredColimit.isColimit_eq_iff (U ⋙ ev) hc₁).mp hfg
    refine ⟨l, a, ?_⟩
    change (F.map a).hom.app (op ⦋1⦌) (f.app (op ⦋1⦌) e) ∈ (F.obj l).marking
    exact hab.symm ▸ (F.map b').preserve hb
  choose l a ha using key
  have hE : HasCardinalLT E κ :=
    (edges_hasCardinalLT X κ).of_injective _ Subtype.val_injective
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have hO : HasCardinalLT (Option E) κ := (hasCardinalLT_option_iff _ _ hκ).2 hE
  let S : Option E → J := fun o => o.elim j l
  let φ : Option E → (j ⟶ IsCardinalFiltered.max S hO) := fun o =>
    match o with
    | none => IsCardinalFiltered.toMax S hO none
    | some e => a e ≫ IsCardinalFiltered.toMax S hO (some e)
  let q : j ⟶ IsCardinalFiltered.coeq φ hO := IsCardinalFiltered.toCoeq φ hO
  refine ⟨IsCardinalFiltered.coeq φ hO, f ≫ (F.map q).hom, ?_, ?_⟩
  · have hnat : (F.map q).hom ≫ (c.ι.app _).hom = (c.ι.app j).hom := by
      have h := congrArg Hom.hom (c.ι.naturality q)
      exact h.trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans ((congrArg (fun t => f ≫ t) hnat).trans hf)
  · intro e he
    let r : l ⟨e, he⟩ ⟶ IsCardinalFiltered.coeq φ hO :=
      IsCardinalFiltered.toMax S hO (some ⟨e, he⟩) ≫ IsCardinalFiltered.coeqHom φ hO
    have hq : q = a ⟨e, he⟩ ≫ r := by
      have h := IsCardinalFiltered.coeq_condition φ hO (some ⟨e, he⟩)
      exact h.symm.trans (Category.assoc _ _ _)
    have hm := (F.map r).preserve (ha ⟨e, he⟩)
    change (F.map q).hom.app (op ⦋1⦌) (f.app (op ⦋1⦌) e) ∈ _
    rw [hq, F.map_comp]
    exact hm

/-- Adjoining any set of original edge markings preserves native κ-presentability at the original
value universe. Adjoining finitely many is a special case; no finiteness is needed, since a
κ-presentable simplicial set has fewer than κ edges. -/
theorem withEdges_isCardinalPresentable (X : SSet.{u}) (E : Set (X _⦋1⦌))
    (κ : Cardinal.{u}) [Fact κ.IsRegular] [IsCardinalPresentable X κ] :
    IsCardinalPresentable (withEdges X E) κ := by
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let _ : PreservesColimitsOfSize.{u, u} forget.{u} := forgetPreservesColimits
  let U := F ⋙ forget
  let cU := forget.mapCocone c
  have hcU : IsColimit cU := isColimitOfPreserves forget hc
  let _ : PreservesColimitsOfShape J (coyoneda.obj (op X)) :=
    preservesColimitsOfShape_of_isCardinalPresentable X κ J
  constructor
  · intro g
    let G : X ⟶ c.pt.toSSet := g.hom
    obtain ⟨j, f, hf, hm⟩ := exists_hom_of_isColimit_with_finite_marking E κ hc G
      (fun e he => g.preserve (Or.inr he))
    exact ⟨j, ofWithEdges f hm, Hom.ext hf⟩
  · intro j f₁ f₂ h
    let f : X ⟶ (F.obj j).toSSet := f₁.hom
    let g : X ⟶ (F.obj j).toSSet := f₂.hom
    have h' : f ≫ (c.ι.app j).hom = g ≫ (c.ι.app j).hom := congrArg Hom.hom h
    obtain ⟨k, a, ha⟩ := exists_eq_of_preservesColimit_coyoneda_self hcU f g h'
    exact ⟨k, a, Hom.ext ha⟩

end SSet.Marked
