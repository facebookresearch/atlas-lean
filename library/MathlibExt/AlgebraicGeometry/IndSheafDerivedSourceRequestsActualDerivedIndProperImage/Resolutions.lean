/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.SmallSupport
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Transport
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization

/-!
# Adapted replacements of unbounded complexes of Ind-sheaves

Given a compact sheaf source, choose a single cardinal for the presentations of all
terms of a given complex of Ind-sheaves.
The corresponding small abelian category has a Grothendieck abelian Ind category.
Every graded map from an acyclic complex of represented objects into the image of
that category factors through an acyclic quotient in the same image.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits Cardinal TopologicalSpace
open CompactSupportIndSheaves IndSheafKanExtensions
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests (stalkAt)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]

private lemma common_bound (Z : CochainComplex (IndSheaf k X) ℤ) :
    ∃ μ : Cardinal.{0}, ℵ₀ ≤ μ ∧ #X ≤ μ ∧ #(Opens X) ≤ μ ∧
      ∀ n i, limited k X μ ((Z.X n).presentation.F.obj i) := by
  let E := Σ n : ℤ, Σ i : (Z.X n).presentation.I, Σ x : X,
    ↥((stalkAt k x).obj ((Z.X n).presentation.F.obj i).obj)
  let μ := max ℵ₀ (max #X (max #(Opens X) #E))
  refine ⟨μ, le_max_left _ _, le_max_of_le_right (le_max_left _ _),
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _)), ?_⟩
  intro n i x
  have h : #E ≤ μ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine le_trans (mk_le_of_injective (f := fun s => (⟨n, i, x, s⟩ : E)) ?_)
    (h.trans (cantor μ).le)
  intro s t he
  simpa using he

section

variable {B : Type} [SmallCategory B] (b : B ⥤ CompactSheaf k X)
  (T : Ind B ⥤ IndSheaf k X) (α : b ⋙ Ind.yoneda ⟶ Ind.yoneda ⋙ T)
  [T.IsLeftKanExtension α]

include α in
private lemma quotients {μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ) (hx : #X ≤ μ) (ho : #(Opens X) ≤ μ)
    (hb : b.essImage = limited k X μ) :
    TestQuotients T (Ind.yoneda (C := CompactSheaf k X)).essImage := by
  let y := Ind.yoneda (C := CompactSheaf k X)
  have : y.Additive := Functor.additive_of_preserves_binary_products _
  have := unit_invertible T α
  intro A hA ha Y f
  obtain ⟨L, ⟨e⟩⟩ := lift_complex y A ha
  have hL : L.Acyclic := fun i =>
    ((L.sc i).exact_map_iff_of_faithful y).mp ((hA i).of_iso e.symm)
  choose j g s hs using fun i => factor_stage T α (L.X i) (Y i) (e.hom.f i ≫ f i)
  let V (i : ℤ) := (Y i).presentation.F.obj (j i)
  have hv (i : ℤ) : limited k X μ (b.obj (V i)) := by
    rw [← hb]
    exact ⟨V i, ⟨Iso.refl _⟩⟩
  obtain ⟨Q, q, hQ, hq, hsmall, hfac⟩ :=
    compact_acyclic_quotient k X hμ hx ho L hL (fun i => b.obj (V i)) hv g
  refine ⟨(y.mapHomologicalComplex (.up ℤ)).obj Q,
    e.inv ≫ (y.mapHomologicalComplex (.up ℤ)).map q,
    fun i => ShortComplex.Exact.map (hQ i) y, ?_, ?_, ?_⟩
  · intro i
    change Epi (e.inv.f i ≫ y.map (q.f i))
    infer_instance
  · intro i
    obtain ⟨W, ⟨u⟩⟩ := show b.essImage (Q.X i) from hb.symm ▸ hsmall i
    exact ⟨Ind.yoneda.obj W, ⟨((asIso α).app W).symm ≪≫ y.mapIso u⟩⟩
  · intro i
    obtain ⟨r, hr⟩ := hfac i
    refine ⟨y.map r ≫ s i, ?_⟩
    change (e.inv.f i ≫ y.map (q.f i)) ≫ _ = _
    have hi : y.map (g i) ≫ s i = e.hom.f i ≫ f i := hs i
    rw [Category.assoc, ← Category.assoc (y.map _), ← y.map_comp, hr, hi,
      ← Category.assoc, show e.inv.f i ≫ e.hom.f i = 𝟙 _ from
        (HomologicalComplex.Hom.isoApp e i).inv_hom_id, Category.id_comp]

end

/-- Given the compact sheaf source, every unbounded complex of Ind-sheaves admits
a monic quasi-isomorphism into a complex adapted to the represented objects. -/
public theorem ind_replacement (Z : CochainComplex (IndSheaf k X) ℤ) :
    ∃ I, Adapted (Ind.yoneda (C := CompactSheaf k X)).essImage I ∧
      ∃ i : Z ⟶ I, Mono i ∧ QuasiIso i := by
  obtain ⟨μ, hμ, hx, ho, hz⟩ := common_bound k X Z
  obtain ⟨B, _, _, b, _, _, _, _, hb⟩ := exists_small_model k X hμ
  have := hasPointwiseLeftKanExtension_ind_yoneda (b ⋙ Ind.yoneda)
  let T := Ind.yoneda.leftKanExtension (b ⋙ Ind.yoneda)
  let α := Ind.yoneda.leftKanExtensionUnit (b ⋙ Ind.yoneda)
  obtain ⟨_, _⟩ := fully_faithful T α
  have := left_exact T α
  have := right_exact T α
  have : T.Additive := Functor.additive_of_preserves_binary_products _
  refine exists_adapted T (quotients k X b T α hμ hx ho hb) Z fun n =>
    lift_presentation T α (Z.X n) ?_
  rw [hb]
  exact hz n

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
