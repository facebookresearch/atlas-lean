/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.ExactQuotient
public import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.Adapted
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Small
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Compactly supported sheaves with bounded stalks

Fix a field `k` and a topological space `X`. Sheaves of `k`-vector spaces on `X` whose
stalks have a common cardinal bound embed into a single product of skyscraper sheaves.
Well-poweredness then bounds the isomorphism classes. Given a compact sheaf source
over `k` on `X` and an infinite cardinal `μ`, there is a fully faithful functor from a
small abelian category to the category of compactly supported sheaves. This functor preserves
finite limits and colimits. Its essential image consists of exactly those compactly supported
sheaves whose stalks have size at most `2 ^ μ`.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.IndSheafResolutions

open CategoryTheory CategoryTheory.Limits Cardinal ZeroObject
open CompactSupportIndSheaves IndSheafObservations
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests
  (stalkAt compactSubobjects compactQuotients)

attribute [local instance] compactSubobjects compactQuotients

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : TopCat.{0}}

private lemma common_target (κ : Cardinal.{0}) :
    ∃ T : OrdinarySheaf k X, ∀ F : OrdinarySheaf k X, (∀ x, #((stalkAt k x).obj F) ≤ κ) →
      ∃ f : F ⟶ T, Mono f := by
  classical
  let V := ModuleCat.of k (κ.out →₀ k)
  let L (x : X) := stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} k) x
  let G (x : X) := (skyscraperSheafFunctor x).obj V
  refine ⟨∏ᶜ G, fun F hF => ?_⟩
  have h (x : X) : ∃ f : (stalkAt k x).obj F ⟶ V, Mono f := by
    have hn : Module.rank k ((stalkAt k x).obj F) ≤ Module.rank k (κ.out →₀ k) := by
      rw [rank_finsupp_self, lift_id, mk_out]
      exact (rank_le_card _ _).trans (hF x)
    obtain ⟨f, hf⟩ := rank_le_iff_exists_linearMap.mp hn
    exact ⟨ModuleCat.ofHom f, (ModuleCat.mono_iff_injective _).mpr hf⟩
  choose f hf using h
  let p : F ⟶ ∏ᶜ G := Pi.lift fun x => (L x).homEquiv F V (f x)
  refine ⟨p, ?_⟩
  have hm (x : X) : Mono ((stalkAt k x).map p) := by
    have e : (stalkAt k x).map p ≫ (stalkAt k x).map (Pi.π G x) ≫
        (L x).counit.app V = f x := by
      rw [← Category.assoc, ← Functor.map_comp]
      change (stalkAt k x).map (Pi.lift _ ≫ Pi.π G x) ≫ _ = _
      rw [Pi.lift_comp_π]
      exact ((L x).homEquiv_counit F V _).symm.trans (((L x).homEquiv F V).symm_apply_apply _)
    have : Mono ((stalkAt k x).map p ≫ (stalkAt k x).map (Pi.π G x) ≫
        (L x).counit.app V) := e.symm ▸ hf x
    exact mono_of_mono _ ((stalkAt k x).map (Pi.π G x) ≫ (L x).counit.app V)
  have : ∀ x, Mono ((TopCat.Presheaf.stalkFunctor (ModuleCat k) x).map p.hom) := hm
  exact TopCat.Presheaf.mono_of_stalk_mono p

private lemma small_stalks (κ : Cardinal.{0}) :
    ObjectProperty.EssentiallySmall.{0}
      (fun F : OrdinarySheaf k X => ∀ x, #((stalkAt k x).obj F) ≤ κ) := by
  obtain ⟨T, hT⟩ := common_target (k := k) (X := X) κ
  let P := ObjectProperty.ofObj (fun S : Subobject T => Subobject.underlying.obj S)
  apply ObjectProperty.EssentiallySmall.of_le (Q := P.isoClosure)
  intro F hF
  obtain ⟨f, hf⟩ := hT F hF
  exact ⟨_, ⟨Subobject.mk f⟩, ⟨(Subobject.underlyingIso f).symm⟩⟩

variable (k X) [CompactSheafSource k X]

/-- The inclusion of compactly supported sheaves into all sheaves of vector spaces
preserves finite limits and colimits under the given compact sheaf source. -/
public theorem compact_exact :
    PreservesFiniteLimits (IsCompactSupported k X).ι ∧
      PreservesFiniteColimits (IsCompactSupported k X).ι := by
  constructor
  · have := (IsCompactSupported k X).preservesKernels_ι
    exact Functor.preservesFiniteLimits_of_preservesKernels _
  · have := (IsCompactSupported k X).preservesCokernels_ι
    exact Functor.preservesFiniteColimits_of_preservesCokernels _

variable (μ : Cardinal.{0})

/-- Compactly supported sheaves whose stalks all have cardinality at most `2 ^ μ`. -/
@[expose] public def limited : ObjectProperty (CompactSheaf k X) :=
  fun F => ∀ x, #((stalkAt k x).obj F.obj) ≤ 2 ^ μ

omit [CompactSheafSource k X] in
private lemma limited_small : EssentiallySmall.{0} (limited k X μ).FullSubcategory := by
  let P : ObjectProperty (OrdinarySheaf k X) := fun F => ∀ x, #((stalkAt k x).obj F) ≤ 2 ^ μ
  have : ObjectProperty.EssentiallySmall.{0} P := small_stalks _
  let R := (limited k X μ).ι ⋙ (IsCompactSupported k X).ι
  let J := ObjectProperty.lift P R (fun F => F.property)
  exact essentiallySmall_of_fully_faithful J

variable {μ} (hμ : ℵ₀ ≤ μ)

private abbrev S (x : X) := (IsCompactSupported k X).ι ⋙ stalkAt k x

private lemma limited_zero : (limited k X μ).ContainsZero := by
  refine ⟨0, isZero_zero _, fun x => ?_⟩
  have h := (S k X x).map_isZero (isZero_zero _)
  have : Subsingleton ((S k X x).obj 0) := ModuleCat.subsingleton_of_isZero h
  exact (mk_eq_one ((S k X x).obj 0)).le.trans (Cardinal.one_le_iff_pos.mpr (power_pos μ two_pos))

private lemma limited_subobjects : (limited k X μ).IsClosedUnderSubobjects := by
  have := (compact_exact k X).1
  refine ⟨fun {F G} f _ hG x => ?_⟩
  exact (mk_le_of_injective ((ModuleCat.mono_iff_injective ((S k X x).map f)).mp
    inferInstance)).trans (hG x)

private lemma limited_quotients : (limited k X μ).IsClosedUnderQuotients := by
  have := (compact_exact k X).2
  refine ⟨fun {F G} f _ hF x => ?_⟩
  exact (mk_le_of_surjective ((ModuleCat.epi_iff_surjective ((S k X x).map f)).mp
    inferInstance)).trans (hF x)

include hμ in
private lemma limited_products : (limited k X μ).IsClosedUnderFiniteProducts := by
  have := (compact_exact k X).1
  refine ⟨fun J _ => ⟨?_⟩⟩
  rintro F ⟨p⟩ x
  have h := isLimitOfPreserves (S k X x) p.isLimit
  apply (mk_le_of_injective (Concrete.to_product_injective_of_isLimit _ h)).trans
  exact mk_pi_le_two_power hμ (mk_le_aleph0.trans hμ) fun i => p.prop_diag_obj i x

include hμ in
/-- For any infinite `μ`, the compact sheaf source admits a fully faithful exact functor
from a small abelian category whose essential image is precisely the compactly supported
sheaves with stalks of size at most `2 ^ μ`. -/
public theorem exists_small_model :
    ∃ (B : Type) (_ : SmallCategory B) (_ : Abelian B) (b : B ⥤ CompactSheaf k X),
      b.Full ∧ b.Faithful ∧ PreservesFiniteLimits b ∧ PreservesFiniteColimits b ∧
      b.essImage = limited k X μ := by
  let P := limited k X μ
  have : P.ContainsZero := limited_zero k X
  have : P.IsClosedUnderSubobjects := limited_subobjects k X
  have : P.IsClosedUnderQuotients := limited_quotients k X
  have : P.IsClosedUnderFiniteProducts := limited_products k X hμ
  have : EssentiallySmall.{0} P.FullSubcategory := limited_small k X μ
  have : PreservesFiniteLimits P.ι := by
    have := P.preservesKernels_ι
    exact Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits P.ι := by
    have := P.preservesCokernels_ι
    exact Functor.preservesFiniteColimits_of_preservesCokernels _
  let B := SmallModel.{0} P.FullSubcategory
  let e : B ⥤ P.FullSubcategory := (equivSmallModel P.FullSubcategory).inverse
  let : Preadditive B := Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful e)
  have : HasFiniteProducts B := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e⟩
  let : Abelian B := abelianOfEquivalence e
  refine ⟨B, inferInstance, inferInstance, e ⋙ P.ι, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [Functor.essImage_comp_of_essSurj]
  ext F
  constructor
  · rintro ⟨Y, ⟨f⟩⟩
    exact P.prop_of_mono f.inv Y.property
  · intro h
    exact ⟨⟨F, h⟩, ⟨Iso.refl _⟩⟩

include hμ in
/-- On a space with a compact sheaf source, for infinite `μ` bounding points and opens,
graded maps from an acyclic complex of compactly supported sheaves to sheaves satisfying
`limited` factor through one termwise epi to an acyclic complex satisfying `limited`
in every degree. -/
public theorem compact_acyclic_quotient (hx : #X ≤ μ) (ho : #(TopologicalSpace.Opens X) ≤ μ)
    (A : CochainComplex (CompactSheaf k X) ℤ) (hA : A.Acyclic)
    (B : ℤ → CompactSheaf k X) (hB : ∀ i, limited k X μ (B i)) (φ : ∀ i, A.X i ⟶ B i) :
    ∃ (Q : CochainComplex (CompactSheaf k X) ℤ) (p : A ⟶ Q),
      Q.Acyclic ∧ (∀ i, Epi (p.f i)) ∧ (∀ i, limited k X μ (Q.X i)) ∧
      ∀ i, ∃ f : Q.X i ⟶ B i, p.f i ≫ f = φ i := by
  let J := (IsCompactSupported k X).ι
  have : PreservesFiniteLimits J := (compact_exact k X).1
  have : PreservesFiniteColimits J := (compact_exact k X).2
  let F := J.mapHomologicalComplex (.up ℤ)
  obtain ⟨Q, p, hQ, hp, hb, hf⟩ :=
    exists_acyclic_quotient hμ ho (F.obj A) (fun i => ShortComplex.Exact.map (hA i) J)
      (B := fun i => J.obj (B i)) (fun i => J.map (φ i))
      (fun i => mk_sections_le hμ hx _ (hB i))
  have h (i : ℤ) : J.essImage (Q.X i) :=
    ⟨⟨Q.X i, (IsCompactSupported k X).prop_of_epi (p.f i) (A.X i).property⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨L, ⟨e⟩⟩ := lift_complex J Q h
  obtain ⟨q, hq⟩ := F.map_surjective (p ≫ e.inv)
  have eq (i : ℤ) : J.map (q.f i) = p.f i ≫ e.inv.f i :=
    congrArg (fun f => HomologicalComplex.Hom.f f i) hq
  refine ⟨L, q, fun i => ((L.sc i).exact_map_iff_of_faithful J).mp
    ((hQ i).of_iso e.symm), ?_, ?_, ?_⟩
  · intro i
    apply J.epi_of_epi_map
    rw [eq]
    infer_instance
  · intro i x
    have hi := (stalkAt k x).mapIso (HomologicalComplex.Hom.isoApp e i)
    exact (mk_le_of_injective ((ModuleCat.mono_iff_injective hi.hom).mp inferInstance)).trans
      (hb i x)
  · intro i
    obtain ⟨g, hg⟩ := hf i
    refine ⟨J.preimage (e.hom.f i ≫ g), J.map_injective ?_⟩
    rw [Functor.map_comp, eq, Functor.map_preimage, Category.assoc,
      ← Category.assoc (e.inv.f i)]
    rw [show e.inv.f i ≫ e.hom.f i = 𝟙 _ from
      (HomologicalComplex.Hom.isoApp e i).inv_hom_id, Category.id_comp, hg]

end MathlibExt.AlgebraicGeometry.IndSheafResolutions
