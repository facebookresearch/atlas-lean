/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.Modules.SectionPullback
public import Mathlib.AlgebraicGeometry.Sites.Etale
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackSections
import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
import MathlibExt.AlgebraicGeometry.SmallEtaleStructureSheaf
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Étale descent of maps into a line bundle

On a covering sieve of the small étale site, a compatible family of maps from the pullbacks
of a sheaf of modules to those of a line bundle descends to a unique map. Evaluate the maps
on pullbacks of local sections. On each open trivializing the target, the values descend by
the étale sheaf condition for regular functions. The Zariski sheaf condition then gives values
on every open, and adjunction recovers the maps.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries ModuleTensorPullbackSections
open AlgebraicGeometry.Scheme.Modules.PullSections (pullbackComp_inv_app_localPullback
  localPullback_smul pullbackStructureModuleIso_hom_localPullback)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace MathlibExt.AlgebraicGeometry.EtaleLineComparison

section Sections

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {N : X.Modules} (O : X.Opens)

private lemma pull_open (N : X.Modules) : Function.Bijective (localPullback O.ι N O) := by
  have h : (restrictAdjunction O.ι).unit.app N ≫ (pushforward O.ι).map
      ((restrictFunctorIsoPullback O.ι).hom.app N) =
      (pullbackPushforwardAdjunction O.ι).unit.app N :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  have : IsIso (((restrictAdjunction O.ι).unit.app N).app O) := by
    rw [restrictAdjunction_unit_app_app]
    have e : O.ι ''ᵁ O.ι ⁻¹ᵁ O = O := by simp
    have : IsIso (homOfLE (O.ι.image_preimage_le O)) := by
      rw [show homOfLE (O.ι.image_preimage_le O) = eqToHom e by rfl]
      infer_instance
    infer_instance
  change Function.Bijective (((pullbackPushforwardAdjunction O.ι).unit.app N).app O)
  rw [← h, Hom.comp_app]
  exact ConcreteCategory.bijective_of_isIso _

private lemma basis_of_one (e : N ≅ structureModule X) (x : Γ(N,O))
    (h : e.hom.app O x = (1 : Γ(X,O))) : Function.Bijective (fun r : Γ(X,O) => r • x) := by
  apply ((ConcreteCategory.bijective_of_isIso (e.hom.app O)).of_comp_iff' _).mp
  have he : (e.hom.app O) ∘ (fun r : Γ(X,O) => r • x) = (fun r : Γ(X,O) => r) := by
    funext r
    rw [Function.comp_apply, Hom.app_smul, h]
    exact mul_one r
  rw [he]
  exact Function.bijective_id

private lemma pull_basis (e : N ≅ structureModule X) (x : Γ(N,O))
    (h : e.hom.app O x = (1 : Γ(X,O))) :
    Function.Bijective (fun r : Γ(Y,f ⁻¹ᵁ O) => r • localPullback f N O x) := by
  apply basis_of_one _ ((pullback f).mapIso e ≪≫ pullbackStructureModuleIso f)
  rw [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply, Functor.mapIso_hom,
    FractionDescent.pull_map, h]
  exact (pullbackStructureModuleIso_hom_localPullback f O 1).trans (map_one (f.app O).hom)

end Sections

section Scalars

open ClassicalComplexesSourceModels

variable {X : Scheme.{u}} {U : X.Etale} {S : Sieve U}

-- The site has objects in Type (u+1), but the coefficient rings and their elements are small.
private lemma scalar_sheaf (X : Scheme.{u}) : Presieve.IsSheaf X.smallEtaleTopology
    (etaleStructurePresheaf X ⋙ forget RingCat) := by
  let P := (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ
  have h : Presheaf.IsSheaf X.smallEtaleTopology P :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (classical_etale_structure_source X).isSheaf
  exact (isSheaf_iff_isSheaf_of_type _ (P ⋙ forget CommRingCat)).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ _ h)

private lemma glue_scalars (hS : S ∈ X.smallEtaleTopology U) (O : U.left.Opens) (hO : O = ⊤)
    (r : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → Γ(V.left, f.left ⁻¹ᵁ O))
    (hr : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      r (g ≫ f) (S.downward_closed hf g) = g.left.app _ (r f hf)) :
    ∃! a : Γ(U.left,O), ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), f.left.app O a = r f hf := by
  subst O
  let t : Presieve.FamilyOfElements (etaleStructurePresheaf X ⋙ forget RingCat) S.arrows :=
    fun _ f hf => r f hf
  exact scalar_sheaf X S hS t ((Presieve.compatible_iff_sieveCompatible t).mpr hr)

end Scalars

section Descent

variable {X : Scheme.{u}} {U : X.Etale} {S : Sieve U} {N : U.left.Modules} {O : U.left.Opens}

private abbrev Values (S : Sieve U) (N : U.left.Modules) (O : U.left.Opens) :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → Γ((pullback f.left).obj N, f.left ⁻¹ᵁ O)

private def Matches (t : Values S N O) (y : Γ(N,O)) : Prop :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), localPullback f.left N O y = t f hf

private def Consistent (t : Values S N O) : Prop :=
  ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
    ((pullbackComp g.left f.left).inv.app N).app ((g ≫ f).left ⁻¹ᵁ O)
      (t (g ≫ f) (S.downward_closed hf g)) = localPullback g.left _ _ (t f hf)

private abbrev sub {V : X.Etale} (D : V.left.Opens) : X.Etale :=
  Scheme.Etale.mk (D.ι ≫ V.hom)

private abbrev incl {V : X.Etale} (D : V.left.Opens) : sub (V := V) D ⟶ V :=
  MorphismProperty.Over.homMk D.ι rfl

private lemma match_open (t : Values S N O) (ht : Consistent t) (y : Γ(N,O))
    (h : ∀ ⦃V : X.Etale⦄ (q : V ⟶ sub (V := U) O) (hq : S (q ≫ incl O)),
      localPullback (q ≫ incl O).left N O y = t (q ≫ incl O) hq) : Matches t y := by
  intro V f hf
  let D := f.left ⁻¹ᵁ O
  let i := incl (V := V) D
  let q : sub (V := V) D ⟶ sub (V := U) O := MorphismProperty.Over.homMk (f.left ∣_ O) (by
    change (f.left ∣_ O) ≫ O.ι ≫ U.hom = D.ι ≫ V.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, MorphismProperty.Over.w])
  have e : i ≫ f = q ≫ incl O := by
    apply (Scheme.Etale.forget X).map_injective
    ext1
    exact (morphismRestrict_ι f.left O).symm
  have a : localPullback (i ≫ f).left N O y = t (i ≫ f) (S.downward_closed hf i) := by
    suffices ∀ p : S (i ≫ f), localPullback (i ≫ f).left N O y = t (i ≫ f) p from this _
    rw [e]
    exact h q
  apply (pull_open D _).injective
  exact (pullbackComp_inv_app_localPullback i.left f.left N O y).symm.trans
    ((congrArg (((pullbackComp i.left f.left).inv.app N).app _) a).trans (ht f i hf))

private abbrev scaled {Y Z : Scheme.{u}} (f : Z ⟶ Y) {M : Y.Modules} {D : Y.Opens}
    (s : Γ(M,D)) (r : Γ(Z, f ⁻¹ᵁ D)) := r • localPullback f M D s

private lemma lift_scaled {Y Z : Scheme.{u}} (f : Y ⟶ U.left) (g : Z ⟶ Y) (s : Γ(N,O))
    (r : Γ(Y, f ⁻¹ᵁ O)) (z : Γ((pullback (g ≫ f)).obj N,(g ≫ f) ⁻¹ᵁ O))
    (h : ((pullbackComp g f).inv.app N).app _ z = localPullback g _ _ (scaled f s r)) :
    z = scaled (g ≫ f) s (g.app _ r) := by
  apply (ConcreteCategory.bijective_of_isIso
    (((pullbackComp g f).inv.app N).app ((g ≫ f) ⁻¹ᵁ O))).injective
  rw [h, scaled, scaled, localPullback_smul, Hom.app_smul,
    pullbackComp_inv_app_localPullback]

private lemma frame (e : (pullback O.ι).obj N ≅ structureModule O) :
    ∃ s : Γ(N,O), Function.Bijective (scaled O.ι s) ∧
      ∀ ⦃V : X.Etale⦄ (f : V ⟶ sub (V := U) O),
        Function.Bijective (scaled (f ≫ incl O).left s) := by
  obtain ⟨m, hm⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app (O.ι ⁻¹ᵁ O))).surjective
    (1 : Γ(O,O.ι ⁻¹ᵁ O))
  obtain ⟨s, rfl⟩ := (pull_open O N).surjective m
  refine ⟨s, basis_of_one _ e _ hm, fun V f => ?_⟩
  change Function.Bijective (scaled (f.left ≫ O.ι) s)
  let j := (pullbackComp f.left O.ι).inv.app N
  apply ((ConcreteCategory.bijective_of_isIso (j.app ((f.left ≫ O.ι) ⁻¹ᵁ O))).of_comp_iff' _).mp
  have h : (j.app ((f.left ≫ O.ι) ⁻¹ᵁ O)) ∘ scaled (f.left ≫ O.ι) s =
      scaled f.left (localPullback O.ι N O s) := by
    funext r
    rw [Function.comp_apply, scaled, Hom.app_smul, pullbackComp_inv_app_localPullback]
  rw [h]
  exact pull_basis f.left _ e _ hm

private lemma descend_trivial (hS : S ∈ X.smallEtaleTopology U) (t : Values S N O)
    (ht : Consistent t) (e : (pullback O.ι).obj N ≅ structureModule O) :
    ∃! y, Matches t y := by
  obtain ⟨s, hs, hs'⟩ := frame (U := U) e
  let i := incl (V := U) O
  let P := O.ι ⁻¹ᵁ O
  let R := S.pullback i
  have hR := X.smallEtaleTopology.pullback_stable i hS
  have coeff : ∀ ⦃V : X.Etale⦄ (f : V ⟶ sub (V := U) O) (hf : R f),
      ∃ r : Γ(V.left, (f ≫ i).left ⁻¹ᵁ O), scaled (f ≫ i).left s r = t (f ≫ i) hf :=
    fun _ f hf => (hs' f).surjective _
  choose r hr using coeff
  have compat : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ sub (V := U) O) (g : W ⟶ V) (hf : R f),
      r (g ≫ f) (R.downward_closed hf g) = g.left.app _ (r f hf) := by
    intro V W f g hf
    apply (hs' (g ≫ f)).injective
    rw [hr]
    have key := ht (f ≫ i) g hf
    rw [← hr f hf] at key
    have eq := lift_scaled (U := U) (f ≫ i).left g.left s (r f hf) _ key
    exact eq
  obtain ⟨a, ha, ua⟩ := glue_scalars hR P O.ι_preimage_self r compat
  have iff (y : Γ(N,O)) (b : Γ(O,P)) (hb : b • localPullback O.ι N O s = localPullback O.ι N O y)
      {V : X.Etale} (f : V ⟶ sub (V := U) O) (hf : R f) :
      localPullback (f ≫ i).left N O y = t (f ≫ i) hf ↔ f.left.app P b = r f hf := by
    rw [← hr f hf, ← (hs' f).injective.eq_iff]
    have h := lift_scaled (U := U) O.ι f.left s b (localPullback (f.left ≫ O.ι) N O y)
      (by rw [pullbackComp_inv_app_localPullback, ← hb])
    exact (congrArg (fun z => z = scaled (f ≫ i).left s (r f hf)) h).to_iff
  obtain ⟨y, hy⟩ := (pull_open O N).surjective (a • localPullback O.ι N O s)
  refine ⟨y, match_open t ht y (fun _ f hf => (iff y a hy.symm f hf).mpr (ha f hf)), ?_⟩
  intro z hz
  obtain ⟨b, hb⟩ := hs.surjective (localPullback O.ι N O z)
  have ba := ua b (fun _ f hf => (iff z b hb f hf).mp (hz _ hf))
  apply (pull_open O N).injective
  exact hb.symm.trans ((congrArg (fun c => c • localPullback O.ι N O s) ba).trans hy.symm)

variable {L : U.left.Modules}

private abbrev Family (S : Sieve U) (L N : U.left.Modules) :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ⟶ (pullback f.left).obj N)

private def Compatible (a : Family S L N) : Prop :=
  ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
    a (g ≫ f) (S.downward_closed hf g) ≫ (pullbackComp g.left f.left).inv.app N =
      (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf)

private abbrev mate (a : Family S L N) {V : X.Etale} (f : V ⟶ U) (hf : S f) :=
  (pullbackPushforwardAdjunction f.left).unit.app L ≫ (pushforward f.left).map (a f hf)

private def values (a : Family S L N) (x : Γ(L,O)) : Values S N O :=
  fun _ f hf => (mate a f hf).app O x

set_option maxHeartbeats 800000 in
-- Comparing the two adjunction units unfolds the composite inverse image on opens.
private lemma consistent_values {a : Family S L N} (ha : Compatible a) (x : Γ(L,O)) :
    Consistent (values a x) := by
  intro V W f g hf
  have e := congrArg (fun k => Hom.app k ((g ≫ f).left ⁻¹ᵁ O)
    (localPullback (g.left ≫ f.left) L O x)) (ha f g hf)
  dsimp only at e
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  refine e.trans ?_
  exact (congrArg (((pullback g.left).map (a f hf)).app (g.left ⁻¹ᵁ (f.left ⁻¹ᵁ O)))
    (pullbackComp_inv_app_localPullback g.left f.left L O x)).trans
      (FractionDescent.pull_map g.left (a f hf) (localPullback f.left L O x))

private lemma match_restrict {a : Family S L N} {x : Γ(L,O)} {y : Γ(N,O)}
    (hy : Matches (values a x) y) {D : U.left.Opens} (i : D ⟶ O) :
    Matches (values a (L.presheaf.map i.op x)) (N.presheaf.map i.op y) := by
  intro V f hf
  exact (PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction f.left).unit.app N).val i.op y).trans
      ((congrArg (((pushforward f.left).obj ((pullback f.left).obj N)).presheaf.map i.op)
        (hy f hf)).trans (PresheafOfModules.naturality_apply (mate a f hf).val i.op x).symm)

private lemma trivial_cover (hN : IsLineBundle N) (O : U.left.Opens) :
    ∃ D : O → U.left.Opens, (∀ x, D x ≤ O) ∧ O ≤ iSup D ∧
      ∀ x, Nonempty ((pullback (D x).ι).obj N ≅ structureModule (D x)) := by
  choose D hx i e using fun x : O => hN.exists_restrict_iso x.property
  refine ⟨fun x => (D x).1, i, ?_, fun x =>
    ⟨((restrictFunctorIsoPullback (D x).1.ι).app N).symm ≪≫ (e x).some⟩⟩
  intro x h
  exact (le_iSup (fun y : O => (D y).1) ⟨x, h⟩) (hx ⟨x, h⟩)

private abbrev abSheaf {Z : Scheme.{u}} (M : Z.Modules) : TopCat.Sheaf Ab Z :=
  ⟨M.presheaf, M.isSheaf⟩

private lemma unique_value (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    {a : Family S L N} (ha : Compatible a) {x : Γ(L,O)} {y z : Γ(N,O)}
    (hy : Matches (values a x) y) (hz : Matches (values a x) z) : y = z := by
  obtain ⟨D, i, hD, e⟩ := trivial_cover hN O
  apply (abSheaf N).eq_of_locally_eq' D O (fun j => homOfLE (i j)) hD y z
  intro j
  exact (descend_trivial hS _ (consistent_values ha _) (e j).some).unique
    (match_restrict hy _) (match_restrict hz _)

private lemma descend_value (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    {a : Family S L N} (ha : Compatible a) (x : Γ(L,O)) : ∃ y, Matches (values a x) y := by
  obtain ⟨D, i, hD, e⟩ := trivial_cover hN O
  let j := fun p => homOfLE (i p)
  choose y hy using fun p => (descend_trivial hS _ (consistent_values ha
    (L.presheaf.map (j p).op x)) (e p).some).exists
  have cy : TopCat.Presheaf.IsCompatible N.presheaf D y := by
    intro p q
    have hp := match_restrict (hy p) (homOfLE (inf_le_left (a := D p) (b := D q)))
    have hq := match_restrict (hy q) (homOfLE (inf_le_right (a := D p) (b := D q)))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hp hq
    exact unique_value hS hN ha hp hq
  obtain ⟨z, hz, -⟩ := (abSheaf N).existsUnique_gluing' D O j hD y cy
  refine ⟨z, fun V f hf => ?_⟩
  apply (abSheaf ((pushforward f.left).obj ((pullback f.left).obj N))).eq_of_locally_eq'
    D O j hD
  intro p
  have p₁ := PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction f.left).unit.app N).val (j p).op z
  have p₂ := PresheafOfModules.naturality_apply (mate a f hf).val (j p).op x
  have hz' : N.presheaf.map (j p).op z = y p := hz p
  exact p₁.symm.trans ((congrArg (localPullback f.left N (D p)) hz').trans
    ((hy p f hf).trans p₂))

private lemma matches_of_map {a : Family S L N} (b : L ⟶ N)
    (hb : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), (pullback f.left).map b = a f hf)
    (x : Γ(L,O)) : Matches (values a x) (b.app O x) := by
  intro V f hf
  unfold values mate
  rw [← hb f hf]
  exact (FractionDescent.pull_map f.left b x).symm

/-- Maps of module sheaves into a line bundle descend uniquely along a covering sieve
of the small étale site, provided each refinement pulls back the given map. -/
public theorem existsUnique_hom (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    (a : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ⟶ (pullback f.left).obj N))
    (ha : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) ≫ (pullbackComp g.left f.left).inv.app N =
        (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf)) :
    ∃! b : L ⟶ N, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), (pullback f.left).map b = a f hf := by
  choose v hv using fun O (x : Γ(L,O)) => descend_value hS hN (a := a) ha x
  have vadd (D : U.left.Opens) (x y : Γ(L,D)) : v D (x + y) = v D x + v D y := by
    apply unique_value hS hN ha (hv D _)
    intro V f hf
    change ((pullbackPushforwardAdjunction f.left).unit.app N).app D _ = (mate a f hf).app D _
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (hv D x f hf) (hv D y f hf)
  have vsmul (D : U.left.Opens) (r : Γ(U.left,D)) (x : Γ(L,D)) : v D (r • x) = r • v D x := by
    apply unique_value hS hN ha (hv D _)
    intro V f hf
    change ((pullbackPushforwardAdjunction f.left).unit.app N).app D _ = (mate a f hf).app D _
    rw [Hom.app_smul, Hom.app_smul]
    exact congrArg (r • ·) (hv D x f hf)
  let b : L ⟶ N := ⟨{
    app := fun D => ModuleCat.ofHom (show Γ(L,D.unop) →ₗ[Γ(U.left,D.unop)] Γ(N,D.unop) from
      { toFun := v D.unop, map_add' := vadd D.unop, map_smul' := vsmul D.unop })
    naturality := by
      intro D E i
      apply ModuleCat.hom_ext
      ext x
      exact unique_value hS hN ha (hv _ _) (match_restrict (hv D.unop x) i.unop) }⟩
  refine ⟨b, ?_, ?_⟩
  · intro V f hf
    apply ((pullbackPushforwardAdjunction f.left).homEquiv _ _).injective
    refine ((pullbackPushforwardAdjunction f.left).unit.naturality b).symm.trans ?_
    apply Scheme.Modules.hom_ext
    intro D
    apply ConcreteCategory.hom_ext
    intro x
    exact hv D x f hf
  · intro b' hb'
    apply Scheme.Modules.hom_ext
    intro D
    apply ConcreteCategory.hom_ext
    intro x
    exact unique_value hS hN ha (matches_of_map b' hb' x) (hv D x)

/-- The pullbacks along a small étale covering sieve detect equality of maps into a line. -/
public theorem hom_ext (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N) {a b : L ⟶ N}
    (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → (pullback f.left).map a = (pullback f.left).map b) :
    a = b := by
  apply (existsUnique_hom (L := L) hS hN (fun _ f _ => (pullback f.left).map b) ?_).unique h
    (fun _ _ _ => rfl)
  intro V W f g hf
  exact (pullbackComp g.left f.left).inv.naturality b

/-- Compatible isomorphisms between the pullbacks of two line bundles along a small étale
covering sieve descend to an isomorphism of the two line bundles. -/
public theorem exists_iso (hS : S ∈ X.smallEtaleTopology U) (hL : IsLineBundle L)
    (hN : IsLineBundle N)
    (a : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ≅ (pullback f.left).obj N))
    (ha : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      (a (g ≫ f) (S.downward_closed hf g)).hom ≫ (pullbackComp g.left f.left).inv.app N =
        (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf).hom) :
    ∃ b : L ≅ N, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f),
      (pullback f.left).map b.hom = (a f hf).hom := by
  obtain ⟨b, hb, -⟩ := existsUnique_hom (L := L) hS hN (fun _ f hf => (a f hf).hom) ha
  have hi : Compatible (S := S) (L := N) (N := L) (fun _ f hf => (a f hf).inv) := by
    intro V W f g hf
    rw [← cancel_epi (a (g ≫ f) (S.downward_closed hf g)).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ha f g hf, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  obtain ⟨c, hc, -⟩ := existsUnique_hom (L := N) hS hL (fun _ f hf => (a f hf).inv) hi
  refine ⟨⟨b, c, ?_, ?_⟩, hb⟩
  · apply hom_ext hS hL
    intro V f hf
    rw [Functor.map_comp, hb f hf, hc f hf, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · apply hom_ext hS hN
    intro V f hf
    rw [Functor.map_comp, hb f hf, hc f hf, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end Descent

end MathlibExt.AlgebraicGeometry.EtaleLineComparison
