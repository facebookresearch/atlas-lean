/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
public import MathlibExt.AlgebraicGeometry.Modules.IsFrameOn
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.ComplexPointResidueEvaluation
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Topology.MetricSpace.Completion

/-!
# Pullback of Hermitian model metrics

The completed residue field map is induced by the residue-field comorphism. In a local frame
of the line, the extended norm is the absolute value of the coefficient times the norm of the
frame. Its pure-tensor formula is independent of the frame, and local frames give continuity.

For conjugation, restrict the original model to a point `Spec ℂ`. The resulting line has a
nonzero section pulled back from the target model: otherwise the pullback adjunction unit would
be zero on every open and its adjoint identity would vanish. Every section at that point is a
scalar multiple of this reference section. Conjugation preserves the norm of the reference
section by the given metric, and replaces the coefficient by its complex conjugate.

Model: Yuan–Zhang, *Adelic line bundles on quasi-projective varieties*, arXiv:2105.13587v9,
§§1.1.2 and 3.2.2.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ArithmeticModelHermitianMetrics HermitianModelRestrictions ComplexAnalytification
open CoherentCurveLinearSeries ValuedLineFibres MetrizedLineOperationModels
open GenericSectionMaps LineBundleTaskContracts
open WantedExt.AlgebraicGeometry.MetrizedLineOperations (lineFibreIso)
open ConcreteCategory (bijective_of_isIso)
open Scheme.Modules (pullbackComp pullbackCongr pullbackPushforwardAdjunction)
open scoped TensorProduct

namespace WantedExt.AlgebraicGeometry.HermitianModels

variable {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} {L : X.left.Modules}

private abbrev residueMap (f : Y ⟶ X) (p : Point K Y) :
    Residue K X (mapPoint K Y f p) →+* Residue K Y p :=
  (f.left.residueFieldMap p.schemePoint).hom

private theorem residueMap_isometry (f : Y ⟶ X) (p : Point K Y) : Isometry (residueMap f p) :=
  (AddMonoidHomClass.isometry_iff_norm (residueMap f p)).2 fun _ ↦ rfl

private def completedMap (f : Y ⟶ X) (p : Point K Y) :
    CompletedResidue K X (mapPoint K Y f p) →+* CompletedResidue K Y p :=
  UniformSpace.Completion.mapRingHom (residueMap f p) (residueMap_isometry f p).continuous

private theorem completedMap_unit (f : Y ⟶ X) (p : Point K Y)
    (a : X.left.residueField (f.left p.schemePoint)) :
    completedMap f p (completionUnit K X (mapPoint K Y f p) a) =
      completionUnit K Y p (f.left.residueFieldMap p.schemePoint a) :=
  UniformSpace.Completion.mapRingHom_coe _ _

private theorem completedMap_norm (f : Y ⟶ X) (p : Point K Y)
    (a : CompletedResidue K X (mapPoint K Y f p)) : ‖completedMap f p a‖ = ‖a‖ :=
  (AddMonoidHomClass.isometry_iff_norm (completedMap f p)).1
    (UniformSpace.Completion.isometry_mapRingHom (residueMap_isometry f p)) a

private theorem continuous_pointMap (f : Y ⟶ X) : Continuous (mapPoint K Y f) := by
  rw [pointTopology, continuous_generateFrom_iff]
  rintro _ ⟨U, s, W, hW, rfl⟩
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨f.left ⁻¹ᵁ U, f.left.app U s, W, hW, ?_⟩
  ext p
  change (∃ hp : f.left p.schemePoint ∈ U, _ ∈ W) ↔ ∃ hp : f.left p.schemePoint ∈ U, _ ∈ W
  exact exists_congr fun hp ↦ by
    change p.absoluteValue (f.left.residueFieldMap p.schemePoint
      (X.left.evaluation U (f.left p.schemePoint) hp s)) ∈ W ↔ _
    rw [Scheme.evaluation_naturality_apply]
    rfl

private theorem line_iso {A : Scheme.{0}} {M N : A.Modules} (e : M ≅ N)
    (h : IsLineBundle M) : IsLineBundle N := by
  intro x
  obtain ⟨U, hu, ⟨g⟩⟩ := h x
  exact ⟨U, hu, ⟨(Scheme.Modules.pullback U.ι).mapIso e.symm ≪≫ g⟩⟩

private def transportMetric {L M : X.left.Modules} (e : L ≅ M)
    (F : FibreIso K X L M e) (N : MetrizedLine K X L) : MetrizedLine K X M where
  line := line_iso e N.line
  fibreNorm p := {
    norm := fun v ↦ (N.fibreNorm p).norm ((F.map p).symm v)
    nonnegative := fun _ ↦ (N.fibreNorm p).nonnegative _
    zero := fun v ↦ by simp [(N.fibreNorm p).zero]
    triangle := fun v w ↦ by
      rw [map_add]
      exact (N.fibreNorm p).triangle _ _
    homogeneous := fun a v ↦ by
      rw [map_smul]
      exact (N.fibreNorm p).homogeneous _ _ }
  continuous U s := by
    convert N.continuous U (e.inv.app U s) using 1
    funext p
    apply congrArg (N.fibreNorm p.val).norm
    apply (F.map p.val).injective
    rw [LinearEquiv.apply_symm_apply, F.section_normalized]
    apply congrArg (fun t : Γ(M, U) ↦ evaluateSection K X M t p.val p.property)
    exact (congrArg (fun i : M ⟶ M ↦ i.app U s) e.inv_hom_id).symm

private theorem transport_norm {L M : X.left.Modules} (e : L ≅ M)
    (F : FibreIso K X L M e) (N : MetrizedLine K X L) (p : Point K X) (v : Fibre K X L p) :
    ((transportMetric e F N).fibreNorm p).norm (F.map p v) = (N.fibreNorm p).norm v := by
  change (N.fibreNorm p).norm ((F.map p).symm (F.map p v)) = _
  rw [LinearEquiv.symm_apply_apply]

private theorem map_conjugate {A B : Scheme.{0}} (f : A ⟶ B)
    (p : ComplexPoints (complexScheme A).hom) :
    ComplexPoints.map (complexMap f).left (Over.w _) (conjugatePoint A p) =
      conjugatePoint B (ComplexPoints.map (complexMap f).left (Over.w _) p) := by
  apply ComplexPoints.ext
  apply pullback.hom_ext
  · change ((conjugatePoint A p).hom ≫ (complexMap f).left) ≫ complexProjection B = _
    rw [Category.assoc, complexMap_projection]
    simp only [conjugatePoint, complexProjection, ComplexPoints.map, ComplexPoints.hom,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    exact congrArg (fun g : (complexScheme A).left ⟶ B ↦
      Spec.map (CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom) ≫ p.hom ≫ g)
      (complexMap_projection f).symm
  · exact (ComplexPoints.hom_comp _).trans (ComplexPoints.hom_comp _).symm

-- The completed fibre of a local frame is a one-dimensional vector space.

private def extendedCoord {R S V : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] (e : V ≃ₗ[R] R) : S ⊗[R] V ≃ₗ[S] S :=
  (e.baseChange R S V R).trans (TensorProduct.AlgebraTensorModule.rid R S S)

private theorem extendedCoord_tmul {R S V : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] (e : V ≃ₗ[R] R) (a : S) (v : V) :
    extendedCoord e (a ⊗ₜ[R] v) = algebraMap R S (e v) * a := by
  simp [extendedCoord, Algebra.smul_def]

/-- At any valued point in the domain of a frame, some linear equivalence from the
completed fibre to the completed residue field sends the frame's value to one. -/
public theorem coord_frame (p : Point K X) {U : X.left.Opens} (hp : p.schemePoint ∈ U)
    (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn s U) :
    ∃ e : Fibre K X L p ≃ₗ[CompletedResidue K X p] CompletedResidue K X p,
      e (evaluateSection K X L s p hp) = 1 := by
  let v := L.presheaf.germ U p.schemePoint hp s
  let m : X.left.presheaf.stalk p.schemePoint →ₗ[X.left.presheaf.stalk p.schemePoint]
      moduleStalk K X L p := LinearMap.toSpanSingleton _ _ v
  have hm : Function.Bijective m := (Function.bijective_iff_existsUnique m).mpr fun w ↦
    Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq L s
      (fun _ h a ↦ hs.existsUnique h h a) hp w
  let e := LinearEquiv.ofBijective m hm
  have he : e.symm v = 1 := e.injective (by
    rw [e.apply_symm_apply]
    change v = (1 : X.left.presheaf.stalk p.schemePoint) • v
    exact (one_smul _ _).symm)
  refine ⟨extendedCoord e.symm, ?_⟩
  change extendedCoord e.symm ((1 : CompletedResidue K X p) ⊗ₜ v) = 1
  rw [extendedCoord_tmul, he, map_one, one_mul]

private theorem coord_exists (hL : IsLineBundle L) (p : Point K X) :
    Nonempty (Fibre K X L p ≃ₗ[CompletedResidue K X p] CompletedResidue K X p) := by
  obtain ⟨U, hp, ⟨t⟩⟩ := hL p.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U t
  exact ⟨(coord_frame p hp s hs).choose⟩

private def scaledNorm {Z : Over (Spec (.of K))} {M : Z.left.Modules} {p : Point K Z}
    (e : Fibre K Z M p ≃ₗ[CompletedResidue K Z p] CompletedResidue K Z p)
    (w : ℝ) (hw : 0 < w) : FibreNorm K Z M p where
  norm v := ‖e v‖ * w
  nonnegative v := mul_nonneg (norm_nonneg _) hw.le
  zero v := by simp [hw.ne']
  triangle v v' := by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) hw.le
  homogeneous a v := by rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]

private theorem norm_in_coords {p : Point K X} (N : FibreNorm K X L p)
    (e : Fibre K X L p ≃ₗ[CompletedResidue K X p] CompletedResidue K X p) (v : Fibre K X L p) :
    N.norm v = ‖e v‖ * N.norm (e.symm 1) := by
  rw [← N.homogeneous]
  congr 1
  apply e.injective
  simp

private def pullbackNorm {f : Y ⟶ X} (F : PullbackFibre K X L f) (N : MetrizedLine K X L)
    (p : Point K Y) : FibreNorm K Y ((Scheme.Modules.pullback f.left).obj L) p := by
  let := (F.embedding p).toAlgebra
  let q := mapPoint K Y f p
  let e := (coord_exists N.line q).some
  let e' := (F.comparison p).symm.trans (extendedCoord e)
  have h : 0 < (N.fibreNorm q).norm (e.symm 1) := by
    refine lt_of_le_of_ne ((N.fibreNorm q).nonnegative _) (Ne.symm ?_)
    intro he
    have hv := ((N.fibreNorm q).zero _).mp he
    exact (one_ne_zero : (1 : CompletedResidue K X q) ≠ 0) (by simpa using congrArg e hv)
  exact scaledNorm e' _ h

private theorem pullbackNorm_tmul {f : Y ⟶ X} (F : PullbackFibre K X L f) (N : MetrizedLine K X L)
    (p : Point K Y) (a : CompletedResidue K Y p) (v : Fibre K X L (mapPoint K Y f p)) :
    letI := (F.embedding p).toAlgebra
    (pullbackNorm F N p).norm (F.comparison p (a ⊗ₜ v)) = ‖a‖ * (N.fibreNorm _).norm v := by
  let := (F.embedding p).toAlgebra
  let q := mapPoint K Y f p
  let e := (coord_exists N.line q).some
  change ‖extendedCoord e ((F.comparison p).symm (F.comparison p (a ⊗ₜ v)))‖ *
    (N.fibreNorm q).norm (e.symm 1) = ‖a‖ * (N.fibreNorm q).norm v
  rw [LinearEquiv.symm_apply_apply, extendedCoord_tmul, norm_mul,
    norm_in_coords (N.fibreNorm q) e v]
  change ‖F.embedding p (e v)‖ * ‖a‖ * _ = _
  rw [F.isometry]
  ac_rfl

private theorem dictionary_scalar_surjective {X : Over (Spec (.of ℂ))}
    (D : PointDictionary X) (p : ComplexPoints X.hom) :
    Function.Surjective (BerkovichAnalytification.scalarMap ℂ X p.schemePoint) := fun a ↦
  ⟨D.residue p a, (D.residue p).injective (D.scalars p (D.residue p a))⟩

private theorem dictionary_mapPoint {X Y : Over (Spec (.of ℂ))} (f : Y ⟶ X)
    (D : PointDictionary Y) (E : PointDictionary X) (p : ComplexPoints Y.hom) :
    MetrizedLineOperationModels.mapPoint ℂ Y f (D.point p) =
      E.point (ComplexPoints.map f.left (Over.w f) p) := by
  let q := ComplexPoints.map f.left (Over.w f) p
  let a := MetrizedLineOperationModels.mapPoint ℂ Y f (D.point p)
  let b := E.point q
  change Point.mk q.schemePoint a.absoluteValue _ = Point.mk q.schemePoint b.absoluteValue _
  congr 1
  ext r
  obtain ⟨c, rfl⟩ := dictionary_scalar_surjective E q r
  exact (a.extends_norm c).trans (b.extends_norm c).symm

-- A norm on the fibres is continuous if it is continuous on local frames.

private abbrev domain (U : X.left.Opens) := {p : Point K X // p.schemePoint ∈ U}

private theorem basic_open (U : X.left.Opens) (s : Γ(X.left, U)) {W : Set ℝ} (h : IsOpen W) :
    IsOpen {p : Point K X | ∃ hp : p.schemePoint ∈ U, p.eval K X s hp ∈ W} :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, s, W, h, rfl⟩

private theorem domain_open (U : X.left.Opens) : IsOpen {p : Point K X | p.schemePoint ∈ U} := by
  simpa using basic_open (K := K) U 0 (W := Set.univ) isOpen_univ

private theorem continuous_scalar (U : X.left.Opens) (s : Γ(X.left, U)) :
    Continuous (fun p : domain (K := K) U ↦ p.val.eval K X s p.property) := by
  rw [continuous_def]
  intro W hW
  apply isOpen_induced_iff.mpr
  refine ⟨_, basic_open (K := K) U s hW, ?_⟩
  ext p
  simp [Set.mem_preimage, p.property]

private theorem eval_res {M : X.left.Modules} {U W : X.left.Opens} (h : W ≤ U) (s : Γ(M, U))
    (p : Point K X) (hp : p.schemePoint ∈ W) :
    evaluateSection K X M (M.presheaf.map (homOfLE h).op s) p hp =
      evaluateSection K X M s p (h hp) := by
  exact congrArg (fun z : moduleStalk K X M p ↦
    (1 : CompletedResidue K X p) ⊗ₜ[X.left.presheaf.stalk p.schemePoint] z)
    (TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE h) p.schemePoint hp s)

private theorem continuous_of_frames {M : X.left.Modules} (n : ∀ p : Point K X, FibreNorm K X M p)
    (frames : ∀ x : X.left, ∃ (U : X.left.Opens) (_ : x ∈ U) (s : Γ(M, U)),
      Scheme.Modules.IsFrameOn s U ∧ Continuous (fun p : domain (K := K) U ↦
        (n p.val).norm (evaluateSection K X M s p.val p.property)))
    (V : X.left.Opens) (t : Γ(M, V)) : Continuous (fun p : domain (K := K) V ↦
      (n p.val).norm (evaluateSection K X M t p.val p.property)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U, hx, s, hframe, hs⟩ := frames x.val.schemePoint
  let D : Set (domain (K := K) V) := {q | q.val.schemePoint ∈ U}
  have ho : IsOpen D := (domain_open (K := K) U).preimage continuous_subtype_val
  have hxD : x ∈ D := hx
  let W := V ⊓ U
  obtain ⟨a, ha, _⟩ := hframe.existsUnique (W := W) inf_le_right inf_le_right
    (M.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op t)
  let u : D → domain (K := K) U := fun q ↦ ⟨q.val.val, q.property⟩
  let w : D → domain (K := K) W := fun q ↦ ⟨q.val.val, q.val.property, q.property⟩
  have hu : Continuous u := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hw : Continuous w := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  apply ContinuousWithinAt.continuousAt (s := D) _ (ho.mem_nhds hxD)
  apply ContinuousOn.continuousWithinAt _ hxD
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert ((continuous_scalar W a).comp hw).mul (hs.comp hu) using 1
  funext q
  let p := q.val.val
  have hp : p.schemePoint ∈ W := ⟨q.val.property, q.property⟩
  change (n p).norm (evaluateSection K X M t p _) =
    p.eval K X a hp * (n p).norm (evaluateSection K X M s p _)
  let s' := M.presheaf.map (homOfLE (inf_le_right : W ≤ U)).op s
  have hval : evaluateSection K X M t p q.val.property =
      completionUnit K X p (X.left.evaluation W p.schemePoint hp a) •
        evaluateSection K X M s p q.property := calc
    _ = evaluateSection K X M (M.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op t) p hp :=
      (eval_res inf_le_left t p hp).symm
    _ = evaluateSection K X M (a • s') p hp :=
      congrArg (fun b ↦ evaluateSection K X M b p hp) ha.symm
    _ = _ := (evaluateSection_smul K X M a s' p hp).trans
      (congrArg (fun z ↦ completionUnit K X p (X.left.evaluation W p.schemePoint hp a) • z)
        (eval_res inf_le_right s p hp))
  have hc : ‖completionUnit K X p (X.left.evaluation W p.schemePoint hp a)‖ = p.eval K X a hp :=
    @UniformSpace.Completion.norm_coe (Residue K X p) _ (X.left.evaluation W p.schemePoint hp a)
  rw [hval, (n p).homogeneous, hc]

-- The native section-pullback sends a trivializing section to a trivializing section.
private abbrev sectionOnOpen {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :
    structureModule U.toScheme ⟶ (Scheme.Modules.pullback U.ι).obj M :=
  topSectionHom U.toScheme _ ((openSectionsIso (Over.mk X.toSpecΓ) M U).inv s)

private theorem sectionOnOpen_pullback_iso {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(M, U))
    (hs : IsIso (sectionOnOpen M U s)) :
    IsIso (sectionOnOpen ((Scheme.Modules.pullback f).obj M) W
      (localPullbackSection f M U W h s)) := by
  let a := f.resLE U W h
  let q := sectionOnOpen M U s
  let c := (pullbackComp a U.ι).hom.app M ≫
    (pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).hom.app M ≫
    (pullbackComp W.ι f).inv.app M
  let t := pullbackSection a q ≫ c
  have ht : sectionOnOpen ((Scheme.Modules.pullback f).obj M) W (localPullbackSection f M U W h s) =
      t := by
    simp only [sectionOnOpen, localPullbackSection, Iso.hom_inv_id_apply]
    exact sectionHom_homSection (Over.mk W.toScheme.toSpecΓ) _ t
  rw [ht]
  change IsIso (pullbackSection a q ≫ c)
  have : IsIso q := hs
  have : IsIso (pullbackSection a q) := by unfold pullbackSection; infer_instance
  have : IsIso c := by dsimp [c]; infer_instance
  infer_instance

private theorem frame_of_iso {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M, U))
    (h : IsIso (sectionOnOpen M U s)) : Scheme.Modules.IsFrameOn s U := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  let A := Over.mk U.toScheme.toSpecΓ
  have eq : Scheme.Modules.smulSectionHom U s ≫ e.hom = sectionOnOpen M U s := by
    have hg : homSection A (Scheme.Modules.smulSectionHom U s ≫ e.hom) =
        homSection A (sectionOnOpen M U s) := by
      rw [show homSection A (sectionOnOpen M U s) = _ from
        homSection_sectionHom A ((Scheme.Modules.pullback U.ι).obj M) _]
      change e.hom.app ⊤ ((Scheme.Modules.smulSectionHom U s).app ⊤ (1 : Γ(U, ⊤))) =
        (openSectionsIso (Over.mk X.toSpecΓ) M U).inv s
      rw [Scheme.Modules.smulSectionHom_app_apply, map_one, one_smul]
      rfl
    simpa only [sectionHom_homSection] using congrArg (sectionHom A _) hg
  have : IsIso (Scheme.Modules.smulSectionHom U s) := IsIso.of_isIso_fac_right eq
  intro W hW _
  obtain ⟨V, rfl⟩ : ∃ V : U.toScheme.Opens, U.ι ''ᵁ V = W :=
    ⟨U.ι ⁻¹ᵁ W, by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        exact ⟨⟨y, hW hy⟩, hy, rfl⟩⟩
  let m := Scheme.Modules.smulSectionHom U s
  have hb := bijective_of_isIso (m.app V)
  have fact : ⇑(ConcreteCategory.hom (m.app V)) =
      (M.restrictAppIso U.ι V).inv ∘
        (fun a : Γ(X, U.ι ''ᵁ V) ↦ a • M.presheaf.map (homOfLE hW).op s) ∘
          (U.ι.appIso V).inv := funext (Scheme.Modules.smulSectionHom_app_apply U s V)
  rw [fact, Function.Bijective.of_comp_iff' (bijective_of_isIso _),
    Function.Bijective.of_comp_iff _ (bijective_of_isIso _)] at hb
  exact hb

/-- For a scheme map and a line bundle on its target, every source point maps into an
open with a frame whose pullback is a frame on the full preimage. -/
public theorem pulled_frames {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (hM : IsLineBundle M)
    (x : Y) : ∃ (U : X.Opens) (_ : f x ∈ U) (s : Γ(M, U)),
      Scheme.Modules.IsFrameOn s U ∧ Scheme.Modules.IsFrameOn
        (localPullbackSection f M U (f ⁻¹ᵁ U) (by rfl) s) (f ⁻¹ᵁ U) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM (f x)
  let A := Over.mk U.toScheme.toSpecΓ
  let s := (openSectionsIso (Over.mk X.toSpecΓ) M U).hom (homSection A e.inv)
  have he : sectionOnOpen M U s = e.inv := by
    simp only [s, sectionOnOpen, Iso.hom_inv_id_apply]
    exact sectionHom_homSection A _ e.inv
  have hs : IsIso (sectionOnOpen M U s) := by rw [he]; infer_instance
  exact ⟨U, hx, s, frame_of_iso M U s hs, frame_of_iso _ _ _
    (sectionOnOpen_pullback_iso f M U (f ⁻¹ᵁ U) (by rfl) s hs)⟩

private def metricOfFibre {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules} (H : HermitianLine L)
    (F : PullbackFibre ℂ (complexScheme B) (complexLine L) (complexMap f)) :
    PullbackMetric ℂ (complexScheme B) (complexLine L) (complexMap f) F H.metric where
  metric := {
    line := H.metric.line.pullback (complexMap f).left
    fibreNorm := pullbackNorm F H.metric
    continuous := by
      apply continuous_of_frames
      intro x
      let g := complexMap f
      obtain ⟨U, hx, s, _, hs⟩ := pulled_frames g.left (complexLine L) H.metric.line x
      refine ⟨g.left ⁻¹ᵁ U, hx, _, hs, ?_⟩
      let u : domain (K := ℂ) (g.left ⁻¹ᵁ U) → domain (K := ℂ) U :=
        fun p ↦ ⟨mapPoint ℂ _ g p.val, p.property⟩
      have hu : Continuous u := ((continuous_pointMap g).comp continuous_subtype_val).subtype_mk _
      convert (H.metric.continuous U s).comp hu using 1
      funext p
      change (pullbackNorm F H.metric p.val).norm (evaluateSection _ _ _
        (localPullbackSection g.left (complexLine L) U (g.left ⁻¹ᵁ U) (by rfl) s)
          p.val p.property) = _
      rw [← F.section_normalized U s p.val p.property, pullbackNorm_tmul, norm_one, one_mul]
      rfl }
  normalized := pullbackNorm_tmul F H.metric

/-- Pullback of a local module section to the full preimage of its domain. -/
public abbrev pb {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens) (s : Γ(M, U)) :=
  localPullbackSection f M U (f ⁻¹ᵁ U) (by rfl) s

/-- The section on the preimage obtained from the pullback–pushforward adjunction unit. -/
public abbrev unitSection {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (s : Γ(M, U)) : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction f).unit.app M).app U s

private theorem unit_res {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) {U V : X.Opens}
    (i : V ⟶ U) (s : Γ(M, U)) :
    unitSection f M V (M.presheaf.map i.op s) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map
        (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ h ↦ i.le h)).op (unitSection f M U s) :=
  NatTrans.naturality_apply ((pullbackPushforwardAdjunction f).unit.app M).mapPresheaf i.op s

private theorem unit_mul {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (a : Γ(X, U)) (s : Γ(M, U)) :
    unitSection f M U (a • s) = f.app U a • unitSection f M U s :=
  Scheme.Modules.Hom.app_smul _ a s

/-- If the restriction of `t` is a regular function times the restriction of `s` on a common
subopen, then at each valued point there, the value of `t` is the completed residue of that
function times the value of `s`. -/
public theorem scaled_value {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {M : X.left.Modules} {U V W : X.left.Opens} (i : W ≤ U) (j : W ≤ V)
    (s : Γ(M, U)) (t : Γ(M, V)) (a : Γ(X.left, W))
    (ha : a • M.presheaf.map (homOfLE i).op s = M.presheaf.map (homOfLE j).op t)
    (p : Point K X) (hp : p.schemePoint ∈ W) :
    evaluateSection K X M t p (j hp) =
      completionUnit K X p (X.left.evaluation W p.schemePoint hp a) •
      evaluateSection K X M s p (i hp) := calc
  _ = evaluateSection K X M (M.presheaf.map (homOfLE j).op t) p hp := (eval_res j t p hp).symm
  _ = evaluateSection K X M (a • M.presheaf.map (homOfLE i).op s) p hp :=
    congrArg (fun z ↦ evaluateSection K X M z p hp) ha.symm
  _ = _ := (evaluateSection_smul K X M a _ p hp).trans
    (congrArg (fun z ↦ completionUnit K X p (X.left.evaluation W p.schemePoint hp a) • z)
      (eval_res i s p hp))

private def fibreOfUnit {K : Type} [NormedField K] {X Y : Over (Spec (.of K))}
    (f : Y ⟶ X) (M : X.left.Modules) (hM : IsLineBundle M)
    (hpb : ∀ (U : X.left.Opens) (s : Γ(M, U)), pb f.left M U s = unitSection f.left M U s) :
    PullbackFibre K X M f := by
  let q (p : Point K Y) := mapPoint K Y f p
  let ch (p : Point K Y) := pulled_frames f.left M hM p.schemePoint
  let U (p : Point K Y) := (ch p).choose
  let hp (p : Point K Y) : f.left p.schemePoint ∈ U p := (ch p).choose_spec.choose
  let s (p : Point K Y) := (ch p).choose_spec.choose_spec.choose
  have hs (p : Point K Y) := (ch p).choose_spec.choose_spec.choose_spec
  let e (p : Point K Y) := (coord_frame (q p) (hp p) (s p) (hs p).1).choose
  let d (p : Point K Y) := (coord_frame p (hp p) (pb f.left M (U p) (s p)) (hs p).2).choose
  have he (p : Point K Y) := (coord_frame (q p) (hp p) (s p) (hs p).1).choose_spec
  have hd (p : Point K Y) := (coord_frame p (hp p) (pb f.left M (U p) (s p)) (hs p).2).choose_spec
  refine { embedding := completedMap f, unit_normalized := completedMap_unit f,
           isometry := completedMap_norm f, comparison := fun p ↦ ?_, section_normalized := ?_ }
  · let : Algebra (CompletedResidue K X (q p)) (CompletedResidue K Y p) :=
      (completedMap f p).toAlgebra
    exact (extendedCoord (e p)).trans (d p).symm
  · intro V t p ht
    let : Algebra (CompletedResidue K X (q p)) (CompletedResidue K Y p) :=
      (completedMap f p).toAlgebra
    let W := U p ⊓ V
    have hw : f.left p.schemePoint ∈ W := ⟨hp p, ht⟩
    obtain ⟨a, ha, _⟩ := (hs p).1.existsUnique (W := W) inf_le_left inf_le_left
      (M.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op t)
    have hv := scaled_value (K := K) (W := W) inf_le_left inf_le_right (s p) t a ha (q p) hw
    let i : f.left ⁻¹ᵁ W ≤ f.left ⁻¹ᵁ U p := fun _ h ↦ h.1
    let j : f.left ⁻¹ᵁ W ≤ f.left ⁻¹ᵁ V := fun _ h ↦ h.2
    have ha' : f.left.app W a • ((Scheme.Modules.pullback f.left).obj M).presheaf.map (homOfLE i).op
          (pb f.left M (U p) (s p)) = ((Scheme.Modules.pullback f.left).obj M).presheaf.map
            (homOfLE j).op (pb f.left M V t) := by
      rw [hpb, hpb, ← unit_res f.left M (homOfLE (inf_le_left : W ≤ U p)),
        ← unit_res f.left M (homOfLE (inf_le_right : W ≤ V)), ← unit_mul, ha]
    have hv' := scaled_value (K := K) i j _ _ _ ha' p hw
    apply (d p).injective
    change d p ((d p).symm (extendedCoord (e p) (_ ⊗ₜ _))) = d p _
    rw [LinearEquiv.apply_symm_apply, extendedCoord_tmul, hv, hv', (e p).map_smul, (d p).map_smul]
    have he₀ : e p (evaluateSection K X M (s p) (q p) (hp p)) = 1 := he p
    have hd₀ : d p (evaluateSection K Y _ (pb f.left M (U p) (s p)) p (hp p)) = 1 := hd p
    rw [he₀, hd₀, smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_one]
    change completedMap f p (completionUnit K X (q p) _) = completionUnit K Y p _
    rw [completedMap_unit]
    exact congrArg (completionUnit K Y p)
      (Scheme.evaluation_naturality_apply f.left p.schemePoint hw a)

private abbrev unitAt {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) : Γ((Scheme.Modules.pullback f).obj M, W) :=
  ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE h).op (unitSection f M U s)

private theorem unitAt_comp {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y) (M : X.Modules)
    (U : X.Opens) (V : Y.Opens) (W : Z.Opens) (i : V ≤ f ⁻¹ᵁ U) (j : W ≤ g ⁻¹ᵁ V) (s : Γ(M,U)) :
    ((pullbackComp g f).inv.app M).app W
      (unitAt (g ≫ f) M U W (fun _ hx ↦ i (j hx)) s) =
      unitAt g ((Scheme.Modules.pullback f).obj M) V W j (unitAt f M U V i s) := by
  let E := (pullbackComp g f).inv.app M
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction f).comp (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction (g ≫ f)) (pullbackComp g f).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h
  have h' := congrArg (fun t ↦ Scheme.Modules.Hom.app t U) h
  simp only [Scheme.Modules.Hom.comp_app, Adjunction.comp_unit_app,
    Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Functor.comp_obj] at h'
  erw [Category.comp_id] at h'
  have h0 : E.app ((g ≫ f) ⁻¹ᵁ U) (unitSection (g ≫ f) M U s) =
      unitSection g _ (f ⁻¹ᵁ U) (unitSection f M U s) :=
    congrArg (fun φ : Γ(M,U) ⟶ _ ↦ φ s) h'.symm
  let k : W ≤ (g ≫ f) ⁻¹ᵁ U := fun _ hx ↦ i (j hx)
  let P := (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M)
  refine (NatTrans.naturality_apply E.mapPresheaf (homOfLE k).op _).trans ?_
  refine (congrArg (fun z ↦ P.presheaf.map (homOfLE k).op z) h0).trans ?_
  dsimp only [unitAt]
  erw [unit_res g _ (homOfLE i)]
  rw [← ConcreteCategory.comp_apply, ← P.presheaf.map_comp]
  rfl

private theorem unitAt_congr {X Y : Scheme.{0}} {f g : Y ⟶ X} (h : f = g) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (i : W ≤ f ⁻¹ᵁ U) (j : W ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((pullbackCongr h).hom.app M).app W (unitAt f M U W i s) = unitAt g M U W j s := by
  subst g
  simp [pullbackCongr]

private theorem unitAt_open {X : Scheme.{0}} (M : X.Modules) (U : X.Opens) (s : Γ(M,U)) :
    unitAt U.ι M U ⊤ (by simp) s = (openSectionsIso (Over.mk X.toSpecΓ) M U).inv s := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction U.ι)
    (pullbackPushforwardAdjunction U.ι) M
  have h' := congrArg (fun t ↦ Scheme.Modules.Hom.app t U) h
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app] at h'
  have h0 := congrArg (fun φ : Γ(M,U) ⟶ _ ↦ φ s) h'.symm
  let k : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  refine (congrArg (fun z : Γ((Scheme.Modules.pullback U.ι).obj M, U.ι ⁻¹ᵁ U) ↦
    ((Scheme.Modules.pullback U.ι).obj M).presheaf.map (homOfLE k).op z) h0).trans ?_
  refine (NatTrans.naturality_apply e.hom.mapPresheaf (homOfLE k).op _).symm.trans ?_
  apply congrArg (e.hom.app ⊤)
  let V := U.ι ⁻¹ᵁ U
  let j : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ≤ U.ι ''ᵁ V := U.ι.image_mono k
  let i : U.ι ''ᵁ V ≤ U := U.ι.image_preimage_le U
  change M.presheaf.map (homOfLE j).op (M.presheaf.map (homOfLE i).op s) =
    M.presheaf.map (homOfLE (U.ι_image_le ⊤)).op s
  exact (congrArg (fun g : Γ(M,U) ⟶ Γ(M, U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ↦ g s)
    (M.presheaf.map_comp (homOfLE i).op (homOfLE j).op)).symm

private theorem unitAt_natural {X Y : Scheme.{0}} (f : Y ⟶ X) {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (W : Y.Opens) (i : W ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback f).map φ).app W (unitAt f M U W i s) =
      unitAt f N U W i (φ.app U s) := by
  have h := ((pullbackPushforwardAdjunction f).unit.naturality φ).symm
  have h' := congrArg (fun g ↦ Scheme.Modules.Hom.app g U) h
  have h0 : ((Scheme.Modules.pullback f).map φ).app (f ⁻¹ᵁ U) (unitSection f M U s) =
      unitSection f N U (φ.app U s) := congrArg (fun ψ : Γ(M,U) ⟶ _ ↦ ψ s) h'
  exact (NatTrans.naturality_apply ((Scheme.Modules.pullback f).map φ).mapPresheaf
    (homOfLE i).op _).trans (congrArg (fun z ↦ ((Scheme.Modules.pullback f).obj N).presheaf.map
    (homOfLE i).op z) h0)

private theorem unitAt_one {X Y : Scheme.{0}} (f : Y ⟶ X) (U : X.Opens) (W : Y.Opens)
    (h : W ≤ f ⁻¹ᵁ U) :
    (pullbackStructureModuleIso f).hom.app W (unitAt f (structureModule X) U W h (1 : Γ(X,U))) =
      (1 : Γ(Y,W)) := by
  have : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  have h0 := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h0
  have h1 := congrArg (fun φ : structureModule X ⟶
      (Scheme.Modules.pushforward f).obj (structureModule Y) ↦
    φ.app U (1 : Γ(X,U))) h0
  have hu : (pullbackStructureModuleIso f).hom.app (f ⁻¹ᵁ U)
      (unitSection f (structureModule X) U (1 : Γ(X,U))) =
      (1 : Γ(Y, f ⁻¹ᵁ U)) := h1.trans (map_one (f.app U).hom)
  refine (NatTrans.naturality_apply (pullbackStructureModuleIso f).hom.mapPresheaf
    (homOfLE h).op _).trans ?_
  exact (congrArg (fun z : Γ(Y, f ⁻¹ᵁ U) ↦ Y.presheaf.map (homOfLE h).op z) hu).trans
    ((Y.presheaf.map (homOfLE h).op).hom.map_one)

private theorem global_pull {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (t : structureModule X ⟶ M) : homSection (Over.mk Y.toSpecΓ) (pullbackSection f t) =
      unitAt f M ⊤ ⊤ (by simp) (homSection (Over.mk X.toSpecΓ) t) := by
  have h : (pullbackStructureModuleIso f).inv.app ⊤ (1 : Γ(Y, ⊤)) =
      unitAt f (structureModule X) ⊤ ⊤ (by simp) (1 : Γ(X, ⊤)) := by
    apply (bijective_of_isIso ((pullbackStructureModuleIso f).hom.app ⊤)).1
    rw [unitAt_one]
    exact congrArg (fun φ : structureModule Y ⟶ structureModule Y ↦ φ.app ⊤ (1 : Γ(Y, ⊤)))
      (pullbackStructureModuleIso f).inv_hom_id
  change ((Scheme.Modules.pullback f).map t).app ⊤ ((pullbackStructureModuleIso f).inv.app ⊤
    (1 : Γ(Y, ⊤))) = _
  rw [h, unitAt_natural]
  rfl

private theorem iso_app_cancel {Z : Scheme.{0}} {M N : Z.Modules} (e : M ≅ N)
    (U : Z.Opens) (x : Γ(N,U)) : e.hom.app U (e.inv.app U x) = x :=
  congrArg (fun φ : N ⟶ N ↦ φ.app U x) e.inv_hom_id

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
-- Comparing the two pullback adjunction units unfolds the native open-restriction isomorphisms.
private theorem section_eq_unitAt {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) (W : Y.Opens) (h : W ≤ f ⁻¹ᵁ U) (s : Γ(M,U)) :
    localPullbackSection f M U W h s = unitAt f M U W h s := by
  let A := Over.mk U.toScheme.toSpecΓ
  let B := Over.mk W.toScheme.toSpecΓ
  let a := f.resLE U W h
  let MU := (Scheme.Modules.pullback U.ι).obj M
  let MW := (Scheme.Modules.pullback f).obj M
  let q := sectionOnOpen M U s
  let C := (pullbackComp a U.ι).hom.app M
  let D := (pullbackCongr (Scheme.Hom.resLE_comp_ι f h)).hom.app M
  let E := (pullbackComp W.ι f).inv.app M
  have hq : homSection A q = unitAt U.ι M U ⊤ (by simp) s :=
    (homSection_sectionHom A MU _).trans (unitAt_open M U s).symm
  have h₁ := unitAt_comp U.ι a M U ⊤ ⊤ (by simp) (by simp) s
  have h₂ := unitAt_comp f W.ι M U W ⊤ h (by simp) s
  have hw := unitAt_congr (Scheme.Hom.resLE_comp_ι f h) M U ⊤
    (show ⊤ ≤ (a ≫ U.ι) ⁻¹ᵁ U from fun x _ ↦ (a x).property)
    (show ⊤ ≤ (W.ι ≫ f) ⁻¹ᵁ U from fun x _ ↦ h x.property) s
  let I := openSectionsIso (Over.mk Y.toSpecΓ) MW W
  let T : structureModule W.toScheme ⟶ (Scheme.Modules.pullback W.ι).obj MW :=
    pullbackSection a q ≫ C ≫ D ≫ E
  have form : localPullbackSection f M U W h s =
      I.hom (homSection B (M := (Scheme.Modules.pullback W.ι).obj MW) T) := rfl
  have h₃ : homSection B (M := (Scheme.Modules.pullback a).obj MU) (pullbackSection a q) =
      unitAt a MU ⊤ ⊤ (by simp) (unitAt U.ι M U ⊤ (by simp) s) :=
    (global_pull a q).trans (congrArg (unitAt a MU ⊤ ⊤ (by simp)) hq)
  let x := unitAt (a ≫ U.ι) M U ⊤ (fun y _ ↦ (a y).property) s
  have h₄ : C.app ⊤ (homSection B (M := (Scheme.Modules.pullback a).obj MU)
      (pullbackSection a q)) = x := by
    refine (congrArg (C.app ⊤) (h₃.trans h₁.symm)).trans ?_
    exact iso_app_cancel ((pullbackComp a U.ι).app M) ⊤ x
  have hv : homSection B (M := (Scheme.Modules.pullback W.ι).obj MW) T =
      I.inv (unitAt f M U W h s) :=
    (congrArg (E.app ⊤) ((congrArg (D.app ⊤) h₄).trans hw)).trans
      (h₂.trans (unitAt_open MW W (unitAt f M U W h s)))
  exact form.trans ((congrArg I.hom hv).trans (I.inv_hom_id_apply _))

/-- On the full preimage, the pullback of a local module section agrees with the section
given by the pullback–pushforward adjunction unit. -/
public theorem pb_eq_unit {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (s : Γ(M,U)) : pb f M U s = unitSection f M U s := by
  refine (section_eq_unitAt f M U (f ⁻¹ᵁ U) (by rfl) s).trans ?_
  exact congrArg (fun φ ↦ φ (unitSection f M U s))
    (((Scheme.Modules.pullback f).obj M).presheaf.map_id (Opposite.op (f ⁻¹ᵁ U)))

private def complexFibre {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules} (H : HermitianLine L) :
    PullbackFibre ℂ (complexScheme B) (complexLine L) (complexMap f) :=
  fibreOfUnit (complexMap f) (complexLine L) H.metric.line (pb_eq_unit _ _)

private def modelMetric {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules} (H : HermitianLine L) :
    MetrizedLine ℂ (complexScheme A) (complexLine ((Scheme.Modules.pullback f).obj L)) :=
  transportMetric (complexPullbackLine f L)
    (lineFibreIso ℂ _ _ _ (complexPullbackLine f L))
    (metricOfFibre f H (complexFibre f H)).metric

-- Compare model-section norms via their pullbacks to the scheme-valued complex point.
private abbrev CSpec := Spec (CommRingCat.of ℂ)
private abbrev cBase := Over.mk (𝟙 CSpec)
private def originPoint : ComplexPoints cBase.hom := ⟨𝟙 CSpec, Category.id_comp _⟩
private abbrev originVal := (complexPointDictionary cBase).point originPoint
private abbrev testMap {X : Over CSpec} (p : ComplexPoints X.hom) : cBase ⟶ X :=
  Over.homMk p.hom p.hom_comp
private abbrev modelMap {A : Scheme.{0}} (p : ComplexPoints (complexScheme A).hom) :=
  p.hom ≫ complexProjection A
private abbrev scalarNorm (a : Γ(CSpec, ⊤)) := ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a‖

private theorem image_origin {X : Over CSpec} (p : ComplexPoints X.hom) (D : PointDictionary X) :
    mapPoint ℂ cBase (testMap p) originVal = D.point p := by
  refine (dictionary_mapPoint (testMap p) _ D originPoint).trans (congrArg D.point ?_)
  exact ComplexPoints.ext (Category.id_comp _)

private abbrev originEval := CSpec.evaluation ⊤ originVal.schemePoint trivial

private theorem origin_weight (a : Γ(CSpec, ⊤)) :
    ‖completionUnit ℂ cBase originVal (originEval a)‖ = scalarNorm a := by
  let D := complexPointDictionary cBase
  have hc : ‖completionUnit ℂ cBase originVal (originEval a)‖ =
      originVal.eval ℂ cBase a trivial :=
    @UniformSpace.Completion.norm_coe (Residue ℂ cBase originVal) _ (originEval a)
  refine hc.trans ((congrArg (fun z : ℂ ↦ ‖z‖)
    (D.regular ⊤ a originPoint originPoint.mem_top)).trans ?_)
  let i : CSpec ⟶ CSpec := 𝟙 _
  change ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (i.appLE ⊤ ⊤ _ a)‖ = _
  have hh : i.appLE ⊤ ⊤ (by simp) = i.appTop := Scheme.Hom.appLE_eq_app i
  rw [hh]
  rfl

private theorem norm_unitAt {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} (g : Y ⟶ X)
    {M : X.left.Modules} (N : MetrizedLine K X M) (F : PullbackFibre K X M g)
    (U : X.left.Opens) (W : Y.left.Opens) (h : W ≤ g.left ⁻¹ᵁ U) (s : Γ(M,U))
    (b : Point K Y) (hb : b.schemePoint ∈ W) :
    (pullbackNorm F N b).norm (evaluateSection K Y _ (unitAt g.left M U W h s) b hb) =
      (N.fibreNorm (mapPoint K Y g b)).norm (evaluateSection K X M s _ (h hb)) := by
  change (pullbackNorm F N b).norm (evaluateSection K Y _
    (((Scheme.Modules.pullback g.left).obj M).presheaf.map (homOfLE h).op
      (unitSection g.left M U s)) b hb) = _
  rw [eval_res h (unitSection g.left M U s), ← pb_eq_unit g.left M U s]
  rw [← F.section_normalized U s b (h hb), pullbackNorm_tmul, norm_one, one_mul]

private def sectionNorm {A : Scheme.{0}} {M : A.Modules}
    (N : MetrizedLine ℂ (complexScheme A) (complexLine M))
    (D : PointDictionary (complexScheme A)) (p : ComplexPoints (complexScheme A).hom) (U : A.Opens)
    (s : Γ(M,U)) (h : p.Mem (complexProjection A ⁻¹ᵁ U)) :=
  (N.fibreNorm (D.point p)).norm (evaluateSection _ _ _ (complexSection U s) (D.point p)
    ((ComplexPoints.schemePoint_mem_iff _ _).mpr h))

private theorem evalNorm_point_congr {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {M : X.left.Modules} (N : MetrizedLine K X M) {p q : Point K X} (hpq : p = q)
    {U : X.left.Opens} (s : Γ(M,U)) (hp : p.schemePoint ∈ U) (hq : q.schemePoint ∈ U) :
    (N.fibreNorm p).norm (evaluateSection K X M s p hp) =
      (N.fibreNorm q).norm (evaluateSection K X M s q hq) := by subst q; rfl

private theorem norm_real_ratio {A : Scheme.{0}} {M : A.Modules}
    (N : MetrizedLine ℂ (complexScheme A) (complexLine M)) (D : PointDictionary (complexScheme A))
    (p : ComplexPoints (complexScheme A).hom) (U V : A.Opens) (s : Γ(M,U)) (t : Γ(M,V))
    (hu : p.Mem (complexProjection A ⁻¹ᵁ U)) (hv : p.Mem (complexProjection A ⁻¹ᵁ V))
    (a : Γ(CSpec,⊤))
    (h : unitAt (modelMap p) M U ⊤ hu.ge s = a • unitAt (modelMap p) M V ⊤ hv.ge t) :
    sectionNorm N D p U s hu = scalarNorm a * sectionNorm N D p V t hv := by
  let u := testMap p
  let M' := complexLine M
  let F := fibreOfUnit u M' N.line (pb_eq_unit _ _)
  let n := pullbackNorm F N originVal
  let E := (pullbackComp p.hom (complexProjection A)).inv.app M
  let U' := complexProjection A ⁻¹ᵁ U
  let V' := complexProjection A ⁻¹ᵁ V
  let s' := complexSection U s
  let t' := complexSection V t
  have pull (W : A.Opens) (z : Γ(M,W)) (hw : p.Mem (complexProjection A ⁻¹ᵁ W)) :
      E.app ⊤ (unitAt (modelMap p) M W ⊤ hw.ge z) =
        unitAt p.hom M' (complexProjection A ⁻¹ᵁ W) ⊤ hw.ge (complexSection W z) := by
    have c := unitAt_comp (complexProjection A) p.hom M W (complexProjection A ⁻¹ᵁ W) ⊤
      (by rfl) hw.ge z
    exact c.trans (congrArg (unitAt p.hom M' _ ⊤ hw.ge)
      (section_eq_unitAt (complexProjection A) M W _ (by rfl) z).symm)
  have hh : unitAt p.hom M' U' ⊤ hu.ge s' = a • unitAt p.hom M' V' ⊤ hv.ge t' :=
    (pull U s hu).symm.trans ((congrArg (E.app ⊤) h).trans
      ((E.app_smul a _).trans (congrArg (fun w ↦ a • w) (pull V t hv))))
  have normTest (W : A.Opens) (z : Γ(M,W)) (hw : p.Mem (complexProjection A ⁻¹ᵁ W)) :
      n.norm (evaluateSection ℂ cBase _ (unitAt p.hom M' (complexProjection A ⁻¹ᵁ W) ⊤ hw.ge
        (complexSection W z)) originVal trivial) = sectionNorm N D p W z hw := by
    refine (norm_unitAt u N F _ ⊤ hw.ge (complexSection W z) originVal trivial).trans ?_
    exact evalNorm_point_congr N (image_origin p D) _ _ _
  rw [← normTest U s hu, ← normTest V t hv]
  have hev := evaluateSection_smul ℂ cBase ((Scheme.Modules.pullback p.hom).obj M') a
    (unitAt p.hom M' V' ⊤ hv.ge t') originVal trivial
  change n.norm (evaluateSection ℂ cBase _ (unitAt p.hom M' U' ⊤ hu.ge s') originVal trivial) = _
  rw [hh, hev, n.homogeneous]
  exact congrArg (fun x : ℝ ↦ x * n.norm
      (evaluateSection ℂ cBase _ (unitAt p.hom M' V' ⊤ hv.ge t') originVal trivial))
    (origin_weight a)

-- Global sections of a line over Spec ℂ are detected by the pullback adjunction unit.
private theorem open_eq_top_of_mem {U : CSpec.Opens} {x : CSpec} (hx : x ∈ U) : U = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ (Subsingleton.elim x y) ▸ hx

private theorem global_frame {M : CSpec.Modules} (hM : IsLineBundle M) :
    ∃ s : Γ(M, ⊤), Function.Bijective (fun a : Γ(CSpec,⊤) ↦ a • s) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM (IsLocalRing.closedPoint ℂ)
  obtain rfl := open_eq_top_of_mem hx
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit ⊤ e
  refine ⟨s, ?_⟩
  have hid : M.presheaf.map (homOfLE (le_refl (⊤ : CSpec.Opens))).op s = s :=
    congrArg (fun g : Γ(M,⊤) ⟶ Γ(M,⊤) ↦ g s) (M.presheaf.map_id _)
  simpa only [hid] using hs.bijective (le_refl _) (le_refl _)

private theorem scalar_multiple {M : CSpec.Modules} (hM : IsLineBundle M)
    (v w : Γ(M,⊤)) (hv : v ≠ 0) : ∃ a : Γ(CSpec,⊤), w = a • v := by
  obtain ⟨b, hb⟩ := global_frame hM
  obtain ⟨c, rfl⟩ := hb.2 v
  obtain ⟨d, rfl⟩ := hb.2 w
  let E := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  have hc : E.hom c ≠ 0 := by
    intro h
    apply hv
    have h0 : c = 0 := (bijective_of_isIso E.hom).1 (h.trans (map_zero E.hom.hom).symm)
    exact (congrArg (fun z : Γ(CSpec,⊤) ↦ z • b) h0).trans (zero_smul _ _)
  refine ⟨E.inv (E.hom d / E.hom c), ?_⟩
  change d • b = E.inv (E.hom d / E.hom c) • (c • b)
  rw [smul_smul]
  apply congrArg (fun z : Γ(CSpec,⊤) ↦ z • b)
  apply (bijective_of_isIso E.hom).1
  rw [map_mul E.hom.hom, E.inv_hom_id_apply, div_mul_cancel₀ _ hc]

private theorem exists_nonzero_source {Z : Scheme.{0}} (r : CSpec ⟶ Z) (L : Z.Modules)
    (hl : IsLineBundle ((Scheme.Modules.pullback r).obj L)) :
    ∃ (U : Z.Opens) (h : ⊤ ≤ r ⁻¹ᵁ U) (s : Γ(L,U)), unitAt r L U ⊤ h s ≠ 0 := by
  classical
  by_contra! hall
  let Q := (Scheme.Modules.pullback r).obj L
  let adj := pullbackPushforwardAdjunction r
  have hη : adj.unit.app L = 0 := by
    apply Scheme.Modules.hom_ext
    intro U
    ext s
    change unitSection r L U s = 0
    by_cases h : r ⁻¹ᵁ U = ⊤
    · have hh := hall U h.ge s
      change Q.presheaf.map (homOfLE h.ge).op (unitSection r L U s) = 0 at hh
      have hi : IsIso (homOfLE h.ge : (⊤ : CSpec.Opens) ⟶ r ⁻¹ᵁ U) := by
        exact (show IsIso (eqToHom h.symm) from inferInstance)
      apply (bijective_of_isIso (Q.presheaf.map (homOfLE h.ge).op)).1
      exact hh.trans (map_zero (Q.presheaf.map (homOfLE h.ge).op).hom).symm
    · have hem : r ⁻¹ᵁ U = ⊥ := bot_unique fun y hy ↦ (h (open_eq_top_of_mem hy)).elim
      have hs : Subsingleton Γ(CSpec, r ⁻¹ᵁ U) := hem ▸ inferInstance
      exact (Module.subsingleton Γ(CSpec, r ⁻¹ᵁ U) Γ(Q, r ⁻¹ᵁ U)).elim _ _
  have hid : 𝟙 Q = (0 : Q ⟶ Q) := by
    apply (adj.homEquiv L Q).injective
    simp [Adjunction.homEquiv_unit, hη]
  have hz (v : Γ(Q,⊤)) : v = 0 := congrArg (fun ψ : Q ⟶ Q ↦ ψ.app ⊤ v) hid
  obtain ⟨b, hb⟩ := global_frame hl
  have hone : (1 : Γ(CSpec,⊤)) = 0 := hb.1 ((hz _).trans (hz _).symm)
  have hC := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hone
  simp at hC

private abbrev conjMap : CSpec ⟶ CSpec :=
  Spec.map (CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom)

private theorem real_conj {A : Scheme.{0}} (p : ComplexPoints (complexScheme A).hom) :
    modelMap (conjugatePoint A p) = conjMap ≫ modelMap p := by
  change CategoryTheory.Limits.pullback.lift _ _ _ ≫ CategoryTheory.Limits.pullback.fst _ _ = _
  rw [CategoryTheory.Limits.pullback.lift_fst]

private theorem scalarNorm_conj (a : Γ(CSpec, ⊤)) :
    scalarNorm (conjMap.appTop a) = scalarNorm a := by
  have h := congrArg (fun ψ : Γ(CSpec,⊤) ⟶ CommRingCat.of ℂ ↦ ψ a)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Complex.conjAe.toRingEquiv.toRingHom))
  change ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (conjMap.appTop a)‖ = _
  change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (conjMap.appTop a) =
    starRingEnd ℂ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a) at h
  rw [h, Complex.norm_conj]

private theorem ratio_precompose {A : Scheme.{0}} (r : CSpec ⟶ A) (k : CSpec ⟶ CSpec)
    (M : A.Modules)
    (U V : A.Opens) (s : Γ(M,U)) (t : Γ(M,V)) (hu : ⊤ ≤ r ⁻¹ᵁ U) (hv : ⊤ ≤ r ⁻¹ᵁ V)
    (hku : ⊤ ≤ (k ≫ r) ⁻¹ᵁ U) (hkv : ⊤ ≤ (k ≫ r) ⁻¹ᵁ V) (a : Γ(CSpec,⊤))
    (h : unitAt r M U ⊤ hu s = a • unitAt r M V ⊤ hv t) :
    unitAt (k ≫ r) M U ⊤ hku s = k.appTop a • unitAt (k ≫ r) M V ⊤ hkv t := by
  let E := (pullbackComp k r).inv.app M
  apply (bijective_of_isIso (E.app ⊤)).1
  have h₁ := unitAt_comp r k M U ⊤ ⊤ hu (by simp) s
  have h₂ := unitAt_comp r k M V ⊤ ⊤ hv (by simp) t
  rw [E.app_smul]
  refine h₁.trans ((congrArg (unitAt k _ ⊤ ⊤ (by simp)) h).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z ↦ k.appTop a • z) h₂.symm)
  unfold unitAt
  rw [unit_mul, Scheme.Modules.map_smul]
  congr 1

-- Compare the two routes around the complexification square on an actual reference section.
private abbrev imageP {A B : Scheme.{0}} (f : A ⟶ B) (p : ComplexPoints (complexScheme A).hom) :=
  ComplexPoints.map (complexMap f).left (Over.w _) p

private theorem image_mem {A B : Scheme.{0}} (f : A ⟶ B) (p : ComplexPoints (complexScheme A).hom)
    (U : B.Opens) (hp : p.Mem (complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U))) :
    (imageP f p).Mem (complexProjection B ⁻¹ᵁ U) := by
  change (p.hom ≫ (complexMap f).left ≫ complexProjection B) ⁻¹ᵁ U = ⊤
  rw [complexMap_projection]
  exact hp

private theorem cong_app {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules) :
    ((pullbackCongr h).hom.app M) =
      (eqToIso (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) h)).hom := by
  subst g
  simp [pullbackCongr]

private theorem complex_square {A B : Scheme.{0}} (f : A ⟶ B) (L : B.Modules) (U : B.Opens)
    (t : Γ(L,U))
    (W : (complexScheme A).left.Opens) (j : W ≤ complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U))
    (i : W ≤ (complexMap f).left ⁻¹ᵁ (complexProjection B ⁻¹ᵁ U)) :
    (complexPullbackLine f L).hom.app W
      (unitAt (complexMap f).left (complexLine L) (complexProjection B ⁻¹ᵁ U) W i
        (complexSection U t)) =
    unitAt (complexProjection A) ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U) W j
      (pb f L U t) := by
  let g := (complexMap f).left
  let E := (pullbackComp g (complexProjection B)).app L
  let D := ((pullbackCongr (complexMap_projection f)).hom.app L)
  let F := (pullbackComp (complexProjection A) f).app L
  let b := unitAt (g ≫ complexProjection B) L U W i t
  have h₁ := unitAt_comp (complexProjection B) g L U (complexProjection B ⁻¹ᵁ U) W (by rfl) i t
  have h₂ := unitAt_comp f (complexProjection A) L U (f ⁻¹ᵁ U) W (by rfl) j t
  have hD := unitAt_congr (complexMap_projection f) L U W i j t
  have hsrc := section_eq_unitAt (complexProjection B) L U (complexProjection B ⁻¹ᵁ U) (by rfl) t
  have hdest := section_eq_unitAt f L U (f ⁻¹ᵁ U) (by rfl) t
  have hE : E.hom.app W (unitAt g (complexLine L) _ W i (complexSection U t)) = b :=
    (congrArg (E.hom.app W) ((congrArg (unitAt g (complexLine L) _ W i) hsrc).trans h₁.symm)).trans
      (iso_app_cancel E W b)
  have hval := (congrArg (F.inv.app W) ((congrArg (D.app W) hE).trans hD)).trans
    (h₂.trans (congrArg (unitAt (complexProjection A) _ _ W j) hdest.symm))
  unfold D at hval
  rw [cong_app] at hval
  exact hval

private theorem ref_norm {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules} (H : HermitianLine L)
    (p : ComplexPoints (complexScheme A).hom) (U : B.Opens) (t : Γ(L,U))
    (hp : p.Mem (complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U))) :
    sectionNorm (modelMetric f H) (complexPointDictionary _) p (f ⁻¹ᵁ U) (pb f L U t) hp =
      sectionNorm H.metric H.dictionary (imageP f p) U t (image_mem f p U hp) := by
  let g := complexMap f
  let e := complexPullbackLine f L
  let G := complexFibre f H
  let F := lineFibreIso ℂ _ _ _ e
  let b := (complexPointDictionary _).point p
  let W := complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U)
  let i : W ≤ g.left ⁻¹ᵁ (complexProjection B ⁻¹ᵁ U) := by
    intro y hy
    change (g.left ≫ complexProjection B) y ∈ U
    rw [complexMap_projection]
    exact hy
  let z := unitAt g.left (complexLine L) (complexProjection B ⁻¹ᵁ U) W i (complexSection U t)
  have hw : b.schemePoint ∈ W := (ComplexPoints.schemePoint_mem_iff p W).mpr hp
  have hh : e.hom.app W z = complexSection (f ⁻¹ᵁ U) (pb f L U t) :=
    (complex_square f L U t W (by rfl) i).trans
      (section_eq_unitAt (complexProjection A) _ _ W (by rfl) _).symm
  have hsec : F.map b (evaluateSection _ _ _ z b hw) =
      evaluateSection _ _ _ (complexSection (f ⁻¹ᵁ U) (pb f L U t)) b hw :=
    (F.section_normalized W z b hw).trans (congrArg (fun s ↦ evaluateSection _ _ _ s b hw) hh)
  refine (congrArg ((modelMetric f H).fibreNorm b).norm hsec.symm).trans ?_
  refine (transport_norm e F (metricOfFibre f H G).metric b _).trans ?_
  refine (norm_unitAt g H.metric G _ W i (complexSection U t) b hw).trans ?_
  exact evalNorm_point_congr H.metric (dictionary_mapPoint g _ H.dictionary p) _ _ _

private theorem sectionNorm_congr {A : Scheme.{0}} {M : A.Modules}
    (N : MetrizedLine ℂ (complexScheme A) (complexLine M)) (D : PointDictionary (complexScheme A))
    {p q : ComplexPoints (complexScheme A).hom} (e : p = q) (U : A.Opens) (t : Γ(M,U))
    (hp : p.Mem (complexProjection A ⁻¹ᵁ U)) (hq : q.Mem (complexProjection A ⁻¹ᵁ U)) :
    sectionNorm N D p U t hp = sectionNorm N D q U t hq := by subst q; rfl

private theorem reference_conj {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules} (H : HermitianLine L)
    (p : ComplexPoints (complexScheme A).hom) (U : B.Opens) (t : Γ(L,U))
    (hp : p.Mem (complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U)))
    (hq : (conjugatePoint A p).Mem (complexProjection A ⁻¹ᵁ (f ⁻¹ᵁ U))) :
    sectionNorm (modelMetric f H) (complexPointDictionary _) (conjugatePoint A p) (f ⁻¹ᵁ U)
      (pb f L U t) hq =
      sectionNorm (modelMetric f H) (complexPointDictionary _) p (f ⁻¹ᵁ U) (pb f L U t) hp := by
  let q := imageP f p
  have hq' : (conjugatePoint B q).Mem (complexProjection B ⁻¹ᵁ U) :=
    (map_conjugate f p) ▸ (image_mem f (conjugatePoint A p) U hq)
  refine (ref_norm f H (conjugatePoint A p) U t hq).trans ?_
  refine (sectionNorm_congr H.metric H.dictionary (map_conjugate f p) U t _ hq').trans ?_
  exact (H.conjugation U t q (image_mem f p U hp) hq').trans (ref_norm f H p U t hp).symm

private theorem pullback_conjugation {A B : Scheme.{0}} (f : A ⟶ B) {L : B.Modules}
    (H : HermitianLine L)
    (V : A.Opens) (s : Γ((Scheme.Modules.pullback f).obj L,V))
    (p : ComplexPoints (complexScheme A).hom)
    (hp : p.Mem (complexProjection A ⁻¹ᵁ V))
    (hq : (conjugatePoint A p).Mem (complexProjection A ⁻¹ᵁ V)) :
    sectionNorm (modelMetric f H) (complexPointDictionary _) (conjugatePoint A p) V s hq =
      sectionNorm (modelMetric f H) (complexPointDictionary _) p V s hp := by
  let M := (Scheme.Modules.pullback f).obj L
  let r := modelMap p
  let N := modelMetric f H
  let D := complexPointDictionary (complexScheme A)
  let q := conjugatePoint A p
  have hl : IsLineBundle ((Scheme.Modules.pullback r).obj M) :=
    line_iso ((pullbackComp p.hom (complexProjection A)).app M) (N.line.pullback p.hom)
  let E := (pullbackComp r f).app L
  obtain ⟨U, hu, t, ht⟩ := exists_nonzero_source (r ≫ f) L (line_iso E hl)
  let W := f ⁻¹ᵁ U
  let t' := pb f L U t
  have hup : p.Mem (complexProjection A ⁻¹ᵁ W) := eq_top_iff.mpr hu
  have huq : q.Mem (complexProjection A ⁻¹ᵁ W) := by
    change modelMap q ⁻¹ᵁ W = ⊤
    rw [real_conj]
    change conjMap ⁻¹ᵁ (r ⁻¹ᵁ W) = ⊤
    rw [eq_top_iff.mpr (show ⊤ ≤ r ⁻¹ᵁ W from hu)]
    exact conjMap.preimage_top
  have hw : unitAt r M W ⊤ hu t' ≠ 0 := by
    intro h0
    apply ht
    apply (bijective_of_isIso (E.inv.app ⊤)).1
    refine (unitAt_comp f r L U W ⊤ (by rfl) hu t).trans ?_
    exact ((congrArg (unitAt r M W ⊤ hu)
      (section_eq_unitAt f L U W (by rfl) t).symm).trans h0).trans
      (map_zero (E.inv.app ⊤).hom).symm
  obtain ⟨a, ha⟩ := scalar_multiple hl _ (unitAt r M V ⊤ hp.ge s) hw
  have hqrel : unitAt (modelMap q) M V ⊤ hq.ge s =
      conjMap.appTop a • unitAt (modelMap q) M W ⊤ huq.ge t' := by
    have Hgen (r' : CSpec ⟶ A) (e : r' = conjMap ≫ r) (iv : ⊤ ≤ r' ⁻¹ᵁ V) (iw : ⊤ ≤ r' ⁻¹ᵁ W) :
        unitAt r' M V ⊤ iv s = conjMap.appTop a • unitAt r' M W ⊤ iw t' := by
      subst r'
      exact ratio_precompose r conjMap M V W s t' hp.ge hu iv iw a ha
    exact Hgen _ (real_conj p) _ _
  rw [norm_real_ratio N D q V W s t' hq huq _ hqrel, norm_real_ratio N D p V W s t' hp hup _ ha,
    scalarNorm_conj, reference_conj f H p U t hup huq]

/-- Pull back the full model metric by its native complexified scheme and line maps. -/
public noncomputable def hermitianPullback {Y Z : Scheme.{0}} (f : Y ⟶ Z) {L : Z.Modules}
    (H : HermitianLine L) : HermitianPullback f H where
  hermitian := ⟨complexPointDictionary _, modelMetric f H, pullback_conjugation f H⟩
  fibre := complexFibre f H
  pullback := metricOfFibre f H (complexFibre f H)
  lineFibre := lineFibreIso ℂ _ _ _ (complexPullbackLine f L)
  normalized := transport_norm _ _ _

end WantedExt.AlgebraicGeometry.HermitianModels
