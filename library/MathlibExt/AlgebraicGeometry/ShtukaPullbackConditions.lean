/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Topology.Sheaves.Abelian
import MathlibExt.AlgebraicGeometry.AffineCoefficientModules
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.SchemeModulesBaseChange

/-!
# Frobenius pullback of a right-shtuka modification

Let `p` be prime, let `X` and `S` be schemes over `𝔽_p` with `X` separated, and let `A` be a
rank-`r` right shtuka on `X × S`. Pulling its pole map back along `id_X × Frob_S` gives a
monomorphism whose cokernel is a line bundle on `S` pushed forward along the graph of
`Frob_X ∘ A.pole`.

## References

* [P. Bieker, *Compactification of level maps of moduli spaces of Drinfeld shtukas*
  (Definition 2.2 and Remark 2.3, pp. 3–4)][bieker2022levelmaps] (not read; unverified).
* [V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*
  (§3, p. 50, formula (3.1))][lafforgue2012chtoucasv4] (not read; unverified).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ShtukaPartialFrobenius
open MathlibExt.AlgebraicGeometry.FrobeniusGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.AffineCoefficientModules
open scoped TensorProduct ChangeOfRings

namespace WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius

section

variable {p : ℕ} [Fact p.Prime] {X S : PrimeFieldScheme p}

omit [Fact p.Prime] in
private theorem graph_closed [IsSeparated X.hom] (x : S ⟶ X) : IsClosedImmersion (graph x) := by
  have hsec : IsClosedImmersion (graph x ≫ pullback.snd X.hom S.hom) := by
    rw [graph_snd]
    infer_instance
  exact IsClosedImmersion.of_comp (graph x) (pullback.snd X.hom S.hom)

private theorem graph_square (x : S ⟶ X) :
    (primeFieldFrobenius p S).left ≫ graph x =
      graph (x ≫ primeFieldFrobenius p X) ≫ twist p X S := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, graph_fst, twist_fst, Over.comp_left] using
      congrArg (fun f : S ⟶ X ↦ f.left) (primeFieldFrobenius_naturality p x)
  · simp

private theorem graph_cartesian (x : S ⟶ X) :
    IsPullback (primeFieldFrobenius p S).left (graph (x ≫ primeFieldFrobenius p X))
      (graph x) (twist p X S) := by
  refine IsPullback.of_isLimit' ⟨graph_square x⟩ ?_
  apply PullbackCone.IsLimit.mk _ (fun t ↦ t.snd ≫ pullback.snd X.hom S.hom)
  · intro t
    simpa only [Category.assoc, graph_snd, Category.comp_id, twist_snd] using
      (congrArg (· ≫ pullback.snd X.hom S.hom) t.condition).symm
  · intro t
    apply pullback.hom_ext
    · have hs := congrArg (· ≫ pullback.snd X.hom S.hom) t.condition
      have hf := congrArg (· ≫ pullback.fst X.hom S.hom) t.condition
      simp only [Category.assoc, graph_snd, Category.comp_id, twist_snd] at hs
      simp only [Category.assoc, graph_fst, twist_fst] at hf
      rw [Category.assoc, graph_fst, ← primeFieldFrobenius_naturality, Over.comp_left,
        ← Category.assoc]
      rw [← Category.assoc] at hs
      rw [← hs, hf]
    · simp
  · intro t m h₁ h₂
    simpa only [Category.assoc, graph_snd, Category.comp_id] using
      congrArg (· ≫ pullback.snd X.hom S.hom) h₂

end

-- The affine pushforward is restriction of scalars under the tilde functor.
private noncomputable def pushTilde {R A : CommRingCat.{0}} (i : R ⟶ A) (M : ModuleCat A) :
    (pushforward (Spec.map i)).obj (tilde M) ≅
      tilde ((ModuleCat.restrictScalars i.hom).obj M) := by
  have hc : IsIso (tilde M).fromTildeΓ := by infer_instance
  have hd := isIso_fromTildeΓ_pushforward i (tilde M)
  exact (asIso (Scheme.Modules.fromTildeΓ ((pushforward (Spec.map i)).obj (tilde M)))).symm ≪≫
    (tilde.functor R).mapIso ((gammaPushforwardIso i).app (tilde M) ≪≫
      (ModuleCat.restrictScalars i.hom).mapIso (tilde.isoTop M).symm)

private noncomputable def algebraSquare {R S A B : CommRingCat.{0}}
    (f : R ⟶ S) (i : R ⟶ A) (j : S ⟶ B) (g : A ⟶ B) (sq : IsPushout f i j g) (M : ModuleCat A) :
    (ModuleCat.extendScalars f.hom).obj ((ModuleCat.restrictScalars i.hom).obj M) ≅
      (ModuleCat.restrictScalars j.hom).obj ((ModuleCat.extendScalars g.hom).obj M) := by
  letI aS : Algebra R S := f.hom.toAlgebra
  letI aA : Algebra R A := i.hom.toAlgebra
  letI aB : Algebra R B := (f ≫ j).hom.toAlgebra
  letI aSB : Algebra S B := j.hom.toAlgebra
  letI aAB : Algebra A B := g.hom.toAlgebra
  have tS : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have tA : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  have ht : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp sq
  letI mR : Module R M := Module.compHom M i.hom
  have mRA : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e := (Algebra.IsPushout.cancelBaseChange R S A B M).symm
  let U := (ModuleCat.extendScalars f.hom).obj ((ModuleCat.restrictScalars i.hom).obj M)
  let V := (ModuleCat.restrictScalars j.hom).obj ((ModuleCat.extendScalars g.hom).obj M)
  let ea : U ≃+ V := e.toAddEquiv
  refine @LinearEquiv.toModuleIso S _ U V _ _ U.isModule V.isModule
    { __ := ea, map_smul' := ?_ }
  intro a x
  change e (a • x) = j.hom a • e x
  exact (e.map_smul a (x : S ⊗[R] M)).trans (IsScalarTower.algebraMap_smul B a (e x)).symm

private noncomputable def affineSquare {R S A B : CommRingCat.{0}}
    (f : R ⟶ S) (i : R ⟶ A) (j : S ⟶ B) (g : A ⟶ B) (sq : IsPushout f i j g) (M : ModuleCat A) :
    (Scheme.Modules.pullback (Spec.map f)).obj
        ((pushforward (Spec.map i)).obj (tilde M)) ≅
      (pushforward (Spec.map j)).obj
        ((Scheme.Modules.pullback (Spec.map g)).obj (tilde M)) :=
  (Scheme.Modules.pullback (Spec.map f)).mapIso (pushTilde i M) ≪≫
    (pullbackTildeIso f).app _ ≪≫ (tilde.functor S).mapIso (algebraSquare f i j g sq M) ≪≫
    (pushTilde j _).symm ≪≫ (pushforward (Spec.map j)).mapIso ((pullbackTildeIso g).app M).symm

private theorem bijective_map_of_counit {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) (X Y : D) [IsIso (a.counit.app X)] :
    Function.Bijective (G.map (X := X) (Y := Y)) := by
  let e := (Iso.homCongr (asIso (a.counit.app X)).symm (Iso.refl Y)).trans (a.homEquiv _ _)
  suffices h : ∀ k : X ⟶ Y, e k = G.map k by
    rw [← funext h]
    exact e.bijective
  intro k
  change (a.homEquiv _ _) ((asIso (a.counit.app X)).hom ≫ k ≫ 𝟙 _) = _
  rw [asIso_hom, Category.comp_id, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, a.right_triangle_components, Category.id_comp]

private theorem bijective_gamma {A : CommRingCat.{0}} {M N : (Spec A).Modules}
    [hc : IsIso M.fromTildeΓ] : Function.Bijective (moduleSpecΓFunctor.map (X := M) (Y := N)) :=
  @bijective_map_of_counit _ _ _ _ _ _ tilde.adjunction M N hc

private theorem bijective_res {R A : CommRingCat.{0}} (i : R ⟶ A) (hi : Function.Surjective i)
    (M N : ModuleCat.{0} A) :
    Function.Bijective ((ModuleCat.restrictScalars i.hom).map (X := M) (Y := N)) := by
  refine ⟨(ModuleCat.restrictScalars i.hom).map_injective, ?_⟩
  intro f
  refine ⟨ModuleCat.ofHom (X := M) (Y := N) { __ := f.hom.toAddHom, map_smul' := ?_ }, ?_⟩
  · intro a x
    obtain ⟨r, rfl⟩ := hi a
    exact f.hom.map_smul r x
  · ext x; rfl

private theorem bijective_push {R A : CommRingCat.{0}} (i : R ⟶ A) (hi : Function.Surjective i)
    (M N : (Spec A).Modules) [hM : IsIso M.fromTildeΓ] :
    Function.Bijective ((pushforward (Spec.map i)).map (X := M) (Y := N)) := by
  let G := pushforward (Spec.map i)
  have hG : IsIso (G.obj M).fromTildeΓ := isIso_fromTildeΓ_pushforward i M
  let e := gammaPushforwardIso i
  let I := Iso.homCongr (e.app M) (e.app N)
  have h (k : M ⟶ N) : I (moduleSpecΓFunctor.map (G.map k)) =
      (ModuleCat.restrictScalars i.hom).map (moduleSpecΓFunctor.map k) := by
    change (e.app M).inv ≫ _ ≫ (e.app N).hom = _
    exact (Iso.inv_comp_eq (e.app M)).mpr (e.hom.naturality k)
  have hres := (bijective_res i hi (moduleSpecΓFunctor.obj M) (moduleSpecΓFunctor.obj N)).comp
    (bijective_gamma (M := M) (N := N))
  change Function.Bijective (G.map (X := M) (Y := N))
  apply (Function.Bijective.of_comp_iff' (bijective_gamma (M := G.obj M) (N := G.obj N)) _).mp
  apply (Function.Bijective.of_comp_iff' I.bijective _).mp
  change Function.Bijective (fun k : M ⟶ N ↦ I (moduleSpecΓFunctor.map (G.map k)))
  rw [funext h]
  exact hres

private theorem counitIso {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) (Y : D)
    (ht : Function.Surjective (G.map (X := Y) (Y := F.obj (G.obj Y))))
    (hy : Function.Injective (G.map (X := Y) (Y := Y))) : IsIso (a.counit.app Y) := by
  obtain ⟨s, hs⟩ := ht (a.unit.app _)
  have hr : s ≫ a.counit.app Y = 𝟙 _ := by
    apply hy
    rw [G.map_comp, hs, a.right_triangle_components, G.map_id]
  refine ⟨s, ?_, hr⟩
  rw [← a.counit_naturality s, hs, a.left_triangle_components]
  rfl

private theorem counit_closed_affine {R A : CommRingCat.{0}} (i : R ⟶ A)
    (hi : Function.Surjective i)
    (M : (Spec A).Modules) [IsIso M.fromTildeΓ] :
    IsIso ((pullbackPushforwardAdjunction (Spec.map i)).counit.app M) :=
  counitIso _ M (bijective_push i hi M _).2 (bijective_push i hi M M).1

-- The counits detect invertibility on the essential image of the closed immersion. This
-- identifies the canonical mate, not just an abstract isomorphism of its source and target.
private theorem mateIso {X T X' T' : Scheme.{0}}
    {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {a : X' ⟶ X}
    (w : a ≫ π = π' ≫ ψ) (M : X.Modules)
    (h₁ : IsIso ((pullbackPushforwardAdjunction π).counit.app M))
    (h₂ : IsIso ((pullbackPushforwardAdjunction π').counit.app
      ((Scheme.Modules.pullback a).obj M)))
    (e : (Scheme.Modules.pullback ψ).obj ((pushforward π).obj M) ≅
      (pushforward π').obj ((Scheme.Modules.pullback a).obj M)) :
    IsIso (baseChangeHom w M) := by
  let F := Scheme.Modules.pullback π'
  let G := pushforward π'
  let adj := pullbackPushforwardAdjunction π'
  let N := (Scheme.Modules.pullback a).obj M
  let b := baseChangeHom w M
  have hpb : IsIso (F.map b) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (adj.counit.app N) h₂ ?_
    rw [baseChangeHom_counit]
    have htop : IsIso ((pullbackTwoSquare w).app
        ((pushforward π).obj M)) := by unfold pullbackTwoSquare; infer_instance
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ htop ((Scheme.Modules.pullback a).map_isIso _)
  have hu : IsIso (adj.unit.app (G.obj N)) := by
    have hc := G.map_isIso (adj.counit.app N)
    exact isIso_of_comp_hom_eq_id _ (adj.right_triangle_components N)
  have hus : IsIso (adj.unit.app ((Scheme.Modules.pullback ψ).obj ((pushforward π).obj M))) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((F ⋙ G).map e.hom) ((F ⋙ G).map_isIso _) ?_
    change IsIso (adj.unit.app _ ≫ (Scheme.Modules.pullback π' ⋙ pushforward π').map e.hom)
    rw [← adj.unit.naturality e.hom]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ e.isIso_hom hu
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ b (adj.unit.app (G.obj N)) hu ?_
  rw [← adj.unit_naturality b]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hus (G.map_isIso (F.map b))

private theorem affine_closed_bc {R S A B : CommRingCat.{0}}
    (f : R ⟶ S) (i : R ⟶ A) (j : S ⟶ B) (g : A ⟶ B) (sq : IsPushout f i j g)
    (hi : Function.Surjective i) (hj : Function.Surjective j) (M : ModuleCat A) :
    IsIso (baseChangeHom (show Spec.map g ≫ Spec.map i = Spec.map j ≫ Spec.map f by
      rw [← Spec.map_comp, ← Spec.map_comp, sq.w]) (tilde M)) := by
  have hqc : IsIso ((Scheme.Modules.pullback (Spec.map g)).obj (tilde M)).fromTildeΓ :=
    isIso_fromTildeΓ_iff.mpr ⟨_, ⟨((pullbackTildeIso g).app M).symm⟩⟩
  exact mateIso _ _ (counit_closed_affine i hi _) (counit_closed_affine j hj _)
    (affineSquare f i j g sq M)

private theorem openUnit {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    (V : Y.Opens) (hV : V ≤ j.opensRange) :
    IsIso (((pullbackPushforwardAdjunction j).unit.app M).app V) := by
  have h : (restrictAdjunction j).unit.app M ≫
      (pushforward j).map ((restrictFunctorIsoPullback j).hom.app M) =
        (pullbackPushforwardAdjunction j).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  have heq : j ''ᵁ (j ⁻¹ᵁ V) = V :=
    j.image_preimage_eq_opensRange_inf V |>.trans (inf_eq_right.mpr hV)
  rw [← h, Scheme.Modules.Hom.comp_app, restrictAdjunction_unit_app_app, pushforward_map_app]
  have ih : IsIso (homOfLE (j.image_preimage_le V)) := (eqToIso heq).isIso_hom
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
  · exact M.presheaf.map_isIso _
  · exact Hom.isIso_iff_isIso_app.mp ((restrictFunctorIsoPullback j).app M).isIso_hom _

-- For a restriction square, evaluate the units on opens contained in the two images.
private theorem openBC {X T X' T' : Scheme.{0}} {π : X ⟶ T} {ψ : T' ⟶ T}
    {π' : X' ⟶ T'} {a : X' ⟶ X} [IsOpenImmersion a] [IsOpenImmersion ψ]
    (w : a ≫ π = π' ≫ ψ) (hr : π ⁻¹ᵁ ψ.opensRange ≤ a.opensRange) (M : X.Modules) :
    IsIso (baseChangeHom w M) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro V
  let W := ψ ''ᵁ V
  have he : ψ ⁻¹ᵁ W = V := ψ.preimage_image_eq _
  have hp : W ≤ ψ.opensRange := ψ.image_le_opensRange V
  have ha : π ⁻¹ᵁ W ≤ a.opensRange := le_trans (π.preimage_mono hp) hr
  have hL := openUnit ψ ((pushforward π).obj M) W hp
  have hR := openUnit a M (π ⁻¹ᵁ W) ha
  have hT := unit_app_app_comp_baseChangeHom_app π ψ π' a w M W
  have hcomp : IsIso ((((pullbackPushforwardAdjunction ψ).unit.app
      ((pushforward π).obj M)).app W) ≫ (baseChangeHom w M).app (ψ ⁻¹ᵁ W)) := by
    rw [hT, eqToHom_op]
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ hR ?_
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ (eqToIso (by
      change Opposite.op ((a ≫ π) ⁻¹ᵁ W) = Opposite.op ((π' ≫ ψ) ⁻¹ᵁ W)
      rw [w])).isIso_hom
  rw [← he]
  exact IsIso.of_isIso_comp_left (((pullbackPushforwardAdjunction ψ).unit.app
    ((pushforward π).obj M)).app W) _

private theorem iso_of_local {T : Scheme.{0}} {M N : T.Modules} (f : M ⟶ N)
    (h : ∀ t : T, ∃ (U : Scheme.{0}) (j : U ⟶ T) (_ : IsOpenImmersion j) (u : U),
      j u = t ∧ IsIso ((Scheme.Modules.pullback j).map f)) : IsIso f := by
  let K : TopCat.Sheaf Ab T := ⟨M.presheaf, M.isSheaf⟩
  let H : TopCat.Sheaf Ab T := ⟨N.presheaf, N.isSheaf⟩
  let g : K ⟶ H := ⟨f.mapPresheaf⟩
  have hg : IsIso g := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso g).mpr
    intro t
    obtain ⟨U, j, hj, u, rfl, hfu⟩ := h t
    have hr := (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) f).mpr hfu
    apply (NatIso.isIso_map_iff (restrictStalkNatIso j u) f).mp
    exact (toPresheaf U ⋙ TopCat.Presheaf.stalkFunctor Ab u).map_isIso ((restrictFunctor j).map f)
  have hforget := (TopCat.Sheaf.forget Ab T).map_isIso g
  exact @isIso_of_reflects_iso _ _ _ _ _ _ f (toPresheaf T) hforget inferInstance

private theorem bc_horiz {X T X' T' X'' T'' : Scheme.{0}}
    {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {a : X' ⟶ X} {ψ' : T'' ⟶ T'}
    {π'' : X'' ⟶ T''} {a' : X'' ⟶ X'}
    {w : a ≫ π = π' ≫ ψ} (w' : a' ≫ π' = π'' ≫ ψ') {M : X.Modules}
    (h : IsIso (baseChangeHom w' ((Scheme.Modules.pullback a).obj M))) :
    IsIso (baseChangeHom (comp_eq_of_horizontal w w') M) ↔
      IsIso ((Scheme.Modules.pullback ψ').map (baseChangeHom w M)) := by
  rw [baseChangeHom_comp_horizontal w w' M]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

private theorem bc_congr {X T X' T' : Scheme.{0}} {π : X ⟶ T} {π' : X' ⟶ T'}
    {ψ₁ ψ₂ : T' ⟶ T} {a₁ a₂ : X' ⟶ X} (w₁ : a₁ ≫ π = π' ≫ ψ₁)
    (w₂ : a₂ ≫ π = π' ≫ ψ₂) (ha : a₁ = a₂) (hψ : ψ₁ = ψ₂) {M : X.Modules} :
    IsIso (baseChangeHom w₁ M) ↔ IsIso (baseChangeHom w₂ M) := by
  subst ha; subst hψ; rfl

private theorem bc_iso_obj {X T X' T' : Scheme.{0}} {π : X ⟶ T} {π' : X' ⟶ T'}
    {ψ : T' ⟶ T} {a : X' ⟶ X} {w : a ≫ π = π' ≫ ψ} {M N : X.Modules} (e : M ≅ N) :
    IsIso (baseChangeHom w M) ↔ IsIso (baseChangeHom w N) := by
  let h := (baseChangeNatTrans w).naturality e.hom
  apply Arrow.isIso_iff_isIso_of_isIso (Arrow.isoMk
    ((pushforward π ⋙ Scheme.Modules.pullback ψ).mapIso e)
    ((Scheme.Modules.pullback a ⋙ pushforward π').mapIso e) h).hom

-- Compare the two ways of pasting the affine square and the open restriction squares.
private theorem bc_on_chart {X T X' T' : Scheme.{0}}
    {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {a : X' ⟶ X}
    (H : IsPullback a π' π ψ) [IsClosedImmersion π] [IsClosedImmersion π']
    (M : X.Modules) {U : T.Opens} {V : T'.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hle : V ≤ ψ ⁻¹ᵁ U)
    (triv : Nonempty ((Scheme.Modules.pullback (hU.preimage π).fromSpec).obj M ≅
      structureModule (Spec Γ(X, π ⁻¹ᵁ U)))) :
    IsIso ((Scheme.Modules.pullback hV.fromSpec).map (baseChangeHom H.w M)) := by
  let hA := hU.preimage π
  let hB := hV.preimage π'
  have hle' : π' ⁻¹ᵁ V ≤ a ⁻¹ᵁ (π ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, H.w]
    exact π'.preimage_mono hle
  have hinter : π' ⁻¹ᵁ V = a ⁻¹ᵁ (π ⁻¹ᵁ U) ⊓ π' ⁻¹ᵁ V := (inf_eq_right.mpr hle').symm
  let f := ψ.appLE U V hle
  let i := π.appLE U _ le_rfl
  let j := π'.appLE V _ le_rfl
  let g := a.appLE _ _ hle'
  have sq : IsPushout f i j g := ((isIso_pushoutSection_iff H hle le_rfl hinter).mp
    (isIso_pushoutSection_of_isAffineOpen H hle le_rfl hinter hU hV hA)).flip
  have hi : Function.Surjective i := by
    simpa only [i, Scheme.Hom.appLE_eq_app] using π.app_surjective U hU
  have hj : Function.Surjective j := by
    simpa only [j, Scheme.Hom.appLE_eq_app] using π'.app_surjective V hV
  have wi : hA.fromSpec ≫ π = Spec.map i ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec π hU hA le_rfl).symm
  have wj : hB.fromSpec ≫ π' = Spec.map j ≫ hV.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec π' hV hB le_rfl).symm
  have ht : Spec.map g ≫ Spec.map i = Spec.map j ≫ Spec.map f := by
    rw [← Spec.map_comp, ← Spec.map_comp, sq.w]
  have hr := openBC wi (by simp) M
  have hl := openBC wj (by simp) ((Scheme.Modules.pullback a).obj M)
  let L := (Scheme.Modules.pullback hA.fromSpec).obj M
  have hlocal : IsIso (baseChangeHom ht L) :=
    (bc_iso_obj (w := ht) (triv.some ≪≫ tildeSelf.symm)).mpr
      (affine_closed_bc f i j g sq hi hj _)
  apply (bc_horiz (w := H.w) wj hl).mp
  apply (bc_congr _ (comp_eq_of_horizontal wi ht) ?_ ?_).mpr
  · exact (bc_horiz (w := wi) ht hlocal).mpr ((Scheme.Modules.pullback (Spec.map f)).map_isIso _)
  · exact (IsAffineOpen.SpecMap_appLE_fromSpec a hA hB hle').symm
  · exact (IsAffineOpen.SpecMap_appLE_fromSpec ψ hU hV hle).symm

private theorem pull_triv_on {X T : Scheme.{0}} {M : X.Modules} (f : T ⟶ X) {U : X.Opens}
    (e : Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ structureModule U))
    (hr : Set.range f ⊆ U) : Nonempty ((Scheme.Modules.pullback f).obj M ≅ structureModule T) := by
  let g := IsOpenImmersion.lift U.ι f (by rwa [U.range_ι])
  exact ⟨(pullbackCongr (IsOpenImmersion.lift_fac U.ι f _).symm).app _ ≪≫
    (pullbackComp g U.ι).symm.app _ ≪≫ (Scheme.Modules.pullback g).mapIso e.some ≪≫
      pullbackStructureModuleIso g⟩

private theorem graph_bc {p : ℕ} [Fact p.Prime] {X S : PrimeFieldScheme p}
    [IsSeparated X.hom] (x : S ⟶ X) (L : S.left.Modules) (hL : IsLineBundle L) :
    IsIso (baseChangeHom (graph_square x) L) := by
  let pr := pullback.snd X.hom S.hom
  have hc := graph_closed x
  have hc' := graph_closed (x ≫ primeFieldFrobenius p X)
  apply iso_of_local
  intro t
  obtain ⟨W, hW, ew⟩ := hL (pr (twist p X S t))
  obtain ⟨_, ⟨U, hU, rfl⟩, hu, hUW⟩ := (product p X S).isBasis_affineOpens.exists_subset_of_mem_open
    (show twist p X S t ∈ pr ⁻¹ᵁ W from hW) (pr ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V, hV, rfl⟩, hv, hVU⟩ := (product p X S).isBasis_affineOpens.exists_subset_of_mem_open
    (show t ∈ twist p X S ⁻¹ᵁ U from hu) (twist p X S ⁻¹ᵁ U).isOpen
  have hVa : IsAffineOpen V := hV
  have hUa : IsAffineOpen U := hU
  have hvt : t ∈ Set.range hVa.fromSpec := by
    change t ∈ hVa.fromSpec.opensRange
    rwa [hVa.opensRange_fromSpec]
  obtain ⟨v, rfl⟩ := hvt
  refine ⟨_, hVa.fromSpec, inferInstance, v, rfl, bc_on_chart (graph_cartesian x) L hUa hVa hVU ?_⟩
  apply pull_triv_on _ ew
  change ((hU.preimage (graph x)).fromSpec.opensRange : Set S.left) ⊆ _
  rw [IsAffineOpen.opensRange_fromSpec]
  intro s hs
  have ht := hUW hs
  change pr (graph x s) ∈ W at ht
  rw [← Scheme.Hom.comp_apply, show graph x ≫ pr = 𝟙 _ from graph_snd x] at ht
  exact ht

private theorem tilde_mono {A : CommRingCat.{0}} {M N : ModuleCat.{0} A}
    (g : M ⟶ N) (hg : Function.Injective g) : Mono (tilde.map g) := by
  apply (Scheme.Modules.toPresheaf _).mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  rw [AddCommGrpCat.mono_iff_injective]
  intro a b h
  apply Subtype.ext
  funext x
  refine IsLocalizedModule.map_injective x.val.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap x.val.asIdeal.primeCompl M)
    (LocalizedModule.mkLinearMap x.val.asIdeal.primeCompl N) g.hom hg ?_
  exact congrArg (fun v => v.val x) h

private theorem affine_pullback_mono {A C : CommRingCat.{0}} (f : A ⟶ C)
    {M N : ModuleCat.{0} A} (g : M ⟶ N)
    (h : Function.Injective ((ModuleCat.extendScalars f.hom).map g)) :
    Mono ((Scheme.Modules.pullback (Spec.map f)).map (tilde.map g)) := by
  let e := pullbackTildeIso f
  have hm : Mono ((ModuleCat.extendScalars f.hom ⋙ tilde.functor C).map g) :=
    tilde_mono _ h
  change Mono ((tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map f)).map g)
  have eqn : (tilde.functor A ⋙ Scheme.Modules.pullback (Spec.map f)).map g =
      (e.app M).hom ≫ (ModuleCat.extendScalars f.hom ⋙ tilde.functor C).map g ≫ (e.app N).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.naturality g
  rw [eqn]
  infer_instance

private theorem mono_nat {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (e : F ≅ G)
    {M N : C} (j : M ⟶ N) (h : Mono (F.map j)) : Mono (G.map j) :=
  (MorphismProperty.monomorphisms D).arrow_mk_iso_iff (Arrow.isoOfNatIso e (Arrow.mk j)) |>.mp h

private theorem mono_of_local {T : Scheme.{0}} {M N : T.Modules} (f : M ⟶ N)
    (h : ∀ t : T, ∃ (U : Scheme.{0}) (j : U ⟶ T) (_ : IsOpenImmersion j) (u : U),
      j u = t ∧ Mono ((Scheme.Modules.pullback j).map f)) : Mono f := by
  let K : TopCat.Sheaf Ab T := ⟨M.presheaf, M.isSheaf⟩
  let H : TopCat.Sheaf Ab T := ⟨N.presheaf, N.isSheaf⟩
  let g : K ⟶ H := ⟨f.mapPresheaf⟩
  have hg : Mono g := by
    apply (TopCat.Presheaf.mono_iff_stalk_mono g).mpr
    intro t
    obtain ⟨U, j, hj, u, rfl, hfu⟩ := h t
    have hr := mono_nat (restrictFunctorIsoPullback j).symm f hfu
    apply mono_nat (restrictStalkNatIso j u) f
    have h₁ := preserves_mono_of_preservesLimit (toPresheaf U) ((restrictFunctor j).map f)
    let α := (restrictFunctor j).map f
    let U₁ : TopCat.Sheaf Ab U := ⟨_, ((restrictFunctor j).obj M).isSheaf⟩
    let U₂ : TopCat.Sheaf Ab U := ⟨_, ((restrictFunctor j).obj N).isSheaf⟩
    let a : U₁ ⟶ U₂ := ⟨α.mapPresheaf⟩
    have ha : Mono a := (TopCat.Sheaf.forget Ab U).mono_of_mono_map h₁
    exact TopCat.Presheaf.stalk_mono_of_mono a u
  exact (toPresheaf T).mono_of_mono_map
    (preserves_mono_of_preservesLimit (TopCat.Sheaf.forget Ab T) g)

private theorem mono_open {X T : Scheme.{0}} (u : X ⟶ T) [IsOpenImmersion u] {M N : T.Modules}
    (f : M ⟶ N) [Mono f] : Mono ((Scheme.Modules.pullback u).map f) := by
  apply mono_nat (restrictFunctorIsoPullback u) f
  apply (toPresheaf X).mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro V
  exact (NatTrans.mono_iff_mono_app _).mp (preserves_mono_of_preservesLimit (toPresheaf T) f)
    (.op (u ''ᵁ V.unop))

-- After forgetting scalars to the base, a flat quotient preserves injectivity under tensoring.
private theorem flat_square_mono {R S A B : CommRingCat.{0}}
    (f : R ⟶ S) (i : R ⟶ A) (j : S ⟶ B) (g : A ⟶ B) (sq : IsPushout f i j g)
    {M N : ModuleCat.{0} A} (k : M ⟶ N) [Mono k]
    (P : ModuleCat.{0} A) (l : N ⟶ P) (hl : Function.Surjective l) (hkl : Function.Exact k l)
    (hP : Module.Flat R ((ModuleCat.restrictScalars i.hom).obj P)) :
    Mono ((Scheme.Modules.pullback (Spec.map g)).map (tilde.map k)) := by
  let I := ModuleCat.restrictScalars i.hom
  let J := ModuleCat.restrictScalars j.hom
  let E := ModuleCat.extendScalars f.hom
  let E' := ModuleCat.extendScalars g.hom
  have hk : Function.Injective k := (ModuleCat.mono_iff_injective _).mp inferInstance
  have hE : Function.Injective (E.map (I.map k)) := by
    let aS : Algebra R S := f.hom.toAlgebra
    have hlin := LinearMap.lTensor_injective_of_exact_of_flat (I.map l).hom hl (I.map k).hom hk hkl
      ((ModuleCat.restrictScalars f.hom).obj (ModuleCat.of S S))
    exact hlin
  have hn : E.map (I.map k) ≫ (algebraSquare f i j g sq N).hom =
      (algebraSquare f i j g sq M).hom ≫ J.map (E'.map k) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rfl
  apply affine_pullback_mono g k
  change Function.Injective (J.map (E'.map k))
  have hm : Function.Injective ((J.map (E'.map k)) ∘ (algebraSquare f i j g sq M).hom) := by
    change Function.Injective ((algebraSquare f i j g sq M).hom ≫ J.map (E'.map k))
    rw [← hn]
    exact (ConcreteCategory.bijective_of_isIso (algebraSquare f i j g sq N).hom).1.comp hE
  exact (Function.Injective.of_comp_iff' _ (ConcreteCategory.bijective_of_isIso _)).mp hm

private theorem mono_affine_modification {R S A B D : CommRingCat.{0}}
    (f : R ⟶ S) (i : R ⟶ A) (j : S ⟶ B) (g : A ⟶ B) (sq : IsPushout f i j g)
    (o : A ⟶ D) (ho : (i ≫ o).hom.Flat) {E E' : (Spec A).Modules} (z : E ⟶ E') [Mono z]
    (hE : (tilde.functor A).essImage E) (hE' : (tilde.functor A).essImage E')
    (c : cokernel z ≅ (pushforward (Spec.map o)).obj (structureModule (Spec D))) :
    Mono ((Scheme.Modules.pullback (Spec.map g)).map z) := by
  obtain ⟨M, ⟨m⟩⟩ := hE
  obtain ⟨N, ⟨n⟩⟩ := hE'
  let T := tilde.functor A
  let k := T.preimage (m.hom ≫ z ≫ n.inv)
  have hk : T.map k = m.hom ≫ z ≫ n.inv := T.map_preimage _
  have hk' : T.map k ≫ n.hom = m.hom ≫ z := by rw [hk]; simp
  have hmk : Mono k := T.mono_of_mono_map (by rw [hk]; infer_instance)
  let Ck := ModuleCat.of A (N ⧸ k.hom.range)
  let P := (ModuleCat.restrictScalars o.hom).obj (ModuleCat.of D D)
  let e : Ck ≅ P := (ModuleCat.cokernelIsoRangeQuotient k).symm ≪≫ T.preimageIso
    (PreservesCokernel.iso T k ≪≫ cokernel.mapIso _ _ m n hk' ≪≫ c ≪≫
      (pushforward (Spec.map o)).mapIso tildeSelf.symm ≪≫ pushTilde o _)
  have hFlat : Module.Flat R ((ModuleCat.restrictScalars i.hom).obj Ck) := by
    let W := (ModuleCat.restrictScalars (o.hom.comp i.hom)).obj (ModuleCat.of D D)
    have hf : Module.Flat R W := ho
    let e' : (ModuleCat.restrictScalars i.hom).obj Ck ≅ W :=
      (ModuleCat.restrictScalars i.hom).mapIso e ≪≫
        ((ModuleCat.restrictScalarsComp i.hom o.hom).app _).symm
    exact Module.Flat.of_linearEquiv e'.toLinearEquiv
  let l : N ⟶ Ck := ModuleCat.ofHom k.hom.range.mkQ
  have hex : Function.Exact k l := by
    intro x
    exact Submodule.Quotient.mk_eq_zero _
  have hm := flat_square_mono f i j g sq k Ck l k.hom.range.mkQ_surjective hex hFlat
  let ar : Arrow.mk (T.map k) ≅ Arrow.mk z := Arrow.isoMk m n hk'.symm
  exact ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff
    ((Scheme.Modules.pullback (Spec.map g)).mapArrow.mapIso ar)).mp hm

private noncomputable def pullTrivial {X T : Scheme.{0}} (f : T ⟶ X) (r : ℕ) :
    (Scheme.Modules.pullback f).obj (trivialBundle X r) ≅
      trivialBundle T r :=
  (asIso (sigmaComparison (Scheme.Modules.pullback f) (fun _ : Fin r ↦ structureModule X))).symm ≪≫
    Sigma.mapIso (fun _ ↦ pullbackStructureModuleIso f)

private theorem tildeImage_of_trivialization {X : Scheme.{0}} {R : CommRingCat.{0}}
    (f : Spec R ⟶ X) {M : X.Modules} {U : X.Opens} {r : ℕ}
    (e : (Scheme.Modules.pullback U.ι).obj M ≅ trivialBundle U r)
    (hr : Set.range f ⊆ U) : (tilde.functor R).essImage ((Scheme.Modules.pullback f).obj M) := by
  let g := IsOpenImmersion.lift U.ι f (by rwa [U.range_ι])
  let F := tilde.functor R
  refine ⟨∐ fun _ : Fin r ↦ ModuleCat.of R R, ⟨?_⟩⟩
  exact (asIso (sigmaComparison F (fun _ : Fin r ↦ ModuleCat.of R R))).symm ≪≫
    Sigma.mapIso (fun _ ↦ tildeSelf) ≪≫ (pullTrivial g r).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e.symm ≪≫ (pullbackComp g U.ι).app _ ≪≫
    (pullbackCongr (IsOpenImmersion.lift_fac U.ι f _)).app _

private theorem twist_cartesian {p : ℕ} [Fact p.Prime] (X S : PrimeFieldScheme p) :
    IsPullback (twist p X S) (pullback.snd X.hom S.hom) (pullback.snd X.hom S.hom)
      (primeFieldFrobenius p S).left := by
  refine IsPullback.of_isLimit' ⟨twist_snd p X S⟩ ?_
  refine PullbackCone.IsLimit.mk _
    (fun t ↦ pullback.lift (t.fst ≫ pullback.fst X.hom S.hom) t.snd ?_)
    ?_ ?_ ?_
  · rw [Category.assoc, pullback.condition, ← Category.assoc, t.condition, Category.assoc, Over.w]
  · intro t
    apply pullback.hom_ext
    · simp
    · simp [t.condition]
  · intro t; exact pullback.lift_snd ..
  · intro t m h₁ h₂
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← h₁, Category.assoc, twist_fst]
    · rwa [pullback.lift_snd]

-- Choose a common affine chart for both bundles and a trivialization of the line on the base.
-- The restriction of the graph to this chart is an open subscheme of the base chart.
private theorem graph_mono {p : ℕ} [Fact p.Prime] {X S : PrimeFieldScheme p} [IsSeparated X.hom]
    {r : ℕ} (A : Shtuka p X S r) : Mono ((Scheme.Modules.pullback (twist p X S)).map A.j) := by
  let pr := pullback.snd X.hom S.hom
  let τ := twist p X S
  let F := (primeFieldFrobenius p S).left
  have hsq := twist_cartesian X S
  have hF : IsAffineHom F := ⟨fun V hV ↦ by
    change IsAffineOpen ((primeFieldFrobenius p S).left ⁻¹ᵁ V)
    rwa [primeFieldFrobenius_left,
      absoluteFrobenius_preimage S.left p (isInCharacteristic_of_over S) V]⟩
  have hτ : IsAffineHom τ := MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip hF
  have hc := graph_closed A.pole
  obtain ⟨L, hL, ⟨e⟩⟩ := A.cokernel_j
  apply mono_of_local
  intro t
  obtain ⟨W, hw, ew⟩ := hL (pr (τ t))
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hv, hVW⟩ :=
    S.left.isBasis_affineOpens.exists_subset_of_mem_open hw W.isOpen
  have hV : IsAffineOpen V := hV₀
  obtain ⟨W₁, hw₁, ⟨e₁⟩⟩ := A.bundle_E (τ t)
  obtain ⟨W₂, hw₂, ⟨e₂⟩⟩ := A.bundle_E' (τ t)
  have hmem : τ t ∈ W₁ ⊓ W₂ ⊓ (pr ⁻¹ᵁ V) := ⟨⟨hw₁, hw₂⟩, hv⟩
  obtain ⟨_, ⟨U, hU₀, rfl⟩, hu, hle⟩ :=
    (product p X S).isBasis_affineOpens.exists_subset_of_mem_open
    hmem (W₁ ⊓ W₂ ⊓ (pr ⁻¹ᵁ V)).isOpen
  have hU : IsAffineOpen U := hU₀
  have hUV : U ≤ pr ⁻¹ᵁ V := fun _ h ↦ (hle h).2
  have hpre : F ⁻¹ᵁ V = V := by
    simpa only [F, primeFieldFrobenius_left] using
      absoluteFrobenius_preimage S.left p (isInCharacteristic_of_over S) V
  have htr : τ ⁻¹ᵁ (pr ⁻¹ᵁ V) = pr ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hsq.w, Scheme.Hom.comp_preimage, hpre]
  let U' := τ ⁻¹ᵁ U
  have hU' : IsAffineOpen U' := hU.preimage τ
  have hUV' : U' ≤ pr ⁻¹ᵁ V := (τ.preimage_mono hUV).trans htr.le
  have hFV : V ≤ F ⁻¹ᵁ V := hpre.ge
  have hin : U' = τ ⁻¹ᵁ U ⊓ pr ⁻¹ᵁ V := (inf_eq_left.mpr hUV').symm
  have ht : t ∈ Set.range hU'.fromSpec := by
    change t ∈ hU'.fromSpec.opensRange
    rwa [hU'.opensRange_fromSpec]
  obtain ⟨t', rfl⟩ := ht
  refine ⟨_, hU'.fromSpec, inferInstance, t', rfl, ?_⟩
  let i := pr.appLE V U hUV
  let j := pr.appLE V U' hUV'
  let g := τ.appLE U U' le_rfl
  let f := F.appLE V V hFV
  let o := (graph A.pole).appLE U _ le_rfl
  have sq : IsPushout f i j g := ((isIso_pushoutSection_iff hsq hFV hUV hin).mp
    (isIso_pushoutSection_of_isAffineOpen hsq hFV hUV hin hV hV hU)).flip
  have ha := hU.preimage (graph A.pole)
  have hgo : graph A.pole ⁻¹ᵁ U ≤ V := fun s hs ↦ by
    have h := hUV hs
    change pr (graph A.pole s) ∈ V at h
    rw [← Scheme.Hom.comp_apply, show graph A.pole ≫ pr = 𝟙 _ from graph_snd A.pole] at h
    exact h
  have ho : (i ≫ o).hom.Flat := by
    dsimp only [i, o]
    rw [Scheme.Hom.appLE_comp_appLE]
    have hh : Flat (graph A.pole ≫ pr) := by
      rw [show graph A.pole ≫ pr = 𝟙 _ from graph_snd A.pole]
      infer_instance
    exact (graph A.pole ≫ pr).flat_appLE hV ha _
  let T := Scheme.Modules.pullback hU.fromSpec
  have hz := mono_open hU.fromSpec A.j
  have wi : ha.fromSpec ≫ graph A.pole = Spec.map o ≫ hU.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec _ hU ha le_rfl).symm
  have hbo := openBC wi (by simp) L
  have hr : Set.range ha.fromSpec ⊆ W := by
    change (ha.fromSpec.opensRange : Set S.left) ⊆ _
    rw [ha.opensRange_fromSpec]; exact hgo.trans hVW
  let c : cokernel (T.map A.j) ≅ (pushforward (Spec.map o)).obj (structureModule _) :=
    (PreservesCokernel.iso T A.j).symm ≪≫ T.mapIso e ≪≫ asIso (baseChangeHom wi L) ≪≫
      (pushforward (Spec.map o)).mapIso (pull_triv_on _ ew hr).some
  have hRange : Set.range hU.fromSpec ⊆ W₁ ⊓ W₂ := by
    change (hU.fromSpec.opensRange : Set (product p X S)) ⊆ _
    rw [hU.opensRange_fromSpec]; exact fun _ hx ↦ (hle hx).1
  have hm := mono_affine_modification f i j g sq o ho (T.map A.j)
    (tildeImage_of_trivialization _ e₁ fun _ h ↦ (hRange h).1)
    (tildeImage_of_trivialization _ e₂ fun _ h ↦ (hRange h).2) c
  let cmp := pullbackComp (Spec.map g) hU.fromSpec ≪≫
    pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec τ hU hU' le_rfl) ≪≫
      (pullbackComp hU'.fromSpec τ).symm
  exact mono_nat cmp A.j hm

/-- Frobenius pullback of the pole modification: let $p$ be a prime, $X$ and $S$ schemes over
$\mathbb{F}_p$ with $X$ separated, and $A$ a right shtuka of rank $r$ on $X \times S$ (rank-$r$
vector bundles $E$, $E'$ with injections $j : E \to E'$ and
$t : (\mathrm{id} \times \mathrm{Frob}_S)^* E \to E'$ whose cokernels are pushforwards of line
bundles on $S$ along the graphs of the pole and the zero). Then the pullback of $j$ along
$\mathrm{id}_X \times \mathrm{Frob}_S$ is injective, and its cokernel is the pushforward of a line
bundle on $S$ along the graph of the shifted pole $\mathrm{Frob}_X \circ \mathrm{pole}$. -/
public theorem pullbackConditions
    (p : ℕ) [Fact p.Prime] (X S : PrimeFieldScheme p) [IsSeparated X.hom] (r : ℕ)
    (A : Shtuka p X S r) : A.PullbackConditions := by
  obtain ⟨L, hL, ⟨e⟩⟩ := A.cokernel_j
  refine ⟨graph_mono A, (Scheme.Modules.pullback (primeFieldFrobenius p S).left).obj L,
    hL.pullback _, ⟨?_⟩⟩
  exact (PreservesCokernel.iso (Scheme.Modules.pullback (twist p X S)) A.j).symm ≪≫
    (Scheme.Modules.pullback (twist p X S)).mapIso e ≪≫
    @asIso _ _ _ _ (baseChangeHom (graph_square A.pole) L) (graph_bc A.pole L hL)

end WantedExt.AlgebraicGeometry.ShtukaPartialFrobenius
