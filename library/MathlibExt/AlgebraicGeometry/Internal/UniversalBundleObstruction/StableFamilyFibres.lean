/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.OrderedAffineCover.Cech
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist
public import MathlibExt.AlgebraicGeometry.Modules.PullbackStalk
public import MathlibExt.AlgebraicGeometry.Modules.SectionPullback
public import MathlibExt.AlgebraicGeometry.ClosedPoint
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableBundleEndomorphisms
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleStalks
public import MathlibExt.AlgebraicGeometry.LineBundleTensor

@[expose] public noncomputable section

/-!
# Scalar endomorphisms of families with stable fibres
-/

namespace MathlibExt.AlgebraicGeometry.StableBundleModuli.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.LineBundleTensor

universe u

-- Sections `e` of a sheaf of modules over `V` form a frame when their restrictions to every open
-- subset of `V` form a basis.
def IsFrame {X : Scheme.{u}} {M : X.Modules} {V : X.Opens} {r : ℕ} (e : Fin r → Γ(M, V)) : Prop :=
  ∀ (W : X.Opens) (hW : W ≤ V), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(M, W),
    ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)

variable {k : Type u} [Field k]

section Helpers

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)

-- Pullbacks of local sections are natural in the sheaf of modules.
theorem localPullback_naturality {X Y : Scheme.{u}} (g : X ⟶ Y) {M N : Y.Modules} (φ : M ⟶ N)
    (U : Y.Opens) (s : Γ(M, U)) :
    ((Scheme.Modules.pullback g).map φ).app (g ⁻¹ᵁ U) (localPullback g M U s) =
      localPullback g N U (φ.app U s) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality φ
  exact (congr($(congrArg (fun χ ↦ Scheme.Modules.Hom.app χ U) h) s)).symm

-- Pullbacks of local sections are additive.
theorem localPullback_sum {X Y : Scheme.{u}} (g : X ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    {ι : Type*} (s : ι → Γ(M, U)) (S : Finset ι) :
    localPullback g M U (∑ i ∈ S, s i) = ∑ i ∈ S, localPullback g M U (s i) :=
  map_sum ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app
    (Opposite.op U)).hom) s S

-- A function vanishing at all closed points of a reduced Jacobson scheme is zero.
private theorem eq_zero_of_forall_isClosed_not_isUnit {X : Scheme.{u}}
    [IsReduced X] [JacobsonSpace X]
    {W : X.Opens} (h : Γ(X, W))
    (H : ∀ (x : X) (hx : x ∈ W), IsClosed ({x} : Set X) → ¬ IsUnit (X.presheaf.germ W x hx h)) :
    h = 0 := by
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  obtain ⟨x, hxD, hcl⟩ := nonempty_inter_closedPoints
    ((TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hne) (X.basicOpen h).isOpen.isLocallyClosed
  have hxW : x ∈ W := X.basicOpen_le h hxD
  exact H x hxW hcl ((X.mem_basicOpen h x hxW).mp hxD)

-- Products of schemes locally of finite type over a base are locally of finite type.
private theorem locallyOfFiniteType_prod {S : Scheme.{u}} (A B : Over S) [LocallyOfFiniteType A.hom]
    [LocallyOfFiniteType B.hom] : LocallyOfFiniteType (prod A B).hom := by
  have h : (prod A B).hom = (Over.prodLeftIsoPullback A B).hom ≫ pullback.fst A.hom B.hom ≫
      A.hom := by
    rw [← Over.w (prod.fst : prod A B ⟶ A), ← Over.prodLeftIsoPullback_hom_fst, Category.assoc]
  rw [h]
  infer_instance

-- Every closed point of `C × T` over an algebraically closed field lies on the fibre over a
-- rational point of `T`.
private theorem exists_pointSection_eq {k : Type u} [Field k] [IsAlgClosed k]
    (C T : Over (Spec (.of k)))
    [LocallyOfFiniteType C.hom] [LocallyOfFiniteType T.hom] (x : (prod C T).left)
    (hx : IsClosed ({x} : Set (prod C T).left)) :
    ∃ (t : 𝟙_ (Over (Spec (.of k))) ⟶ T) (y : C.left), (pointSection C T t).left y = x := by
  have := locallyOfFiniteType_prod C T
  obtain ⟨z, hz⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k (prod C T).hom x hx
  let z' : 𝟙_ (Over (Spec (.of k))) ⟶ prod C T := z
  let yC : 𝟙_ (Over (Spec (.of k))) ⟶ C := z' ≫ prod.fst
  let p0 : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  refine ⟨z' ≫ prod.snd, yC.left p0, ?_⟩
  have h : yC ≫ pointSection C T (z' ≫ prod.snd) = z' := by
    refine prod.hom_ext ?_ ?_
    · simp [pointSection, yC]
    · simp only [pointSection, Category.assoc, prod.lift_snd]
      rw [← Category.assoc, Subsingleton.elim (yC ≫ toUnit C) (𝟙 _), Category.id_comp]
  calc (pointSection C T (z' ≫ prod.snd)).left (yC.left p0)
      = (yC ≫ pointSection C T (z' ≫ prod.snd)).left p0 := rfl
    _ = z'.left p0 := by rw [h]
    _ = x := hz

end Helpers

open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback) in
-- **Endomorphisms of a family of stable bundles are scalar on frames.** Let `V` be a family of
-- stable bundles on integral `C × T` over an algebraically closed field. In a frame of
-- `V` over an open set, every endomorphism of `V` multiplies all frame elements by the same
-- function.
private theorem IsStableFamily.exists_frame_scalar {k : Type u} [Field k] [IsAlgClosed k]
    {C T : Over (Spec (.of k))} [IsProperCurve C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsIntegral C.left] {r : ℕ} {hr : 0 < r} {d : ℤ} {V : (prod C T).left.Modules}
    (hV : IsStableFamily C T r hr d V) [IsIntegral (prod C T).left] (β : V ⟶ V)
    {O : (prod C T).left.Opens} (e : Fin r → Γ(V, O))
    (he : ∀ (W : (prod C T).left.Opens) (hW : W ≤ O), ∃ b : Module.Basis (Fin r)
      Γ((prod C T).left, W) Γ(V, W), ∀ i, b i = V.presheaf.map (homOfLE hW).op (e i)) :
    ∃ g : Γ((prod C T).left, O), ∀ i, β.app O (e i) = g • e i := by
  classical
  have : LocallyOfFiniteType T.hom := hV.1
  have : LocallyOfFiniteType (prod C T).hom := locallyOfFiniteType_prod C T
  have : JacobsonSpace (prod C T).left := LocallyOfFiniteType.jacobsonSpace (prod C T).hom
  obtain ⟨b, hb⟩ := he O le_rfl
  have hbe : ∀ i, b i = e i := fun i ↦ by
    rw [hb i]
    exact (congrArg (fun φ ↦ V.presheaf.map φ (e i))
      (Subsingleton.elim (homOfLE (le_refl O)).op (𝟙 _))).trans (by simp)
  let B : Fin r → Fin r → Γ((prod C T).left, O) := fun i j ↦ b.repr (β.app O (e j)) i
  have hB : ∀ j, β.app O (e j) = ∑ i, B i j • e i := fun j ↦ by
    conv_lhs => rw [← b.sum_repr (β.app O (e j))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hbe]
  let i₀ : Fin r := ⟨0, hr⟩
  let g := B i₀ i₀
  have key : ∀ i j, B i j = if i = j then g else 0 := by
    intro i j
    refine sub_eq_zero.mp (eq_zero_of_forall_isClosed_not_isUnit _ fun x hx hcl ↦ ?_)
    obtain ⟨t, y, rfl⟩ := exists_pointSection_eq C T x hcl
    let π := (pointSection C T t).left
    obtain ⟨hF, hst, -⟩ := hV.2.2.2 t
    obtain ⟨c, hc⟩ := hst.exists_forall_app_eq_smul C.hom ((Scheme.Modules.pullback π).map β)
    have hy : y ∈ π ⁻¹ᵁ O := hx
    let P := (Scheme.Modules.pullback π).obj V
    let v : Fin r → P.presheaf.stalk y := fun i ↦
      P.presheaf.germ (π ⁻¹ᵁ O) y hy (localPullback π V O (e i))
    obtain ⟨V', hyV', e', he'⟩ := hF.exists_basis y
    let bb := basisOfTopLeSpanOfCardEqFinrank v
      (span_germ_localPullback_eq_top_of_span π V y hx e (span_germ_eq_top e he hx)).ge
      (Module.finrank_eq_card_basis (stalkBasis e' he' hyV')).symm
    have hbb : ∀ i, bb i = v i := fun i ↦ Module.Basis.mk_apply _ _ _
    let scal := (@algebraMap k Γ(C.left, (π ⁻¹ᵁ O)) _ _ (C.hom.sectionsAlgebra (π ⁻¹ᵁ O)))
    have hcoef : ∀ j, ∑ i, π.stalkMap y ((prod C T).left.presheaf.germ O (π y) hx (B i j)) • v i =
        C.left.presheaf.germ (π ⁻¹ᵁ O) y hy (scal c) • v j := by
      intro j
      have h1 : localPullback π V O (β.app O (e j)) =
          ∑ i, π.app O (B i j) • localPullback π V O (e i) := by
        rw [hB j, localPullback_sum]
        exact Finset.sum_congr rfl fun i _ ↦ ModulesCohomology.localPullback_smul π V _ _
      have h2 : localPullback π V O (β.app O (e j)) =
          scal c • localPullback π V O (e j) := by
        rw [← localPullback_naturality]
        exact hc _ _
      calc ∑ i, π.stalkMap y ((prod C T).left.presheaf.germ O (π y) hx (B i j)) • v i
          = P.presheaf.germ (π ⁻¹ᵁ O) y hy
              (∑ i, π.app O (B i j) • localPullback π V O (e i)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Scheme.Modules.germ_smul, Scheme.Hom.germ_stalkMap_apply]
        _ = P.presheaf.germ (π ⁻¹ᵁ O) y hy
              (scal c • localPullback π V O (e j)) := by rw [← h1, h2]
        _ = _ := Scheme.Modules.germ_smul _ _ _ _ _ _
    have hrepr : ∀ i j, π.stalkMap y ((prod C T).left.presheaf.germ O (π y) hx (B i j)) =
        if i = j then C.left.presheaf.germ (π ⁻¹ᵁ O) y hy (scal c) else 0 := by
      intro i' j'
      have h := Fintype.linearIndependent_iff.mp bb.linearIndependent
        (fun i ↦ π.stalkMap y ((prod C T).left.presheaf.germ O (π y) hx (B i j')) -
          if i = j' then C.left.presheaf.germ (π ⁻¹ᵁ O) y hy (scal c) else 0) (by
          simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, hbb]
          rw [hcoef j', sub_self]) i'
      exact sub_eq_zero.mp h
    intro hu
    have hu' := hu.map (π.stalkMap y).hom
    have h0 : (π.stalkMap y).hom ((prod C T).left.presheaf.germ O (π y) hx
        (B i j - if i = j then g else 0)) = 0 := by
      rw [map_sub, map_sub]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        change π.stalkMap y _ - π.stalkMap y _ = 0
        rw [hrepr, hrepr]
        simp
      · simp only [hij, ite_false, map_zero, sub_zero]
        change π.stalkMap y _ = 0
        rw [hrepr]
        simp [hij]
    rw [h0] at hu'
    exact not_isUnit_zero hu'
  refine ⟨g, fun j ↦ ?_⟩
  rw [hB j]
  simp [key]

-- If a morphism multiplies the elements of a frame over `O` by `g`, it multiplies every section
-- over an open subset of `O` by the restriction of `g`.
private theorem app_eq_smul_of_frame {X : Scheme.{u}} {V : X.Modules} (β : V ⟶ V)
    {O : X.Opens} {r : ℕ}
    (e : Fin r → Γ(V, O))
    (he : ∀ (W : X.Opens) (hW : W ≤ O), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(V, W),
      ∀ i, b i = V.presheaf.map (homOfLE hW).op (e i))
    (g : Γ(X, O)) (hg : ∀ i, β.app O (e i) = g • e i) {W : X.Opens} (hW : W ≤ O)
    (m : Γ(V, W)) : β.app W m = X.presheaf.map (homOfLE hW).op g • m := by
  obtain ⟨b, hb⟩ := he W hW
  rw [← b.sum_repr m, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Scheme.Modules.Hom.app_smul, hb i, ModulesCohomology.app_rs, hg i,
    ModulesCohomology.rs, Scheme.Modules.map_smul, smul_comm]

-- **Endomorphisms of a family of stable bundles are global scalars.** Let `C` be a smooth integral
-- proper curve over an algebraically closed field and `V` a family of stable bundles on `C × T`
-- with `C × T` integral. Every endomorphism of `V` is multiplication by a global function on
-- `C × T`.
theorem IsStableFamily.exists_global_scalar {k : Type u} [Field k] [IsAlgClosed k]
    {C T : Over (Spec (.of k))} [IsProperCurve C.hom] [SmoothOfRelativeDimension 1 C.hom]
    [IsIntegral C.left] {r : ℕ} {hr : 0 < r} {d : ℤ} {V : (prod C T).left.Modules}
    (hV : IsStableFamily C T r hr d V) [IsIntegral (prod C T).left] (β : V ⟶ V) :
    ∃ g : Γ((prod C T).left, ⊤), ∀ (U : (prod C T).left.Opens) (m : Γ(V, U)),
      β.app U m = (prod C T).left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g • m := by
  classical
  let X := (prod C T).left
  have hfr := fun x : X ↦ hV.2.2.1.exists_basis x
  choose O hxO e he using hfr
  have hloc := fun x : X ↦ IsStableFamily.exists_frame_scalar hV β (e x) (he x)
  choose gl hgl using hloc
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf O gl := by
    intro x y
    let W := O x ⊓ O y
    obtain ⟨b, hb⟩ := he x W inf_le_left
    have h1 := app_eq_smul_of_frame β (e x) (he x) (gl x) (hgl x) (inf_le_left : W ≤
      O x) (b ⟨0, hr⟩)
    have h2 := app_eq_smul_of_frame β (e y) (he y) (gl y) (hgl y) (inf_le_right : W ≤ O y)
      (b ⟨0, hr⟩)
    have h3 : (X.presheaf.map (homOfLE (inf_le_left : W ≤ O x)).op (gl x) -
        X.presheaf.map (homOfLE (inf_le_right : W ≤ O y)).op (gl y)) • b ⟨0, hr⟩ = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    have h4 := Fintype.linearIndependent_iff.mp b.linearIndependent
      (Pi.single ⟨0, hr⟩ (X.presheaf.map (homOfLE (inf_le_left : W ≤ O x)).op (gl x) -
        X.presheaf.map (homOfLE (inf_le_right : W ≤ O y)).op (gl y))) (by
          rw [Finset.sum_eq_single ⟨0, hr⟩ (fun i _ hi ↦ by simp [hi]) (by simp)]
          simpa using h3) ⟨0, hr⟩
    have h5 : X.presheaf.map (homOfLE (inf_le_left : W ≤ O x)).op (gl x) =
        X.presheaf.map (homOfLE (inf_le_right : W ≤ O y)).op (gl y) := by
      simpa [sub_eq_zero] using h4
    exact h5
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf O ⊤ (fun _ ↦ homOfLE le_top)
    (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxO x⟩) gl hcomp
  refine ⟨g, fun U m ↦ ?_⟩
  refine TopCat.Presheaf.section_ext (⟨V.presheaf, V.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U _ _
    fun z hz ↦ ?_
  have hzW : z ∈ U ⊓ O z := TopologicalSpace.Opens.mem_inf.mpr ⟨hz, hxO z⟩
  rw [← TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE (inf_le_left : U ⊓ O z ≤ U)) z hzW,
    ← TopCat.Presheaf.germ_res_apply V.presheaf (homOfLE (inf_le_left : U ⊓ O z ≤ U)) z hzW]
  change V.presheaf.germ _ z hzW (V.presheaf.map (homOfLE inf_le_left).op (β.app U m)) =
    V.presheaf.germ _ z hzW (V.presheaf.map (homOfLE inf_le_left).op
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op g • m))
  have hres := ModulesCohomology.app_rs β (inf_le_left : U ⊓ O z ≤ U) m
  unfold ModulesCohomology.rs at hres
  rw [← hres,
    app_eq_smul_of_frame β (e z) (he z) (gl z) (hgl z) inf_le_right,
    Scheme.Modules.map_smul, ← hg z]
  congr 2
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply]
  have e1 : X.presheaf.map (homOfLE (le_top : O z ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE (inf_le_right : U ⊓ O z ≤ O z)).op =
      X.presheaf.map (homOfLE (le_top : U ⊓ O z ≤ ⊤)).op := by
    rw [← Functor.map_comp]; rfl
  have e2 : X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ O z ≤ U)).op =
      X.presheaf.map (homOfLE (le_top : U ⊓ O z ≤ ⊤)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ ↦ (ConcreteCategory.hom φ) g) (e1.trans e2.symm)

end MathlibExt.AlgebraicGeometry.StableBundleModuli.Internal
