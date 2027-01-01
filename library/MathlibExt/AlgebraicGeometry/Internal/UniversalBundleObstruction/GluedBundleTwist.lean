/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveTwistStability
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointGlued
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointIdealSections
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.GluedBundleMul
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.FibreSkyscraperRestriction

@[expose] public noncomputable section

/-!
# Twisting glued bundles at a point

A section of a vector bundle with a local frame near a closed point `x` has vanishing image in the
fibre at `x` exactly when its coordinates vanish at `x`. For a bundle glued from two charts with
inverse gluing matrix `h`, with `x` in the first chart only and a uniformizer `t` at `x` on that
chart, replacing `h` by `t⁻¹ h` twists the bundle down at `x`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (localPullback)
open _root_.AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {x : X}

private theorem germ_residueField_injective {W : (Spec (X.residueField x)).Opens}
    (p : Spec (X.residueField x)) (hp : p ∈ W) :
    Function.Injective ((Spec (X.residueField x)).presheaf.germ W p hp) := fun a b h ↦
  TopCat.Presheaf.section_ext (Spec (X.residueField x)).sheaf W a b fun q _ ↦ by
    obtain rfl : p = q := Subsingleton.elim _ _
    exact h

-- **The fibre of a section in a local frame.** A combination `Σ aₖ eₖ` of a local frame near `x`
-- has vanishing image in the fibre at `x` exactly when all `aₖ` vanish at `x`.
private theorem localPullback_comb_eq_zero_iff {M : X.Modules} {r : ℕ} (hM : IsVectorBundle M r)
    {O : X.Opens} (hxO : x ∈ O) (e : Fin r → Γ(M, O))
    (he : ∀ (W : X.Opens) (hW : W ≤ O), ∃ b : Module.Basis (Fin r) Γ(X, W) Γ(M, W),
      ∀ i, b i = M.presheaf.map (homOfLE hW).op (e i)) (a : Fin r → Γ(X, O)) :
    localPullback (X.fromSpecResidueField x) M O (∑ k, a k • e k) = 0 ↔
      ∀ k, X.presheaf.germ O x hxO (a k) ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  classical
  set i := X.fromSpecResidueField x
  let p : Spec (X.residueField x) := IsLocalRing.closedPoint _
  have hip : i p = x := Scheme.fromSpecResidueField_apply _ _
  have hpO : p ∈ i ⁻¹ᵁ O := show i p ∈ O by rw [hip]; exact hxO
  have hpO' : i p ∈ O := hpO
  have hspan := span_germ_localPullback_eq_top_of_span i M p hpO' e (span_germ_eq_top e he hpO')
  obtain ⟨V2, hp2, e2, he2⟩ := (vb_pullback i hM).exists_basis p
  let bb := basisOfTopLeSpanOfCardEqFinrank _ hspan.ge
    (Module.finrank_eq_card_basis (stalkBasis e2 he2 hp2)).symm
  have hind := bb.linearIndependent
  have hbb : ∀ k, bb k = ((Scheme.Modules.pullback i).obj M).presheaf.germ _ p hpO'
      (localPullback i M O (e k)) := fun k ↦ Module.Basis.mk_apply _ _ _
  have hev : ∀ k, (X.presheaf.germ O x hxO (a k) ∈ IsLocalRing.maximalIdeal _) ↔
      (Spec (X.residueField x)).presheaf.germ _ p hpO (i.app O (a k)) = 0 := by
    intro k
    rw [← evalResidue_app_eq_zero_iff hxO]
    have he' : (evalResidue x).app O (a k) = i.app O (a k) := evalResidue_app O (a k)
    constructor
    · intro h
      have h0 : i.app O (a k) = 0 := he'.symm.trans h
      rw [h0, map_zero]
    · intro h
      have h0 : i.app O (a k) = 0 := germ_residueField_injective p hpO (h.trans (map_zero _).symm)
      exact he'.trans h0
  constructor
  · intro h k
    rw [hev]
    have h1 := congrArg (((Scheme.Modules.pullback i).obj M).presheaf.germ _ p hpO) h
    rw [germ_localPullback_comb, map_zero] at h1
    have h2 : ∑ l, (Spec (X.residueField x)).presheaf.germ _ p hpO (i.app O (a l)) • bb l = 0 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hbb]
    exact Fintype.linearIndependent_iff.mp hind _ h2 k
  · intro h
    refine injective_germ_residueField _ p hpO ?_
    rw [germ_localPullback_comb, map_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [(hev k).mp (h k), zero_smul]

section Coords

variable {Y : Scheme.{u}} [IsIntegral Y] {U V : Y.Opens} {r : ℕ}
  {h g : Matrix (Fin r) (Fin r) Y.functionField}

-- **Coordinates in the frame over the first chart.** The coordinates of a section of a glued
-- bundle in the frame given by the columns of `g = h⁻¹` are the entries of `h s`.
private theorem germ_repr_frameG (hhg : h * g = 1) (hgU : ∀ i j, IsRegularOn (U ⊓ V) (g i j))
    (hU : Nonempty U) {W : Y.Opens} (hW : W ≤ U) (hWne : Nonempty W)
    (B : Module.Basis (Fin r) Γ(Y, W) Γ(gluedSheaf U V h, W))
    (hB : ∀ l, B l = (gluedSheaf U V h).presheaf.map (homOfLE hW).op (frameG U V h g hhg hgU hU l))
    (s : Γ(gluedSheaf U V h, W)) (l : Fin r) :
    @Scheme.germToFunctionField _ _ W hWne (B.repr s l) =
      (h.mulVec (ratTuple W hWne (gluedIncl _ _ _ W s))) l := by
  have hcol : ∀ l, ratTuple W hWne (gluedIncl _ _ _ W (B l)) = fun i ↦ g i l := by
    intro l
    rw [hB l]
    change ratTuple W hWne ((rationalPow Y r).presheaf.map (homOfLE hW).op
      (gluedIncl _ _ _ U (frameG U V h g hhg hgU hU l))) = _
    rw [ratTuple_map hU hWne hW]
    exact ratTuple_ofRatTuple _ _ _
  have hs : ratTuple W hWne (gluedIncl _ _ _ W s) =
      g.mulVec (fun l ↦ @Scheme.germToFunctionField _ _ W hWne (B.repr s l)) := by
    conv_lhs => rw [← B.sum_repr s]
    rw [map_sum, ratTuple_sum]
    have e : ∀ l, ratTuple W hWne (gluedIncl _ _ _ W (B.repr s l • B l)) =
        @Scheme.germToFunctionField _ _ W hWne (B.repr s l) • fun i ↦ g i l := by
      intro l
      rw [LinearMap.map_smul, ratTuple_smul, hcol]
    simp only [e]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [hs, Matrix.mulVec_mulVec, hhg, Matrix.one_mulVec]

end Coords

section Twist

variable {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens} {x : X} (hxU : x ∈ U) (hxV : x ∉ V)
  {t : Γ(X, U)} (hunit : ∀ y ∈ U, y ≠ x → y ∈ X.basicOpen t)
  (hspan : Ideal.span {X.presheaf.germ U x hxU t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
  (ht0 : ratFun hxU t ≠ 0) {r : ℕ} {h g : Matrix (Fin r) (Fin r) X.functionField}
  (hgh : g * h = 1) (hhg : h * g = 1) (hgUV : ∀ i j, IsRegularOn (U ⊓ V) (g i j))
  (hhUV : ∀ i j, IsRegularOn (U ⊓ V) (h i j)) (hUV : U ⊔ V = ⊤)

include hunit hspan ht0 hgh hhg hgUV hhUV hUV in
-- **The fibre of a section of a glued bundle** at the point of the first chart vanishes exactly
-- when `t⁻¹ h s` is regular there.
private theorem fibreMap_glued_eq_zero_iff {O : X.Opens} (hxO : x ∈ O) (hO : Nonempty O)
    (s : Γ(gluedSheaf U V h, O)) :
    (fibreMap x (gluedSheaf U V h)).app O s = 0 ↔
      IsRegularTuple (O ⊓ U) ((ratFun hxU t)⁻¹ • h.mulVec (ratTuple O hO
        (gluedIncl _ _ _ O s))) := by
  classical
  have hM := isVectorBundle_gluedSheaf U V h g hgh hhg hhUV hUV hgUV
  have hUne : Nonempty U := ⟨⟨x, hxU⟩⟩
  set W := O ⊓ U
  have hxW : x ∈ W := ⟨hxO, hxU⟩
  have hWne : Nonempty W := ⟨⟨x, hxW⟩⟩
  obtain ⟨B, hB⟩ := frameG_basis U V h g hgh hhg hgUV hUne (inf_le_right : W ≤ U) hWne
  have hframe : ∀ (W' : X.Opens) (hW' : W' ≤ W), ∃ b : Module.Basis (Fin r) Γ(X, W')
      Γ(gluedSheaf U V h, W'), ∀ i, b i = (gluedSheaf U V h).presheaf.map (homOfLE hW').op (B i) :=
    frame_of_nonempty B fun W' hW' hW'ne ↦ by
      obtain ⟨b, hb⟩ := frameG_basis U V h g hgh hhg hgUV hUne (hW'.trans inf_le_right) hW'ne
      exact ⟨b, fun i ↦ by rw [hb, hB]; exact (ModulesCohomology.rs_rs _ _ _ _).symm⟩
  set sW := (gluedSheaf U V h).presheaf.map (homOfLE (inf_le_left : W ≤ O)).op s
  have hcoord : ∀ l, @Scheme.germToFunctionField _ _ W hWne (B.repr sW l) =
      (h.mulVec (ratTuple O hO (gluedIncl _ _ _ O s))) l := by
    intro l
    rw [germ_repr_frameG hhg hgUV hUne inf_le_right hWne B hB sW l]
    have e : ratTuple W hWne (gluedIncl _ _ _ W sW) = ratTuple O hO (gluedIncl _ _ _ O s) := by
      change ratTuple W hWne ((rationalPow X r).presheaf.map (homOfLE inf_le_left).op
        (gluedIncl _ _ _ O s)) = _
      exact ratTuple_map hO hWne inf_le_left _
    rw [e]
  have hsW : sW = ∑ l, B.repr sW l • B l := (B.sum_repr sW).symm
  have hres : (fibreMap x (gluedSheaf U V h)).app O s = 0 ↔
      (fibreMap x (gluedSheaf U V h)).app W sW = 0 := by
    have e := ModulesCohomology.app_rs (fibreMap x (gluedSheaf U V h))
      (inf_le_left : W ≤ O) s
    unfold ModulesCohomology.rs at e
    have hbij := bijective_res_fibreSkyscraper (y := x) (M := gluedSheaf U V h)
      (inf_le_left : W ≤ O) hxW
    constructor
    · intro h0
      rw [e, h0, map_zero]
    · intro h0
      apply hbij.1
      rw [map_zero, ← e]
      exact h0
  have hlp : (fibreMap x (gluedSheaf U V h)).app W sW = 0 ↔
      localPullback (X.fromSpecResidueField x) (gluedSheaf U V h) W (∑ l,
        B.repr sW l • B l) = 0 := by
    rw [← hsW]; rfl
  rw [hres, hlp, localPullback_comb_eq_zero_iff hM hxW B hframe]
  constructor
  · intro hk l
    have := isRegularOn_of_mem_maximalIdeal hxU hunit hspan ht0 hWne (B.repr sW l)
      (fun _ ↦ hk l)
    rw [hcoord] at this
    have hWU : W ⊓ U = O ⊓ U := by rw [inf_assoc, inf_idem]
    rw [hWU] at this
    simpa [Pi.smul_apply, smul_eq_mul] using this
  · intro hk l
    refine mem_maximalIdeal_of_isRegularOn hxU hspan ht0 hWne hxW _ ?_
    rw [hcoord]
    have hWU : W ⊓ U = O ⊓ U := by rw [inf_assoc, inf_idem]
    rw [hWU]
    simpa [Pi.smul_apply, smul_eq_mul] using hk l

-- A regular scalar multiple of a matrix with regular entries has regular entries.
theorem isRegularOn_smul_entries {W : X.Opens} {c : X.functionField} (hc : IsRegularOn W c)
    {A : Matrix (Fin r) (Fin r) X.functionField} (hA : ∀ i j, IsRegularOn W (A i j)) (i j : Fin r) :
    IsRegularOn W ((c • A) i j) := by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (hA i j)

include ht0 in
-- Compatibility of the scalar matrices defining the twist inclusion.
private theorem twist_hSM : h * 1 = (ratFun hxU t • (1 : Matrix (Fin r) (Fin r) X.functionField)) *
    ((ratFun hxU t)⁻¹ • h) := by
  rw [mul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ ht0, one_smul]

variable (h) in
include ht0 in
-- The inclusion of the bundle with inverse gluing matrix `t⁻¹ h` in the one with inverse gluing
-- matrix `h`.
def twistIncl : gluedSheaf U V ((ratFun hxU t)⁻¹ • h) ⟶ gluedSheaf U V h :=
  mulHom (U₁ := U) (V₁ := V) (U₂ := U) (V₂ := V) le_rfl le_rfl (isRegularOn_one_matrix V)
    (isRegularOn_smul_entries (isRegularOn_ratFun hxU t) (isRegularOn_one_matrix U))
    (by exact twist_hSM hxU ht0)

-- The inclusion of the lower twist preserves the rational tuple.
theorem ratTuple_twistIncl {O : X.Opens} (hO : Nonempty O)
    (s : Γ(gluedSheaf U V ((ratFun hxU t)⁻¹ • h), O)) :
    ratTuple O hO (gluedIncl _ _ _ O ((twistIncl hxU ht0 h).app O s)) =
      ratTuple O hO (gluedIncl _ _ _ O s) := by
  rw [twistIncl, mulHom_app, ratTuple_mulFun, Matrix.one_mulVec]

include hunit hspan hgh hhg hgUV hhUV hUV in
-- The natural inclusion of the lower twist vanishes in the fibre at the point.
private theorem twistIncl_comp_fibreMap :
    twistIncl hxU ht0 h ≫ fibreMap x (gluedSheaf U V h) = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun O ↦ ?_
  ext s
  by_cases hxO : x ∈ O
  · have hO : Nonempty O := ⟨⟨x, hxO⟩⟩
    change (fibreMap x (gluedSheaf U V h)).app O ((twistIncl hxU ht0 h).app O s) = 0
    rw [fibreMap_glued_eq_zero_iff hxU hunit hspan ht0 hgh hhg hgUV hhUV hUV hxO hO,
      ratTuple_twistIncl, ← Matrix.smul_mulVec]
    exact fun j ↦ ((s.2 hO).2 j)
  · have := subsingleton_fibreSkyscraper (F := gluedSheaf U V h) hxO
    exact Subsingleton.elim _ _

-- The bundle with inverse gluing matrix `t⁻¹ h` mapped into the twist of the one with inverse
-- gluing matrix `h`.
def twistLift : gluedSheaf U V ((ratFun hxU t)⁻¹ • h) ⟶ twistDown x (gluedSheaf U V h) :=
  kernel.lift _ (twistIncl hxU ht0 h)
    (by exact twistIncl_comp_fibreMap hxU hunit hspan ht0 hgh hhg hgUV hhUV hUV)

include hunit hspan hgh hhg hgUV hhUV hUV in
-- **Twisting a glued bundle at a point.** Let `U` and `V` cover an integral scheme, `x ∈ U`, and
-- let `t` be a function on `U`, nonzero as a rational function, that generates the maximal ideal at
-- `x` and is invertible at every other point of `U`. Let `h` be an invertible matrix of rational
-- functions, regular with regular inverse on `U ∩ V`. The natural map from the glued sheaf with
-- inverse gluing matrix `t⁻¹ h` to the twist down at `x` of the one with inverse gluing matrix `h`
-- is an isomorphism.
theorem isIso_twistLift : IsIso (twistLift hxU hunit hspan ht0 hgh hhg hgUV hhUV hUV) := by
  apply ModulesCohomology.isIso_of_app_bijective
  intro O
  set κ := twistLift hxU hunit hspan ht0 hgh hhg hgUV hhUV hUV
  have hκ : κ ≫ twistDownι x _ = twistIncl hxU ht0 h := kernel.lift_ι _ _ _
  have hκapp : ∀ s, (twistDownι x (gluedSheaf U V h)).app O (κ.app O s) =
      (twistIncl hxU ht0 h).app O s := fun s ↦ by rw [← hκ]; rfl
  have hinjι : Function.Injective ((twistDownι x (gluedSheaf U V h)).app O) :=
    SectionExt.injective_app_of_mono _ O
  by_cases hO : Nonempty O
  swap
  · have h1 := subsingleton_of_isEmpty_opens (gluedSheaf U V ((ratFun hxU t)⁻¹ • h)) hO
    have h2 := subsingleton_of_isEmpty_opens (twistDown x (gluedSheaf U V h)) hO
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun k ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  constructor
  · intro a b hab
    have h1 : (twistIncl hxU ht0 h).app O a = (twistIncl hxU ht0 h).app O b := by
      rw [← hκapp, ← hκapp, hab]
    apply glued_ext O hO
    rw [← ratTuple_twistIncl hxU ht0 hO a, ← ratTuple_twistIncl hxU ht0 hO b, h1]
  · intro k
    set s := (twistDownι x (gluedSheaf U V h)).app O k
    have hfs : (fibreMap x (gluedSheaf U V h)).app O s = 0 := by
      have := congrArg (fun φ ↦ φ.app O k) (kernel.condition (fibreMap x (gluedSheaf U V h)))
      exact this.trans rfl
    have hpred : gluedPred U V ((ratFun hxU t)⁻¹ • h) O (gluedIncl _ _ _ O s) := by
      intro hO'
      rw [show hO' = hO from Subsingleton.elim _ _]
      refine ⟨(s.2 hO).1, ?_⟩
      rw [Matrix.smul_mulVec]
      by_cases hxO : x ∈ O
      · exact (fibreMap_glued_eq_zero_iff hxU hunit hspan ht0 hgh hhg hgUV hhUV hUV hxO hO s).mp hfs
      · intro j
        have hle : O ⊓ U ≤ X.basicOpen t := fun y hy ↦ hunit y hy.2 (fun h' ↦ hxO (h' ▸ hy.1))
        exact ((isRegularOn_ratFun_inv hxU t).mono hle).mul ((s.2 hO).2 j)
    let s' : Γ(gluedSheaf U V ((ratFun hxU t)⁻¹ • h), O) := ⟨gluedIncl _ _ _ O s, hpred⟩
    refine ⟨s', hinjι ?_⟩
    rw [hκapp]
    apply glued_ext O hO
    rw [ratTuple_twistIncl]
    rfl

end Twist

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
