/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldTateWordTransfer
public import MathlibExt.AlgebraicGeometry.FieldEtaleSplitting

/-!
# Local sections of the weighted trace

After a simultaneous splitting and root extension, each field component
contributes a multiple of a single word on the test. Its pullback gives
the prescribed value in every geometric coordinate system. The weights
are the lengths of the actual local rings of the geometric fibre.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem

variable {l : ℕ} [Fact l.Prime]
variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S) (j : ℕ)

variable {X Y : Scheme.{0}}

/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for
a natural number `l`. For a finite morphism, the trace condition on two
sections of a nonnegative twist over an étale test requires the weighted
sum at every geometric lift and every primitive root where `l` is invertible. -/
def TateTraceFormula (f : Y ⟶ X) [IsFinite f] (U : X.Etale)
    (a : ((pushforward f).obj (S.coefficient Y j)).obj.obj (op U))
    (b : (S.coefficient X j).obj.obj (op U)) : Prop :=
  ∀ (B : Type) [Field B] [IsAlgClosed B] (p : Spec (.of B) ⟶ X)
    (t : GeometricLift p U) (ζ : Bˣ) (hu : IsUnit (l : B)) (hζ : IsPrimitiveRoot ζ l),
    letI := P.finite f B p
    let := Fintype.ofFinite (Lifts f p)
    ((P.coordinates X B p ζ hu hζ).comparison j).hom
      (stalkSection p (S.coefficient X j) U t b) =
    ∑ s : Lifts f p, fibreMultiplicity f p s •
      ((P.coordinates Y B s.val ζ hu hζ).comparison j).hom
        ((P.projection f B p s (S.coefficient Y j)).map
          (stalkSection p ((pushforward f).obj (S.coefficient Y j)) U t a))

private theorem fieldTraceComponent (f : Y ⟶ X) (U : X.Etale)
    (ξ : (Γ(U.left, ⊤))ˣ) (hξ : ξ ^ l = 1)
    (C : Y.Etale) [Subsingleton C.left] (d : C ⟶ (baseChange f).obj U)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hΩ : IsUnit (l : Ω))
    (v : Spec (.of Ω) ⟶ C.left)
    (hv : IsPrimitiveRoot (Units.map (((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp
      (v ≫ d.left ≫ pullback.fst U.hom f).appTop.hom).toMonoidHom) ξ) l)
    (a : (S.coefficient Y j).obj.obj (op ((baseChange f).obj U))) :
    ∃ b : (S.coefficient X j).obj.obj (op U),
      ∀ (B : Type) [Field B] [IsAlgClosed B] (p : Spec (.of B) ⟶ X)
        (t : GeometricLift p U) (ζ : Bˣ) (hu : IsUnit (l : B)) (hζ : IsPrimitiveRoot ζ l)
        (s : Lifts f p) (z : Spec (.of B) ⟶ C.left),
        z ≫ d.left = (pulledLift f p s U t).left →
        ((P.coordinates X B p ζ hu hζ).comparison j).hom
          (stalkSection p (S.coefficient X j) U t b) =
        ((P.coordinates Y B s.val ζ hu hζ).comparison j).hom
          (stalkSection s.val (S.coefficient Y j) _ (pulledLift f p s U t) a) := by
  let g := d.left ≫ pullback.fst U.hom f
  let η := Units.map g.appTop.hom.toMonoidHom ξ
  have hη : η ^ l = 1 := by unfold η; rw [← map_pow, hξ, map_one]
  obtain ⟨w, hw⟩ := fieldTateWord S P j U ξ hξ
  obtain ⟨w', hw'⟩ := fieldTateWord S P j C η hη
  let θ := Units.map (((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp
    (v ≫ g).appTop.hom).toMonoidHom) ξ
  let u : GeometricLift (v ≫ C.hom) C := Over.homMk v
  have hθ : Units.map (((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp
      u.left.appTop.hom).toMonoidHom) η = θ ^ (1 : ℤ) := by
    unfold θ
    rw [zpow_one, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨n, hn⟩ := fieldTateMultiple S P j C _ u θ hΩ hv w'
    ((S.coefficient Y j).obj.map d.op a) (by
      rw [hw' Ω _ u θ hΩ hv 1 hθ, Int.cast_one, one_pow]
      rfl)
  refine ⟨n • w, ?_⟩
  intro B _ _ p t ζ hu hζ s z hz
  let r := Units.map (((Scheme.ΓSpecIso (.of B)).hom.hom.comp t.left.appTop.hom).toMonoidHom) ξ
  have hr : (r : B) ^ l = 1 := by
    have h : r ^ l = 1 := by unfold r; rw [← map_pow, hξ, map_one]
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  obtain ⟨m, _, hm⟩ := (IsPrimitiveRoot.coe_units_iff.mpr hζ).eq_pow_of_pow_eq_one hr
  have hm' : r = ζ ^ (m : ℤ) := by
    rw [zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, hm])
  let z' : GeometricLift s.val C := Over.homMk z (by
    change z ≫ C.hom = s.val
    rw [← MorphismProperty.Over.w d, ← Category.assoc, hz]
    exact (pulledLift f p s U t).w)
  have hz' : (Scheme.pointSmallEtale s.val).fiber.map d z' = pulledLift f p s U t :=
    Over.OverMorphism.ext hz
  have he : Units.map (((Scheme.ΓSpecIso (.of B)).hom.hom.comp
      z'.left.appTop.hom).toMonoidHom) η = ζ ^ (m : ℤ) := by
    have hf : z ≫ g = t.left := by
      unfold g
      rw [← Category.assoc, hz]
      exact pullback.lift_fst _ _ _
    rw [← hm']
    unfold r
    rw [← hf, Scheme.Hom.comp_appTop]
    rfl
  have hres := (Scheme.pointSmallEtale s.val).toPresheafFiber_w_apply d z'
    (S.coefficient Y j).obj a
  rw [hz', hn] at hres
  have heq : stalkSection s.val (S.coefficient Y j) _ (pulledLift f p s U t) a =
      n • stalkSection s.val (S.coefficient Y j) C z' w' := by
    rw [map_nsmul] at hres
    exact hres.symm
  have hmul : stalkSection p (S.coefficient X j) U t (n • w) =
      n • stalkSection p (S.coefficient X j) U t w := map_nsmul _ _ _
  rw [heq, hmul, map_nsmul, map_nsmul, hw B p t ζ hu hζ m hm', hw' B _ z' ζ hu hζ m he]

variable {k L Ω : Type} [Field k] [Field L] [Algebra k L] [Module.Finite k L]
  [IsFinite (Spec.algebraMap k L)] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for
a prime `l`. For a finite extension L/k with `l` invertible in k and
any section of any nonnegative twist pushed from Spec L, the trace formula
has a solution after a pointed refinement at each geometric lift. -/
theorem fieldLocalTateTrace (hl : IsUnit (l : k)) {U : (Spec (.of k)).Etale}
    (t : GeometricLift (Spec.algebraMap k Ω) U)
    (a : ((pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j)).obj.obj
      (op U)) :
    ∃ (W : (Spec (.of k)).Etale) (i : W ⟶ U) (v : Spec (.of Ω) ⟶ W.left),
      v ≫ i.left = t.left ∧ ∃ b, TateTraceFormula S P j (Spec.algebraMap k L) W
        (((pushforward (Spec.algebraMap k L)).obj (S.coefficient (Spec (.of L)) j)).obj.map
          i.op a) b := by
  let f := Spec.algebraMap k L
  let p := Spec.algebraMap k Ω
  obtain ⟨R, hr, hr', hR⟩ := fieldRootSubfield k Ω hl
  obtain ⟨V, hfin, hsep, hRV, i, hv, hD⟩ := pointedSplittingField L t R
  let W := @Scheme.Etale.mk _ _ (Spec.algebraMap k V) (etaleSpecOfSeparable k V)
  choose b ht hb using hD
  obtain ⟨C, d, _, hfield, hs', hlabels⟩ := fieldComponents V b ht hb
  obtain ⟨ξ, hξ, hprim⟩ := hR V hRV
  have hΩ : IsUnit (l : Ω) := by simpa using hl.map (algebraMap k Ω)
  let F := S.coefficient (Spec (.of L)) j
  let a' := ((pushforward f).obj F).obj.map i.op a
  have hsub (s : Lifts f p) : Subsingleton (C s).left := by
    obtain ⟨H, _, ⟨e⟩⟩ := hfield s
    exact (Scheme.homeoOfIso e).symm.injective.subsingleton
  choose z hz hz' using hs'
  choose c hc using fun s : Lifts f p => fieldTraceComponent S P j f W ξ hξ (C s)
    (d s) hΩ (z s) (by rw [hz]; exact hprim) a'
  have := P.finite f Ω p
  let := Fintype.ofFinite (Lifts f p)
  refine ⟨W, i, Spec.algebraMap V Ω, hv, ∑ s, Field.finInsepDegree k L • c s, ?_⟩
  intro B _ _ q y ζ hB hζ
  have := P.finite f B q
  let := Fintype.ofFinite (Lifts f q)
  obtain ⟨e, h⟩ := hlabels B q y
  let G := S.coefficient (Spec (.of k)) j
  have hsum : stalkSection q G W y (∑ s, Field.finInsepDegree k L • c s) =
      ∑ s, Field.finInsepDegree k L • stalkSection q G W y (c s) := by
    unfold stalkSection
    rw [map_sum]
    simp only [map_nsmul]
  dsimp only
  rw [hsum, map_sum]
  apply Fintype.sum_equiv e
  intro s
  obtain ⟨w, hw⟩ := (h s (e s)).mpr rfl
  rw [map_nsmul, fieldFibreMultiplicity, hc s B q y ζ hB hζ (e s) w hw]
  rw [(P.projection f B q (e s) F).normalized W y a']

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
