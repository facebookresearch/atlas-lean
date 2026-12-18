/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Local-field scalars in the de Rham period ring of a marked untilt

Let `p` be prime, `E` a mixed-characteristic local field with coefficient data `C`, and `T` a
marked untilt of a perfectoid base `S` over the residue field of `E`. The given `E`-action agrees
after theta with the marked map on residue-field Witt vectors. There is a ring map from `E` to
`B_dR^+` of `T` whose composite with theta is the given `E`-action and whose restriction along
the Cohen map is the marked Witt map into `B_dR^+`.

## References

- [L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*
  (§§I.2, II.1)][farguesScholzeGeometrizationV4] (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffinoidPeriodRings

open MathlibExt.RingTheory.CompleteHuberPairModels

private theorem formallySmooth_of_injective {A L : Type*} [CommRing A] [IsDomain A] [Field L]
    [CharZero L] [Algebra A L] (hinj : Function.Injective (algebraMap A L)) :
    Algebra.FormallySmooth A L := by
  let K := FractionRing A
  let fractionAction : Algebra K L := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have tower : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsFractionRing.lift_algebraMap hinj a).symm
  have localizationSmooth : Algebra.FormallySmooth A K :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have algebraic : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L :=
    hs.isAlgebraic_field
  have fieldSmooth : Algebra.FormallySmooth K L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact Algebra.FormallySmooth.comp A K L

private theorem liftCompatible {W A B L : Type*} [CommRing W] [CommRing A] [CommRing B]
    [Field L] [CharZero L] [IsDomain W] (i : W →+* L) (hi : Function.Injective i)
    (j : W →+* A) (f : A →+* B) (hf : Function.Surjective f) (a : L →+* B)
    (h : ∀ w, a (i w) = f (j w)) :
    ∃ g : L →+* AdicCompletion (RingHom.ker f) A,
      (∀ x, f.kerLift (AdicCompletion.evalOneₐ _ (g x)) = a x) ∧
      ∀ w, g (i w) = algebraMap A _ (j w) := by
  let sourceAlgebra := i.toAlgebra
  let targetAlgebra := j.toAlgebra
  have smooth : Algebra.FormallySmooth W L := formallySmooth_of_injective hi
  let e := RingHom.quotientKerEquivOfSurjective hf
  let q : L →ₐ[W] A ⧸ RingHom.ker f :=
    { __ := e.symm.toRingHom.comp a
      commutes' := fun w ↦ e.symm_apply_eq.mpr (h w) }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq q
  refine ⟨g.toRingHom, fun x ↦ ?_, g.commutes⟩
  exact (congrArg e (AlgHom.congr_fun hg x)).trans (e.apply_symm_apply (a x))

private theorem wittMap_injective {p : ℕ} [hp : Fact p.Prime] {k L : Type*}
    [Field k] [CharP k p] [PerfectRing k p] [Field L] [CharZero L] (i : WittVector p k →+* L) :
    Function.Injective i := by
  refine (injective_iff_map_eq_zero i).2 fun w hw ↦ ?_
  by_contra hn
  obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hn
  rw [map_mul, map_pow, map_natCast] at hw
  exact (mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (u.isUnit.map i).ne_zero) hw

/-- Let `P` be a perfectoid pair satisfying `IntegralPeriodInput p P` for a prime `p`. Let `k` be
a perfect field of characteristic `p` and `L` a characteristic-zero field, with maps from `W(k)`
to `L` and to the `Ainf` of `P`. If an `L`-action on `P.ring` agrees with the latter map after
theta on all Witt scalars, it lifts to `DeRhamPlus p P` and restricts there to the given Witt
map followed by `AinfToDeRham`. -/
theorem exists_wittCompatibleLift (p : ℕ) [Fact p.Prime]
    (P : PerfectoidPair p) [IntegralPeriodInput p P]
    {k L : Type*} [Field k] [CharP k p] [PerfectRing k p] [Field L] [CharZero L]
    (i : WittVector p k →+* L) (j : WittVector p k →+* Ainf p P) (a : L →+* P.ring)
    (h : ∀ w, a (i w) = thetaPlusToRing p P (AinfToDeRham p P (j w))) :
    ∃ g : L →+* DeRhamPlus p P, (thetaPlusToRing p P).comp g = a ∧
      ∀ w, g (i w) = AinfToDeRham p P (j w) := by
  let e := rationalPlusEquiv p P
  let j' := (algebraMap (Ainf p P) (PreDeRham p P)).comp j
  have square (w) : e.symm (a (i w)) = thetaInvertP p P (j' w) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans ((h w).trans
      (congrArg e (RingHom.congr_fun (thetaPlus_unit p P) (j' w))))
  have localized : IsLocalization ((Submonoid.powers (p : Ainf p P)).map (theta p P))
      (RationalPlus p P) := by
    rw [Submonoid.map_powers, map_natCast]
    infer_instance
  obtain ⟨g, hg, hw⟩ := liftCompatible i (wittMap_injective i) j' (thetaInvertP p P)
    (IsLocalization.map_surjective_of_surjective (Submonoid.powers (p : Ainf p P))
      (PreDeRham p P) (RationalPlus p P)
      (show Function.Surjective (theta p P) from
        surjective_fontaineTheta (IntegralPeriodInput.frobenius (P := P))))
    (e.symm.toRingHom.comp a) square
  exact ⟨g, RingHom.ext fun x ↦ (congrArg e (hg x)).trans (e.apply_symm_apply _), hw⟩

end MathlibExt.AlgebraicGeometry.AffinoidPeriodRings

namespace WantedExt.AlgebraicGeometry.UntiltingDivisors

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)
  {S : Base p C} (T : Untilting p C S)

/-- The original finite local-field scalars have their theta- and Cohen-normalized lift. The
untilt lies over `E`: its integral `E`-action agrees after theta with the marked residue action on
the Cohen--Witt scalars (`Untilting.residue_compatible`), which the lift extends. -/
public def scalarLift : ScalarLift p C S T := by
  apply Classical.choice
  let residueChar := C.residueCharacteristic
  let j := (WittVector.map (p := p) T.marking.toRingHom).comp
    (WittVector.map (algebraMap (Residue p E) S.pair.plus))
  obtain ⟨g, hg, hw⟩ := exists_wittCompatibleLift p T.affine.pair
    ((𝒪[E.field]).subtype.comp C.cohen) j (algebraMap E.field T.affine.pair.ring)
    T.residue_compatible
  exact ⟨⟨g, hg, fun w ↦ (hw w).symm⟩⟩

end WantedExt.AlgebraicGeometry.UntiltingDivisors
