/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
import MathlibExt.AlgebraicGeometry.LocalFieldUniformizer
import MathlibExt.RingTheory.AdicCompletion.Localization
import MathlibExt.RingTheory.Perfectoid.Functoriality
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.WittVector.Compare

/-!
# Relative period completion

The marked period embedding identifies the relative theta-adic completion with the native
positive de Rham period ring, matching the kernels of the projections at every level.

The extension of the second tensor factor to the coefficient field adapts the localization
argument in `MathlibExt.AlgebraicGeometry.LocalCoefficientScalarFrames.chartScalars_integral`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.UntiltingDivisors

open MathlibExt.AlgebraicGeometry.LocalWittCoefficientFields
open MathlibExt.AlgebraicGeometry.RelativeFarguesFontaineRings
open MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels
open MathlibExt.AlgebraicGeometry.AffinoidPeriodRings
open MathlibExt.AlgebraicGeometry
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime] {E : MixedField p} (C : CoefficientData p E)

-- Both maps from the p-adic integers into the valuation ring agree on the natural
-- approximants, hence modulo every power of the maximal ideal.
private theorem cohen_contains_padic (x : ℤ_[p]) :
    ∃ w, (C.cohen w : E.field) = algebraMap ℚ_[p] E.field (algebraMap ℤ_[p] ℚ_[p] x) := by
  let := C.residueCharacteristic
  let w := (WittVector.map (p := p) (ZMod.castHom (dvd_refl p) (Residue p E))).comp
    (WittVector.fromPadicInt p)
  let j := (algebraMap ℚ_[p] E.field).comp (algebraMap ℤ_[p] ℚ_[p])
  have hj : ∀ a, j a ∈ 𝒪[E.field] := by
    intro a
    refine PadicInt.denseRange_natCast.induction_on a ?_ ?_
    · have hc : IsClosed (𝒪[E.field] : Set E.field) :=
        (IsNonarchimedeanLocalField.isCompact_closedBall E.field 1).isClosed
      exact hc.preimage (E.continuous_padic.comp (continuous_subtype_val (X := ℚ_[p])))
    · intro n
      rw [map_natCast]
      exact natCast_mem _ _
  let g := j.codRestrict 𝒪[E.field] hj
  let f := C.cohen.comp w
  refine ⟨w x, congrArg Subtype.val (show f x = g x from ?_)⟩
  let m := IsLocalRing.maximalIdeal (Integers p E)
  have hp : (p : Integers p E) ∈ m := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero (Residue p E) p
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing m
    Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  intro n
  have h (u : ℤ_[p] →+* Integers p E) : u x - ↑(x.appr n) ∈ m ^ n := by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
    rw [← map_natCast u, ← map_sub, hb, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)
  simpa only [sub_sub_sub_cancel_right] using (m ^ n).sub_mem (h f) (h g)

-- Agreement on the Cohen scalars gives agreement on Q_p. The finite separable extension
-- E / Q_p then has unique lifts through nilpotent thickenings.
private theorem scalar_ext {D : Type} [CommRing D] (K : Ideal D) (hK : IsNilpotent K)
    (u v : E.field →+* D) (hw : ∀ w, u (C.cohen w : E.field) = v (C.cohen w : E.field))
    (he : ∀ a, u a - v a ∈ K) : u = v := by
  have hq : u.comp (algebraMap ℚ_[p] E.field) = v.comp (algebraMap ℚ_[p] E.field) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨w, hw'⟩ := cohen_contains_padic p C x
    simpa only [RingHom.comp_apply, ← hw'] using hw w
  let := (u.comp (algebraMap ℚ_[p] E.field)).toAlgebra
  let u' : E.field →ₐ[ℚ_[p]] D := { __ := u, commutes' := fun _ ↦ rfl }
  let v' : E.field →ₐ[ℚ_[p]] D := { __ := v, commutes' := RingHom.congr_fun hq.symm }
  have := Algebra.FormallyUnramified.of_isSeparable ℚ_[p] E.field
  have h : u' = v' := Algebra.FormallyUnramified.ext K hK fun a ↦ Ideal.Quotient.eq.mpr (he a)
  exact congrArg AlgHom.toRingHom h

section Ramified

open RelativeWittLoopTests

variable (R : PerfectAlgebra p (Residue p E))

private def wittFactor : WittVector p R.obj →+* RamifiedRational p C R := by
  letI := coefficientAlgebra p C
  letI := wittAlgebra p (Residue p E) R
  exact (algebraMap (RamifiedWitt p C R) _).comp Algebra.TensorProduct.includeLeftRingHom

-- The second tensor factor extends to E because the ramified uniformizer was inverted.
private theorem ramified_factors :
    IsUnit (p : RamifiedRational p C R) ∧
    ∀ {D : Type} [CommRing D] (K : Ideal D), IsNilpotent K →
      ∀ u v : RamifiedRational p C R →+* D,
        (∀ w, u (wittFactor p C R w) = v (wittFactor p C R w)) →
        (∀ b, u b - v b ∈ K) → u = v := by
  let := coefficientAlgebra p C
  let := wittAlgebra p (Residue p E) R
  let j := algebraMap (RamifiedWitt p C R) (RamifiedRational p C R)
  let r := coefficient p (Residue p E) (Integers p E) R
  have hu : IsUnit ((j.comp r) C.uniformizer) :=
    IsLocalization.Away.algebraMap_isUnit (S := RamifiedRational p C R) (r C.uniformizer)
  let F := LocalFieldUniformizer.localFieldIntegers p C
  let e := (Localization.awayLift (j.comp r) C.uniformizer hu).comp F.localization.symm.toRingHom
  have he (b : Integers p E) : e (b : E.field) = j (r b) := by
    change IsLocalization.Away.lift C.uniformizer hu (F.localization.symm (b : E.field)) = _
    rw [← F.normalized b, F.localization.symm_apply_apply, IsLocalization.Away.lift_eq]
    rfl
  constructor
  · rw [← map_natCast e]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).map e
  intro D _ K hK u v hw hk
  have hs : u.comp e = v.comp e := by
    apply scalar_ext p C K hK _ _ _ (fun a ↦ hk (e a))
    intro w
    have hbal : j (r (C.cohen w)) = wittFactor p C R (wittScalars p (Residue p E) R w) := by
      apply congrArg j
      exact (Algebra.TensorProduct.includeRight (A := WittVector p R.obj)
        (B := Integers p E) (R := WittVector p (Residue p E))).commutes w
    change u (e (C.cohen w : E.field)) = v (e (C.cohen w : E.field))
    rw [he, hbal]
    exact hw _
  apply IsLocalization.ringHom_ext (Submonoid.powers (r C.uniformizer))
  apply Algebra.TensorProduct.ringHom_ext
  · exact RingHom.ext hw
  · refine RingHom.ext fun b ↦ ?_
    change u (j (r b)) = v (j (r b))
    rw [← he]
    exact RingHom.congr_fun hs _

end Ramified

section Completion

open AdicCompletion hiding map_zero
open MathlibExt.RingTheory.AdicCompletionMaps

variable {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
  (f : B →+* AdicCompletion I A)
  (hJ : ∀ b, b ∈ J ↔ evalOneₐ I (f b) = 0)

-- A common representative at levels n and one, including when n = 0.
private theorem representative (x : AdicCompletion I A) (n : ℕ) :
    ∃ a : A, Ideal.Quotient.mk (I ^ n) a = evalₐ I n x ∧
      Ideal.Quotient.mk I a = evalOneₐ I x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n + 1) x)
  refine ⟨a, ?_, ?_⟩
  · rw [← factorPow_evalₐ I n.le_succ, ← ha, Ideal.Quotient.factor_mk]
  · rw [← factorₐ_evalₐ_one, ← factorPow_evalₐ I (Nat.succ_pos n), ← ha,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]

include hJ in
private theorem level_continuous (n : ℕ) :
    J ^ n ≤ RingHom.ker ((evalₐ I n).toRingHom.comp f) := by
  let q := Ideal.Quotient.mk (I ^ n)
  have h : J.map ((evalₐ I n).toRingHom.comp f) ≤ I.map q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    obtain ⟨a, ha, ha'⟩ := representative I (f b) n
    change evalₐ I n (f b) ∈ I.map q
    rw [← ha]
    exact Ideal.mem_map_of_mem q (Ideal.Quotient.eq_zero_iff_mem.mp
      (ha'.trans ((hJ b).mp hb)))
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  exact bot_unique ((pow_le_pow_left' h n).trans (by
    rw [← Ideal.map_pow, Ideal.map_quotient_self]))

-- If B is rigid under nilpotent thickenings over A, any extension f of the completion
-- unit induces a filtered isomorphism for the preimage of the first filtration ideal.
include hJ in
private theorem completion_equiv (i : A →+* B) (hi : ∀ a, f (i a) = of I A a)
    (rigid : ∀ {D : Type} [CommRing D] (K : Ideal D), IsNilpotent K →
      ∀ u v : B →+* D, (∀ a, u (i a) = v (i a)) → (∀ b, u b - v b ∈ K) → u = v) :
    ∃ e : AdicCompletion J B ≃+* AdicCompletion I A,
      e.toRingHom.comp (algebraMap _ _) = f ∧
      ∀ n, Ideal.comap e.toRingHom (RingHom.ker (evalₐ I n).toRingHom) =
        RingHom.ker (evalₐ J n).toRingHom := by
  have h : I.map i ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ (hJ _).mpr ?_
    rw [hi, evalOneₐ_of]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let G := mapRingHom I J i h
  -- The two maps out of B agree on A and modulo J. Rigidity gives equality modulo J^n.
  have hG (n : ℕ) (b : B) : evalₐ J n (G (f b)) = Ideal.Quotient.mk (J ^ n) b := by
    let q := Ideal.Quotient.mk (J ^ n)
    refine RingHom.congr_fun (rigid (J.map q) ⟨n, ?_⟩
      ((evalₐ J n).toRingHom.comp (G.comp f)) q ?_ ?_) b
    · rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
    · intro a
      change evalₐ J n (mapRingHom I J i h (f (i a))) = _
      rw [hi, mapRingHom_of, evalₐ_of]
    · intro y
      obtain ⟨a, ha, ha'⟩ := representative I (f y) n
      change evalₐ J n (mapRingHom I J i h (f y)) - q y ∈ J.map q
      rw [evalₐ_mapRingHom, ← ha, quotientMap_mk]
      change q (i a) - q y ∈ J.map q
      rw [← map_sub]
      apply Ideal.mem_map_of_mem
      rw [hJ, map_sub, map_sub, hi, evalOneₐ_of, sub_eq_zero]
      exact ha'
  let level (n : ℕ) := Ideal.Quotient.lift (J ^ n) ((evalₐ I n).toRingHom.comp f)
    (fun _ hb ↦ level_continuous I J f hJ n hb)
  let F := liftRingHom I (fun n ↦ (level n).comp (evalₐ J n).toRingHom) (by
    intro m n hmn
    refine RingHom.ext fun x ↦ ?_
    change Ideal.Quotient.factorPow I hmn (level n (evalₐ J n x)) = level m (evalₐ J m x)
    rw [← factorPow_evalₐ J hmn]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
    rw [← hb, Ideal.Quotient.factor_mk]
    exact factorPow_evalₐ I hmn (f b))
  have hF (n : ℕ) (x : AdicCompletion J B) : evalₐ I n (F x) = level n (evalₐ J n x) :=
    evalₐ_liftRingHom I _ _ n x
  have hFG : F.comp G = RingHom.id _ := by
    refine RingHom.ext fun x ↦ ext_evalₐ fun n ↦ ?_
    change evalₐ I n (F (mapRingHom I J i h x)) = evalₐ I n x
    rw [hF, evalₐ_mapRingHom]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    rw [← ha, quotientMap_mk]
    change evalₐ I n (f (i a)) = _
    rw [hi, evalₐ_of]
  have hGF : G.comp F = RingHom.id _ := by
    refine RingHom.ext fun x ↦ ext_evalₐ fun n ↦ ?_
    change evalₐ J n (mapRingHom I J i h (F x)) = evalₐ J n x
    rw [evalₐ_mapRingHom, hF]
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalₐ J n x)
    rw [← hb]
    exact (evalₐ_mapRingHom I J i h n (f b)).symm.trans (hG n b)
  refine ⟨RingEquiv.ofRingHom F G hFG hGF, ?_, ?_⟩
  · refine RingHom.ext fun b ↦ ext_evalₐ fun n ↦ ?_
    change evalₐ I n (F (of J B b)) = _
    rw [hF, evalₐ_of]
    rfl
  · intro n
    refine Ideal.ext fun x ↦ ?_
    change evalₐ I n (F x) = 0 ↔ evalₐ J n x = 0
    constructor
    · intro hx
      have hgf : mapRingHom I J i h (F x) = x := RingHom.congr_fun hGF x
      rw [← hgf, evalₐ_mapRingHom, hx, map_zero]
    · intro hx
      rw [hF, hx, map_zero]

end Completion

variable {S : Base p C} (T : Untilting p C S) (L : ScalarLift p C S T)

private theorem period_on_witt (w : WittVector p S.pair.plus) :
    rationalPeriodEmbedding p C T L (wittFactor p C (residueTest p C S) w) =
      AinfToDeRham p T.affine.pair (WittVector.map T.marking.toRingHom w) := by
  let := coefficientAlgebra p C
  change IsLocalization.Away.lift (S := Localization.Away (prime p C S))
    (prime p C S) (periodEmbedding_prime_unit p C T L)
    (algebraMap _ (Localization.Away (prime p C S))
      (RelativeWittLoopTests.tensor p (Residue p E) (Integers p E) (residueTest p C S) w 1)) = _
  rw [IsLocalization.Away.lift_eq, periodEmbedding_tensor]
  change wittEmbedding p C S T w * L.map 1 = _
  rw [map_one, mul_one]
  rfl

private theorem relative_kernel (b : RamifiedRational p C (residueTest p C S)) :
    b ∈ RingHom.ker (relativeTheta p C T L) ↔
      AdicCompletion.evalOneₐ (deRhamIdeal p T.affine.pair)
        (rationalPeriodEmbedding p C T L b) = 0 := by
  let P := T.affine.pair
  change rationalPlusEquiv p P ((thetaInvertP p P).kerLift
    (AdicCompletion.evalOneₐ (deRhamIdeal p P) (rationalPeriodEmbedding p C T L b))) = 0 ↔ _
  rw [map_eq_zero_iff _ (rationalPlusEquiv p P).injective,
    map_eq_zero_iff _ (RingHom.kerLift_injective _)]

-- Use the inverse marking on Witt vectors, then invert p in the ramified ring.
private theorem comparison_exists : Nonempty (CompletionComparison p C T L) := by
  obtain ⟨hp, rigid⟩ := ramified_factors p C (residueTest p C S)
  let j := (wittFactor p C (residueTest p C S)).comp (WittVector.map T.marking.symm.toRingHom)
  have hu : IsUnit (j (p : Ainf p T.affine.pair)) := by rwa [map_natCast]
  let i := Localization.awayLift j (p : Ainf p T.affine.pair) hu
  have hi : (rationalPeriodEmbedding p C T L).comp i = completionUnit p T.affine.pair := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p T.affine.pair))
    refine RingHom.ext fun w ↦ ?_
    change rationalPeriodEmbedding p C T L (IsLocalization.Away.lift _ hu
      (algebraMap (Ainf p T.affine.pair) (PreDeRham p T.affine.pair) w)) = _
    rw [IsLocalization.Away.lift_eq]
    change rationalPeriodEmbedding p C T L (wittFactor p C (residueTest p C S)
      (WittVector.map T.marking.symm.toRingHom w)) = _
    rw [period_on_witt p C T L (WittVector.map T.marking.symm.toRingHom w),
      ← RingHom.comp_apply (WittVector.map T.marking.toRingHom),
      ← WittVector.map_comp, RingEquiv.toRingHom_comp_symm_toRingHom, WittVector.map_id]
    rfl
  have hi' (w : WittVector p S.pair.plus) : i (algebraMap _ (PreDeRham p T.affine.pair)
      (WittVector.map T.marking.toRingHom w)) = wittFactor p C (residueTest p C S) w := by
    unfold i Localization.awayLift
    rw [IsLocalization.Away.lift_eq]
    change wittFactor p C (residueTest p C S) (WittVector.map T.marking.symm.toRingHom
      (WittVector.map T.marking.toRingHom w)) = _
    rw [← RingHom.comp_apply (WittVector.map T.marking.symm.toRingHom),
      ← WittVector.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom, WittVector.map_id]
    rfl
  obtain ⟨e, he, hf⟩ := completion_equiv (deRhamIdeal p T.affine.pair)
    (RingHom.ker (relativeTheta p C T L)) (rationalPeriodEmbedding p C T L)
    (relative_kernel p C T L) i (RingHom.congr_fun hi) (by
      intro D _ K hK u v hw hk
      apply rigid K hK u v _ hk
      intro w
      exact (congrArg u (hi' w)).symm.trans ((hw _).trans (congrArg v (hi' w))))
  exact ⟨⟨e, he, hf⟩⟩

/-- Compare the actual relative theta-kernel completion to native B_dR-plus at every level. -/
public def relativePeriodCompletion (L : ScalarLift p C S T) :
    MathlibExt.AlgebraicGeometry.MarkedUntiltingPeriodModels.CompletionComparison p C T L :=
  Classical.choice (comparison_exists p C T L)

end WantedExt.AlgebraicGeometry.UntiltingDivisors
