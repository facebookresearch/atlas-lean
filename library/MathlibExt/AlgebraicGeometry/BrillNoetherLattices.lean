/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.CurveAdeles.Degree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic
import MathlibExt.Algebra.Smooth.Localization
import MathlibExt.AlgebraicGeometry.ArithmeticCurveClassification
import MathlibExt.AlgebraicGeometry.SchemeModulesIsFrameOn
import MathlibExt.Topology.KrullDimensionOne

@[expose] public noncomputable section

/-!
# Idele lattices and point conditions on a curve

On an integral proper curve over a field, each idele for the local rings of the curve gives a
line bundle whose degree and dimension of global sections equal the idele degree and the nullity
of its adelic map, respectively. If the curve is smooth and the field is algebraically closed,
every point whose stalk is not a field carries a point condition. When global functions are
constant, the degree and the dimension of the section space determine the rank and the nullity
of the principal-parts map of an effective lattice.
-/

open CurveAdeles.Internal (structureModule_index krullDimLE_one_stalk)

open CurveAdeles.IsAdelic.Internal (finite_ker_coker)

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ

private theorem eval_idele_inv (a : J) (x : X) : a.val.val x * a.inv.val x = 1 :=
  congrArg (fun b : adeles O ↦ b.val x) a.val_inv

private theorem eval_idele_ne (a : J) (x : X) : a.val.val x ≠ 0 :=
  left_ne_zero_of_mul (by rw [eval_idele_inv hf a x]; exact one_ne_zero :
    a.val.val x * a.inv.val x ≠ 0)

private def bounded (a : J) (U : X.Opens) : Submodule Γ(X, U) Γ(rationalFunctions X, U) where
  carrier := {s | ∀ x (hx : x ∈ U),
    a.inv.val x * (@rationalFunctionsEquiv X _ U ⟨⟨x, hx⟩⟩) s ∈ O x}
  zero_mem' := by
    intro x hx
    rw [map_zero, mul_zero]
    exact zero_mem _
  add_mem' := by
    intro s t hs ht x hx
    rw [map_add, mul_add]
    exact add_mem (hs x hx) (ht x hx)
  smul_mem' := by
    intro r s hs x hx
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    rw [map_smul, Algebra.smul_def, mul_left_comm]
    exact mul_mem (show algebraMap Γ(X, U) X.functionField r ∈ O x from
      ⟨X.presheaf.germ U x hx r, X.algebraMap_germ_eq_germToFunctionField hx r⟩) (hs x hx)

private def idealSheaf (a : J) : (rationalFunctions X).Submodule where
  obj U := bounded hf a U.unop
  map {U V} i := by
    intro s hs x hx
    have : Nonempty V.unop := ⟨⟨x, hx⟩⟩
    have : Nonempty U.unop := ⟨⟨x, i.unop.le hx⟩⟩
    have h := hs x (i.unop.le hx)
    rw [← rationalFunctionsEquiv_map i.unop s] at h
    exact h
  isSheaf {U} s hs := by
    intro x hx
    obtain ⟨W, i, hi, hxW⟩ := hs x hx
    have : Nonempty W := ⟨⟨x, hxW⟩⟩
    have : Nonempty U.unop := ⟨⟨x, hx⟩⟩
    rw [← rationalFunctionsEquiv_map i s]
    exact hi x hxW

variable [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)

include hdim in
omit [NoetherianSpace X] in
private theorem near_integral (b : adeles O) (x : X) (hx : b.val x ∈ O x) :
    ∃ U : X.Opens, x ∈ U ∧ ∀ y ∈ U, b.val y ∈ O y := by
  let S : Set X := {y | b.val y ∉ O y}
  have hs : S.Finite := b.property
  have hc : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    refine hs.isClosed_biUnion fun y hy ↦ ?_
    refine (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one
      hdim y).resolve_right ?_
    rintro rfl
    exact hy (by rw [localRings_genericPoint]; exact Algebra.mem_top)
  exact ⟨⟨Sᶜ, hc.isOpen_compl⟩, not_not.mpr hx, fun _ hy ↦ not_not.mp hy⟩

include hdim in
private theorem lattice_iff (a : J) (x : X) (g : X.functionField) :
    g ∈ lattice (idealSheaf hf a).ι x ↔ ∃ o ∈ O x, g = a.val.val x * o := by
  constructor
  · rintro ⟨U, hx, t, ht⟩
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have h := t.property x hx
    change t.val = (rationalFunctionsEquiv U).symm g at ht
    change a.inv.val x * rationalFunctionsEquiv U t.val ∈ O x at h
    rw [ht, LinearEquiv.apply_symm_apply] at h
    exact ⟨_, h, by rw [← mul_assoc, eval_idele_inv, one_mul]⟩
  · rintro ⟨o, ho, rfl⟩
    let b := a.inv * constants (finite_notMem_localRings hf hdim) (a.val.val x * o)
    have hb : b.val x ∈ O x := by
      change a.inv.val x * (a.val.val x * o) ∈ O x
      rw [mul_left_comm, ← mul_assoc, eval_idele_inv, one_mul]
      exact ho
    obtain ⟨U, hx, hU⟩ := near_integral hf hdim b x hb
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine ⟨U, hx, ⟨(rationalFunctionsEquiv U).symm (a.val.val x * o), ?_⟩, rfl⟩
    intro y hy
    rw [LinearEquiv.apply_symm_apply]
    exact hU y hy

include hdim in
private theorem idealSheaf_line (a : J) : IsLineBundle (idealSheaf hf a).toSheafOfModules := by
  intro x
  let v := a.val.val x
  let w := a.inv.val x
  have hvw : v * w = 1 := eval_idele_inv hf a x
  let c := constants (finite_notMem_localRings hf hdim)
  obtain ⟨U, hxU, hU⟩ := near_integral hf hdim (a.inv * c v) x (by
    change w * v ∈ O x
    rw [mul_comm, hvw]; exact one_mem _)
  obtain ⟨V, hxV, hV⟩ := near_integral hf hdim (a.val * c w) x (by
    change v * w ∈ O x
    rw [hvw]; exact one_mem _)
  let T := U ⊓ V
  have hxT : x ∈ T := ⟨hxU, hxV⟩
  have : Nonempty T := ⟨⟨x, hxT⟩⟩
  let L : X.Modules := (idealSheaf hf a).toSheafOfModules
  let s : Γ(L, T) := ⟨(rationalFunctionsEquiv T).symm v, by
    intro y hy
    rw [LinearEquiv.apply_symm_apply]
    exact hU y hy.1⟩
  suffices hs : Scheme.Modules.IsFrameOn (M := L) s T from
    ⟨T, hxT, hs.nonempty_pullback_iso_unit T le_rfl le_rfl⟩
  intro W hWT _
  by_cases hW : Nonempty W
  · have eq (r : Γ(X, W)) : rationalFunctionsEquiv W
        ((r • L.presheaf.map (homOfLE hWT).op s : Γ(L, W)).val) =
        X.germToFunctionField W r * v := by
      change rationalFunctionsEquiv W (r • (rationalFunctions X).presheaf.map (homOfLE hWT).op
        ((rationalFunctionsEquiv T).symm v)) = _
      rw [map_smul, rationalFunctionsEquiv_map, LinearEquiv.apply_symm_apply]
      rfl
    constructor
    · intro r t e
      have hh := (eq r).symm.trans ((congrArg (fun z : Γ(L, W) ↦
        rationalFunctionsEquiv W z.val) e).trans (eq t))
      exact X.germToFunctionField_injective W (mul_right_cancel₀ (eval_idele_ne hf a x) hh)
    · intro z
      let g := rationalFunctionsEquiv W z.val
      have reg : ∀ y ∈ W, g * w ∈ O y := by
        intro y hy
        have h1 : a.inv.val y * g ∈ O y := z.property y hy
        have h2 : a.val.val y * w ∈ O y := hV y (hWT hy).2
        have h3 := mul_mem h2 h1
        rwa [mul_mul_mul_comm, eval_idele_inv, one_mul, mul_comm w] at h3
      obtain ⟨r, hr⟩ :=
        _root_.WantedExt.AlgebraicGeometry.HermitianModels.Internal.exists_germToFunctionField_eq
        W (g * w) reg
      refine ⟨r, Subtype.ext ((rationalFunctionsEquiv W).injective ((eq r).trans ?_))⟩
      rw [hr, mul_assoc, mul_comm w, hvw, mul_one]
  · have hR : Subsingleton Γ(X, W) := ⟨fun _ _ ↦ TopCat.Presheaf.section_ext X.sheaf _ _ _
      fun y hy ↦ absurd ⟨⟨y, hy⟩⟩ hW⟩
    have hM : Subsingleton Γ(rationalFunctions X, W) := subsingleton_rationalFunctions hW
    exact ⟨fun _ _ _ ↦ hR.elim _ _, fun z ↦ ⟨0, Subtype.ext (hM.elim _ _)⟩⟩

omit [NoetherianSpace X] in
-- Realization on an integral proper curve, with equality of degree and section dimension.
theorem realize_idele [IsProperCurve f] (a : J) : ∃ (L : X.Modules) (hL : IsLineBundle L),
    degree f L hL = ((isAdelic_localRings hf).degree a).toAdd ∧
    Module.finrank k (cohomology f L 0) = Module.finrank k
      (LinearMap.ker (adelicMap (isAdelic_localRings hf).finite_notMem a.val)) := by
  have hdim' := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  let L : X.Modules := (idealSheaf hf a).toSheafOfModules
  let ι : L ⟶ rationalFunctions X := (idealSheaf hf a).ι
  have : Mono ι := by
    refine ⟨fun g h hgh ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_⟩
    ext t
    exact Subtype.ext (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U t) hgh)
  have ha : ∀ x g, g ∈ lattice ι x ↔ ∃ o ∈ O x, g = a.val.val x * o := lattice_iff hf hdim' a
  refine ⟨L, idealSheaf_line hf hdim' a, ?_, ?_⟩
  · rw [degree_eq_finrankEuler01_sub f L, finrankEuler01_eq_index hf hdim' ι ha,
      (structureModule_index hf hdim').1, IsAdelic.toAdd_degree]
  · obtain ⟨e⟩ := nonempty_cohomology_zero_equiv hf hdim' ι ha
    exact e.finrank_eq

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ

-- A point condition specified by an integral idele and its evaluation map.
structure Condition where
  t : J
  c : ∀ x, O x
  integral : t.val = integralAdele c
  ev : (∀ x, O x) →ₗ[k] k
  onto : Function.Surjective ev
  zero_iff : ∀ z, ev z = 0 ↔ ∃ y, c * y = z

omit [Algebra k X.functionField] in
private theorem point_exists [IsProperCurve f] : ∃ x : X, ¬ IsField (X.presheaf.stalk x) := by
  by_contra! h
  have eq (x : X) : x = genericPoint X := by
    let := (h x).toField
    have hsub : Subsingleton (Spec (X.presheaf.stalk x)) := by
      refine ⟨fun p q ↦ PrimeSpectrum.ext ?_⟩
      exact ((Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top).trans
        ((Ideal.eq_bot_or_top _).resolve_right q.isPrime.ne_top).symm
    have hr : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact genericPoint_specializes _
    obtain ⟨y, hy⟩ := hr
    rw [← hy, Subsingleton.elim y (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]
  have : Subsingleton X := ⟨fun x y ↦ (eq x).trans (eq y).symm⟩
  have hdim := topologicalKrullDim_zero_of_discreteTopology X
  rw [IsProperCurve.topologicalKrullDim_eq_one f] at hdim
  exact absurd hdim (by decide)

omit [Algebra k X.functionField] in
omit [IsIntegral X] in
private theorem normal_stalk [SmoothOfRelativeDimension 1 f] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let z : U := ⟨x, hx⟩
  have := SmoothOfRelativeDimension.smooth 1 f
  let : Algebra Γ(X, U) (X.presheaf.stalk (z : X)) := (X.presheaf.germ U _ z.2).hom.toAlgebra
  have loc : IsLocalization.AtPrime (X.presheaf.stalk (z : X)) (hU.primeIdealOf z).asIdeal :=
    hU.isLocalization_stalk z
  let φ := f.appLE ⊤ U (by simp)
  let σ := (Scheme.ΓSpecIso (.of k)).inv
  let := (φ.hom.comp σ.hom).toAlgebra
  have : Algebra.Smooth k Γ(X, U) := by
    apply RingHom.smooth_algebraMap.mp
    exact (RingHom.Smooth.respectsIso.cancel_left_isIso σ φ).mpr
      (Smooth.smooth_appLE f (isAffineOpen_top _) hU _)
  exact (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime k
    Γ(X, U) (hU.primeIdealOf z).asIdeal (X.presheaf.stalk (z : X))).2

variable [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

-- The valuation alternative in the function field of a smooth proper integral curve.
theorem local_val (x : X) (g : X.functionField) : g ∈ O x ∨ g⁻¹ ∈ O x := by
  have hV : ValuationRing (X.presheaf.stalk x) := by
    by_cases h : IsField (X.presheaf.stalk x)
    · let := h.toField; infer_instance
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have := krullDimLE_one_stalk (IsProperCurve.topologicalKrullDim_eq_one f).le x
    have := normal_stalk (f := f) x
    have hD : IsDedekindDomain (X.presheaf.stalk x) := {
      maximalOfPrime := fun hne hprime ↦ hprime.isMaximal_of_ne_bot hne }
    exact ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk x) h).out 3 2).mp hD
  exact ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) g

private theorem uniformizer (x : X) (hx : ¬ IsField (X.presheaf.stalk x)) :
    ∃ p : O x, p ≠ 0 ∧ (Ideal.span {p}).IsPrime := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := krullDimLE_one_stalk (IsProperCurve.topologicalKrullDim_eq_one f).le x
  have := normal_stalk (f := f) x
  have hD : IsDedekindDomain (X.presheaf.stalk x) := {
    maximalOfPrime := fun hne hprime ↦ hprime.isMaximal_of_ne_bot hne }
  have hP := ((IsDiscreteValuationRing.TFAE (X.presheaf.stalk x) hx).out 3 5).mp hD
  obtain ⟨p, hp⟩ := hP.principal
  have hp0 : p ≠ 0 := fun h ↦ hx <| IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    (hp.trans (Ideal.span_singleton_eq_bot.mpr h))
  let φ := algebraMap (X.presheaf.stalk x) X.functionField
  let e : X.presheaf.stalk x ≃+* O x := RingEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h ↦ IsFractionRing.injective _ X.functionField (congrArg Subtype.val h),
     φ.rangeRestrict_surjective⟩
  refine ⟨e p, (map_ne_zero_iff e e.injective).mpr hp0, ?_⟩
  have he : Ideal.span {e p} = (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap
      e.symm.toRingHom := by
    ext y
    rw [Ideal.mem_span_singleton, Ideal.mem_comap, hp, Ideal.mem_span_singleton]
    exact (dvd_map_symm e.toMulEquiv).symm
  rw [he]
  infer_instance

omit [SmoothOfRelativeDimension 1 f] in
private theorem residueMap [IsAlgClosed k] (x : X) (p : O x) (hp : p ≠ 0)
    (hP : (Ideal.span {p}).IsPrime) :
    ∃ q : O x →ₐ[k] k, Function.Surjective q ∧ ∀ z, q z = 0 ↔ p ∣ z := by
  let I := Ideal.span {p}
  let q := (Ideal.Quotient.mkₐ k I).toLinearMap
  have hq (z : O x) : q z = 0 ↔ p ∣ z :=
    (Ideal.Quotient.eq_zero_iff_mem (I := I)).trans Ideal.mem_span_singleton
  have he : LinearMap.ker q = LinearMap.range (LinearMap.mulLeft k p) := by
    ext z
    exact hq z |>.trans (exists_congr fun _ ↦ eq_comm)
  have hsur : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k I
  have hfin : Module.Finite k (O x ⧸ LinearMap.ker q) := by
    rw [he]; exact (isAdelic_localRings hf).finite_quotient x p hp
  have hfin' : Module.Finite k (O x ⧸ I) := Module.Finite.equiv (q.quotKerEquivOfSurjective hsur)
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap k (O x ⧸ I))
    (RingHom.finite_algebraMap.mpr hfin').to_isIntegral
  let e := (AlgEquiv.ofBijective (Algebra.ofId k (O x ⧸ I)) hbij).symm
  refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k I), e.surjective.comp hsur, fun z ↦ ?_⟩
  change e (q z) = 0 ↔ _
  rw [← hq z, ← show e (0 : O x ⧸ I) = 0 from map_zero e, e.injective.eq_iff]

-- A point condition concentrated at `x`, with the corresponding residue algebra map.
structure Mark (x : X) extends Condition hf where
  residue : O x →ₐ[k] k
  vanishes : ∀ u, residue u = 0 ↔ c x ∣ u
  away : ∀ y : X, y ≠ x → c y = 1

-- A parameter and residue map at a nonfield stalk on a smooth proper integral curve over an
-- algebraically closed field.
theorem mark_exists [IsAlgClosed k] (x : X) (hx : ¬ IsField (X.presheaf.stalk x)) :
    Nonempty (Mark hf x) := by
  classical
  obtain ⟨p, hp, hp'⟩ := uniformizer hf x hx
  obtain ⟨q, hq, hq'⟩ := residueMap hf x p hp hp'
  let c : ∀ y, O y := Function.update (fun _ ↦ 1) x p
  have hc : c x = p := Function.update_self ..
  have he (y : X) (hy : y ≠ x) : c y = 1 := Function.update_of_ne hy ..
  have hn (y : X) : (c y).val ≠ 0 := by
    by_cases hy : y = x
    · subst y; rw [hc]; exact fun h ↦ hp (Subtype.ext h)
    · rw [he y hy]; exact one_ne_zero
  let d : adeles O := ⟨fun y ↦ (c y).val⁻¹, (Set.finite_singleton x).subset fun y hy ↦ by
    by_contra h
    apply hy
    change (c y).val⁻¹ ∈ O y
    rw [he y h]; simp⟩
  let t : J := ⟨integralAdele c, d, Subtype.ext (funext fun y ↦ mul_inv_cancel₀ (hn y)),
    Subtype.ext (funext fun y ↦ inv_mul_cancel₀ (hn y))⟩
  refine ⟨⟨⟨t, c, rfl, q.toLinearMap ∘ₗ LinearMap.proj x, ?_, ?_⟩, q,
    fun u ↦ by change q u = 0 ↔ c x ∣ u; rw [hc, hq'], he⟩⟩
  · intro y
    obtain ⟨z, rfl⟩ := hq y
    exact ⟨Function.update (fun _ ↦ 0) x z, by simp⟩
  · intro z
    change q (z x) = 0 ↔ _
    rw [hq']
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Function.update z x w, funext fun y ↦ ?_⟩
      by_cases hy : y = x
      · subst y; simp [hc, hw]
      · simp [he y hy, hy]
    · rintro ⟨w, rfl⟩
      simp [hc]

-- A point condition on a smooth proper integral curve over an algebraically closed field.
theorem exists_condition [IsAlgClosed k] : Nonempty (Condition hf) := by
  obtain ⟨x, hx⟩ := point_exists (f := f)
  obtain ⟨p⟩ := mark_exists hf x hx
  exact ⟨p.toCondition⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf

-- The dimension of the space of rational functions in the given lattices.
def hZero (a : J) : ℕ := Module.finrank k (LinearMap.ker (adelicMap (H).finite_notMem a.val))

-- The signed degree of the lattice family.
def deg (a : J) : ℤ := ((H).degree a).toAdd

omit [IsProperCurve f] in
private theorem injective_mul (P : Condition hf) :
    Function.Injective (LinearMap.mulLeft k P.c) := by
  intro x y e
  have e' : P.t.val * integralAdele x = P.t.val * integralAdele y := by
    rw [P.integral, ← map_mul, ← map_mul]; exact congrArg integralAdele e
  have eq := P.t.isUnit.mul_right_inj.mp e'
  exact funext fun i ↦ Subtype.ext (congrArg (fun z : adeles O ↦ z.val i) eq)

private theorem add_condition (P : Condition hf) (a : J) :
    adelicMap (H).finite_notMem (a * P.t).val =
    adelicMap (H).finite_notMem a.val ∘ₗ LinearMap.mulLeft k P.c := by
  rw [Units.val_mul, P.integral]
  ext z
  simp [adelicMap]

-- Degree of the idele of a point condition.
theorem deg_t (P : Condition hf) : deg hf P.t = -1 := by
  let m := LinearMap.mulLeft k P.c
  have hk : LinearMap.ker m = ⊥ := LinearMap.ker_eq_bot.mpr (injective_mul hf P)
  have hr : LinearMap.range m = LinearMap.ker P.ev := by
    ext x; exact (P.zero_iff x).symm
  let e := P.ev.quotKerEquivOfSurjective P.onto
  have hfq : Module.Finite k ((∀ x, O x) ⧸ LinearMap.range m) := by
    rw [hr]; exact Module.Finite.equiv e.symm
  have hfk : Module.Finite k (LinearMap.ker m) := by rw [hk]; infer_instance
  have hm : m.index = -1 := by
    rw [LinearMap.index_eq_finrank_sub, hk, hr, finrank_bot, e.finrank_eq, Module.finrank_self]
    simp
  have h1 := (H).finite_ker
  have h2 := (H).finite_coker
  have he := add_condition hf P 1
  rw [one_mul, Units.val_one] at he
  rw [deg, IsAdelic.toAdd_degree, he, LinearMap.index_comp, hm]
  omega

-- Section dimension under a single point condition.
theorem hZero_mul (P : Condition hf) (a : J) :
    hZero hf (a * P.t) ≤ hZero hf a ∧ hZero hf a ≤ hZero hf (a * P.t) + 1 := by
  let T := adelicMap (H).finite_notMem a.val
  let m := LinearMap.mulLeft k P.c
  let B := P.ev ∘ₗ T.ker.subtype
  let i : LinearMap.ker (T ∘ₗ m) →ₗ[k] LinearMap.ker B :=
    ((m ∘ₗ (T ∘ₗ m).ker.subtype).codRestrict T.ker (fun z ↦ z.property)).codRestrict B.ker
      (fun z ↦ (P.zero_iff _).mpr ⟨z.val, rfl⟩)
  have hi : Function.Bijective i := by
    constructor
    · intro x y e
      exact Subtype.ext (injective_mul hf P (congrArg (fun z : B.ker ↦ z.val.val) e))
    · rintro ⟨⟨z, hz⟩, he⟩
      obtain ⟨y, hy⟩ := (P.zero_iff z).mp he
      change m y = z at hy
      refine ⟨⟨y, show T (m y) = 0 by rw [hy]; exact hz⟩, Subtype.ext (Subtype.ext hy)⟩
  have : Module.Finite k (LinearMap.ker T) := (finite_ker_coker (H) a).1
  have h := B.finrank_range_add_finrank_ker
  have hb := B.range.finrank_le
  rw [Module.finrank_self] at hb
  unfold hZero
  rw [add_condition, (LinearEquiv.ofBijective i hi).finrank_eq]
  change Module.finrank k B.ker ≤ Module.finrank k T.ker ∧
    Module.finrank k T.ker ≤ Module.finrank k B.ker + 1
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus

universe u

variable {k : Type u} [Field k]

private theorem rank_in_quotient {E V : Type u} [AddCommGroup E] [Module k E]
    [AddCommGroup V] [Module k V] (S T : E →ₗ[k] V) [Module.Finite k (V ⧸ S.range)]
    (hst : S.range ≤ T.range) :
    Module.finrank k (S.range.mkQ ∘ₗ T).range + Module.finrank k (V ⧸ T.range) =
      Module.finrank k (V ⧸ S.range) := by
  let F := Submodule.factor hst
  have hf : Function.Surjective F := Submodule.factor_surjective hst
  have he : (S.range.mkQ ∘ₗ T).range = F.ker := by
    ext x
    obtain ⟨z, rfl⟩ := S.range.mkQ_surjective x
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self T w)
    · intro h
      obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero T.range).mp h
      exact ⟨w, rfl⟩
  rw [he, add_comm, ← (F.quotKerEquivOfSurjective hf).finrank_eq,
    Submodule.finrank_quotient_add_finrank]

variable {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)

-- Effectivity expressed by integrality of the inverse idele.
def ContainsUnit (a : J) : Prop := ∃ z : ∀ x, O x, integralAdele z = a.inv

-- The image of the principal parts with poles bounded by `a` in the space of obstructions.
def principalImage (a : J) := LinearMap.range ((T 1).range.mkQ ∘ₗ T a.val)

-- The rank of the map sending principal parts to their obstruction classes.
def principalRank (a : J) : ℕ := Module.finrank k (principalImage hf a)

variable [HasConstantGlobalSections f]

private theorem unit_eq : hZero hf 1 = 1 := by
  have : IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  obtain ⟨e⟩ := (structureModule_index hf (IsProperCurve.topologicalKrullDim_eq_one f).le).2
  exact e.finrank_eq.symm.trans (finrank_cohomology_zero_structureModule f)

-- The finrank of the unit obstruction space for a curve with constant global functions.
theorem obstruction_dim : Module.finrank k (_ ⧸ (T 1).range) = genus f := by
  have : IsNoetherian X := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  have e := (structureModule_index hf (IsProperCurve.topologicalKrullDim_eq_one f).le).1
  have h : Module.finrank k (T 1).ker = 1 := unit_eq hf
  rw [finrankEuler01, finrank_cohomology_zero_structureModule, LinearMap.index_eq_finrank_sub,
    h] at e
  unfold genus
  omega

-- Principal rank in terms of degree and section dimension for an effective lattice, on a curve
-- with constant global functions.
theorem principalRank_formula (a : J) (ha : ContainsUnit hf a) :
    (principalRank hf a : ℤ) + hZero hf a = deg hf a + 1 := by
  obtain ⟨z, hz⟩ := ha
  have hi : (T 1).range ≤ (T a.val).range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨z * w, by simp [adelicMap, hz, ← mul_assoc]⟩
  have h := (H).finite_coker
  have hr : principalRank hf a + Module.finrank k (_ ⧸ (T a.val).range) =
      Module.finrank k (_ ⧸ (T 1).range) := rank_in_quotient (T 1) (T a.val) hi
  have h1 : Module.finrank k (T 1).ker = 1 := unit_eq hf
  unfold hZero deg
  rw [IsAdelic.toAdd_degree, LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub]
  omega

omit [HasConstantGlobalSections f] in
private theorem principal_shift (a : J) (g : X.functionFieldˣ) :
    let b := a * Units.map (ι).toMonoidHom g
    deg hf b = deg hf a ∧ hZero hf b = hZero hf a ∧
      ∀ P : Condition hf, hZero hf (b * P.t) = hZero hf (a * P.t) := by
  let u := Units.map (ι).toMonoidHom g
  have hd : (H).degree u = 1 :=
    (H).degree_eq_one_of_forall_eq_mul u (fun _ ↦ 1) g (fun _ ↦ (one_mul _).symm)
  have he (v : J) : hZero hf (v * u) = hZero hf v := by
    have hk : (T (v * u).val).ker = (T v.val).ker := by
      ext z
      have hs : (v * u).val * integralAdele z = (ι) (g : X.functionField) *
          (v.val * integralAdele z) := by
        change (v.val * (ι) _) * _ = _
        ring
      simp only [LinearMap.mem_ker, adelicMap, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        AlgHom.toLinearMap_apply, hs]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨(g⁻¹ : X.functionFieldˣ) * x, ?_⟩
        change (ι) _ = _
        change (ι) x = _ at hx
        rw [map_mul, hx, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
      · rintro ⟨x, hx⟩
        exact ⟨(g : X.functionField) * x, by rw [AlgHom.toLinearMap_apply, map_mul, ← hx]; rfl⟩
    unfold hZero; rw [hk]
  exact ⟨by change deg hf (a * u) = _; simp [deg, hd], he a, fun P ↦ by
    change hZero hf (a * u * P.t) = _; rw [mul_right_comm, he]⟩

omit [HasConstantGlobalSections f] in
-- Effective representative from a nonzero section; the dimension identities include one further
-- point condition.
theorem effective_representative (a : J) (ha : 0 < hZero hf a) :
    ∃ b : J, ContainsUnit hf b ∧ deg hf b = deg hf a ∧ hZero hf b = hZero hf a ∧
      ∀ P : Condition hf, hZero hf (b * P.t) = hZero hf (a * P.t) := by
  have hp : 0 < Module.finrank k (T a.val).ker := ha
  have : Nontrivial (T a.val).ker := Module.nontrivial_of_finrank_pos hp
  obtain ⟨z, hz⟩ := exists_ne (0 : (T a.val).ker)
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp z.property
  change (ι) g = a.val * integralAdele z.val at hg
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at hg
    have he : integralAdele z.val = 0 := a.isUnit.mul_right_inj.mp (by rw [← hg, mul_zero])
    exact hz (Subtype.ext (funext fun x ↦ Subtype.ext (congrArg (fun t : adeles O ↦ t.val x) he)))
  let v := Units.mk0 g hg0
  refine ⟨_, ⟨z.val, ?_⟩, principal_shift hf a v⁻¹⟩
  change integralAdele z.val = ((a * Units.map (ι).toMonoidHom v⁻¹)⁻¹ : J).val
  rw [mul_inv_rev, ← map_inv, inv_inv, Units.val_mul, Units.coe_map]
  change _ = (ι) g * a.inv
  rw [hg, mul_right_comm, a.val_inv, one_mul]

omit [HasConstantGlobalSections f] in
private theorem quotient_rank {E V : Type u} [AddCommGroup E] [Module k E]
    [AddCommGroup V] [Module k V] (U W : E →ₗ[k] V) (m : E →ₗ[k] E)
    [Module.Finite k W.ker] [Module.Finite k (V ⧸ U.range)]
    (hin : Function.Injective m) (h : W ∘ₗ m = U) :
    ∃ δ : (E ⧸ m.range) →ₗ[k] (V ⧸ U.range),
      Module.Finite k (E ⧸ m.range) ∧ δ.range = (U.range.mkQ ∘ₗ W).range ∧
      Module.finrank k δ.ker + Module.finrank k U.ker = Module.finrank k W.ker := by
  let δ := m.range.liftQ (U.range.mkQ ∘ₗ W) (by
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, by rw [← h]; rfl⟩)
  have he (z : E) : δ (m.range.mkQ z) = U.range.mkQ (W z) := rfl
  have hδ : δ.range = (U.range.mkQ ∘ₗ W).range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := m.range.mkQ_surjective x
      exact ⟨z, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨m.range.mkQ x, rfl⟩
  let j := (m.range.mkQ ∘ₗ W.ker.subtype).codRestrict δ.ker (by
    intro z
    change δ (m.range.mkQ z.val) = 0
    rw [he, LinearMap.mem_ker.mp z.property, map_zero])
  have hj : Function.Surjective j := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := m.range.mkQ_surjective z
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero U.range).mp
      (show U.range.mkQ (W x) = 0 from hz)
    refine ⟨⟨x - m y, ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, h, hy, sub_self]
    · change m.range.mkQ (x - m y) = m.range.mkQ x
      rw [map_sub, show m.range.mkQ (m y) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩, sub_zero]
  let i := ((m ∘ₗ U.ker.subtype).codRestrict W.ker (by
    intro z
    change (W ∘ₗ m) z.val = 0
    rw [h]; exact z.property)).codRestrict j.ker (by
      intro z
      exact Subtype.ext ((Submodule.Quotient.mk_eq_zero m.range).mpr ⟨z.val, rfl⟩))
  have hi : Function.Bijective i := by
    constructor
    · intro x y e
      exact Subtype.ext (hin (congrArg (fun z : j.ker ↦ z.val.val) e))
    · rintro ⟨⟨x, hx⟩, he'⟩
      have hx' : m.range.mkQ x = 0 := congrArg (fun z : δ.ker ↦ z.val)
        (LinearMap.mem_ker.mp he')
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero m.range).mp hx'
      refine ⟨⟨y, ?_⟩, Subtype.ext (Subtype.ext hy)⟩
      rw [LinearMap.mem_ker, ← h, LinearMap.comp_apply, hy]; exact hx
  have : Module.Finite k δ.ker := Module.Finite.of_surjective j hj
  have : Module.Finite k ((E ⧸ m.range) ⧸ δ.ker) := Module.Finite.equiv δ.quotKerEquivRange.symm
  refine ⟨δ, Module.Finite.of_submodule_quotient δ.ker, hδ, ?_⟩
  rw [(LinearEquiv.ofBijective i hi).finrank_eq, ← (j.quotKerEquivOfSurjective hj).finrank_eq,
    Submodule.finrank_quotient_add_finrank]

-- Source dimension, range and kernel dimension of the principal-parts map for an effective
-- lattice, on a curve with constant global functions.
theorem principal_map (a : J) (z : ∀ x, O x) (hz : integralAdele z = a.inv) :
    ∃ δ : ((_ ⧸ (LinearMap.mulLeft k z).range) →ₗ[k] (_ ⧸ (T 1).range)),
      Module.Finite k (_ ⧸ (LinearMap.mulLeft k z).range) ∧
      (Module.finrank k (_ ⧸ (LinearMap.mulLeft k z).range) : ℤ) = deg hf a ∧
      δ.range = principalImage hf a ∧ Module.finrank k δ.ker + 1 = hZero hf a := by
  have h1 := (H).finite_ker
  have h2 := (H).finite_coker
  have h3 := (finite_ker_coker (H) a).1
  have hin : Function.Injective (LinearMap.mulLeft k z) := by
    intro x y he
    have he' : a.inv * integralAdele x = a.inv * integralAdele y := by
      rw [← hz, ← map_mul, ← map_mul]; exact congrArg integralAdele he
    have hxy := (a⁻¹ : J).isUnit.mul_right_inj.mp he'
    exact funext fun x ↦ Subtype.ext (congrArg (fun t : adeles O ↦ t.val x) hxy)
  have he : T a.val ∘ₗ LinearMap.mulLeft k z = T 1 := by
    ext x; simp [adelicMap, hz, ← mul_assoc]
  obtain ⟨δ, hδ, hδ', hker⟩ := quotient_rank (T 1) (T a.val) _ hin he
  have hker' : Module.finrank k δ.ker + 1 = hZero hf a := by
    rw [← unit_eq hf]; exact hker
  refine ⟨δ, hδ, ?_, hδ', hker'⟩
  have hdim := δ.finrank_range_add_finrank_ker
  rw [hδ'] at hdim
  have hr := principalRank_formula hf a ⟨z, hz⟩
  unfold principalRank principalImage at hr
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
