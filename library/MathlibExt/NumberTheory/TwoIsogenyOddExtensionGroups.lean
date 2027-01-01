/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyDegree
import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinity
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.Algebra.Polynomial.Derivative
import MathlibExt.FieldTheory.FinrankAlong
import Mathlib.Tactic

namespace MetaMathlibExt
local notation "killed" A:arg n:arg => AddSubgroup.torsionBy A ((n : ℕ) : ℤ)
namespace LemniscaticPair
open WeierstrassCurve WeierstrassCurve.Affine
open Polynomial
private def U {K : Type*} [Field K] (x : K) := (x^2+1)/x
private def V {K : Type*} [Field K] (x y : K) := y*(1-1/x^2)
private lemma target {K : Type*} [Field K] (x y : K) (eq : y ^ 2 = x ^ 3 + x) (nx : x ≠ 0) :
    (V x y)^2=(U x)^3-4*(U x) := by unfold U V; rw [mul_pow,eq]; field_simp; ring
/-- The source y²=x³+x. -/
@[expose] public def src (F : Type*) [CommRing F] : WeierstrassCurve F := ⟨0,0,0,1,0⟩
/-- The target Y²=X³−4X. -/
@[expose] public def dst (F : Type*) [CommRing F] : WeierstrassCurve F := ⟨0,0,0,-4,0⟩
section GenericQuotient
variable (F : Type*) [Field F] [CharZero F]
@[expose] public local instance elSrc : (src F).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  norm_num [src,Δ,b₂,b₄,b₆,b₈]
@[expose] public local instance elDst : (dst F).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  norm_num [dst,Δ,b₂,b₄,b₆,b₈]
attribute [local instance high] Affine.instDecidableEqFunctionField
private abbrev L := (src F).toAffine.FunctionField
local instance cz : CharZero (L F) :=
  charZero_of_injective_algebraMap (algebraMap F (L F)).injective
private noncomputable abbrev xg : L F := Affine.genericX (src F) F
private noncomputable abbrev yg : L F := Affine.genericY (src F) F
private noncomputable def ev : F[X] →+* L F :=
  (algebraMap (src F).toAffine.CoordinateRing (L F)).comp
    (AdjoinRoot.of (src F).toAffine.polynomial)
omit [CharZero F] in
private lemma evX : (ev F) X=(xg F) := rfl
omit [CharZero F] in
private lemma valPoly (p : F[X]) (h : p ≠ 0) :
    (src F).valuationAtInfinity ((ev F) p) = WithZero.exp (2 * (p.natDegree : ℤ)) := by
  simpa only [ev,RingHom.comp_apply,ite_eq_right h] using (src F).valuationAtInfinity_polynomial p
private lemma pole : xg F≠0 ∧ (src F).valuationAtInfinity (U (xg F))=WithZero.exp 2 := by
  have dn : (Polynomial.X^2+1 : F[X]).natDegree=2 := by compute_degree!
  have n : (X^2+1 : F[X])≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at dn; contradiction
  have x := valPoly F X Polynomial.X_ne_zero
  have v := valPoly F (X^2+1) n
  rw [evX,Polynomial.natDegree_X] at x; rw [map_add,map_pow,map_one,evX,dn] at v
  refine ⟨?_,?_⟩
  · intro z; rw [z,Valuation.map_zero] at x; exact WithZero.exp_ne_zero x.symm
  · unfold U; rw [Valuation.map_div,v,x,←WithZero.exp_sub]; norm_num
omit [CharZero F] in
private lemma srcEqu {M : Type*} [Field M] [Algebra F M] {x y : M}
    (h : ((src F)⁄M).Equation x y) : y^2=x^3+x := by
  rw [equation_iff] at h
  simpa only [baseChange_a₁,baseChange_a₂,baseChange_a₃,baseChange_a₄,baseChange_a₆,src,
    map_zero,map_one,zero_mul,one_mul,add_zero] using h
omit [CharZero F] in
private lemma genericEq : (yg F)^2=(xg F)^3+xg F :=
  srcEqu F (M:=((src F)⁄F).FunctionField) (Affine.generic_equation (src F) F)
private lemma targetEq : ((dst F)⁄(L F)).toAffine.Nonsingular (U (xg F)) (V (xg F) (yg F)) := by
  have el : ((dst F)⁄(L F)).IsElliptic := inferInstanceAs (((dst F).map (algebraMap F
    (L F))).IsElliptic)
  apply (Affine.equation_iff_nonsingular ..).mp; rw [equation_iff]
  simpa [dst,sub_eq_add_neg,map_ofNat] using target (xg F) (yg F) (genericEq F) (pole F).1
private noncomputable def quotientMap : Isogeny (src F) (dst F) :=
  ⟨Point.some (U (xg F)) (V (xg F) (yg F)) (targetEq F),Or.inr <| by
    change 1<(src F).valuationAtInfinity (U (xg F))
    rw [(pole F).2,←WithZero.exp_zero,WithZero.exp_lt_exp]; decide⟩
end GenericQuotient
private noncomputable def rat := U (RatFunc.X : RatFunc ℚ)
private lemma degreeRat : rat.num.natDegree=2 ∧ rat.denom.natDegree=1 := by
  let f : ℚ[X] := X^2+1; let g : ℚ[X] := X
  have eq : rat=algebraMap ℚ[X] (RatFunc ℚ) f/algebraMap ℚ[X] (RatFunc ℚ) g := by simp [rat,f,g,U]
  have hg : g≠0 := Polynomial.X_ne_zero
  have cp : IsCoprime f g := ⟨1,-X,by dsimp [f,g]; ring⟩
  have h := (RatFunc.num_mul_eq_mul_denom_iff (x:=rat) hg).mpr eq
  have gd : g∣rat.denom := cp.symm.dvd_of_dvd_mul_left ⟨rat.num,by rw [←h,mul_comm]⟩
  have de := Polynomial.eq_of_monic_of_associated Polynomial.monic_X (RatFunc.monic_denom rat)
    (associated_of_dvd_dvd gd ((RatFunc.denom_dvd (x:=rat) hg).mpr ⟨f,eq⟩))
  change g=rat.denom at de; rw [←de] at h; have nu := mul_right_cancel₀ hg h
  exact ⟨nu ▸ (by dsimp [f]; compute_degree!),de ▸ Polynomial.natDegree_X⟩
open AlgebraicCurve
section DegreeSquare
variable {F : Type*} [Field F]
private noncomputable def xMap (W : WeierstrassCurve F) : RatFunc F →ₐ[F] (W⁄F).FunctionField := by
  let C := (W⁄F).CoordinateRing; let K := (W⁄F).FunctionField
  let g := IsScalarTower.toAlgHom F F[X] K
  have inj : Function.Injective g := FaithfulSMul.algebraMap_injective F[X] K
  exact IsFractionRing.liftAlgHom (K:=RatFunc F) (g:=g) inj
private lemma xMapPol (W : WeierstrassCurve F) (p : F[X]) :
    xMap W (algebraMap F[X] (RatFunc F) p)=algebraMap F[X] (W⁄F).FunctionField p := by
  unfold xMap; apply IsFractionRing.lift_algebraMap; exact FaithfulSMul.algebraMap_injective F[X] _
private lemma xMapX (W : WeierstrassCurve F) : xMap W RatFunc.X=genericX W F := by
  rw [←RatFunc.algebraMap_X,xMapPol,IsScalarTower.algebraMap_apply F[X] (W⁄F).CoordinateRing]
  rfl
private lemma xMapTwo (W : WeierstrassCurve F) : finrankAlong (xMap W)=2 := by
  let K := (W⁄F).FunctionField; let C := (W⁄F).CoordinateRing
  let alg : Algebra (RatFunc F) K := (xMap W).toRingHom.toAlgebra
  have tower : IsScalarTower F[X] (RatFunc F) K :=
    IsScalarTower.of_algebraMap_eq fun x => (xMapPol W x).symm
  change Module.finrank (RatFunc F) K=2
  rw [IsFractionRing.finrank_eq F[X] (RatFunc F) C K,
    Module.finrank_eq_card_basis (CoordinateRing.basis (W⁄F)),Fintype.card_fin]
private lemma alongRange {K G : Type*} [Field K] [Field G] [Algebra F K] [Algebra F G]
    (f : K →ₐ[F] G) : Module.finrank f.fieldRange G=finrankAlong f := by
  let alg := f.toRingHom.toAlgebra
  let i : K ≃+* f.fieldRange := RingEquiv.ofBijective
    (f.toRingHom.codRestrict f.fieldRange.toSubfield fun x => ⟨x,rfl⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),fun ⟨x,y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl G) (RingHom.ext fun _ => rfl)).symm
end DegreeSquare
section Comparison
variable (F : Type*) [Field F] [CharZero F]
attribute [local instance] elSrc elDst
private noncomputable abbrev frac := U (RatFunc.X : RatFunc F)
omit [CharZero F] in
private lemma transc (hr : (frac F).denom.natDegree = 1) : Transcendental F (frac F) := by
  apply RatFunc.transcendental_of_ne_C; rintro ⟨c,e⟩
  have d := hr; rw [e,RatFunc.denom_C,Polynomial.natDegree_one] at d; contradiction
private noncomputable def substX (hr : (frac F).denom.natDegree = 1) : RatFunc F →ₐ[F] RatFunc F :=
  (IntermediateField.adjoin F ({(frac F)}:Set (RatFunc F))).val.comp
    (RatFunc.algEquivOfTranscendental (frac F) (transc F hr)).toAlgHom
omit [CharZero F] in
private lemma subX (hr : (frac F).denom.natDegree = 1) : substX F hr RatFunc.X = (frac F) := by
  simp [substX,RatFunc.algEquivOfTranscendental_X]
omit [CharZero F] in
private lemma degSub (hn : (frac F).num.natDegree = 2) (hr : (frac F).denom.natDegree = 1) :
    finrankAlong (substX F hr) = 2 := by
  rw [←alongRange]; have r : (substX F hr).fieldRange=IntermediateField.adjoin F {(frac F)} := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ((RatFunc.algEquivOfTranscendental (frac F) (transc F hr)) y).property
    · intro hx
      obtain ⟨y,e⟩ := (RatFunc.algEquivOfTranscendental (frac F) (transc F hr)).surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val e⟩
  rw [r]; have eq := RatFunc.finrank_eq_max_natDegree (frac F)
  rw [eq,hn,hr]; decide
private lemma nonzero : quotientMap F≠0 := fun e =>
  Point.some_ne_zero (targetEq F) (congrArg Isogeny.point e)
private lemma mapU {K G : Type*} [Field K] [Field G] (f : K →+* G) (x : K) : f (U x)=U (f x) := by
  simp [U]
private lemma degTwo (hn : (frac F).num.natDegree = 2) (hr : (frac F).denom.natDegree = 1) :
    (quotientMap F).degree = 2 := by
  let f := (quotientMap F).pullback (nonzero F)
  have commute : f.comp (xMap (dst F))=(xMap (src F)).comp (substX F hr) := by
    apply AlgHom.toRingHom_injective; apply IsFractionRing.ringHom_ext (A:=F[X]); intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
    | monomial n c =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul,map_pow]
      congr 1
      · exact (f.comp (xMap (dst F))).commutes c |>.trans
          (((xMap (src F)).comp (substX F hr)).commutes c).symm
      · congr 1; change f (xMap (dst F) (algebraMap F[X] (RatFunc F) X))=_
        rw [RatFunc.algebraMap_X,xMapX,Isogeny.pullback_genericX]
        change U (xg F)=xMap (src F) (substX F hr RatFunc.X)
        rw [subX]; change U _=(xMap (src F)).toRingHom (U RatFunc.X)
        rw [mapU]; exact congrArg U (xMapX (src F)).symm
  have h := congrArg finrankAlong commute
  rw [finrankAlong_comp,finrankAlong_comp,xMapTwo,xMapTwo,degSub F hn hr] at h
  rw [Isogeny.degree_of_ne_zero (nonzero F),alongRange]; change finrankAlong f=2; omega

end Comparison
attribute [local instance] elSrc elDst
private lemma rationalIsogeny : ∃ φ : Isogeny (src ℚ) (dst ℚ),φ.degree=2 ∧
    φ.point.xc=U (xg ℚ) ∧ φ.point.yc=V (xg ℚ) (yg ℚ) :=
  ⟨quotientMap ℚ,degTwo ℚ degreeRat.1 degreeRat.2,rfl,rfl⟩

section OddFields
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
private def model (c : K) : Affine K := ⟨0,0,0,c,0⟩
omit [DecidableEq K] in
private lemma countOdd (c : K) (hc : c ≠ 0) (two : (2 : K) ≠ 0) (mod4 : Fintype.card K % 4 = 3) :
    Nat.card (model c).Point=Fintype.card K+1 := by
  classical
  have el : (model c).IsElliptic := by
    rw [isElliptic_iff,isUnit_iff_ne_zero]; convert neg_ne_zero.mpr (mul_ne_zero
      (pow_ne_zero 6 two) (pow_ne_zero 3 hc)) using 1
    simp [model,Δ,b₂,b₄,b₆,b₈]; ring
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype (model c).Equation),Nat.card_sigma]
  let f (x : K) := x^3+c*x
  have odd : ringChar K≠2 := fun h => two ((ringChar.spec K 2).mpr (h ▸ dvd_rfl))
  have term (x : K) : (Nat.card {y // (model c).Equation x y}:ℤ)=quadraticChar K (f x)+1 := by
    have eq (y : K) : (model c).Equation x y ↔ y^2=f x := by simp [model,equation_iff,f]
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]; change (Nat.card ↥{y : K | y^2=f x}:ℤ)=_
    rw [Nat.card_eq_fintype_card,←Set.toFinset_card,quadraticChar_card_sqrts odd]
  have sum0 : ∑ x,quadraticChar K (f x)=0 := by
    apply quadraticChar_sum_comp_eq_zero_of_odd
    · simp [FiniteField.isSquare_neg_one_iff,mod4]
    · intro x; unfold f; ring
  congr 1; exact_mod_cast (show (∑ x,(Nat.card {y // (model c).Equation x y}:ℤ))=Fintype.card K by
    simp_rw [term]; rw [sum_add_distrib,sum0]; simp)
private abbrev kerTwo (A : Type*) [AddCommGroup A] := {x : A // (2:ℕ) • x=0}
omit [Fintype K] in
private lemma kernelCount [Finite K] (c : K) (hc : c ≠ 0) (two : (2 : K) ≠ 0) :
    Nat.card (kerTwo (model c).Point)=1+Nat.card {x : K // x^3+c*x=0} := by
  let ft : Fintype K := Fintype.ofFinite K
  let on (x : K) (hx : x^3+c*x=0) : (model c).Nonsingular x 0 := by
    rw [nonsingular_iff,equation_iff]
    simp only [model,zero_mul,zero_pow (by decide : 2≠0),mul_zero,
      add_zero,hx,true_and,neg_zero,zero_sub,ne_self_iff_false,or_false]; intro d
    have h : x*(x^2+c)=0 := by linear_combination hx
    rcases mul_eq_zero.mp h with h|h
    · subst x; exact hc (by simpa using d.symm)
    · apply (mul_ne_zero two hc); linear_combination 3*h+d
  let fn : Option {x : K // x^3+c*x=0} → kerTwo (model c).Point
    | none => ⟨0,nsmul_zero ..⟩
    | some ⟨x,h⟩ => ⟨Point.some x 0 (on x h),by rw [two_nsmul,
      Point.add_self_of_Y_eq (by simp [model,negY])]⟩
  have inj : Function.Injective fn := by
    rintro (_|⟨x,hx⟩) (_|⟨y,hy⟩) e
    · rfl
    · exact False.elim (Point.some_ne_zero _ (congrArg Subtype.val e).symm)
    · exact False.elim (Point.some_ne_zero _ (congrArg Subtype.val e))
    · exact congrArg some (Subtype.ext (Point.some.inj (congrArg Subtype.val e)).1)
  have onto : Function.Surjective fn := by
    rintro ⟨P,e⟩; cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      have t : y=(model c).negY x y := by
        by_contra z; rw [two_nsmul,Point.add_self_of_Y_ne z] at e; exact Point.some_ne_zero _ e
      have hy : y=0 := by
        apply mul_left_cancel₀ two; simpa [model,negY,two_mul,eq_neg_iff_add_eq_zero] using t
      subst y; have eq : x^3+c*x=0 := by simpa [model,equation_iff,eq_comm] using h.1
      exact ⟨some ⟨x,eq⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective fn ⟨inj,onto⟩)]
  simp [Nat.card_eq_fintype_card,Nat.add_comm]
private lemma plusTwo (two : (2 : K) ≠ 0) (h : Fintype.card K % 4 = 3) :
    Nat.card (kerTwo (src K).toAffine.Point)=2 := by
  change Nat.card (kerTwo (model (1:K)).Point)=_; rw [kernelCount _ one_ne_zero two]
  have eq (x : K) : x^3+1*x=0 ↔ x=0 := by
    constructor
    · intro e; have k : x*(x^2+1)=0 := by linear_combination e
      rcases mul_eq_zero.mp k with k|k
      · exact k
      · have ns : ¬IsSquare (-1:K) := by simp [FiniteField.isSquare_neg_one_iff,h]
        exact False.elim (ns ⟨x,by linear_combination -k⟩)
    · rintro rfl; ring
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]; simp
omit [Fintype K] in
private lemma minusTwo [Finite K] (two : (2 : K) ≠ 0) :
    Nat.card (kerTwo (dst K).toAffine.Point) = 4 := by
  have four : (4:K)≠0 := by convert mul_ne_zero two two using 1; norm_num
  change Nat.card (kerTwo (model (-4:K)).Point)=_; rw [kernelCount _ (neg_ne_zero.mpr four) two]
  let S : Finset K := {0,2,-2}
  have eq (x : K) : x^3+(-4)*x=0 ↔ x∈S := by
    rw [show x^3+(-4)*x=x*(x-2)*(x+2) by ring]
    simp [S,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
  have ne : (2:K)≠ -2 := by intro e; apply four; linear_combination e
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [S,two,two.symm,ne]
end OddFields
private def kerCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (e : A ≃+ B) : kerTwo A ≃ kerTwo B :=
  e.toEquiv.subtypeEquiv fun x => by
    change (2:ℕ) • x=0 ↔ 2 • e x=0; rw [←map_nsmul]; exact e.map_eq_zero_iff.symm
private lemma cyclicTwo (n : ℕ) (hn : 0 < n) : Nat.card (kerTwo (ZMod n))≤2 := by
  let nz : NeZero n := ⟨hn.ne'⟩; rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact IsAddCyclic.card_nsmul_eq_zero_le (by decide)
private lemma fourInProd (n : ℕ) (hn :
    0 < n) (ev : 2 ∣ n) : 4≤Nat.card (kerTwo (ZMod 2 × ZMod n)) := by
  classical
  obtain ⟨k,h⟩ := ev; subst n; let nz : NeZero (2*k) := ⟨by omega⟩
  have ak : (k:ZMod (2*k))≠0 := fun e => by
    have d := (ZMod.natCast_eq_zero_iff ..).mp e; have le := Nat.le_of_dvd (by omega : 0<k) d; omega
  have kill : (2:ℕ) • (k:ZMod (2*k))=0 := by
    rw [nsmul_eq_mul]; exact_mod_cast ((ZMod.natCast_eq_zero_iff (2*k) (2*k)).mpr dvd_rfl)
  let g (a : ZMod 2 × Bool) : kerTwo (ZMod 2 × ZMod (2*k)) := ⟨(a.1,if a.2 then k else 0),by
    apply Prod.ext
    · exact (by decide : ∀ x : ZMod 2,(2:ℕ) • x=0) a.1
    · change (2:ℕ) • (if a.2 then (k:ZMod (2*k)) else 0)=0
      split <;> first | exact kill | exact nsmul_zero ..⟩
  have inj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e; have f := congrArg (fun t : kerTwo (ZMod 2 × ZMod (2*k)) => t.val) e
    obtain ⟨e1,e2⟩ := Prod.mk.inj f; apply Prod.ext e1; cases b <;> cases d <;> simp_all
  have le := Nat.card_le_card_of_injective g inj; simpa using le
private lemma shape {A : Type*} [AddCommGroup A] (q : ℕ) (hq : 1 < q) (s t : ℕ)
    (ord : s * t = q + 1) (dv : s ∣ t) (weil : s ∣ q - 1) (e : A ≃+ ZMod s × ZMod t) :
    (Nat.card (kerTwo A)=2 → Nonempty (A ≃+ ZMod (q+1))) ∧
    (Nat.card (kerTwo A)=4 → Nonempty (A ≃+ ZMod 2 × ZMod ((q+1)/2))) := by
  have d : s∣2 := by
    have u : s∣q+1 := ord ▸ dvd_mul_right s t
    simpa [show q+1-(q-1)=2 by omega] using Nat.dvd_sub u weil
  have pos : 0<s := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
  have st : s=1 ∨ s=2 := (Nat.dvd_prime Nat.prime_two).mp d
  rcases st with rfl|rfl
  · rw [one_mul] at ord; subst t; let u := e.trans AddEquiv.uniqueProd; refine ⟨fun _ => ⟨u⟩,?_⟩
    intro h; have le := cyclicTwo (q+1) (by omega); rw [←Nat.card_congr (kerCongr u),h] at le; omega
  · have eq : t=(q+1)/2 := by omega
    refine ⟨?_,fun _ => ⟨eq ▸ e⟩⟩; intro h; have le := fourInProd t (by omega) dv
    rw [←Nat.card_congr (kerCongr e),h] at le; omega


/-- The subgroup of points fixed by the r-th power of Frobenius. -/
public def fixed {A : Type*} [AddCommGroup A] (φ : AddMonoid.End A) (r : ℕ) : AddSubgroup A :=
  ((φ^r)-(1:AddMonoid.End A)).ker
private lemma fixEven {A : Type*} [AddCommGroup A] (p k : ℕ) (φ : AddMonoid.End A)
    (charEq : ∀ x, φ (φ x) = -(p : ℤ) • x) :
    fixed φ (2*k)=killed A (1-(-(p:ℤ))^k).natAbs := by
  have evenPow (n : ℕ) (x : A) : (φ^(2*n)) x= (-(p:ℤ))^n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,pow_add]; change (φ^(2*n)) (φ (φ x))=_
                   rw [charEq,map_zsmul,ih,pow_succ,mul_comm, mul_smul]
  ext x; change (φ^(2*k)) x-x=0 ↔ ((1-(-(p:ℤ))^k).natAbs : ℤ) • x=0
  rw [natCast_zsmul,evenPow,←addOrderOf_dvd_iff_nsmul_eq_zero,←Int.natCast_dvd,
    addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul,one_smul]; simp [sub_eq_zero,eq_comm]
private lemma evenOrder (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    0<(1-(-(p:ℤ))^k).natAbs ∧ p.Coprime (1-(-(p:ℤ))^k).natAbs := by
  have ne : 1-(-(p:ℤ))^k≠0 := by
    intro z; have eq := congrArg Int.natAbs (sub_eq_zero.mp z)
    simp only [Int.natAbs_one,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] at eq
    exact (Nat.ne_of_lt (one_lt_pow₀ hp.one_lt hk.ne')) eq
  refine ⟨Int.natAbs_pos.mpr ne,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro d; have dvd : (p:ℤ)∣1-(-(p:ℤ))^k := Int.ofNat_dvd_left.mpr d
  have powD : (p:ℤ)∣(-(p:ℤ))^k := dvd_pow (by simp) hk.ne'
  have bad : (p:ℤ)∣1 := by simpa using dvd_add dvd powD
  exact hp.not_dvd_one (by exact_mod_cast bad)
/-- The pairing constraint and the two invariant factors of a finite elliptic point group. -/
public def Invariants (A : Type*) [AddCommGroup A] (q : ℕ) :=
  ∃ s t : ℕ,0<s ∧ 0<t ∧ s∣t ∧ s∣q-1 ∧ Nonempty (A ≃+ ZMod s × ZMod t)
private lemma oddGroup {K : Type} [Field K] [Fintype K] [DecidableEq K] (p r : ℕ)
    (card : Fintype.card K = p ^ r) (p4 : p % 4 = 3) (hr : Odd r) (two : (2 : K) ≠ 0) :
    let q := p^r
    Nat.card (src K).toAffine.Point=q+1 ∧ Nat.card (dst K).toAffine.Point=q+1 ∧
    (Invariants (src K).toAffine.Point q → Nonempty ((src K).toAffine.Point ≃+ ZMod (q+1))) ∧
    (Invariants (dst K).toAffine.Point q → Nonempty ((dst K).toAffine.Point ≃+ ZMod 2 × ZMod
      ((q+1)/2))) := by
  have mod4 : Fintype.card K%4=3 := by
    obtain ⟨k,hk⟩ := hr; rw [card,hk]; have e : p^(2*k+1)%4=3 := by
      rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]; have sq : p^2%4=1 := by rw [Nat.pow_mod,p4]
      rw [sq,one_pow,p4]; decide
    exact e
  let q := p^r; have four : (4:K)≠0 := by convert mul_ne_zero two two using 1; norm_num
  have pcount : Nat.card (src K).toAffine.Point=q+1 :=
    (countOdd (1:K) one_ne_zero two mod4).trans (congrArg (·+1) card)
  have mcount : Nat.card (dst K).toAffine.Point=q+1 :=
    (countOdd (-4:K) (neg_ne_zero.mpr four) two mod4).trans (congrArg (·+1) card)
  have result (A : Type) [AddCommGroup A] (hA : Nat.card A=q+1) (inv : Invariants A q) :
      (Nat.card (kerTwo A)=2 → Nonempty (A ≃+ ZMod (q+1))) ∧
      (Nat.card (kerTwo A)=4 → Nonempty (A ≃+ ZMod 2 × ZMod ((q+1)/2))) := by
    obtain ⟨s,t,hs,ht,dv,wp,⟨e⟩⟩ := inv
    let ns : NeZero s := ⟨hs.ne'⟩; let nt : NeZero t := ⟨ht.ne'⟩
    have n := Nat.card_congr e.toEquiv; rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,hA] at n
    exact shape q (by dsimp [q]; omega) s t n.symm dv wp e
  exact ⟨pcount,mcount,fun h => (result _ pcount h).1 (plusTwo two mod4),
    fun h => (result _ mcount h).2 (minusTwo two)⟩
private lemma evenGroup {A B : Type*} [AddCommGroup A] [AddCommGroup B] (p k : ℕ)
    (hp : p.Prime) (hk : 0 < k) (φ : AddMonoid.End A) (charEq : ∀ x, φ (φ x) = -(p : ℤ) • x)
    (e : B ≃+ fixed φ (2 * k)) (tors : ∀ n : ℕ, 0 < n → p.Coprime n →
      Nonempty (killed A n ≃+ ZMod n × ZMod n)) :
    let n := (1-(-(p:ℤ))^k).natAbs
    Nonempty (B ≃+ ZMod n × ZMod n) ∧ Nat.card B=n^2 := by
  let n := (1-(-(p:ℤ))^k).natAbs; have h := evenOrder p k hp hk
  let nz : NeZero n := ⟨h.1.ne'⟩; obtain ⟨t⟩ := tors n h.1 h.2
  have c : fixed φ (2*k) ≃+ killed A n := (fixEven p k φ charEq) ▸ AddEquiv.refl _
  let iso := (e.trans c).trans t; exact ⟨⟨iso⟩,by simpa [pow_two] using Nat.card_congr iso.toEquiv⟩
@[expose] public local instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma on1 : (src (ZMod 7)).toAffine.Nonsingular 3 3 := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on2 : (dst (ZMod 7)).toAffine.Nonsingular 1 2 := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private lemma on3 : (dst (ZMod 7)).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff,equation_iff]; decide +kernel
private noncomputable abbrev a := Point.some 3 3 on1
private noncomputable abbrev b := Point.some 1 2 on2
private noncomputable abbrev c := Point.some 0 0 on3
private lemma example7 : addOrderOf a=8 ∧ addOrderOf b=4 ∧ addOrderOf c=2 ∧
    (∀ x : (src (ZMod 7)).toAffine.Point, ∃ j : Fin 8,j.val • a=x) ∧
    (∀ x : (dst (ZMod 7)).toAffine.Point, ∃ j : Fin 4 × Fin 2,j.1.val • b+j.2.val • c=x) := by
  have oa : addOrderOf a=8 := by apply (addOrderOf_eq_iff (by decide : 0<8)).mpr
                                 refine ⟨by decide +kernel,?_⟩; intro n hn h
                                 interval_cases n <;> decide +kernel
  have ob : addOrderOf b=4 := by apply (addOrderOf_eq_iff (by decide : 0<4)).mpr
                                 refine ⟨by decide +kernel,?_⟩; intro n hn h
                                 interval_cases n <;> decide +kernel
  have oc : addOrderOf c=2 := addOrderOf_eq_prime (by decide +kernel) (by decide +kernel)
  let f (j : Fin 8) := j.val • a; let g (j : Fin 4 × Fin 2) := j.1.val • b+j.2.val • c
  have I : Function.Injective f := fun i j => (by decide +kernel : ∀ k l, f k=f l → k=l) i j
  have J : Function.Injective g := fun i j => (by decide +kernel : ∀ k l, g k=g l → k=l) i j
  have H := oddGroup (K:=ZMod 7) 7 1 (by simp) (by decide) (by decide) (by decide)
  exact ⟨oa,ob,oc,((Nat.bijective_iff_injective_and_card (f:=f)).mpr ⟨I,by simp [H.1]⟩).2,
    ((Nat.bijective_iff_injective_and_card (f:=g)).mpr ⟨J,by simp [H.2.1]⟩).2⟩


private def image {K : Type*} [Field K] (two : (2 : K) ≠ 0) [DecidableEq K] :
    (src K).toAffine.Point → (dst K).toAffine.Point
  | .zero => 0
  | .some x y h => if nx : x=0 then 0 else Point.some (U x) (V x y) (by
      apply (equation_iff_nonsingular_of_Δ_ne_zero (by
        have d : (dst K).Δ=2^12 := by simp [dst,Δ,b₂,b₄,b₆,b₈]; ring
        exact d ▸ pow_ne_zero _ two)).mp
      rw [equation_iff]; simp [dst]; have e : y^2=x^3+x := by
        simpa [src,equation_iff] using h.1
      linear_combination target x y e nx)
private lemma kernelImage {K : Type*} [Field K] [DecidableEq K] (two : (2 : K) ≠ 0) :
    ∃ h : (src K).toAffine.Nonsingular 0 0,∀ P, image two P=0 ↔ P=0 ∨ P=Point.some 0 0 h := by
  have h : (src K).toAffine.Nonsingular 0 0 := by simp [src,nonsingular_iff,equation_iff]
  refine ⟨h,?_⟩; intro P; cases P with
  | zero => simp [image,←Point.zero_def]
  | some x y hp => by_cases z : x=0
                   · subst x; have hy : y=0 := by simpa [src,equation_iff] using hp.1
                     subst y; simp [image]
                   · simp [image,z,Point.some_ne_zero]
end LemniscaticPair
open LemniscaticPair WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] elSrc elDst p7

/-- **Odd and even extension point groups of two isogenous lemniscatic curves.**
The curves E₊: y²=x³+x and E₋: Y²=X³−4X are related over ℚ by the degree-two isogeny
(X,Y)=(x+1/x,y(1−1/x²)), with kernel consisting of infinity and (0,0).
For p≡3 modulo 4 and odd r, put q=pʳ. Both point counts are q+1: the quadratic characters at
x and −x cancel. The two-torsion has size two on E₊ and four on E₋. Use the finite-field
structure theorem and Weil pairing: each group has invariant factors s|t with s|q−1. Then
E₊(𝔽q)≅ℤ/(q+1) whereas E₋(𝔽q)≅ℤ/2 × ℤ/((q+1)/2).
For r=2k>0 use the Frobenius equation π²=[−p] from trace zero, the identification of rational
points with the fixed points of πʳ, and geometric n-torsion (ℤ/n)² for n prime to p.
Both groups are (ℤ/n)² with n=|1−(−p)ᵏ|, so their common count is 1+p²ᵏ−2(−p)ᵏ, a Hasse
endpoint. At 7, (3,3) generates the group of order eight on E₊; (1,2) of order four and
(0,0) of order two generate E₋(𝔽₇). Over 𝔽₄₉ both groups are (ℤ/8)².

Source: J. S. Milne, *Elliptic Curves* (2006),
[II, Exercise 5.12, p. 69](https://www.jmilne.org/math/Books/ectext6.pdf#page=77),
[IV, Exercise 5.9(1), p. 131](https://www.jmilne.org/math/Books/ectext6.pdf#page=139),
and [IV, §9, pp. 147–150, 155–157](https://www.jmilne.org/math/Books/ectext6.pdf#page=155).
The extension groups are deduced here from the finite-field inputs. -/
public theorem odd_and_even_extension_point_groups_of_two_isogenous_lemniscatic_curves :
    (∃ φ : Isogeny (src ℚ) (dst ℚ),φ.degree=2 ∧
      let x := genericX (src ℚ) ℚ; let y := genericY (src ℚ) ℚ
      φ.point.xc=x+1/x ∧ φ.point.yc=y*(1-1/x^2)) ∧
    (∀ (K : Type) [Field K] [DecidableEq K],(2:K)≠0 →
      ∃ h : (src K).toAffine.Nonsingular 0 0,∃ ψ : (src K).toAffine.Point → (dst K).toAffine.Point,
      (∀ P,ψ P=0 ↔ P=0 ∨ P=Point.some 0 0 h) ∧
      ∀ x y : K, ∀ h : (src K).toAffine.Nonsingular x y, x≠0 →
        (ψ (Point.some x y h)).xc=x+1/x ∧ (ψ (Point.some x y h)).yc=y*(1-1/x^2)) ∧
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (p r : ℕ),
      Fintype.card K=p^r → p%4=3 → Odd r → (2:K)≠0 →
      let q := p^r
      Nat.card (src K).toAffine.Point=q+1 ∧ Nat.card (dst K).toAffine.Point=q+1 ∧
      (Invariants (src K).toAffine.Point q → Nonempty ((src K).toAffine.Point ≃+ ZMod (q+1))) ∧
      (Invariants (dst K).toAffine.Point q → Nonempty
        ((dst K).toAffine.Point ≃+ ZMod 2 × ZMod ((q+1)/2)))) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (p k : ℕ),p.Prime → 0<k →
      ∀ φ : AddMonoid.End A,(∀ x,φ (φ x)= -(p : ℤ) • x) → (B ≃+ fixed φ (2*k)) →
      (∀ n : ℕ,0<n → p.Coprime n → Nonempty (killed A n ≃+ ZMod n × ZMod n)) →
      let n := (1-(-(p:ℤ))^k).natAbs
      Nonempty (B ≃+ ZMod n × ZMod n) ∧ Nat.card B=n^2 ∧
      (Nat.card B:ℤ)=1+(p:ℤ)^(2*k)-2*(-(p:ℤ))^k) ∧
    (∃ (hA : (src (ZMod 7)).toAffine.Nonsingular 3 3) (hB : (dst (ZMod 7)).toAffine.Nonsingular 1 2)
      (hC : (dst (ZMod 7)).toAffine.Nonsingular 0 0),
      let P := Point.some _ _ hA; let Q := Point.some _ _ hB; let T := Point.some _ _ hC
      addOrderOf P=8 ∧ addOrderOf Q=4 ∧ addOrderOf T=2 ∧
      (∀ x : (src (ZMod 7)).toAffine.Point,∃ j : Fin 8,j.val • P=x) ∧
      (∀ x : (dst (ZMod 7)).toAffine.Point,∃ j : Fin 4 × Fin 2,j.1.val • Q+j.2.val • T=x)) := by
  refine ⟨?_,?_,?_,?_,⟨on1,on2,on3,example7⟩⟩
  · obtain ⟨φ,d,x,y⟩ := rationalIsogeny; refine ⟨φ,d,?_,y⟩; rw [x]
    change U (xg ℚ)=xg ℚ+1/xg ℚ; unfold U; have n := (pole ℚ).1; field_simp
  · intro K _ _ two; obtain ⟨h,ker⟩ := kernelImage two; refine ⟨h,image two,ker,?_⟩
    intro x y h nx; simp only [image,dite_eq_right nx,Point.xc,Point.yc,V]; constructor
    · unfold U; field_simp
    · trivial
  · intro K _ _ _ p r h p4 hr two; exact oddGroup p r h p4 hr two
  · intro A B _ _ p k hp hk φ h e t; obtain ⟨iso,n⟩ := evenGroup p k hp hk φ h e t
    refine ⟨iso,n,?_⟩; rw [n,Nat.cast_pow,Int.natCast_natAbs,sq_abs]
    have sq : ((-(p:ℤ))^k)^2=(p:ℤ)^(2*k) := by rw [←pow_mul,mul_comm k 2,pow_mul,neg_sq,←pow_mul]
    linear_combination sq

end MetaMathlibExt
