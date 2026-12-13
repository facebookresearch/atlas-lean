/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import MathlibExt.FieldTheory.FinrankAlong
public import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DiagonalFlex
open Polynomial IntermediateField AlgebraicCurve
/-- In characteristic zero with A+B+C=0 and h³=ABC/6, these coordinates give the
affine image only for h ≠ 0. -/
@[expose] public def coords {K : Type*} [Field K] (a b c h : K) : K × K :=
  (-4*(a*b+b*c+c*a)/h^2,4*(a-b)*(b-c)*(c-a)/h^3)
private lemma equation {K : Type*} [Field K] [CharZero K] (a b c h : K) (sum : a + b + c = 0)
    (prod : 6 * h ^ 3 = a * b * c) (nh : h ≠ 0) : (coords a b c h).2 ^ 2 =
      (coords a b c h).1 ^ 3 - 15552 := by
  obtain rfl : c= -(a+b) := by linear_combination sum
  unfold coords; dsimp only; field_simp; linear_combination 432*(6*h^3+a*b*(-(a+b)))*prod
private def H {K : Type*} [Field K] (t : K) := 2304*(t^2+t+1)^3/(t^2*(t+1)^2)
private lemma cubeCoord {K : Type*} [Field K] [CharZero K] (x z : K) (e : x ^ 3 + 2 + 3 * z ^ 3 = 0)
    (nx : x ≠ 0) (nz : z ≠ 0) : (coords (x ^ 3) 2 (3 * z ^ 3) (x * z)).1 ^ 3 = H (x ^ 3 / 2) := by
  have v : 3*z^3= -(x^3+2) := by linear_combination e
  have ne : x^3/2+1≠0 := by
    intro h; have f : z^3=0 := by linear_combination (e-2*h)/3
    exact pow_ne_zero 3 nz f
  have nx2 : x^3+2≠0 := by intro h; apply pow_ne_zero 3 nz; linear_combination (e-h)/3
  unfold coords H; dsimp only; rw [v,div_pow]; apply (div_eq_div_iff (by positivity) (mul_ne_zero
    (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 3 nx) (by norm_num))) (pow_ne_zero 2 ne))).mpr
  ring_nf
  rw [show z^6=(z^3)^2 by ring,show z^3= -(x^3+2)/3 by linear_combination e/3]; ring
private lemma noPower {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (c d : K) (hc : c ≠ 0)
    (hd : d ≠ 0) (n : ℕ) (hn : 1 < n) (v : RatFunc K) :
    v^n≠algebraMap K[X] (RatFunc K) (C c*(X^3+C d)) := by
  let f : K[X] := X^3+C d
  have nf : f≠0 := (monic_X_pow_add (n:=3) (p:=C d) (by compute_degree!)).ne_zero
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-d) (by decide : 0<3)
  have nr : r≠0 := by rintro rfl; simp [hd] at hr
  have rt : f.IsRoot r := by simp [IsRoot.def,f,hr]
  have df : ¬f.derivative.IsRoot r := by
    simp [IsRoot.def,f,Polynomial.derivative_add,Polynomial.derivative_pow,nr]
  have mult : f.rootMultiplicity r=1 := by
    have t := (rootMultiplicity_pos nf).mpr rt
    have k := mt (one_lt_rootMultiplicity_iff_isRoot (t:=r) nf).mp (fun h => df h.2); omega
  intro e; have vn : v≠0 := by
    intro z; rw [z,zero_pow (by omega : n≠0)] at e
    exact RatFunc.algebraMap_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) nf) e.symm
  have cross : v.num^n=(C c*f)*v.denom^n := by
    apply RatFunc.algebraMap_injective K; rw [map_mul,map_pow,map_pow,←e]
    nth_rw 2 [←RatFunc.num_div_denom v]; rw [div_pow]
    field_simp [RatFunc.algebraMap_ne_zero v.denom_ne_zero]
  have m (p : K[X]) (np : p≠0) (k : ℕ) : (p^k).rootMultiplicity r=k*p.rootMultiplicity r := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ np) np),ih,
      Nat.succ_mul]
  have k := congrArg (rootMultiplicity r) cross
  rw [m _ (RatFunc.num_ne_zero vn),rootMultiplicity_mul (mul_ne_zero (mul_ne_zero
    (C_ne_zero.mpr hc) nf)
    (pow_ne_zero _ v.denom_ne_zero)),rootMultiplicity_C_mul hc,mult,m _ v.denom_ne_zero] at k
  have a : n∣n*v.num.rootMultiplicity r := dvd_mul_right ..
  rw [k] at a; have b := (Nat.dvd_add_iff_left (dvd_mul_right n (v.denom.rootMultiplicity r))).mpr a
  exact (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hn) b
section Functions
variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev R := RatFunc K
/-- Over algebraically closed constants of characteristic zero, the equation for z
over the rational x-line on the chart y=1. -/
@[expose] public noncomputable def sourcePoly : (RatFunc K)[X] := X^3-C (-(RatFunc.X^3+2)/3)
/-- Over algebraically closed constants of characteristic zero, the equation for V
over the rational U-line on the target. -/
@[expose] public noncomputable def targetPoly : (RatFunc K)[X] := X^2-C (RatFunc.X^3-15552)
public local instance srcIrr : Fact (Irreducible (sourcePoly K)) := ⟨by
  apply irreducible_X_pow_sub_C_of_prime (by decide); intro v
  convert noPower (-(1/3):K) 2 (by norm_num) (by norm_num) 3 (by decide) v using 1
  simp [map_ofNat]; ring⟩
public local instance dstIrr : Fact (Irreducible (targetPoly K)) := ⟨by
  apply irreducible_X_pow_sub_C_of_prime (by decide); intro v
  convert noPower (1:K) (-15552) (by norm_num) (by norm_num) 2 (by decide) v using 1
  simp [map_ofNat]; ring⟩
/-- The function field of x³+2+3z³=0 over algebraically closed constants of characteristic zero. -/
public abbrev S := AdjoinRoot (sourcePoly K)
/-- The function field of V²=U³−15552 over algebraically closed constants of characteristic zero. -/
public abbrev T := AdjoinRoot (targetPoly K)
local instance charS :
    CharZero (S K) := charZero_of_injective_algebraMap (algebraMap K (S K)).injective
private noncomputable abbrev incS : R K →ₐ[K] S K := IsScalarTower.toAlgHom _ _ _
private noncomputable abbrev incT : R K →ₐ[K] T K := IsScalarTower.toAlgHom _ _ _
private noncomputable abbrev x := incS K RatFunc.X
private noncomputable abbrev z := AdjoinRoot.root (sourcePoly K)
private noncomputable abbrev u := (coords ((x K)^3) 2 (3*(z K)^3) (x K*z K)).1
private noncomputable abbrev v := (coords ((x K)^3) 2 (3*(z K)^3) (x K*z K)).2
private lemma srcEq : (x K)^3+2+3*(z K)^3=0 := by
  have root (b : R K) : (AdjoinRoot.root (X^3-C b))^3=AdjoinRoot.of _ b := by
    have h := AdjoinRoot.eval₂_root (X^3-C b)
    simpa only [eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero] using h
  have e : (z K)^3=AdjoinRoot.of (sourcePoly K) (-(RatFunc.X^3+2)/3) := by apply root
  rw [map_div₀,map_neg,map_add,map_pow,map_ofNat,map_ofNat] at e
  change (z K)^3= -((x K)^3+2)/3 at e; linear_combination 3*e
private lemma coordinateRel : (v K)^2=(u K)^3-15552 ∧ (u K)^3=H ((x K)^3/2) := by
  have nx : x K≠0 := (map_ne_zero (incS K)).mpr RatFunc.X_ne_zero
  have nz : z K≠0 := by
    intro n; have e := srcEq K; rw [n,zero_pow (by decide : 3≠0),mul_zero,add_zero] at e
    have ne : (RatFunc.X^3+2 : RatFunc K)≠0 := by
      rw [←RatFunc.algebraMap_X,←map_pow,←map_ofNat (algebraMap K[X] (RatFunc K)) 2,←map_add]
      apply RatFunc.algebraMap_ne_zero; apply (monic_X_pow_add (by compute_degree!)).ne_zero
    apply ne; apply (incS K).injective; change incS K (RatFunc.X^3+2)=incS K 0
    simpa only [map_add,map_pow,map_ofNat,map_zero] using e
  exact ⟨equation _ _ _ _ (srcEq K) (by ring) (mul_ne_zero nx nz),cubeCoord _ _ (srcEq K) nx nz⟩

private noncomputable def subst {F L : Type*} [Field F] [Field L] [Algebra F L] (w : L)
    (tr : Transcendental F w) : RatFunc F →ₐ[F] L :=
      (IntermediateField.adjoin F ({w}:Set L)).val.comp
      (RatFunc.algEquivOfTranscendental w tr).toAlgHom
private lemma subX {F L : Type*} [Field F] [Field L] [Algebra F L] (w : L) (tr :
    Transcendental F w) :
    subst w tr RatFunc.X=w := by simp [subst,RatFunc.algEquivOfTranscendental_X]
private lemma alongRange {F :
    Type*} [Field F] {K G : Type*} [Field K] [Field G] [Algebra F K] [Algebra F G]
    (f : K →ₐ[F] G) : Module.finrank f.fieldRange G=finrankAlong f := by
  let alg := f.toRingHom.toAlgebra
  let i : K ≃+* f.fieldRange := RingEquiv.ofBijective
    (f.toRingHom.codRestrict f.fieldRange.toSubfield fun x => ⟨x,rfl⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),fun ⟨x,y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl G) (RingHom.ext fun _ => rfl)).symm
private lemma subDegree {F : Type*} [Field F] (w : RatFunc F) (tr : Transcendental F w) :
    finrankAlong (subst w tr)=max w.num.natDegree w.denom.natDegree := by
  let f := subst w tr
  rw [←alongRange]
  have ran : f.fieldRange=IntermediateField.adjoin F {w} := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ((RatFunc.algEquivOfTranscendental w tr) y).prop
    · intro hx; obtain ⟨y,e⟩ := (RatFunc.algEquivOfTranscendental w tr).surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val e⟩
  change Module.finrank f.fieldRange (RatFunc F)=_; rw [ran,RatFunc.finrank_eq_max_natDegree]
private lemma fromX {F L : Type*} [Field F] [Field L] [Algebra F L] {a b : RatFunc F →ₐ[F] L}
    (h : a RatFunc.X = b RatFunc.X) : a = b := by
  apply AlgHom.toRingHom_injective; apply IsFractionRing.ringHom_ext (A:=F[X]); intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using congrArg₂ (·+·) hp hq
  | monomial n c => rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul,map_pow]
                    congr 1
                    · exact (a.commutes c).trans (b.commutes c).symm
                    · rw [RatFunc.algebraMap_X]; exact congrArg (·^n) h
private lemma transImage {F L : Type*} [Field F] [Field L] [Algebra F L] (φ : RatFunc F →ₐ[F] L) :
    Transcendental F (φ RatFunc.X) := by
  intro alg; apply RatFunc.transcendental_X (K:=F)
  exact (isAlgebraic_algHom_iff φ φ.injective).mp alg
private lemma degPoly (F : Type*) [Field F] (a :
    F[X]) (d : ℕ) (nd : a.natDegree = d) (pos : 0 < d) :
    ∃ f : RatFunc F →ₐ[F] RatFunc F, f RatFunc.X=algebraMap F[X]
      (RatFunc F) a ∧ finrankAlong f=d := by
  let w := algebraMap F[X] (RatFunc F) a
  have tr : Transcendental F w := by apply RatFunc.transcendental_of_ne_C; rintro ⟨c,e⟩
                                     have h := congrArg (fun r : RatFunc F => r.num.natDegree) e
                                     simp [w,nd] at h; omega
  exact ⟨subst w tr,subX ..,by rw [subDegree]; simp [w,nd]⟩
omit [IsAlgClosed K] in
private lemma substitutions : ∃ t g powU : R K →ₐ[K] R K,
    t RatFunc.X=RatFunc.X^3/2 ∧ g RatFunc.X=H RatFunc.X ∧ powU RatFunc.X=RatFunc.X^3 ∧
    finrankAlong t=3 ∧ finrankAlong g=6 ∧ finrankAlong powU=3 := by
  let x := (X:K[X]); let n := 2304*(x^2+x+1)^3; let d := x^2*(x+1)^2
  have nn : n.natDegree=6 := by dsimp [n,x]; compute_degree!
  have nd : d.natDegree=4 := by dsimp [d,x]; compute_degree!
  have dz : d≠0 := by intro h; rw [h,natDegree_zero] at nd; contradiction
  have dm : d.Monic := by dsimp [d,x]; monicity!
  have cp (r : K) (h : n.eval r≠0) : IsCoprime n (X-C r) :=
    ((irreducible_X_sub_C r).coprime_iff_not_dvd.mpr (fun dv => h ((dvd_iff_isRoot).mp dv))).symm
  have cop : IsCoprime n d := by
    have a := cp 0 (by norm_num [n,x,eval_ofNat]); have b := cp (-1) (by norm_num [n,x,eval_ofNat])
    apply IsCoprime.mul_right <;> apply IsCoprime.pow_right
    · simpa [x] using a
    · simpa [x] using b
  let h := H (RatFunc.X : R K)
  have e : h=algebraMap K[X] (R K) n/algebraMap K[X] (R K) d := by simp [h,n,d,x,H,map_ofNat]
  have cross := (RatFunc.num_mul_eq_mul_denom_iff (x:=h) dz).mpr e
  have de : d=h.denom := Polynomial.eq_of_monic_of_associated dm (RatFunc.monic_denom h)
    (associated_of_dvd_dvd (cop.symm.dvd_of_dvd_mul_left ⟨h.num,by rw [←cross,mul_comm]⟩)
      ((RatFunc.denom_dvd (x:=h) dz).mpr ⟨n,e⟩))
  rw [←de] at cross; have nu := mul_right_cancel₀ dz cross
  have tr : Transcendental K h := by apply RatFunc.transcendental_of_ne_C; rintro ⟨a,ha⟩
                                     rw [de,ha,RatFunc.denom_C,natDegree_one] at nd; contradiction
  obtain ⟨t,tx,dt⟩ := degPoly K (C (1/2)*X^3) 3 (by compute_degree!) (by decide)
  obtain ⟨r,rx,dr⟩ := degPoly K (X^3) 3 (by compute_degree!) (by decide)
  exact ⟨t,subst h tr,r,by rw [tx]; simp [map_ofNat]; ring,subX ..,by simpa using rx,dt,
    by rw [subDegree,←de,nd,nu,nn]; decide,dr⟩
private lemma degreeNine : ∃ φ : T K →ₐ[K] S K, finrankAlong φ=9 ∧
    φ (incT K RatFunc.X)=u K ∧ φ (AdjoinRoot.root (targetPoly K))=v K := by
  obtain ⟨t,g,r,tx,gx,rx,dt,dg,dr⟩ := substitutions K
  obtain ⟨eq,cube⟩ := coordinateRel K
  let f := (incS K).comp (t.comp g)
  have value : f RatFunc.X=(u K)^3 := by
    change incS K (t (g RatFunc.X))=_; rw [gx,cube]; simp [H,tx,map_ofNat,x]
  have trans : Transcendental K (u K) := fun alg => transImage f (value ▸ alg.pow 3)
  let s := subst (u K) trans
  have rel : eval₂ s.toRingHom (v K) (targetPoly K)=0 := by
    change eval₂ s.toRingHom (v K) (X^2-C (RatFunc.X^3-15552))=0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_sub,map_pow,map_ofNat]; change _-(s RatFunc.X^3-15552)=0
    rw [show s RatFunc.X=u K from subX ..]; linear_combination eq
  let φ := AdjoinRoot.liftAlgHom (targetPoly K) s (v K) rel
  have agree (a : R K) : φ (incT K a)=s a := AdjoinRoot.lift_of rel
  have square : (φ.comp ((incT K).comp r))=f := by
    apply fromX; change φ (incT K (r RatFunc.X))=_
    rw [agree,rx,map_pow,value,show s RatFunc.X=u K from subX ..]
  have ds : finrankAlong (incS K)=3 := by
    unfold finrankAlong; rw [show (incS K).toRingHom.toAlgebra=inferInstanceAs (Algebra (R K)
      (S K)) by
      exact Algebra.algebra_ext _ _ fun _ => rfl]
    rw [(AdjoinRoot.powerBasis (srcIrr K).out.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]; unfold sourcePoly; compute_degree!
  have dtar : finrankAlong (incT K)=2 := by
    unfold finrankAlong; rw [show (incT K).toRingHom.toAlgebra=inferInstanceAs (Algebra (R K)
      (T K)) by
      exact Algebra.algebra_ext _ _ fun _ => rfl]
    rw [(AdjoinRoot.powerBasis (dstIrr K).out.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]; unfold targetPoly; compute_degree!
  have d := congrArg finrankAlong square; simp only [f,finrankAlong_comp,dr,dtar,dt,dg,ds] at d
  exact ⟨φ,by omega,(agree _).trans (subX ..),AdjoinRoot.lift_root rel⟩

end Functions

private lemma irrTwo : Irreducible (X^3-C 2 : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide); intro u h
  have v := congrArg (padicValRat 2) h; rw [padicValRat.pow] at v
  have val : padicValRat 2 (2:ℚ)=1 := padicValRat.self (by decide : 1<2); rw [val] at v; omega
private lemma oddCubes (c : ℚ) (hc : c = 3 ∨ c = 3 / 2) : Irreducible (X ^ 3 - C c) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide); intro u h
  have v := congrArg (padicValRat 3) h; rw [padicValRat.pow] at v
  have val : padicValRat 3 (3:ℚ)=1 := padicValRat.self (by decide : 1<3)
  have unit : padicValRat 3 (2:ℚ)=0 := by
    rw [show (2:ℚ)=((2:ℕ):ℚ) by norm_num,padicValRat.of_nat]; norm_num
  rcases hc with rfl|rfl
  · rw [val] at v; omega
  · let primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.div (by norm_num) (by norm_num),val,unit] at v; omega
private lemma irrCyclo : Irreducible (X^2+X+1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc,show (X^2+X+1 : ℚ[X]).natDegree=2 by compute_degree!]; decide
  · intro x h; rw [IsRoot.def] at h; simp only [eval_add,eval_pow,eval_X,eval_one] at h
    nlinarith [sq_nonneg (2*x+1)]
private local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private lemma separated : (∃ a : ℚ_[31],a^3=2) ∧ ∀ b : ℚ_[31],b^3≠3 := by
  have r : ‖(62:ℤ_[31])‖<1 := by
    simpa only [Int.cast_ofNat] using ((PadicInt.norm_int_lt_one_iff_dvd (p:=31) 62).mpr
      (by decide))
  have g : ‖(48:ℤ_[31])‖=1 := le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt fun z =>
    (by decide : ¬(31:ℤ)∣48) ((PadicInt.norm_int_lt_one_iff_dvd (p:=31) 48).mp z))
  obtain ⟨u,hu,_,_,_⟩ := hensels_lemma (F:=(X^3-2 : ℤ[X])) (a:=(4:ℤ_[31])) (by
    norm_num [Polynomial.derivative_sub,Polynomial.derivative_pow,←Polynomial.C_ofNat,
      map_ofNat]; exact (g ▸ (by simpa using r)))
  have u3 : u^3=2 := by simpa [map_ofNat,sub_eq_zero] using hu
  refine ⟨⟨algebraMap ℤ_[31] ℚ_[31] u,by
    simpa only [map_pow,map_ofNat] using congrArg (algebraMap ℤ_[31] ℚ_[31]) u3⟩,?_⟩
  intro b h; have hi : IsIntegral ℤ_[31] b := ⟨X^3-3,by monicity!,by simp [h]⟩
  obtain ⟨v,hv⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hi
  have v3 : v^3=3 := (IsFractionRing.injective ℤ_[31] ℚ_[31]) (by rw [map_pow,hv,h,map_ofNat])
  apply (by decide +kernel : ∀ z : ZMod 31,z^3≠3) (PadicInt.toZMod v)
  simpa only [map_pow,map_ofNat] using congrArg (PadicInt.toZMod (p:=31)) v3
private lemma cycloEq {K : Type*} [Field K] (w : K) (hw : IsPrimitiveRoot w 3) : w^2+w+1=0 := by
  have h := hw.geom_sum_eq_zero (by decide : 1<3)
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using h
private lemma splittingDegree {K : Type*} [Field K] [CharZero K] (a b w : K) (ha :
    a ^ 3 = 2) (hb : b ^ 3 = 3)
    (hw : IsPrimitiveRoot w 3) : Module.finrank ℚ (adjoin ℚ ({a,b,w}:Set K))=18 := by
  let A := ℚ⟮a⟯; let B := (adjoin ℚ ({a,b}:Set K)); let L := adjoin ℚ ({a,b,w}:Set K)
  have ma : (X^3-C 2 : ℚ[X])=minpoly ℚ a := minpoly.eq_of_irreducible_of_monic irrTwo
    (by simp [ha,map_ofNat]) (by monicity!)
  have ia : IsIntegral ℚ a := ⟨X^3-C 2,by monicity!,by simp [ha,map_ofNat]⟩
  have dA : Module.finrank ℚ A=3 := by rw [adjoin.finrank ia,←ma]; compute_degree!
  obtain ⟨aa,ae⟩ := separated.1
  let embed : A →ₐ[ℚ] ℚ_[31] := (adjoin.powerBasis ia).lift aa (by
    rw [adjoin.powerBasis_gen,←minpoly.algHom_eq A.val A.val.injective]
    change aeval aa (minpoly ℚ a)=0
    rw [←ma]; simp [ae,map_ofNat])
  have ib : Irreducible (X^3-C (3:A)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide); intro v e
    exact separated.2 (embed v) (by simpa only [map_pow,map_ofNat] using congrArg embed e)
  let bA := adjoin A ({b}:Set K)
  have mb : (X^3-C (3:A))=minpoly A b := minpoly.eq_of_irreducible_of_monic ib (by simp [hb,
    map_ofNat]) (by monicity!)
  have bD : Module.finrank A bA=3 := by
    rw [adjoin.finrank (show IsIntegral A b from ⟨_,monic_X_pow_sub_C (3:A) (by decide : 3≠0),
      by simp [hb,map_ofNat]⟩),←mb]; compute_degree!
  have be : bA.restrictScalars ℚ=B := by rw [adjoin_adjoin_left]; congr 1
  have dB : Module.finrank ℚ B=9 := by
    rw [←be]; change Module.finrank ℚ bA=9; rw [←Module.finrank_mul_finrank ℚ A bA,dA,bD]
  have notRoot (x : B) : x^2+x+1≠0 := by
    intro hx; have mx : (X^2+X+1 : ℚ[X])=minpoly ℚ x := minpoly.eq_of_irreducible_of_monic irrCyclo
      (by simp [hx]) (by monicity!)
    have d2 : Module.finrank ℚ ℚ⟮x⟯=2 := by
      rw [adjoin.finrank (show IsIntegral ℚ x from ⟨_,show (X^2+X+1 : ℚ[X]).Monic by monicity!,
        by simp [hx]⟩),←mx]; compute_degree!
    have d := Module.finrank_mul_finrank ℚ ℚ⟮x⟯ B; rw [d2,dB] at d; omega
  have iw : Irreducible (X^2+X+1 : B[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,show (X^2+X+1 : B[X]).natDegree=2 by compute_degree!]; decide
    · intro x; simpa [IsRoot.def] using notRoot x
  have mw : (X^2+X+1 : B[X])=minpoly B w := minpoly.eq_of_irreducible_of_monic iw
    (by simp [cycloEq w hw]) (by monicity!)
  let C := adjoin B ({w}:Set K)
  have wd : Module.finrank B C=2 := by
    rw [adjoin.finrank (show IsIntegral B w from ⟨_,show (X^2+X+1 : B[X]).Monic by monicity!,
      by simp [cycloEq w hw]⟩),←mw]; compute_degree!
  have ce : C.restrictScalars ℚ=L := by
    rw [adjoin_adjoin_left]; congr 1; ext; simp only [Set.mem_union,Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  change Module.finrank ℚ L=18; rw [←ce]; change Module.finrank ℚ C=18
  rw [←Module.finrank_mul_finrank ℚ B C,dB,wd]


/-- In characteristic zero, for a³=2, b³=3 and w a primitive cube root of unity, the three
distinct ratios on each axis, in the order z=0, y=0, x=0. -/
@[expose] public def ratio {K : Type*} [Field K] (a b w : K) (i j : Fin 3) : K :=
  (![ -a,-b,-b/a] : Fin 3 → K) i * w^j.val
private lemma axisRoots {K : Type*} [Field K] [CharZero K] (a b w : K) (ha :
    a ^ 3 = 2) (hb : b ^ 3 = 3)
    (hw : IsPrimitiveRoot w 3) (i : Fin 3) (x : K) :
    x^3=(![-2,-3,-3/2] : Fin 3 → K) i ↔ ∃! j : Fin 3,x=ratio a b w i j := by
  let r := (![ -a,-b,-b/a] : Fin 3 → K) i
  have an : a≠0 := by rintro rfl; norm_num at ha
  have bn : b≠0 := by rintro rfl; norm_num at hb
  have rn : r≠0 := by fin_cases i <;> simp [r,an,bn]
  have eq : r^3=(![-2,-3,-3/2] : Fin 3 → K) i := by
    fin_cases i
    · change (-a)^3= -2; linear_combination -ha
    · change (-b)^3= -3; linear_combination -hb
    · change (-b/a)^3= -3/2; rw [div_pow,ha]; linear_combination -hb/2
  change _ ↔ ∃! j : Fin 3, x=r*w^j.val
  constructor
  · intro h; obtain ⟨j,hj,ej⟩ := hw.eq_pow_of_pow_eq_one (ξ:=x/r) (by rw [div_pow,eq,h,
    div_self (eq ▸ pow_ne_zero _ rn)])
    refine ⟨⟨j,hj⟩,(eq_div_iff rn).mp ej |>.symm.trans (mul_comm ..),?_⟩
    intro k hk; apply Fin.ext; apply hw.pow_inj k.isLt hj; rw [ej,eq_div_iff rn,mul_comm]
    exact hk.symm
  · rintro ⟨j,ex,_⟩; rw [ex,mul_pow,←pow_mul,mul_comm j.val 3,pow_mul,hw.pow_eq_one,one_pow,
    mul_one,eq]
private lemma generates {K : Type*} [Field K] [CharZero K] (a b w : K) (ha : a ^ 3 = 2) :
    adjoin ℚ (Set.range fun k : Fin 3 × Fin 3 => ratio a b w k.1 k.2)=adjoin ℚ ({a,b,w}:Set K) := by
  let L := adjoin ℚ ({a,b,w}:Set K); let D := adjoin ℚ
    (Set.range fun k : Fin 3 × Fin 3 => ratio a b w k.1 k.2)
  have ar : a∈L := subset_adjoin _ _ (by simp); have br : b∈L := subset_adjoin _ _ (by simp)
  have wr : w∈L := subset_adjoin _ _ (by simp)
  apply le_antisymm
  · apply adjoin_le_iff.mpr; rintro _ ⟨⟨i,j⟩,rfl⟩; change ((![ -a,-b,-b/a] : Fin 3 → K) i)*w^j.val∈L
    refine L.mul_mem ?_ (L.toSubalgebra.pow_mem wr j.val)
    fin_cases i
    · exact L.neg_mem ar
    · exact L.neg_mem br
    · exact L.div_mem (L.neg_mem br) ar
  · have mem (i j : Fin 3) : ratio a b w i j∈D := subset_adjoin _ _ ⟨(i,j),rfl⟩
    have aD : a∈D := by simpa [ratio] using D.neg_mem (mem 0 0)
    have bD : b∈D := by simpa [ratio] using D.neg_mem (mem 1 0)
    have an : a≠0 := by rintro rfl; norm_num at ha
    have wD : w∈D := by simpa [ratio,an] using D.div_mem (mem 0 1) (mem 0 0)
    apply adjoin_le_iff.mpr; intro x hx; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
/-- In characteristic zero with w a primitive cube root of unity, cyclically permute the
Fermat coordinates and then multiply by cube-root phases. -/
@[expose] public def deck {K : Type*} [Field K] (w : K) (i j : Fin 3) (P : Fin 3 → K)
  (k : Fin 3) : K :=
  w^(i.val*k.val)*P (k+j)
private lemma rotate {K : Type*} [Field K] (P : Fin 3 → K) (j : Fin 3) :
    P (0+j)*P (1+j)*P (2+j)=P 0*P 1*P 2 ∧
    (∀ h : K,coords ((P (0+j))^3) ((P (1+j))^3) ((P (2+j))^3) h=coords ((P 0)^3) ((P 1)^3)
      ((P 2)^3) h) := by
  have go (x y z : K) (h : K) : coords (y^3) (z^3) (x^3) h=coords (x^3) (y^3) (z^3) h := by
    apply Prod.ext <;> unfold coords <;> dsimp only <;> ring
  fin_cases j
  · exact ⟨rfl,fun _ => rfl⟩
  · refine ⟨?_,go (P 0) (P 1) (P 2)⟩; change P 1*P 2*P 0=_; ring
  · exact ⟨by change P 2*P 0*P 1=_; ring,fun h => (go (P 1) (P 2) (P 0) h).trans (go ..)⟩
private lemma phase {K : Type*} [Field K] (w : K) (hw :
    w ^ 3 = 1) (i : Fin 3) (e : ℕ) : (w ^ (i.val * e)) ^ 3 = 1 := by
  rw [←pow_mul,mul_comm (i.val*e) 3,pow_mul,hw,one_pow]
private lemma invariant {K : Type*} [Field K] (d w : K) (hw :
    IsPrimitiveRoot w 3) (i j : Fin 3) (P : Fin 3 → K) :
    let Q := deck w i j P
    Q 0*Q 1*Q 2=P 0*P 1*P 2 ∧
    coords ((Q 0)^3) ((Q 1)^3) ((Q 2)^3) (Q 0*Q 1*Q 2/d)=
    coords ((P 0)^3) ((P 1)^3) ((P 2)^3) (P 0*P 1*P 2/d) := by
  change (deck w i j P 0*deck w i j P 1*deck w i j P 2)=_ ∧ _
  have pre : deck w i j P 0*deck w i j P 1*deck w i j P 2=P 0*P 1*P 2 := by
    rw [←(rotate P j).1]; unfold deck
    have ph : w^(i.val*0)*w^(i.val*1)*w^(i.val*2)=1 := by
      rw [←pow_add,←pow_add,show i.val*0+i.val*1+i.val*2=3*i.val by omega,pow_mul,
        hw.pow_eq_one,one_pow]
    calc _ = (w^(i.val*0)*w^(i.val*1)*w^(i.val*2))*(P (0+j)*P (1+j)*P (2+j)) := by
           change w^(i.val*0)*_*(w^(i.val*1)*_)*(w^(i.val*2)*_)=_; ring
         _ = _ := by rw [ph,one_mul]
  refine ⟨pre,?_⟩; rw [pre]; simp only [deck,mul_pow,phase w hw.pow_eq_one,one_mul]
  exact (rotate P j).2 _
private lemma free {K : Type*} [Field K] [CharZero K] (w : K) (hw : IsPrimitiveRoot w 3)
    (P : Fin 3 → K) (notZero : ∃ k, P k ≠ 0) (eq : (P 0) ^ 3 + (P 1) ^ 3 + (P 2) ^ 3 = 0)
      (i j : Fin 3)
    (scalar : K) (ns : scalar ≠ 0) (fix : ∀ k, deck w i j P k = scalar * P k) : i = 0 ∧ j = 0 := by
  have nw := (hw.isUnit (by decide)).ne_zero
  have zero (k : Fin 3) : P (k+j)=0 ↔ P k=0 := by
    have e := fix k; unfold deck at e; simpa [mul_eq_zero,nw,ns] using (congrArg (·=0) e).to_iff
  have nn : ¬(P 0=0 ∧ P 1=0 ∧ P 2=0) := by
    rintro ⟨a,b,c⟩; obtain ⟨k,n⟩ := notZero; fin_cases k <;> contradiction
  have jm : j=0 := by
    by_contra jn
    have allN : P 0*P 1*P 2≠0 := by
      have z0 := zero 0; have z1 := zero 1; have z2 := zero 2
      fin_cases j <;> simp_all [mul_eq_zero]
    have mul := (invariant 1 w hw i j P).1; rw [fix,fix,fix] at mul
    have l3 : scalar^3=1 := by apply mul_right_cancel₀ allN; linear_combination mul
    have move (k : Fin 3) : (P (k+j))^3=(P k)^3 := by
      have h := congrArg (·^3) (fix k); simpa only [deck,mul_pow,phase w hw.pow_eq_one,l3,
        one_mul] using h
    have m0 := move 0; have m1 := move 1; have m2 := move 2
    have e3 : (P 0)^3=0 := by
      fin_cases j
      · contradiction
      · change (P 1)^3=(P 0)^3 at m0; change (P 2)^3=(P 1)^3 at m1
        linear_combination (eq-2*m0-m1)/3
      · change (P 2)^3=(P 0)^3 at m0; change (P 1)^3=(P 2)^3 at m2
        linear_combination (eq-2*m0-m2)/3
    exact allN (by simp [pow_eq_zero_iff (by decide : 3≠0) |>.mp e3])
  subst j; simp only [deck,add_zero] at fix
  refine ⟨?_,rfl⟩; by_contra ni
  have diff (k l : Fin 3) (h : k≠l) : w^(i.val*k.val)≠w^(i.val*l.val) := by
    intro e
    have ep : (i.val*k.val)%3=(i.val*l.val)%3 := hw.pow_inj (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (by simpa only [hw.eq_orderOf,pow_mod_orderOf] using e)
    exact (by decide : ∀ i k l : Fin 3,i≠0 → k≠l → (i.val*k.val)%3≠(i.val*l.val)%3) i k l ni h ep
  have line (k : Fin 3) (n : P k≠0) : w^(i.val*k.val)=scalar := mul_right_cancel₀ n (fix k)
  have excl (k l : Fin 3) (h : k≠l) : P k=0 ∨ P l=0 := by
    by_contra! bad; exact diff k l h ((line k bad.1).trans (line l bad.2).symm)
  have a := excl 0 1 (by decide); have b := excl 0 2 (by decide); have c := excl 1 2 (by decide)
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> simp_all


private lemma distinctDeck {K : Type*} [Field K] [CharZero K] (a b w : K)
    (ha : a ^ 3 = 2) (hb : b ^ 3 = 3) (hw : IsPrimitiveRoot w 3) (i j k l : Fin 3) (s : K)
    (eq : ∀ h, deck w i j (![1, a, -b]) h = s * deck w k l (![1, a, -b]) h) : i = k ∧ j = l := by
  let P : Fin 3 → K := ![1,a,-b]
  have an : a≠0 := by rintro rfl; norm_num at ha
  have bn : b≠0 := by rintro rfl; norm_num at hb
  have pn (h : Fin 3) : P h≠0 := by fin_cases h <;> simp [P,an,bn]
  have n := mul_ne_zero (mul_ne_zero (pn 0) (pn 1)) (pn 2)
  have e := (invariant 1 w hw i j P).1
  change deck w i j P 0*deck w i j P 1*deck w i j P 2=_ at e
  have ident (h) : deck w i j P h=s*deck w k l P h := eq h
  rw [ident,ident,ident] at e; have f := (invariant 1 w hw k l P).1
  have s3 : s^3=1 := by apply mul_right_cancel₀ n; linear_combination e-s^3*f
  have cubes (h : Fin 3) : (P (h+j))^3=(P (h+l))^3 := by
    have t := congrArg (·^3) (ident h)
    simpa only [deck,mul_pow,phase _ hw.pow_eq_one,s3,one_mul] using t
  have cube (m : Fin 3) : (P m)^3=((![1,2,-3] : Fin 3 → ℤ) m:K) := by
    fin_cases m
    · norm_num [P]
    · simpa [P] using ha
    · change (-b)^3=((-3:ℤ):K); push_cast; linear_combination -hb
  have c0 := cubes 0; rw [zero_add,zero_add,cube,cube] at c0
  have z : (![1,2,-3] : Fin 3 → ℤ) j=(![1,2,-3] : Fin 3 → ℤ) l := by exact_mod_cast c0
  have jl := (by decide : ∀ j l : Fin 3,
    (![1,2,-3] : Fin 3 → ℤ) j=(![1,2,-3] : Fin 3 → ℤ) l → j=l) j l z
  subst l; refine ⟨Fin.ext ?_,rfl⟩
  have h0 := ident 0; change w^(i.val*0)*P (0+j)=s*(w^(k.val*0)*P (0+j)) at h0
  have one : s=1 := by simpa [pn] using h0.symm
  have h1 := ident 1; change w^(i.val*1)*P (1+j)=s*(w^(k.val*1)*P (1+j)) at h1
  rw [one,one_mul,mul_one,mul_one] at h1; exact hw.pow_inj i.isLt k.isLt (mul_right_cancel₀
    (pn _) h1)

private lemma fiberInfinity {K : Type*} [Field K] [CharZero K] (x y z : K)
    (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (on : x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 = 0) :
    let a := x^3; let b := 2*y^3; let c := 3*z^3; let h := x*y*z
    (h^3=0 ↔ x=0 ∨ y=0 ∨ z=0) ∧ (h=0 → 4*(a-b)*(b-c)*(c-a)≠0) := by
  dsimp only; constructor
  · simp [mul_eq_zero,or_assoc]
  · intro h; have general (a b c : K) (sum : a+b+c=0) (nn : a≠0 ∨ b≠0 ∨ c≠0)
        (e : a=0 ∨ b=0 ∨ c=0) : 4*(a-b)*(b-c)*(c-a)≠0 := by
      rcases e with rfl|rfl|rfl <;> simp only [mul_ne_zero_iff,sub_ne_zero] <;>
        refine ⟨⟨⟨by norm_num,?_⟩,?_⟩,?_⟩ <;> intro bad <;> apply nn.elim <;> intros <;> grind
    apply general _ _ _ on
    · simpa using nz
    · simpa [mul_eq_zero,or_assoc] using h
private lemma normalize {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) (h : A →+ B)
    (translation : ∀ x, h x = f x - f 0) (onto : Function.Surjective h)
    (ker : ∀ x, h x = 0 ↔ (3 : ℕ) • x = 0) (sur : Function.Surjective (fun x : A => (3:ℕ) • x)) :
    ∃ e : A ≃+ B, ∀ x,f x-f 0=e (3 • x) := by
  let r := Function.surjInv sur
  have sectionR (x : A) : 3 • r x=x := Function.surjInv_eq sur x
  have eq (a b : A) : h a=h b ↔ (3:ℕ) • a=3 • b := by
    rw [←sub_eq_zero,←map_sub,ker,nsmul_sub,sub_eq_zero]
  let g : A →+ B :=
    { toFun := fun x => h (r x)
      map_zero' := by rw [←h.map_zero]; apply (eq ..).mpr; rw [sectionR,nsmul_zero]
      map_add' := fun x y => by
        rw [←map_add]; apply (eq ..).mpr; rw [nsmul_add,sectionR,sectionR,sectionR] }
  have inj : Function.Injective g := fun a b E => by
    have k := (eq (r a) (r b)).mp E; rwa [sectionR,sectionR] at k
  have s : Function.Surjective g := by
    intro y; obtain ⟨x,rfl⟩ := onto y; exact ⟨3 • x,(eq ..).mpr (sectionR _)⟩
  exact ⟨AddEquiv.ofBijective g ⟨inj,s⟩,fun x => (translation x).symm.trans ((eq ..).mpr
    (sectionR _)).symm⟩
open WeierstrassCurve WeierstrassCurve.Affine
/-- The rescaled Weierstrass equation v²=u³−243. -/
@[expose] public def E : Affine ℚ := ⟨0,0,0,0,-243⟩
private lemma onP : E.Nonsingular 7 (-10) := by norm_num [nonsingular_iff,equation_iff,E]
private lemma onD : E.Nonsingular (16009/400) (2021723/8000) := by
  norm_num [nonsingular_iff,equation_iff,E]
private lemma twice : (2:ℕ) • Point.some 7 (-10) onP=Point.some _ _ onD := by decide +kernel
private lemma infOrder (NL : ∀ x y : ℚ,∀ h : E.Nonsingular x y,IsOfFinAddOrder (Point.some x y h) →
    ∃ z : ℤ,x=z) : ¬IsOfFinAddOrder (Point.some 7 (-10) onP) := by
  intro ht; have k := ht.nsmul (n:=2); rw [twice] at k
  obtain ⟨z,h⟩ := NL _ _ _ k; have q : (16009:ℚ)=400*z := by linear_combination 400*h
  have eq : (16009:ℤ)=400*z := by exact_mod_cast q
  omega
end DiagonalFlex
open DiagonalFlex WeierstrassCurve WeierstrassCurve.Affine Polynomial IntermediateField
  AlgebraicCurve
attribute [local instance] srcIrr dstIrr

/-- **A nine-flex quotient of a diagonal cubic and an infinite-order rational image.**
Work in characteristic zero. On x³+2y³+3z³=0 write A=x³, B=2y³, C=3z³, h=xyz.
For h ≠ 0 the functions
U=−4(AB+BC+CA)/h² and V=4(A−B)(B−C)(C−A)/h³ satisfy V²=U³−15552. At (1:1:−1)
the image is (28,−80), or P=(7,−10) after U=4u,V=8v on v²=u³−243. Since
2P=(16009/400,2021723/8000), P has infinite order assuming the Nagell–Lutz criterion.
On the function fields over algebraically closed constants of characteristic zero, t=A/B satisfies
U³=2304(t²+t+1)³/(t²(t+1)²). The source has degree nine over t, the rational function of t
has degree six, and the target has degree six over U³. Thus the map has degree nine.
In Fermat coordinates (x,∛2 y,∛3 z) a cyclic rotation and multiplication by (1,ζ,ζ²), with
ζ a primitive cube root of unity, preserve the invariant functions. The nine transformations
act without fixed points except for the identity. At h=0 the projective image is infinity.
The Hessian determinant is 1296xyz: by the Hessian criterion the nine points there are flexes.
Their three ratios satisfy r³=−2,−3,−3/2, respectively. Each gives one Galois orbit of size three;
together their splitting field is ℚ(∛2,∛3,ζ), of degree eighteen. There is no rational flex.
The Jacobian discussion is an interpretation: only the abstract factorization is proved,
assuming surjectivity and the kernel condition. In that interpretation use the rational base
point as origin, the genus-one identification with the Jacobian, and the quotient by the
full geometric three-torsion.
The origin-preserving homomorphism is obtained by subtracting (28,−80); it corresponds,
up to target isomorphism, to multiplication by three. The unshifted map does not send the
chosen origin to infinity.

Source: J. S. Milne, *Elliptic Curves* (2006),
[IV, Exercise 7.25, p. 143](https://www.jmilne.org/math/Books/ectext6.pdf#page=151),
and [II, Remark 5.2(c), p. 65](https://www.jmilne.org/math/Books/ectext6.pdf#page=73).
The invariant functions and the arithmetic of this example are derived here. -/
public theorem a_nine_flex_quotient_of_a_diagonal_cubic_and_an_infinite_order_rational_image :
    (∀ (K : Type) [Field K] [CharZero K] (x y z : K),x^3+2*y^3+3*z^3=0 →
      let a := x^3; let b := 2*y^3; let c := 3*z^3; let h := x*y*z
      (h≠0 → (coords a b c h).2^2=(coords a b c h).1^3-15552) ∧
      (x≠0 ∨ y≠0 ∨ z≠0 → (h^3=0 ↔ x=0 ∨ y=0 ∨ z=0) ∧ (h=0 → 4*(a-b)*(b-c)*(c-a)≠0)) ∧
      (Matrix.diagonal (![6*x,12*y,18*z] : Fin 3 → K)).det=1296*h) ∧
    (coords (1:ℚ) 2 (-3) (-1)=(28,-80)) ∧
    (∃ (hP : E.Nonsingular 7 (-10)) (hD : E.Nonsingular (16009/400) (2021723/8000)),
      (2:ℕ) • Point.some _ _ hP=Point.some _ _ hD ∧ ((∀ x y : ℚ,∀ h : E.Nonsingular x y,
      IsOfFinAddOrder (Point.some x y h) → ∃ z : ℤ,x=z) → ¬IsOfFinAddOrder (Point.some _ _ hP))) ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      let x := AdjoinRoot.of (sourcePoly K) RatFunc.X; let z := AdjoinRoot.root (sourcePoly K)
      let uv := coords (x^3) 2 (3*z^3) (x*z); let t := x^3/2
      uv.1^3=2304*(t^2+t+1)^3/(t^2*(t+1)^2) ∧
      ∃ φ : T K →ₐ[K] S K, finrankAlong φ=9 ∧ φ (AdjoinRoot.of (targetPoly K) RatFunc.X)=uv.1 ∧
        φ (AdjoinRoot.root (targetPoly K))=uv.2) ∧
    (∀ (K : Type) [Field K] [CharZero K] (a b w : K),a^3=2 → b^3=3 → IsPrimitiveRoot w 3 →
      (∀ i : Fin 3,∀ r : K,r^3=(![-2,-3,-3/2] : Fin 3 → K) i ↔ ∃! j : Fin 3,r=ratio a b w i j) ∧
      adjoin ℚ (Set.range fun k : Fin 3 × Fin 3 => ratio a b w k.1 k.2)=adjoin ℚ ({a,b,w}:Set K) ∧
      Module.finrank ℚ (adjoin ℚ ({a,b,w}:Set K))=18 ∧
      (∀ i j k l : Fin 3,∀ s : K, (∀ h,deck w i j (![1,a,-b]) h=s*deck w k l (![1,a,-b]) h) →
        i=k ∧ j=l) ∧ ∀ (i j : Fin 3) (P : Fin 3 → K), let Q := deck w i j P
        (coords ((Q 0)^3) ((Q 1)^3) ((Q 2)^3) (Q 0*Q 1*Q 2/(a*b))=
          coords ((P 0)^3) ((P 1)^3) ((P 2)^3) (P 0*P 1*P 2/(a*b))) ∧
        ((∃ k,P k≠0) → (P 0)^3+(P 1)^3+(P 2)^3=0 → ∀ l : K,l≠0 → (∀ k,Q k=l*P k) → i=0 ∧ j=0)) ∧
    Irreducible (X^3-C (2:ℚ)) ∧ Irreducible (X^3-C (3:ℚ)) ∧ Irreducible (X^3-C (3/2:ℚ)) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A → B) (h : A →+ B),
      (∀ x,h x=f x-f 0) → Function.Surjective h → (∀ x,h x=0 ↔ (3:ℕ) • x=0) →
      Function.Surjective (fun x : A => (3:ℕ) • x) → ∃ e : A ≃+ B,∀ x,f x-f 0=e (3 • x)) := by
  refine ⟨?_,by decide +kernel,⟨onP,onD,twice,infOrder⟩,?_,?_,irrTwo,oddCubes _ (Or.inl rfl),
    oddCubes _ (Or.inr rfl),?_⟩
  · intro K _ _ x y z on; exact ⟨equation _ _ _ _ on (by ring),fun n => fiberInfinity _ _ _ n on,
      by rw [Matrix.det_diagonal,Fin.prod_univ_three]; change (6*x)*(12*y)*(18*z)=_; ring⟩
  · intro K _ _ _; exact ⟨(coordinateRel K).2,degreeNine K⟩
  · intro K _ _ a b w ha hb hw; refine ⟨axisRoots _ _ _ ha hb hw,generates _ _ _ ha,
    splittingDegree _ _ _ ha hb hw,distinctDeck _ _ _ ha hb hw,?_⟩
    intro i j P; exact ⟨(invariant (a*b) w hw i j P).2,fun nz eq => free w hw P nz eq i j⟩
  · intros; apply DiagonalFlex.normalize <;> assumption
end MetaMathlibExt
