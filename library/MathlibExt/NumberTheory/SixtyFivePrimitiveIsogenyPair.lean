/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SixtyFivePair
open WeierstrassCurve WeierstrassCurve.Affine
/-- The minimal equations y²+xy=x³−x and y²+xy=x³+4x+1. -/
@[expose] public def E (b : Bool) (K : Type*) [CommRing K] : Affine K :=
  if b then ⟨1,0,0,4,1⟩ else ⟨1,0,0,-1,0⟩
/-- Rational points on the first curve. -/
public abbrev A := (E false ℚ).Point
/-- Rational points on the second curve. -/
public abbrev B := (E true ℚ).Point
private def aPt (x y : ℚ) (h : (E false ℚ).Nonsingular x y) : A := Point.some x y h
private def bPt (x y : ℚ) (h : (E true ℚ).Nonsingular x y) : B := Point.some x y h
private def P := aPt 1 (-1) (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def Q := bPt 1 2 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def T := aPt 0 0 (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def U := bPt (-1/4) (1/8) (by rw [nonsingular_iff,equation_iff]; decide +kernel)
private def c {b : Bool} : (E b ℚ).Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x,y)
/-- The abscissa and ordinate after rescaling the minimal models. -/
@[expose] public def scale (b : Bool) (x y : ℚ) := (4*x+(if b then 1 else 0),8*y+4*x)
/-- The two rational maps in the rescaled coordinates, away from abscissa zero. -/
@[expose] public def phi (b : Bool) (x y : ℚ) : ℚ × ℚ :=
  if b then ((x-2+65/x)/4,y*(1-65/x^2)/8) else (x+1-16/x,y*(1+16/x^2))
private def unscale (b : Bool) (v : ℚ × ℚ) :=
  let k : ℚ := if b then 1 else 0; ((v.1-k)/4,(v.2-v.1+k)/8)
private def formula (b : Bool) : Option (ℚ × ℚ) → Option (ℚ × ℚ)
  | none => none
  | some (x,y) => let (u,v) := scale b x y
                   if u=0 then none else some (unscale (!b) (phi b u v))
private lemma scale_eq (b : Bool) (x y : ℚ) : (E b ℚ).Equation x y ↔
    let (u,v) := scale b x y; v^2=u^3+(if b then -2 else 1)*u^2+(if b then 65 else -16)*u := by
  rw [equation_iff]; cases b <;> dsimp [E,scale] <;> constructor <;> intro h
  all_goals first | linear_combination 64*h | linear_combination h/64
private lemma target (b : Bool) (x y : ℚ) (nx : x ≠ 0)
    (eq : y ^ 2 = x ^ 3 + (if b then -2 else 1) * x ^ 2 + (if b then 65 else -16) * x) :
    let (r,s) := phi b x y; s^2=r^3+(if b then 1 else -2)*r^2+(if b then -16 else 65)*r := by
  cases b <;> dsimp [phi] at eq ⊢
  · rw [mul_pow,eq]; field_simp; ring
  · rw [div_pow,mul_pow,eq]; field_simp; ring
private lemma coords_inj {b : Bool} : Function.Injective (c (b:=b)) := by
  intro x y h; cases x <;> cases y <;> simp_all [c]
/-- The dual isogenies in short coordinates send the exceptional points to infinity. -/
public def Formulas (f : A →+ B) (g : B →+ A) :=
  (∀ x,c (f x)=formula false (c x)) ∧ (∀ y,c (g y)=formula true (c y))
private lemma kernels (f : A →+ B) (g : B →+ A) (h : Formulas f g) :
    (∀ x,f x=0 ↔ x=0 ∨ x=T) ∧ (∀ y,g y=0 ↔ y=0 ∨ y=U) ∧ g Q=P ∧ f P=2 • Q := by
  refine ⟨?_,?_,coords_inj ((h.2 Q).trans (by decide +kernel)),
    coords_inj ((h.1 P).trans (by decide +kernel))⟩
  · intro x; cases x with
    | zero => exact iff_of_true (map_zero _) (Or.inl rfl)
    | some x y n =>
      rw [←coords_inj.eq_iff,h.1]; change (if 4*x+0=0 then none else some _)=none ↔ _
      by_cases nx : x=0
      · subst x; have d := (equation_iff ..).mp n.1; simp [E] at d; have e : y=0 := by nlinarith
        subst y; simp [T,aPt]
      · simp [nx,T,aPt,Point.some.injEq]
  · intro x; cases x with
    | zero => exact iff_of_true (map_zero _) (Or.inl rfl)
    | some x y n =>
      rw [←coords_inj.eq_iff,h.2]; change (if 4*x+1=0 then none else some _)=none ↔ _
      by_cases nx : 4*x+1=0
      · have e : x= -1/4 := by linarith
        subst x; have d := (equation_iff ..).mp n.1
        norm_num [E] at d; have e : y=1/8 := by nlinarith [sq_nonneg (y-1/8)]
        subst y; norm_num [U,bPt]
      · have ne : x≠ -1/4 := by intro h; rw [h] at nx; norm_num at nx
        simp [nx,ne,U,bPt,Point.some.injEq]
/-- Signed candidates for the two primitive quartic equations. -/
public def reps (b : Bool) : Finset ℤ := if b then {1,-1,5,-5,13,-13,65,-65} else {1,-1,2,-2}
private lemma signedFactors (b : Bool) (d : ℤ) :
    d∈reps b ↔ Squarefree d.natAbs ∧ d.natAbs∣(if b then 65 else 16) := by
  by_cases bound : d.natAbs≤65
  · let i : Fin 66 := ⟨d.natAbs,by omega⟩
    have check := (by decide +kernel : ∀ b : Bool,∀ i : Fin 66,∀ neg : Bool,
      ((if neg then -(i.val:ℤ) else (i.val:ℤ))∈reps b) ↔
        Squarefree i.val ∧ i.val∣(if b then 65 else 16)) b i
    by_cases nd : 0≤d
    · have eq : (d.natAbs:ℤ)=d := by rw [Int.natCast_natAbs,abs_of_nonneg nd]
      simpa only [i,ite_false,Bool.false_eq_true,eq] using check false
    · have eq : -(d.natAbs:ℤ)=d := by rw [Int.natCast_natAbs,abs_of_neg (lt_of_not_ge nd),neg_neg]
      simpa only [i,ite_true,eq] using check true
  · have nd : ¬d.natAbs∣(if b then 65 else 16) := by
      intro e; have h := Nat.le_of_dvd (show 0<(if b then 65 else 16) by cases b <;> decide) e
      cases b <;> simp_all <;> omega
    simp only [nd,and_false,iff_false]; intro e; cases b <;>
      simp only [reps,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,
        Finset.mem_singleton] at e
    · rcases e with rfl|rfl|rfl|rfl <;> exact bound (by decide)
    · rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact bound (by decide)
/-- The primitive quartic condition for a signed squarefree divisor in simple two-descent. -/
public def Image (b : Bool) (d : ℤ) := d∈reps b ∧ ∃ m e n : ℤ, IsCoprime m e ∧
  n^2=d*m^4+(if b then -2 else 1)*m^2*e^2+((if b then 65 else -16)/d)*e^4
private lemma obstruction (d : ℤ) (hd : d = 2 ∨ d = -2) (m e n : ℤ) (co : IsCoprime m e)
    (h : n ^ 2 = d * m ^ 4 + 1 * m ^ 2 * e ^ 2 + (-16 / d) * e ^ 4) : False := by
  obtain ⟨u,v,uv⟩ := co; let f := Int.castRingHom (ZMod 25)
  have q : ∀ M E N u v : ZMod 25,u*M+v*E=1 →
    (N^2=2*M^4+M^2*E^2-8*E^4 ∨ N^2= -2*M^4+M^2*E^2+8*E^4) → False := by
    intro M E N u v be eq
    have both := (by decide +kernel : ∀ M E N : ZMod 25,
      (N^2=2*M^4+M^2*E^2-8*E^4 ∨ N^2= -2*M^4+M^2*E^2+8*E^4) →
      (ZMod.castHom (by decide : 5∣25) (ZMod 5)) M=0 ∧
        (ZMod.castHom (by decide : 5∣25) (ZMod 5)) E=0) M E N eq
    have z := congrArg (ZMod.castHom (by decide : 5∣25) (ZMod 5)) be
    simp only [map_add,map_mul,map_one,both.1,both.2,mul_zero,add_zero] at z
    exact (by decide : (0:ZMod 5)≠1) z
  apply q (f m) (f e) (f n) (f u) (f v) (by simpa [f] using congrArg f uv)
  rcases hd with rfl|rfl
  · left; norm_num at h; simpa [f,sub_eq_add_neg] using congrArg f h
  · right; norm_num at h; simpa [f] using congrArg f h
private lemma images : (∀ d : ℤ,Image false d ↔ d∈({1,-1}:Finset ℤ)) ∧
    (∀ d : ℤ,Image true d ↔ d∈({1,5,13,65}:Finset ℤ)) := by
  constructor
  · intro d; constructor
    · rintro ⟨mem,m,e,n,co,h⟩
      simp only [reps,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · decide
      · decide
      · exact (obstruction _ (Or.inl rfl) _ _ _ co h).elim
      · exact (obstruction _ (Or.inr rfl) _ _ _ co h).elim
    · simp only [Finset.mem_insert,Finset.mem_singleton]; rintro (rfl|rfl)
      · exact ⟨by decide,1,0,1,by decide,by decide⟩
      · exact ⟨by decide,0,1,4,by decide,by decide⟩
  · intro d; constructor
    · rintro ⟨mem,m,e,n,co,h⟩; have nz : m≠0 ∨ e≠0 := by
        obtain ⟨u,v,z⟩ := co; by_contra! zz; simp [zz.1,zz.2] at z
      simp only [reps,ite_true,Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try decide
      all_goals
        norm_num at h; rcases nz with a|a <;>
          nlinarith [sq_pos_of_ne_zero a,pow_pos (sq_pos_of_ne_zero a) 2,sq_nonneg n,
            mul_nonneg (sq_nonneg m) (sq_nonneg e),sq_nonneg (m^2),sq_nonneg (e^2)]
    · simp only [Finset.mem_insert,Finset.mem_singleton]; rintro (rfl|rfl|rfl|rfl)
      · exact ⟨by decide,1,0,1,by decide,by decide⟩
      · exact ⟨by decide,1,1,4,by decide,by decide⟩
      · exact ⟨by decide,1,1,4,by decide,by decide⟩
      · exact ⟨by decide,0,1,1,by decide,by decide⟩

public local instance p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
public local instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private lemma order (b : Bool) (p : ℕ) [Fact p.Prime] (nd : (E b (ZMod p)).Δ ≠ 0) :
    Nat.card (E b (ZMod p)).Point=Fintype.card {v : ZMod p × ZMod p //
      v.2^2+v.1*v.2=v.1^3+(if b then 4 else -1)*v.1+(if b then 1 else 0)}+1 := by
  have el : (E b (ZMod p)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr nd)
  rw [Affine.natCard_point_eq_natCard_affineSolutions_add_one,←Nat.card_eq_fintype_card]; congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro v
  rw [equation_iff]
  cases b <;> simp [E]
private lemma orders (b : Bool) :
    Nat.card (E b (ZMod 3)).Point=6 ∧ Nat.card (E b (ZMod 11)).Point=10 := by
  cases b <;> constructor <;> rw [order _ _ (by decide +kernel)] <;> decide +kernel
/-- Prime-to-p torsion injects into the group of a good reduction. -/
public def Reduction := ∀ (b : Bool) (p : ℕ) [Fact p.Prime], p = 3 ∨ p = 11 → ∀ n : ℕ, p.Coprime n →
    ∃ f : (Submodule.torsionBy ℤ (E b ℚ).Point (n:ℤ)) →+ (E b (ZMod p)).Point,Function.Injective f
private lemma ordDvd (red : Reduction) (b : Bool) (p : ℕ) [Fact p.Prime] (hp : p = 3 ∨ p = 11)
    (x : (E b ℚ).Point) (co : p.Coprime (addOrderOf x)) :
    addOrderOf x∣Nat.card (E b (ZMod p)).Point := by
  let n := addOrderOf x; let a : Submodule.torsionBy ℤ (E b ℚ).Point (n:ℤ) :=
    ⟨x,by rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; exact addOrderOf_nsmul_eq_zero _⟩
  obtain ⟨f,inj⟩ := red b p hp n co; have k := addOrderOf_dvd_natCard (f a)
  rw [addOrderOf_injective _ inj] at k
  let S := Submodule.torsionBy ℤ (E b ℚ).Point (n:ℤ)
  have eq := addOrderOf_injective S.subtype.toAddMonoidHom S.subtype_injective a
  exact eq ▸ k
private lemma twoTors (red : Reduction) (b : Bool) (x : (E b ℚ).Point)
    (h : IsOfFinAddOrder x) : 2 • x=0 := by
  have cop (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hr : r=3 ∨ r=11) (rp : r.Coprime p)
      (pn : p.Coprime (Nat.card (E b (ZMod r)).Point)) : p.Coprime (addOrderOf x) := by
    apply (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr; rintro ⟨k,e⟩
    let y := k • x; have hy : p • y=0 := by rw [←mul_nsmul,mul_comm,←e,addOrderOf_nsmul_eq_zero]
    have dv := addOrderOf_dvd_of_nsmul_eq_zero hy
    have onto := ordDvd red b r hr y (rp.of_dvd_right dv)
    have eq : addOrderOf y=1 := Nat.eq_one_of_dvd_one
      (by simpa only [pn.gcd_eq_one] using Nat.dvd_gcd dv onto)
    have kd := addOrderOf_dvd_of_nsmul_eq_zero
      (show k • x=0 from AddMonoid.addOrderOf_eq_one_iff.mp eq)
    have pos := h.addOrderOf_pos; have pp := (Fact.out : p.Prime).two_le
    have kp : 0<k := by
      by_contra! bad; have kz : k=0 := by omega
      rw [kz,mul_zero] at e; omega
    have le := Nat.le_of_dvd kp kd; nlinarith
  have k := ordDvd red b 3 (Or.inl rfl) x
    (cop 3 11 (Or.inr rfl) (by decide) (by rw [(orders b).2]; decide))
  have t := ordDvd red b 11 (Or.inr rfl) x
    (cop 11 3 (Or.inl rfl) (by decide) (by rw [(orders b).1]; decide))
  rw [(orders b).1] at k
  rw [(orders b).2] at t
  exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp (Nat.dvd_gcd k t)
private lemma classifyA (red : Reduction) (x : A) : IsOfFinAddOrder x ↔ x=0 ∨ x=T := by
  constructor
  · intro h; have two := twoTors red false x h; have e : x= -x := eq_neg_of_add_eq_zero_left
      (by simpa [two_nsmul] using two)
    cases x with
    | zero => exact Or.inl rfl
    | some x y n =>
      right; rw [Point.neg_some,Point.some.injEq] at e
      have y0 := e.2; change y= -y-1*x-0 at y0
      have c := (equation_iff ..).mp n.1; change y^2+1*x*y+0*y=x^3+0*x^2+(-1)*x+0 at c
      have f : x*((8*x+1)^2-65)=0 := by linear_combination -64*c+(32*y+16*x)*y0
      have z : x=0 := (mul_eq_zero.mp f).resolve_right fun a =>
        (by decide +kernel : ¬IsSquare (65:ℚ)) ⟨8*x+1,by linear_combination -a⟩
      subst x; have a : y=0 := by linarith
      subst y; rfl
  · rintro (rfl|rfl) <;> apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr <;>
    exact ⟨2,by decide,by decide +kernel⟩
private lemma classifyB (red : Reduction) (x : B) : IsOfFinAddOrder x ↔ x=0 ∨ x=U := by
  constructor
  · intro h; have two := twoTors red true x h; have e : x= -x := eq_neg_of_add_eq_zero_left
      (by simpa [two_nsmul] using two)
    cases x with
    | zero => exact Or.inl rfl
    | some x y n =>
      right; rw [Point.neg_some,Point.some.injEq] at e
      have y0 := e.2; change y= -y-1*x-0 at y0
      have c := (equation_iff ..).mp n.1; change y^2+1*x*y+0*y=x^3+0*x^2+4*x+1 at c
      have f : (4*x+1)*(x^2+4)=0 := by linear_combination -4*c+(2*y+x)*y0
      have z : 4*x+1=0 := (mul_eq_zero.mp f).resolve_right (by nlinarith [sq_nonneg x])
      have a : x= -1/4 := by linarith
      have b : y=1/8 := by linarith
      subst x; subst y; rfl
  · rintro (rfl|rfl) <;> apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr <;>
    exact ⟨2,by decide,by decide +kernel⟩
/-- A point generating the free cyclic factor modulo torsion. -/
public def Primitive {G : Type*} [AddCommGroup G] (p : G) :=
  ¬IsOfFinAddOrder p ∧ ∀ x : G,∃ n : ℤ,IsOfFinAddOrder (x-n • p)
private def integral (x : A) := ∃ a b : ℤ,c x=some ((a:ℚ),(b:ℚ))
private def oddIntegral (x : A) := ∃ a b : ℤ,a≤0 ∧ c x=some ((a:ℚ),(b:ℚ))
private lemma oddSet (x : A) : oddIntegral x ↔ x=T ∨ x=P+T ∨ x= -P+T := by
  constructor
  · rintro ⟨a,b,le,e⟩; cases x with
    | zero => contradiction
    | some x y h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      have eq := (equation_iff ..).mp h.1
      simp only [E,Bool.false_eq_true,ite_false,one_mul,zero_mul,add_zero,neg_one_mul] at eq
      have z : b^2+a*b=a^3-a := by exact_mod_cast (show (b:ℚ)^2+a*b=a^3-a by linear_combination eq)
      have four : (2*b+a)^2=a*(4*a^2+a-4) := by linear_combination 4*z
      have lo : -1≤a := by
        by_contra! bad
        have neg : a<0 := by omega
        have pos : 0<4*a^2+a-4 := by
          nlinarith [mul_nonneg (by omega : 0≤ -a-2) (by omega : 0≤ -a)]
        nlinarith [mul_neg_of_neg_of_pos neg pos,sq_nonneg (2*b+a)]
      interval_cases a <;> norm_num at z
      · have v : b=0 ∨ b=1 := by
          have h : b*(b-1)=0 := by nlinarith
          exact mul_eq_zero.mp h |>.imp id (fun a => by omega)
        rcases v with rfl|rfl
        · right; left; apply coords_inj; change some ((-1:ℚ),0)=c (P+T); decide +kernel
        · right; right; apply coords_inj; change some ((-1:ℚ),1)=c (-P+T); decide +kernel
      · have v : b=0 := by nlinarith [sq_nonneg b]
        subst b; left; rfl
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,0,by decide,rfl⟩
    · exact ⟨-1,0,by decide,by decide +kernel⟩
    · exact ⟨-1,1,by decide,by decide +kernel⟩

private lemma primitive_shift {G : Type*} [AddCommGroup G] (p t : G) (ht : IsOfFinAddOrder t)
    (np : ¬IsOfFinAddOrder p) (h : Primitive (p + t) ∨ Primitive (-p + t)) : Primitive p := by
  let S := AddCommGroup.torsion G; have tmem : t∈S := ht
  refine ⟨np,fun x => ?_⟩; rcases h with h|h
  · obtain ⟨n,hn⟩ := h.2 x; refine ⟨n,?_⟩; have eq : x-n • p=(x-n • (p+t))+n • t := by
      rw [zsmul_add]; abel
    rw [eq]; exact S.add_mem hn (S.zsmul_mem tmem n)
  · obtain ⟨n,hn⟩ := h.2 x; refine ⟨-n,?_⟩; have eq : x-(-n) • p=(x-n • (-p+t))+n • t := by
      rw [zsmul_add,zsmul_neg,neg_zsmul]; abel
    rw [eq]; exact S.add_mem hn (S.zsmul_mem tmem n)
/-- Connell's integral-generator lemma applied to a rank-one integral curve with positive
 discriminant, a rational point on its odd component, and an integral full torsion coset. -/
public def IntegralCriterion (r : ℕ) := r=1 → 0<(E false ℚ).Δ →
    (∃ x : A, oddIntegral x) →
    (∃ p : A,¬IsOfFinAddOrder p ∧ ∀ t,IsOfFinAddOrder t → integral (p+t)) →
    ∃ x : A,oddIntegral x ∧ Primitive x
private lemma primitiveA (red : Reduction) (r : ℕ) (hr : r = 1)
    (crit : IntegralCriterion r) : Primitive P := by
  have np : ¬IsOfFinAddOrder P := fun e =>
    (by decide +kernel : ¬(P=0 ∨ P=T)) ((classifyA red P).mp e)
  have tor := (classifyA red T).mpr (Or.inr rfl)
  have coset : ∀ t,IsOfFinAddOrder t → integral (P+t) := by
    intro t ht; rcases (classifyA red t).mp ht with rfl|rfl
    · exact ⟨1,-1,by decide +kernel⟩
    · exact ⟨-1,0,by decide +kernel⟩
  obtain ⟨x,hx,g⟩ := crit hr (by decide +kernel) ⟨T,(oddSet T).mpr (Or.inl rfl)⟩ ⟨P,np,coset⟩
  rcases (oddSet x).mp hx with rfl|rfl|rfl
  · exact (g.1 tor).elim
  · exact primitive_shift _ _ tor np (Or.inl g)
  · exact primitive_shift _ _ tor np (Or.inr g)
private lemma primitiveB (red : Reduction) (f : A →+ B) (g : B →+ A) (h : Formulas f g)
    (a : Primitive P) : Primitive Q := by
  obtain ⟨_,ker,q,_⟩ := kernels f g h
  have back (x : B) (t : IsOfFinAddOrder (g x)) : IsOfFinAddOrder x := by
    obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t; rw [←map_nsmul] at e
    have d := (ker _).mp e
    have k : (2:ℕ) • (n • x)=0 := by rcases d with h|h <;> rw [h] <;> decide +kernel
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2*n,by omega,by rw [←smul_smul]; exact k⟩
  refine ⟨fun h => (by decide +kernel : ¬(Q=0 ∨ Q=U)) ((classifyB red Q).mp h),?_⟩
  intro y; obtain ⟨n,hn⟩ := a.2 (g y); refine ⟨n,back _ ?_⟩; rwa [map_sub,map_zsmul,q]
private def torsionHom {G : Type*} [AddCommGroup G] (t : G)
    (k : (2 : ℕ) • t = 0) : ZMod 2 →+ G where
  toFun a := a.val • t
  map_zero' := by simp
  map_add' a b := by
    rw [ZMod.val_add,←add_nsmul]; let z := a.val+b.val
    nth_rw 2 [show a.val+b.val=z%2+2*(z/2) from (Nat.mod_add_div z 2).symm]
    rw [add_nsmul,mul_nsmul,k,nsmul_zero,add_zero]
private def form {G : Type*} [AddCommGroup G] (p t : G) (k : (2 : ℕ) • t = 0) :=
  (zmultiplesHom G p).coprod (torsionHom t k)
private lemma presentationOf {G : Type*} [AddCommGroup G] (p t : G) (tne : t ≠ 0)
    (k : (2 : ℕ) • t = 0)
    (gen : Primitive p) (tor : ∀ x : G,IsOfFinAddOrder x ↔ x=0 ∨ x=t) :
    Function.Bijective (form p t k) := by
  have hzero (n : ℤ) (b : ZMod 2) (e : n • p+b.val • t=0) : n=0 ∧ b=0 := by
    have eq : (2*n) • p=0 := by
      have z := congrArg ((2:ℤ) • ·) e; rw [smul_add,←mul_zsmul,smul_zero] at z
      have t2 : (2:ℤ) • (b.val • t)=0 := by
        rw [smul_comm,show (2:ℤ) • t=(2:ℕ) • t by norm_cast,k,nsmul_zero]
      simpa only [t2,add_zero] using z
    have ord := addOrderOf_dvd_iff_zsmul_eq_zero.mpr eq
    rw [addOrderOf_eq_zero gen.1,Int.natCast_zero,zero_dvd_iff] at ord
    have nz : n=0 := by omega
    subst n; simp only [zero_zsmul,zero_add] at e; refine ⟨rfl,?_⟩; fin_cases b
    · rfl
    · exact (tne (by simpa [ZMod.val] using e)).elim
  constructor
  · apply (AddMonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    rintro ⟨n,b⟩ e
    obtain ⟨rfl,rfl⟩ := hzero n b e
    rfl
  · intro x; obtain ⟨n,e⟩ := gen.2 x; rcases (tor _).mp e with e|e
    · exact ⟨(n,0),by change n • p+(0:ℕ) • t=x; simp [sub_eq_zero.mp e]⟩
    · exact ⟨(n,1),by change n • p+(1:ℕ) • t=x; rw [one_nsmul,←e]; abel⟩
private abbrev Z2 := ZMod 2
private def forwardIndex : (ℤ × Z2) →+ Z2 × Z2 := (Int.castAddHom Z2).prodMap (AddMonoidHom.id Z2)
private def reverseIndex : (ℤ × Z2) →+ Z2 := AddMonoidHom.snd _ _
private lemma coker (f : A →+ B) (g : B →+ A) (h : Formulas f g) (red : Reduction)
    (ap : Primitive P) (bq : Primitive Q) :
    Nonempty ((B ⧸ f.range) ≃+ Z2 × Z2) ∧ Nonempty ((A ⧸ g.range) ≃+ Z2) := by
  obtain ⟨fa,gb,beta,alpha⟩ := kernels f g h
  have ft : f T=0 := (fa T).mpr (Or.inr rfl); have gu : g U=0 := (gb U).mpr (Or.inr rfl)
  let i := AddEquiv.ofBijective (form P T (by decide +kernel))
    (presentationOf P T (by decide +kernel) _ ap (classifyA red))
  let j := AddEquiv.ofBijective (form Q U (by decide +kernel))
    (presentationOf Q U (by decide +kernel) _ bq (classifyB red))
  let F := forwardIndex.comp j.symm.toAddMonoidHom; let G := reverseIndex.comp i.symm.toAddMonoidHom
  have ff (n : ℤ) (b : Z2) : f (i (n,b))=j (2*n,0) := by
    change f (n • P+b.val • T)=(2*n) • Q+(0:ℕ) • U
    rw [map_add,map_nsmul,map_zsmul,ft,alpha]
    simp [mul_comm,mul_zsmul,show (2:ℤ) • Q=(2:ℕ) • Q by norm_cast]
  have gg (n : ℤ) (b : Z2) : g (j (n,b))=i (n,0) := by
    change g (n • Q+b.val • U)=n • P+(0:ℕ) • T; rw [map_add,map_nsmul,map_zsmul,gu,beta]; simp
  have fr : f.range=F.ker := by
    ext x; constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨⟨n,b⟩,rfl⟩ := i.surjective x
      rw [ff]
      change forwardIndex (j.symm (j _))=0
      rw [j.symm_apply_apply]
      change (((2*n:ℤ):Z2),0)=0
      simp [show (2:Z2)=0 by decide]
    · obtain ⟨⟨n,b⟩,rfl⟩ := j.surjective x
      intro z
      change forwardIndex (j.symm (j _))=0 at z
      rw [j.symm_apply_apply] at z
      obtain ⟨zn,zb⟩ := Prod.mk.inj z
      change (n:Z2)=0 at zn
      obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zn
      change b=0 at zb; subst b; exact ⟨i (k,0),ff _ _⟩
  have gr : g.range=G.ker := by
    ext x; constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨⟨n,b⟩,rfl⟩ := j.surjective x
      rw [gg]
      change reverseIndex (i.symm (i _))=0
      rw [i.symm_apply_apply]
      rfl
    · obtain ⟨⟨n,b⟩,rfl⟩ := i.surjective x
      intro z
      change reverseIndex (i.symm (i _))=0 at z
      rw [i.symm_apply_apply] at z
      change b=0 at z
      subst b
      exact ⟨j (n,0),gg _ _⟩
  have Fs : Function.Surjective F := by
    rintro ⟨a,b⟩
    refine ⟨j ((a.val:ℤ),b),?_⟩
    change forwardIndex (j.symm (j _))=_
    rw [j.symm_apply_apply]
    change ((((a.val:ℕ):ℤ):Z2),b)=(a,b)
    simp
  have Gs : Function.Surjective G := by
    intro b
    refine ⟨i (0,b),?_⟩
    change reverseIndex (i.symm (i _))=b
    rw [i.symm_apply_apply]
    rfl
  rw [fr,gr]; exact ⟨⟨QuotientAddGroup.quotientKerEquivOfSurjective F Fs⟩,
    ⟨QuotientAddGroup.quotientKerEquivOfSurjective G Gs⟩⟩

/-- Equality of rational Kummer values modulo nonzero squares. -/
public def squareRep (b : Bool) (q : ℚ) := q≠0 ∧ ∃ p : (E b ℚ).Point,
  let d := match c p with
    | none => 1
    | some (x,y) => let u := (scale b x y).1; if u=0 then (if b then 65 else -16) else u
  IsSquare (q/d)
/-- Simple two-descent identifies the coordinate image with the primitive quartic covers,
and the product of the two image orders with four times two to the Mordell–Weil rank. -/
public def Descent (r : ℕ) :=
  (∀ b q,squareRep b q ↔ q≠0 ∧ ∃ d : ℤ,Image b d ∧ IsSquare (q/(d:ℚ))) ∧
    Nat.card {d // Image false d}*Nat.card {d // Image true d}=4*2^r
private lemma rankOne (r : ℕ) (h : Descent r) : r=1 := by
  have a := Nat.card_congr (Equiv.subtypeEquivRight images.1)
  have b := Nat.card_congr (Equiv.subtypeEquivRight images.2)
  have ca : Nat.card {d // d∈({1,-1}:Finset ℤ)}=2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have cb : Nat.card {d // d∈({1,5,13,65}:Finset ℤ)}=4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hr := h.2
  rw [a,b,ca,cb] at hr
  exact Nat.pow_right_injective (by decide : 1<2) (by omega : 2^r=2^1)
private lemma composites (f : A →+ B) (g : B →+ A) (h : Formulas f g) (red : Reduction)
    (a : Primitive P) (b : Primitive Q) :
    (∀ x,g (f x)=2 • x) ∧ (∀ y,f (g y)=2 • y) := by
  obtain ⟨fa,gb,beta,alpha⟩ := kernels f g h
  have ft := (fa T).mpr (Or.inr rfl); have gu := (gb U).mpr (Or.inr rfl)
  have p (n : ℤ) : g (f (n • P))=2 • (n • P) := by
    rw [map_zsmul,map_zsmul,alpha,map_nsmul,beta,two_nsmul,two_nsmul,zsmul_add]
  have q (n : ℤ) : f (g (n • Q))=2 • (n • Q) := by
    rw [map_zsmul,map_zsmul,beta,alpha,two_nsmul,two_nsmul,zsmul_add]
  constructor
  · intro x; obtain ⟨n,ht⟩ := a.2 x; rcases (classifyA red _).mp ht with e|e
    · rw [sub_eq_zero.mp e,p]
    · have ex := eq_add_of_sub_eq e
      rw [ex,map_add,map_add,ft,map_zero,nsmul_add,p,show 2 • T=0 by decide +kernel,zero_add]
  · intro x; obtain ⟨n,ht⟩ := b.2 x; rcases (classifyB red _).mp ht with e|e
    · rw [sub_eq_zero.mp e,q]
    · have ex := eq_add_of_sub_eq e
      rw [ex,map_add,map_add,gu,map_zero,nsmul_add,q,show 2 • U=0 by decide +kernel,zero_add]
/-- Exact rational images, generators, kernels, and quotients for the two minimal models. -/
public def conclusions (r : ℕ) (f : A →+ B) (g : B →+ A) :=
  r = 1 ∧ (∀ b q, squareRep b q ↔ q ≠ 0
    ∧ ∃ d : ℤ, d ∈ (if b then ({1, 5, 13, 65} : Finset ℤ) else {1, -1}) ∧
    IsSquare (q / (d : ℚ))) ∧
  (∀ x : A,IsOfFinAddOrder x ↔ x=0 ∨ x=T) ∧ (∀ y : B,IsOfFinAddOrder y ↔ y=0 ∨ y=U) ∧
  Primitive P ∧ Primitive Q ∧ g Q=P ∧ f P=2 • Q ∧ c (2 • Q)=some (0,-1) ∧
  (∀ x,f x=0 ↔ x=0 ∨ x=T) ∧ (∀ y,g y=0 ↔ y=0 ∨ y=U) ∧ (∀ x,g (f x)=2 • x) ∧ (∀ y,f (g y)=2 • y) ∧
  Nonempty ((B ⧸ f.range) ≃+ ZMod 2 × ZMod 2) ∧ Nonempty ((A ⧸ g.range) ≃+ ZMod 2)
private lemma result (r : ℕ) (f : A →+ B) (g : B →+ A) (h : Formulas f g)
    (red : Reduction) (d : Descent r)
    (crit : IntegralCriterion r) : conclusions r f g := by
  have rr := rankOne r d; have ap := primitiveA red r rr crit; have bq := primitiveB red f g h ap
  obtain ⟨fa,gb,beta,alpha⟩ := kernels f g h; have comp := composites f g h red ap bq
  refine ⟨rr,?_,classifyA red,classifyB red,ap,bq,beta,alpha,by decide +kernel,
    fa,gb,comp.1,comp.2,coker f g h red ap bq⟩
  intro b q
  rw [d.1]
  cases b <;> simp only [images.1,images.2,Bool.false_eq_true,ite_false,ite_true]
end SixtyFivePair
open SixtyFivePair WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] p3 p11

/-- **Conditional two-isogeny cokernels and primitive generators on the conductor-65 pair.**
Unconditional are the discriminants, the point counts at 3 and 11, the coordinate identities and the
quartic images. The last clause, `conclusions r f g`, with the rank, torsion, kernels, generators,
composites and cokernels, is only an implication: it holds for a free `r` and supplied homomorphisms
`f`, `g` that satisfy `Formulas f g`, `Reduction`, `Descent r` and `IntegralCriterion r`. These four
hypotheses are not proved here; the text below uses them.

On A: y²+xy=x³−x and B: y²+xy=x³+4x+1 put P=(1,−1), Q=(1,2). The changes
(u,v)=(4x,8y+4x), (U,W)=(4x+1,8y+4x) give v²=u³+u²−16u and W²=U³−2U²+65U.
Use the usual two-isogeny homomorphisms (`Formulas f g`): away from zero abscissas they are
α(u,v)=(u+1−16/u,v(1+16/u²)) and β(U,W)=((U−2+65/U)/4,W(1−65/U²)/8).
The kernels are O,(0,0) on A and O,(−1/4,1/8) on B. The good reductions at 3 and 11
have orders 6 and 10 for each curve; assume prime-to-p torsion injects at good primes (`Reduction`).
Use simple two-descent (`Descent r`): the abscissa modulo squares (at O use 1 and at the nonzero
kernel point use −16 or 65) has class d precisely when a primitive quartic cover is soluble. For
signed squarefree d dividing b the equation is N²=dM⁴+aM²e²+(b/d)e⁴, gcd(M,e)=1, with (a,b)=(1,−16)
or (−2,65). On A, d=±2 fails modulo 25; on B the point (U,W)=(5,20) realizes 5. The images are
{1,−1} and {1,5,13,65}. Their orders multiply to 4·2ʳ, giving r=1. Use Connell's rank-one
integral-generator criterion (`IntegralCriterion r`): a positive discriminant, a rational point on
the odd real component and an integral full torsion coset of an infinite-order point force a free
generator among the odd integral points. Here Δ(A)=65; those points are (−1,0),(−1,1),(0,0). Both P
and P+(0,0)=(−1,0) are integral, so P generates modulo torsion. Since βQ=P, αP=2Q=(0,−1), Q is also
primitive. Both composites are doubling. The rational cokernels of α and β are respectively C₂×C₂
and C₂.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[§3.6.3, Example 4, p. 351](https://www.math.rug.nl/~top/ian.pdf#page=204) and
[§3.6.5, Example 4 and Lemma 3.6.8, pp. 355–357](https://www.math.rug.nl/~top/ian.pdf#page=208). -/
public theorem two_isogeny_cokernels_and_primitive_generators_on_the_conductor_65_pair :
    (E false ℚ).Δ=65 ∧ (E true ℚ).Δ= -65^2 ∧
    (∀ b : Bool,Nat.card (E b (ZMod 3)).Point=6 ∧ Nat.card (E b (ZMod 11)).Point=10) ∧
    (∀ b x y,(E b ℚ).Equation x y ↔
      let (u,v) := scale b x y; v^2=u^3+(if b then -2 else 1)*u^2+(if b then 65 else -16)*u) ∧
    (∀ b (x y : ℚ),x≠0 → y^2=x^3+(if b then -2 else 1)*x^2+(if b then 65 else -16)*x →
      let (r,s) := phi b x y; s^2=r^3+(if b then 1 else -2)*r^2+(if b then -16 else 65)*r) ∧
    (∀ b (d : ℤ),d∈reps b ↔ Squarefree d.natAbs ∧ d.natAbs∣(if b then 65 else 16)) ∧
    (∀ d : ℤ,Image false d ↔ d∈({1,-1}:Finset ℤ)) ∧
    (∀ d : ℤ,Image true d ↔ d∈({1,5,13,65}:Finset ℤ)) ∧
    (∀ r f g,Formulas f g → Reduction → Descent r → IntegralCriterion r → conclusions r f g) :=
  ⟨by decide +kernel,by decide +kernel,orders,scale_eq,target,
    signedFactors,images.1,images.2,result⟩
end MetaMathlibExt
