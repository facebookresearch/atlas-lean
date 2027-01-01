/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.Isogeny
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine
section
variable {F : Type*} [Field F] [CharZero F]
private abbrev eqn (x y : F) := y^2=x^3-35*x-98
private abbrev rho (d : F) := (d-7)/2
private abbrev num (d x : F) := 2*x^2+(7-d)*x-7-21*d
private abbrev den (d x : F) := (d-3)*x-7+5*d
private abbrev snum (d x : F) := 2*x^2+(14-2*d)*x+28+14*d
private abbrev sden (d x : F) := (5+d)*x^2+(42+2*d)*x+77-7*d
private abbrev aX (d x : F) := num d x/den d x
private abbrev aY (d x : F) := snum d x/sden d x
private lemma denFact (d x : F) (hd : d ^ 2 = -7) : den d x = (d - 3) * (x - rho d) := by
  dsimp [den,rho]; linear_combination (1/2:F)*hd
private lemma sdenFact (d x : F) (hd : d ^ 2 = -7) : sden d x = (5 + d) * (x - rho d) ^ 2 := by
  dsimp [sden,rho]; linear_combination (x-d/4+9/4)*hd
private lemma goodDen (d x : F) (hd : d ^ 2 = -7) (hx : x ≠ rho d) : den d x ≠ 0 ∧ sden d x ≠ 0
    := by
  rw [denFact _ _ hd,sdenFact _ _ hd]
  have c : d-3≠0 := by intro e; rw [sub_eq_zero.mp e] at hd; norm_num at hd
  have e : 5+d≠0 := by
    intro e; have w : d= -5 := by linear_combination e
    rw [w] at hd; norm_num at hd
  exact ⟨mul_ne_zero c (sub_ne_zero.mpr hx),mul_ne_zero e (pow_ne_zero 2 (sub_ne_zero.mpr hx))⟩
omit [CharZero F] in
private lemma mapQuot (u v s t y : F) (hv : v ≠ 0) (ht : t ≠ 0)
    (h : s ^ 2 * y ^ 2 * v ^ 3 = (u ^ 3 - 35 * u * v ^ 2 - 98 * v ^ 3) * t ^ 2) : eqn (u / v)
        (s / t * y) := by
  unfold eqn; field_simp; linear_combination h
private lemma maps (d x y : F) (hd : d ^ 2 = -7) (h : eqn x y) (hx : x ≠ rho d) :
    eqn (aX d x) (aY d x*y) := by
  obtain ⟨n,s⟩ := goodDen d x hd hx
  apply mapQuot _ _ _ _ _ n s
  change y^2=x^3-35*x-98 at h
  rw [h]; dsimp [num,den,snum,sden]; grind only

private abbrev cub {F : Type*} [Field F] : WeierstrassCurve F := ⟨0,0,0,-35,-98⟩
private instance cmSevenSmooth {F : Type*} [Field F] [CharZero F] : (cub (F:=F)).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; norm_num [cub,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
private lemma curveOn {F : Type*} [Field F] [CharZero F] (x y : F) :
    (cub (F:=F)).toAffine.Nonsingular x y ↔ eqn x y := by
  rw [← equation_iff_nonsingular,equation_iff]; simp [eqn]; ring_nf
private def mpoint {F : Type*} [Field F] [CharZero F] [DecidableEq F] (d : F) (hd : d ^ 2 = -7) :
    (cub (F:=F)).toAffine.Point → (cub (F:=F)).toAffine.Point
  | .zero => .zero
  | .some x y H => if h : x=rho d then 0 else
      .some (aX d x) (aY d x*y) ((curveOn ..).mpr (maps d x y hd ((curveOn ..).mp H) h))
private lemma cordData {F : Type*} [Field F] [CharZero F] (d x y : F) (hd : d ^ 2 = -7)
    (on : eqn x y) (hx : x ≠ rho d) (hz : x ≠ rho (-d)) :
    let m := y*(x+7)/(2*(x^2+7*x+14))
    let a := aX d x; let b := aX (-d) x
    m^2=a+b+x ∧ aY d x*y=y+m*(a-x) ∧ aY (-d) x*y=y+m*(b-x) ∧
      -35-2*m*(y-m*x)=a*b+a*x+b*x := by
  have hn : (-d)^2= -7 := by linear_combination hd
  have w : x^2+7*x+14=(x-rho d)*(x-rho (-d)) := by dsimp [rho]; linear_combination (1/4:F)*hd
  have z : x^2+7*x+14≠0 := w ▸ mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hz)
  obtain ⟨u,v⟩ := goodDen d x hd hx; obtain ⟨u',v'⟩ := goodDen (-d) x hn hz
  change y^2=x^3-35*x-98 at on; dsimp only; unfold aX aY
  generalize hz0 : x^2+7*x+14=L at z ⊢
  generalize hD : den d x=V at u ⊢
  generalize hT : sden d x=T at v ⊢
  generalize hB : den (-d) x=V' at u' ⊢
  generalize hC : sden (-d) x=T' at v' ⊢
  constructor <;> repeat' apply And.intro
  all_goals field_simp [z,u,v,u',v']
  all_goals subst L V T V' T'; dsimp [num,den,snum,sden]; ring_nf
  all_goals simp only [hd,on]
  all_goals ring_nf
private lemma sumData {F : Type*} [Field F] [CharZero F] [DecidableEq F] (x y a b v w m : F)
    (X : (cub (F := F)).toAffine.Nonsingular x y) (A : cub.toAffine.Nonsingular a v)
    (B : cub.toAffine.Nonsingular b w) (h : m ^ 2 = a + b + x) (v0 : v = y + m * (a - x))
    (w0 : w = y + m * (b - x)) (coef : -35 - 2 * m * (y - m * x) = a * b + a * x + b * x) :
    Point.some a v A + Point.some b w B= -Point.some x y X := by
  let E := (cub (F:=F)).toAffine
  have slope : E.slope a b v w=m := by
    by_cases e : a=b
    · subst b; have e : v=w := v0.trans w0.symm
      have tangent : 2*v*m=3*a^2-35 := by linear_combination 2*m*v0-coef+2*a*h
      have nz : v≠0 := by
        intro z; have f := (curveOn a v).mp A; change v^2=a^3-35*a-98 at f
        rw [z] at tangent f; grind only
      have ne : v≠E.negY a w := by dsimp [E,cub,negY]; rw [← e]; grind only
      rw [slope_of_Y_ne rfl ne]; rw [← e] at ne; apply (div_eq_iff (sub_ne_zero.mpr ne)).mpr
      dsimp [E,cub,negY]; linear_combination -tangent
    · rw [slope_of_X_ne e]; apply (div_eq_iff (sub_ne_zero.mpr e)).mpr; linear_combination v0-w0
  have ne : ¬(a=b ∧ v=E.negY b w) := by
    rintro ⟨rfl,k⟩; dsimp [E,cub,negY] at k
    have t : 2*v*m=3*a^2-35 := by linear_combination 2*m*v0-coef+2*a*h
    have f := (curveOn a v).mp A; change v^2=a^3-35*a-98 at f; grind only
  rw [Point.add_some ne,Point.neg_some,Point.some.injEq]
  change E.addX _ _ _=_ ∧ E.addY _ _ _ _=E.negY x y; rw [slope]
  dsimp [E,cub,addX,addY,negAddY,negY]; constructor
  · linear_combination h
  · linear_combination -m*h-v0


private lemma rootsFactor {F : Type*} [Field F] [CharZero F] (d x : F) (hd : d ^ 2 = -7) :
    x^3-35*x-98=(x-7)*(x-rho d)*(x-rho (-d)) := by
  dsimp [rho]; linear_combination (x/4-7/4)*hd
private lemma rhoDiff {F : Type*} [Field F] [CharZero F] (d : F) (hd : d ^ 2 = -7) :
    rho d ≠ rho (-d) := by
  intro h; dsimp [rho] at h; have z : d=0 := by linear_combination h
  rw [z] at hd; norm_num at hd
private lemma firstAt {F : Type*} [Field F] [CharZero F] (d : F) (hd : d ^ 2 = -7) :
    aX (-d) (rho d)=rho d := by
  have hn : (-d)^2= -7 := by linear_combination hd
  have h := (goodDen (-d) (rho d) hn (rhoDiff d hd)).1
  apply (div_eq_iff h).mpr; dsimp [num,den,rho]; grind only
private lemma cross {F : Type*} [Field F] [CharZero F] (d x : F) (hd : d ^ 2 = -7) (h : x ≠ rho d) :
    (aX d x-rho (-d))*den d x=2*(x-7)*(x-rho (-d)) := by
  rw [sub_mul,div_mul_cancel₀ _ (goodDen d x hd h).1]; dsimp [num,den,rho]; grind only
private lemma compData {F : Type*} [Field F] [CharZero F] (d x y : F) (hd : d ^ 2 = -7)
    (on : eqn x y) (hy : y ≠ 0) :
    let m := (3*x^2-35)/(2*y)
    x≠rho d ∧ aX d x≠rho (-d) ∧ aX (-d) (aX d x)=m^2-2*x ∧
      aY (-d) (aX d x)*(aY d x*y)=m*(3*x-m^2)-y := by
  change y^2=x^3-35*x-98 at on; have ff := (rootsFactor d x hd).symm.trans on.symm
  have nz : (x-7)*(x-rho d)*(x-rho (-d))≠0 := ff ▸ pow_ne_zero 2 hy
  have no := mul_ne_zero_iff.mp nz; have ab := mul_ne_zero_iff.mp no.1
  have h := sub_ne_zero.mp ab.2
  have hh : aX d x≠rho (-d) := by
    intro e; have c := cross d x hd h; rw [e,sub_self,zero_mul] at c
    exact (mul_ne_zero (mul_ne_zero (by norm_num) ab.1) no.2) c.symm
  refine ⟨h,hh,?_,?_⟩
  all_goals have hn : (-d)^2= -7 := by linear_combination hd
  all_goals obtain ⟨v,t⟩ := goodDen d x hd h
  all_goals obtain ⟨w,q⟩ := goodDen (-d) (aX d x) hn hh
  all_goals simp only [aX,aY] at w q ⊢
  all_goals generalize hv : den d x=V at v w q ⊢
  all_goals generalize ht : sden d x=T at t ⊢
  all_goals generalize hp : num d x=P at w q ⊢
  all_goals generalize hw : den (-d) (P/V)=W at w ⊢
  all_goals generalize hq : sden (-d) (P/V)=Q at q ⊢
  all_goals field_simp [v,t,w,q,hy]
  all_goals subst W Q; dsimp only [den,num,sden,snum]; field_simp [v]
  all_goals subst V T P; dsimp only [den,num,sden,snum]
  all_goals have d3 : d^3= -7*d := by linear_combination d*hd
  all_goals have d4 : d^4=49 := by linear_combination (d^2-7)*hd
  all_goals have y4 : y^4=(x^3-35*x-98)^2 := by rw [← on]; ring
  all_goals ring_nf; simp only [d3,d4,hd,on,y4]; ring
private lemma sumCM {F : Type*} [Field F] [CharZero F] [DecidableEq F] (d : F) (hd : d ^ 2 = -7)
    (P : (cub (F := F)).toAffine.Point) :
    mpoint d hd P + mpoint (-d) (by linear_combination hd) P = -P := by
  cases P with
  | zero => rfl
  | some x y H =>
    have hn : (-d)^2= -7 := by linear_combination hd
    have on := (curveOn ..).mp H
    have zero (e : x=rho d ∨ x=rho (-d)) : y=0 := by
      apply sq_eq_zero_iff.mp; rw [on,rootsFactor d x hd]; rcases e with e|e <;> simp [e]
    by_cases h : x=rho d
    · have yz := zero (Or.inl h); have h' := h ▸ rhoDiff d hd
      subst x; subst y; simp [mpoint,rhoDiff d hd,firstAt d hd,Point.neg_some,negY,cub]
    by_cases h' : x=rho (-d)
    · have yz := zero (Or.inr h'); subst x; subst y; have f := firstAt (-d) hn
      simp only [neg_neg] at f; simp [mpoint,h,f,Point.neg_some,negY,cub]
    obtain ⟨a,b,c,v⟩ := cordData d x y hd on h h'
    simp only [mpoint,dite_eq_right h,dite_eq_right h']
    exact sumData _ _ _ _ _ _ _ H _ _ a b c v
private lemma compCM {F : Type*} [Field F] [CharZero F] [DecidableEq F] (d : F) (hd : d ^ 2 = -7)
    (P : (cub (F := F)).toAffine.Point) :
    mpoint (-d) (by linear_combination hd) (mpoint d hd P)=2 • P := by
  cases P with
  | zero => simp [mpoint,← Point.zero_def]
  | some x y H =>
    have hn : (-d)^2= -7 := by linear_combination hd
    have on := (curveOn ..).mp H
    by_cases hy : y=0
    · subst y; rw [two_nsmul,Point.add_self_of_Y_eq (by simp [negY])]
      by_cases h : x=rho d
      · simp [mpoint,h]; rfl
      · have e := cross d x hd h
        have f := rootsFactor d x hd; change 0^2=x^3-35*x-98 at on
        have zz : (x-7)*(x-rho (-d))=0 := by
          apply mul_right_cancel₀ (sub_ne_zero.mpr h); linear_combination -f-on
        have out : aX d x=rho (-d) := by
          apply sub_eq_zero.mp; apply mul_right_cancel₀ (goodDen d x hd h).1
          rw [e,zero_mul]; linear_combination 2*zz
        simp [mpoint,h,out]
    obtain ⟨hx,hz,ax,ay⟩ := compData d x y hd on hy
    have ny : y≠(cub (F:=F)).toAffine.negY x y := by dsimp [cub,negY]; grind only
    simp only [mpoint,dite_eq_right hx,dite_eq_right hz,two_nsmul,
      Point.add_self_of_Y_ne ny,Point.some.injEq]
    rw [slope_of_Y_ne rfl ny]; dsimp [cub,negY,addX,addY,negAddY]
    simp only [zero_mul,mul_zero,sub_zero,add_zero] at *
    rw [show y- -y=2*y by ring]; constructor
    · linear_combination ax
    · linear_combination ay


private lemma differential {F : Type*} [Field F] [CharZero F] (d x : F) (hd : d ^ 2 = -7)
    (h : x ≠ rho d) :
    ((4*x+7-d)*den d x-num d x*(d-3))/(den d x)^2 = -(1+d)/2*aY d x := by
  obtain ⟨v,t⟩ := goodDen d x hd h; unfold aY
  generalize hv : den d x=V at v ⊢; generalize ht : sden d x=T at t ⊢
  field_simp; subst V T; dsimp [den,sden,num,snum]; ring_nf
  have d3 : d^3= -7*d := by linear_combination d*hd
  have d4 : d^4=49 := by linear_combination (d^2-7)*hd
  simp only [hd,d3,d4]; ring

end

open Polynomial
attribute [local instance high] Affine.instDecidableEqFunctionField
private lemma isog {F : Type*} [Field F] [CharZero F] (d : F) (hd : d ^ 2 = -7) :
    let E := (cub (F:=F)); let L := (E.toAffine.baseChange F).FunctionField
    ∃ φ : E.Isogeny E, φ.point.xc = aX (algebraMap F L d) (Affine.genericX E F) ∧
      φ.point.yc = aY (algebraMap F L d) (Affine.genericX E F)*Affine.genericY E F := by
  let E := (cub (F:=F)); let L := (E.toAffine.baseChange F).FunctionField
  let _cmFunctionCharZero : CharZero L :=
        charZero_of_injective_algebraMap (algebraMap F L).injective
  let x := Affine.genericX E F; let y := Affine.genericY E F; let d' := algebraMap F L d
  let V : Valuation L (WithZero (Multiplicative ℤ)) := E.valuationAtInfinity
  let g : F[X] →+* L := eval₂RingHom (algebraMap F L) x
  have hC (z : F) (nz : z≠0) : V (g (C z))=1 := by
    rw [coe_eval₂RingHom,eval₂_C]; exact E.valuationAtInfinity_algebraMap_constant nz
  have hX : V (g X)=WithZero.exp 2 := by
    rw [coe_eval₂RingHom,eval₂_X]; exact E.valuationAtInfinity_affineX
  let u : F[X] := C 2*X^2+C (7-d)*X+C (-7-21*d)
  let v : F[X] := C (d-3)*X+C (-7+5*d)
  have t : d-3≠0 := by intro h; rw [sub_eq_zero.mp h] at hd; norm_num at hd
  have ud : u.natDegree=2 := by dsimp [u]; compute_degree!
  have vd : v.natDegree=1 := by dsimp [v]; compute_degree!
  have U := valuation_map_polynomial V g hC hX two_pos
    (ne_zero_of_natDegree_gt (p:=u) (show 0<u.natDegree by omega))
  have Z := valuation_map_polynomial V g hC hX two_pos
    (ne_zero_of_natDegree_gt (p:=v) (show 0<v.natDegree by omega))
  have gu : g u=num d' x := by simp [g,u,num,d',map_ofNat]; ring
  have gv : g v=den d' x := by simp [g,v,den,d',map_ofNat]; ring
  have dd : d'^2= -7 := by simpa [d',map_ofNat] using congrArg (algebraMap F L) hd
  have vz : den d' x≠0 := by
    intro z; have eq0 : V (g v)=0 := (congrArg V (gv.trans z)).trans V.map_zero
    exact WithZero.exp_ne_zero (Z.symm.trans eq0)
  have hx : x≠rho d' := by intro h; apply vz; rw [denFact _ _ dd,h,sub_self,mul_zero]
  have curve : E.toAffine.baseChange L=(cub (F:=L)).toAffine := by
    ext <;> simp [E,cub,WeierstrassCurve.baseChange,Affine.baseChange,map_ofNat]
  have on : eqn x y := by
    have h := Affine.generic_equation E F; change (E.toAffine.baseChange L).Equation x y at h
    rw [curve,equation_iff] at h; simp only [zero_mul,add_zero] at h
    unfold eqn; linear_combination h
  have good : (E.toAffine.baseChange L).Nonsingular (aX d' x) (aY d' x*y) := by
    rw [curve]; exact (curveOn ..).mpr (maps d' x y dd on hx)
  let P : (E.toAffine.baseChange L).Point := .some _ _ good
  refine ⟨⟨P,Or.inr ?_⟩,rfl,rfl⟩; change 1 < V (num d' x / den d' x)
  rw [← gu,← gv,V.map_div,U,Z,ud,vd,← WithZero.exp_sub,
    ← WithZero.exp_zero,WithZero.exp_lt_exp]; norm_num

/-- The curve $y^2=x^3-35x-98$. -/
public abbrev cmMinusSevenCurve (F : Type*) [Field F] : WeierstrassCurve F := ⟨0,0,0,-35,-98⟩
/-- **The signed characteristic equation of a degree-two CM map at discriminant $-7$.**
Over a field of characteristic zero, let $E:y^2=x^3-35x-98$, let $d^2=-7$, and let $\phi$ be the
endomorphism $(x,y)\mapsto\bigl(u(x)/v(x),\,s(x)y/q(x)\bigr)$ with $u=2x^2+(7-d)x-7-21d$,
$v=(d-3)x-7+5d$, $s=2x^2+(14-2d)x+28+14d$ and $q=(5+d)x^2+(42+2d)x+77-7d$. Let $\bar\phi$ be the
same map with $-d$ in place of $d$. Then $\phi+\bar\phi=-1$ and $\bar\phi\phi=2$, so
$\phi^2+\phi+2=0$. The kernel of $\phi$ is $\{O,((d-7)/2,0)\}$, and, as a rational-function
identity, the ratio of the derivative of $u/v$ to $s/q$ is the constant $-(1+d)/2$.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2017, Problem Set 7, Problem 3(a), pp. 4–5, with Lecture 17, Theorem 17.4 and Corollary 17.5,
<https://math.mit.edu/classes/18.783/2017/ProblemSet7.pdf#page=4>. Problem Set 9, Problem 1,
uses the positive period multiplier. The sign, the conjugate identities and the kernel are
derived from the coordinate map given in Problem Set 7. -/
public theorem signed_cm_two_endomorphism_at_minus_seven {F : Type*} [Field F] [CharZero F]
    [DecidableEq F] (d : F) (hd : d ^ 2 = -7) :
    let E := cmMinusSevenCurve F
    let u (t x : F) := 2*x^2+(7-t)*x-7-21*t
    let v (t x : F) := (t-3)*x-7+5*t
    let s (t x : F) := 2*x^2+(14-2*t)*x+28+14*t
    let q (t x : F) := (5+t)*x^2+(42+2*t)*x+77-7*t
    ∃ (_ : E.IsElliptic), (let L := (E.toAffine.baseChange F).FunctionField
      let x := Affine.genericX E F; let y := Affine.genericY E F; let w := algebraMap F L d
      ∃ φ : E.Isogeny E, φ.point.xc=(2*x^2+(7-w)*x-7-21*w)/((w-3)*x-7+5*w) ∧
        φ.point.yc=(2*x^2+(14-2*w)*x+28+14*w)/((5+w)*x^2+(42+2*w)*x+77-7*w)*y) ∧
      ∃ f g : E.toAffine.Point → E.toAffine.Point,
      (∀ (t : F) (k : E.toAffine.Point → E.toAffine.Point), (t=d ∧ k=f ∨ t= -d ∧ k=g) →
        k 0=0 ∧ ∀ x y h, (k (.some x y h)=0 ↔ x=(t-7)/2 ∧ y=0) ∧
        (x≠(t-7)/2 → ∃ h', k (.some x y h)=.some (u t x/v t x) (s t x/q t x*y) h')) ∧
      (∀ x,x≠(d-7)/2 → ((4*x+7-d)*v d x-u d x*(d-3))/(v d x)^2= -(1+d)/2*(s d x/q d x)) ∧
      (∀ P, f P+g P= -P ∧ g (f P)=2 • P ∧ f (f P)+f P+2 • P=0) := by
  let E := cmMinusSevenCurve F
  have hn : (-d)^2= -7 := by linear_combination hd
  refine ⟨cmSevenSmooth,isog d hd,mpoint d hd,mpoint (-d) hn,?_,
    (fun x hx ↦ differential d x hd hx),?_⟩
  · intro t k alt
    have H (t : F) (e : t^2= -7) : mpoint t e 0=0 ∧ ∀ x y h,
        (mpoint t e (.some x y h)=0 ↔ x=rho t ∧ y=0) ∧
        (x≠rho t → ∃ h',mpoint t e (.some x y h)=.some (aX t x) (aY t x*y) h') := by
      refine ⟨rfl,?_⟩; intro x y h; by_cases w : x=rho t
      · have r := (curveOn ..).mp h; change y^2=x^3-35*x-98 at r
        rw [rootsFactor t x e,w,sub_self,mul_zero,zero_mul] at r
        simp [mpoint,w,sq_eq_zero_iff.mp r]
      · refine ⟨by simp [mpoint,w],fun _ ↦
          ⟨(curveOn ..).mpr (maps t x y e ((curveOn ..).mp h) w),by simp [mpoint,w]⟩⟩
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact H _ hd | exact H _ hn
  · intro P; have A := sumCM d hd P; have B := compCM d hd P
    have C := sumCM d hd (mpoint d hd P); rw [B] at C
    exact ⟨A,B,by rw [add_right_comm,C,neg_add_cancel]⟩

end MetaMathlibExt
