/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace MetaMathlibExt
namespace NonsplitEleven
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
/-- The modular elliptic curve at level eleven. -/
@[expose] public def E : Affine ℚ := ⟨0,-1,1,-7,10⟩
private local instance el : E.IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private def pt (x y : ℚ) (h : y ^ 2 + y = x ^ 3 - x ^ 2 - 7 * x + 10) : E.Point :=
  Point.some x y (by
    rw [←Affine.equation_iff_nonsingular,equation_iff]; simp [E]; linear_combination h)
/-- The rational Mordell–Weil generator. -/
public def P : E.Point := pt 4 5 (by norm_num)
private lemma pts : -P=pt 4 (-6) (by norm_num) ∧ 2 • P=pt 2 0 (by norm_num) ∧
    3 • P=pt (5/4) (7/8) (by norm_num) := by decide +kernel
private def f1 (x : ℚ) := x^2+3*x-6
private def f2 (x y : ℚ) := 11*(x^2-5)*y+2*x^4+23*x^3-72*x^2-28*x+127
private def f3 (x y : ℚ) := 6*y+11*x-19
private def f4 (x y : ℚ) := 22*(x-2)*y+5*x^3+17*x^2-112*x+120
private def f5 (x y : ℚ) := 11*y+2*x^2+17*x-34
private def f6 (x y : ℚ) := (x-4)*y-(5*x-9)
private def num (x y : ℚ) := (f1 x*f2 x y*f3 x y*f4 x y)^3
private def den (x y : ℚ) := (f5 x y)^2*(f6 x y)^11
/-- The modular j-function where its fractional expression is defined. -/
public def J (x y : ℚ) := num x y / den x y
private def mT (u : ℚ) := -6-3*u-2*u^2/11+u^3/121
private def mRem (u : ℚ) := 2/121+4*u/1331-u^2/14641
private lemma mChart (u y : ℚ) (curve : y ^ 2 + y = (u + (4)) ^ 3 - (u + (4)) ^ 2 - 7 * (u +
    (4)) + 10) (nz : y + mT u + 1 ≠ 0) :
    y=mT u+u^4*(mRem u/(y+mT u+1)) := by
  field_simp [nz]; unfold mRem mT; linear_combination curve
private def mF4 (u z : ℚ) := 3+15*u/11+2*u^2/11+44*u^2*z+22*u^3*z
private lemma mF4Eq (u z : ℚ) : f4 (u+(4)) (mT u+u^4*z)=u^2*mF4 u z := by
  unfold f4 mT mF4; ring
private def mF5 (u z : ℚ) := 1/11+11*u*z
private lemma mF5Eq (u z : ℚ) : f5 (u+(4)) (mT u+u^4*z)=u^3*mF5 u z := by
  unfold f5 mT mF5; ring
private def mN (u z : ℚ) := (f1 (u+(4))*f2 (u+(4)) (mT u+u^4*z)*f3 (u+(4)) (mT u+u^4*z)*mF4 u z)^3
private def mD (u z : ℚ) := (mF5 u z)^2*(f6 (u+(4)) (mT u+u^4*z))^11
/-- The regular expression on this chart after cancelling powers of the local parameter. -/
public def mJ (u z : ℚ) := mN u z/mD u z
private lemma mAgrees (u z : ℚ) (nz : u ≠ 0) : J (u + (4)) (mT u + u ^ 4 * z) = mJ u z := by
  unfold J num den mJ mN mD
  rw [mF4Eq,mF5Eq]; simp only [mul_pow,mul_inv_rev,div_eq_mul_inv]; field_simp [nz]
private lemma mAt (z : ℚ) : mD 0 z≠0 ∧ mJ 0 z=287496 := by
  norm_num [mD,mJ,mN,mT,mF4,mF5,f1,f2,f3,f4,f5,f6]
private def tT (u : ℚ) := 7/8-7*u/4
private def tRem (u : ℚ) := -5/16+u
private lemma tChart (u y : ℚ) (curve : y ^ 2 + y = (u + (5 / 4)) ^ 3 - (u +
    (5 / 4)) ^ 2 - 7 * (u + (5 / 4)) + 10)
    (nz : y + tT u + 1 ≠ 0) :
    y=tT u+u^2*(tRem u/(y+tT u+1)) := by
  field_simp [nz]; unfold tRem tT; linear_combination curve
private def tF3 (u z : ℚ) := 1/2+6*u*z
private lemma tF3Eq (u z : ℚ) : f3 (u+(5/4)) (tT u+u^2*z)=u^1*tF3 u z := by
  unfold f3 tT tF3; ring
private def tF5 (u z : ℚ) := 11/4+2*u+11*u*z
private lemma tF5Eq (u z : ℚ) : f5 (u+(5/4)) (tT u+u^2*z)=u^1*tF5 u z := by
  unfold f5 tT tF5; ring
private def tN (u z : ℚ) := (f1 (u+(5/4))*f2 (u+(5/4)) (tT u+u^2*z)*tF3 u z*f4 (u+(5/4))
    (tT u+u^2*z))^3
private def tD (u z : ℚ) := (tF5 u z)^2*(f6 (u+(5/4)) (tT u+u^2*z))^11
/-- The regular expression on this chart after cancelling powers of the local parameter. -/
public def tJ (u z : ℚ) := u*tN u z/tD u z
private lemma tAgrees (u z : ℚ) (nz : u ≠ 0) : J (u + (5 / 4)) (tT u + u ^ 2 * z) = tJ u z := by
  unfold J num den tJ tN tD
  rw [tF3Eq,tF5Eq]; simp only [mul_pow,mul_inv_rev,div_eq_mul_inv]; field_simp [nz]
private lemma tAt (z : ℚ) : tD 0 z≠0 ∧ tJ 0 z=0 := by
  norm_num [tD,tJ,tN,tT,tF3,tF5,f1,f2,f3,f4,f5,f6]
/-- The nonintegral j-value at the negative triple of the generator. -/
public def jStar : ℚ := 21400770996000000/952809757913927
/-- The elliptic specialization at this value. -/
@[expose] public def model : WeierstrassCurve ℚ := let k := jStar/(jStar-1728); ⟨0,0,0,-3*k,-2*k⟩
private lemma ordinary : J 4 5= -147197952000 ∧ J 2 0=1728 ∧ J 2 (-1)= -12288000 ∧
    J (5/4) (-15/8)=jStar ∧ model.c₄^3/model.Δ=jStar := by decide +kernel

open Matrix
public abbrev F := ZMod 11
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GL11 := Matˣ
@[expose] public local instance eleven : Fact (Nat.Prime 11) := ⟨by decide⟩
private def eps (s : Bool) : F := if s then -1 else 1
private def raw (s : Bool) (a b : F) : Mat := !![a,-b*eps s;b,a*eps s]
private def form (g : GL11) := ∃ s a b,g.val=raw s a b
/-- Multiplications in the nonsplit quadratic algebra, together with their compositions with
  conjugation. -/
public def N := Subgroup.closure {g : GL11 | form g}
private lemma exactForm (g : GL11) : g∈N ↔ form g := by
  refine ⟨fun m => ?_,fun h => Subgroup.subset_closure (show g∈{v : GL11 | form v} from h)⟩
  have sub : g∈Submonoid.closure {g : GL11 | form g} :=
    Subgroup.closure_toSubmonoid_of_finite (s:={g : GL11 | form g}) ▸ m
  clear m; induction sub using Submonoid.closure_induction_right with
  | one => exact ⟨false,1,0,by decide +kernel⟩
  | mul_right x _ y hy ih =>
    obtain ⟨s,a,b,e⟩ := ih; obtain ⟨t,c,d,h⟩ := hy
    refine ⟨xor s t,a*c-b*eps s*d,b*c+a*eps s*d,?_⟩
    change x.val*y.val=_; rw [e,h]; ext i j
    cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> simp [raw,eps,Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
private abbrev Params := Bool × {w : F×F // w≠0}
private noncomputable def entry (z : Params) : GL11 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (raw z.1 z.2.val.1 z.2.val.2)
    ((by decide +kernel : ∀ (s : Bool) (u : F×F),u≠0 → (raw s u.1 u.2).det≠0) z.1 _ z.2.prop)
private lemma normal (g : GL11) : g∈N ↔ ∃ z : Params,entry z=g := by
  rw [exactForm]; constructor
  · rintro ⟨s,a,b,eq⟩; have nz : (a,b)≠(0,0) := by
      intro z; have ha : a=0 := congrArg Prod.fst z; have hb : b=0 := congrArg Prod.snd z
      have h := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit)
      rw [eq,ha,hb] at h
      exact h ((by decide +kernel : ∀ t : Bool,(raw t 0 0).det=0) _)
    exact ⟨(s,⟨(a,b),nz⟩),Units.ext eq.symm⟩
  · rintro ⟨z,rfl⟩; exact ⟨_,_,_,rfl⟩
private lemma inj : Function.Injective entry := by
  rintro ⟨s,⟨⟨a,b⟩,n⟩⟩ ⟨t,⟨⟨c,d⟩,_⟩⟩ eq; have v := congrArg Units.val eq
  change raw s a b=raw t c d at v
  have x : a=c := congrFun (congrFun v 0) 0; have y : b=d := congrFun (congrFun v 1) 0
  subst c; subst d
  have st := (by decide +kernel : ∀ (s t : Bool) (a b : F),(a,b)≠(0,0) → raw s a b=raw t a b →
    s=t) s t a b n v
  subst t; rfl
private noncomputable def equiv : Params ≃ N := Equiv.ofBijective (fun z => ⟨entry z,
    (normal _).mpr ⟨z,rfl⟩⟩) ⟨
  fun _ _ e => inj (congrArg Subtype.val e),by
    intro g; obtain ⟨z,e⟩ :=     (normal _).mp g.prop; exact ⟨z,Subtype.ext e⟩⟩
private lemma evalEntry (z : Params) : (equiv z).val.val=raw z.1 z.2.val.1 z.2.val.2 := rfl
private lemma sizeN : Nat.card N=240 := by
  rw [←Nat.card_congr equiv,Nat.card_eq_fintype_card]; decide +kernel
private lemma idx : N.index=55 := by
  have e := N.index_mul_card; rw [sizeN] at e
  have a : Nat.card GL11=13200 := by
    rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
  rw [a] at e; exact Nat.eq_of_mul_eq_mul_right (by decide) e
/-- For an invertible matrix this is the slope of the image line, with `none` for the
vertical line. For other matrices the same formula also returns `none` if the image of the
chosen representative is zero. -/
public def slope (m : Mat) (l : Option F) : Option F :=
  let v : F×F := l.elim (0,1) (fun z => (1,z))
  let x := m 0 0*v.1+m 0 1*v.2; let y := m 1 0*v.1+m 1 1*v.2
  if x=0 then none else some (y/x)
/-- For an invertible matrix this counts the fixed lines. In general it counts unchanged
slope labels under the convention that a zero image has the vertical label. -/
public def fixes (m : Mat) := (Finset.univ.filter (fun l : Option F => slope m l=l)).card
private lemma freq (k : ℕ) : Nat.card {g : N // fixes g.val.val=k}=(Finset.univ.filter
    (fun z : Params => fixes (raw z.1 z.2.val.1 z.2.val.2)=k)).card := by
  let e := equiv.subtypeEquiv (p:=fun z => fixes (raw z.1 z.2.val.1 z.2.val.2)=k)
    (q:=fun g => fixes g.val.val=k) (fun i => by rw [evalEntry])
  rw [←Nat.card_congr e]; simp [Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma transitive (v : Fin 2 → F) (nz : v ≠ 0) : ∃ g ∈ N,
    (g:GL11).val.mulVec ![1, 0] = v := by
  have n : (v 0,v 1)≠(0,0) := by
    intro e; apply nz; funext i; fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  let z : Params := (false,⟨(v 0,v 1),n⟩); refine ⟨entry z,(normal _).mpr ⟨z,rfl⟩,?_⟩
  ext i; fin_cases i <;> simp [entry,z,raw,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
/-- Both local representatives come from expressions whose denominators are nonzero at the
  center. -/
public def RegularValues := (∀ u z : ℚ,u≠0 → J (u+4) (mT u+u^4*z)=mJ u z) ∧
  (∀ z,mD 0 z≠0 ∧ mJ 0 z=287496) ∧ (∀ u z : ℚ,u≠0 → J (u+5/4) (tT u+u^2*z)=tJ u z) ∧
  (∀ z,tD 0 z≠0 ∧ tJ 0 z=0) ∧
  (∀ u y : ℚ,y^2+y=(u+4)^3-(u+4)^2-7*(u+4)+10 → y+mT u+1≠0 → ∃ z,y=mT u+u^4*z) ∧
  (∀ u y : ℚ,y^2+y=(u+5/4)^3-(u+5/4)^2-7*(u+5/4)+10 → y+tT u+1≠0 → ∃ z,y=tT u+u^2*z)
private lemma regular : RegularValues := ⟨mAgrees,mAt,tAgrees,tAt,
  fun _ _ e n => ⟨_,mChart _ _ e n⟩,fun _ _ e n => ⟨_,tChart _ _ e n⟩⟩
end
end NonsplitEleven
open NonsplitEleven

/-- **Two removable values of the j-map on the nonsplit curve of level eleven.**
On y²+y=x³−x²−7x+10 take P=(4,5), 2P=(2,0) and 3P=(5/4,7/8). The modular function
J=(f₁f₂f₃f₄)³/(f₅²f₆¹¹) has zero numerator and denominator at −P and 3P. At −P take u=x−4;
the equation gives y=−6−3u−2u²/11+u³/121 modulo u⁴. The leading terms of f₄ and f₅ are
3u² and u³/11. Their cancellation gives J(−P)=287496. At 3P take u=x−5/4; f₃ and f₅
start with u/2 and 11u/4. Thus J has a simple zero there. These values come from regular
expressions on both charts, not from assigning a value to a fraction with zero denominator.

At P, 2P, −2P and −3P the values are −147197952000, 1728, −12288000 and
j₀=21400770996000000/952809757913927. For k=j₀/(j₀−1728), the elliptic curve
y²=x³−3kx−2k has this nonintegral j₀. The identification of its mod-eleven image with
the nonsplit normalizer is the classification input. The group has order 240 and index 55;
it acts transitively on the 120 nonzero vectors. Of its elements, 170 fix no torsion line,
60 fix two and 10 fix twelve.

Source: D. Zywina, *On the possible images of the mod ℓ representations associated to elliptic
curves over ℚ*, [§1.5, pp. 6–7](https://arxiv.org/pdf/1508.07660#page=7) and
[§4.5.5, pp. 27–28](https://arxiv.org/pdf/1508.07660#page=27), gives the modular curve
and rational function. The local cancellations and finite action counts are computed here. -/
public theorem two_removable_values_of_the_j_map_on_the_nonsplit_curve_of_level_eleven
    (e : torsionPts model 11 ≃ₗ[F] (Fin 2 → F)) (r : Field.absoluteGaloisGroup ℚ →* GL11)
    (_coords : ∀ σ v, e (galLinearMap model 11 σ v) = (r σ).val.mulVec (e v))
      (image : r.range = N) :
    RegularValues ∧ J 4 5= -147197952000 ∧ J 2 0=1728 ∧ J 2 (-1)= -12288000 ∧
    J (5/4) (-15/8)=jStar ∧ model.c₄^3/model.Δ=jStar ∧ Nat.card r.range=240 ∧ r.range.index=55 ∧
    (∀ v : Fin 2→F,v≠0 → ∃ g∈r.range,(g:GL11).val.mulVec ![1,0]=v) ∧
    Nat.card {g : r.range // fixes g.val.val=0}=170 ∧ Nat.card {g : r.range // fixes
      g.val.val=2}=60 ∧
    Nat.card {g : r.range // fixes g.val.val=12}=10 := by
  rw [image]; refine ⟨regular,ordinary.1,ordinary.2.1,ordinary.2.2.1,ordinary.2.2.2.1,
    ordinary.2.2.2.2,sizeN,idx,transitive,?_,?_,?_⟩ <;> rw [freq] <;> decide +kernel
end MetaMathlibExt
