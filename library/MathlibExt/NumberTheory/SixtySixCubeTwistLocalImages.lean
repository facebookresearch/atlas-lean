/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyDegree
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Field.ZMod
import MathlibExt.AlgebraicGeometry.EllipticCurve.PoleOrderAtInfinity
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import MathlibExt.FieldTheory.FinrankAlong
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubeTwist66
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
/-- The two twists y²=x³−11D²x−14D³ and v²=z³−D²z. -/
@[expose] public def E {K : Type*} [CommRing K] (b : Bool) (D : K) : Affine K :=
  if b then ⟨0,0,0,-D^2,0⟩ else ⟨0,0,0,-11*D^2,-14*D^3⟩
/-- In characteristic zero with D nonzero, the coordinate functions on the complement of
the rational kernel, with X=x+2D. -/
@[expose] public def phi {K : Type*} [Field K] (D X y : K) := ((X-D)^2/(4*X),y*(1-D^2/X^2)/8)
private lemma changeVars {K : Type*} [Field K] (D x y : K) :
    (E false D).Equation x y ↔ y^2=(x+2*D)*((x+2*D)^2-6*D*(x+2*D)+D^2) := by
  rw [equation_iff]
  simp only [E,Bool.false_eq_true,↓reduceIte,neg_mul,zero_mul,add_zero]
  constructor <;> intro h <;> linear_combination h
private lemma mapped {K : Type*} [Field K] [CharZero K] (D X y : K) (nx : X ≠ 0)
    (eq : y ^ 2 = X * (X ^ 2 - 6 * D * X + D ^ 2)) : (E true D).Equation (phi D X y).1
      (phi D X y).2 := by
  rw [equation_iff]
  simp only [phi,E,↓reduceIte,zero_mul,add_zero,neg_mul]
  rw [div_pow,mul_pow,eq]
  field_simp
  ring
private lemma invariants {K : Type*} [Field K] [CharZero K] (D : K) (_d : D ≠ 0) :
    (E false D).Δ=2^9*D^6 ∧ (E true D).Δ=2^6*D^6 ∧
    (E false D).c₄^3=66^3*(E false D).Δ ∧ (E true D).c₄^3=1728*(E true D).Δ := by
  dsimp [E,Δ,c₄,b₂,b₄,b₆,b₈]; refine ⟨by ring,by ring,by ring,by ring⟩
private lemma smoothE {K : Type*} [Field K] [CharZero K] (D : K) (d : D ≠ 0)
    (b : Bool) : (E b D).Δ≠0 := by
  cases b
  · rw [(invariants D d).1]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ d)
  · rw [(invariants D d).2.1]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ d)
/-- The local valuation and squareclass rules: products add valuations; a sufficiently small
additive perturbation of a nonzero element does not change its squareclass. -/
public structure LocalRules {K C : Type*} [Field K] [CharZero K] [CommGroup C]
    (v : K → ℤ) (c : K → C) : Prop where
  valMul : ∀ x y,x≠0 → y≠0 → v (x*y)=v x+v y
  valNeg : ∀ x,v (-x)=v x
  valTwo : v 2=0
  valAdd : ∀ x y,x≠0 → y≠0 → x+y≠0 → min (v x) (v y)≤v (x+y)
  classMul : ∀ x y,x≠0 → y≠0 → c (x*y)=c x*c y
  square : ∀ x,x≠0 → (c x=1 ↔ IsSquare x)
  hensel : ∀ x y,x≠0 → y≠0 → v x<v y → c (x+y)=c x
private lemma exponent {K C : Type*} [Field K] [CharZero K] [CommGroup C]
    {v : K → ℤ} {c : K → C}
    (L : LocalRules v c) (x : K) (nx : x ≠ 0) : c x * c x = 1 := by
  rw [←L.classMul _ _ nx nx]; exact (L.square _ (mul_ne_zero nx nx)).mpr ⟨x,rfl⟩
private lemma oddNotOne {K C : Type*} [Field K] [CharZero K] [CommGroup C]
    {v : K → ℤ} {c : K → C}
    (L : LocalRules v c) (x : K) (nx : x ≠ 0) (h : v x = 1) : c x ≠ 1 := by
  intro e; obtain ⟨y,eq⟩ := (L.square _ nx).mp e; have ny : y≠0 := fun z => nx (by simp [eq,z])
  rw [eq,L.valMul _ _ ny ny] at h; omega
private lemma localUpper {K C : Type*} [Field K] [CharZero K] [CommGroup C]
    {v : K → ℤ} {c : K → C}
    (L : LocalRules v c) (D z y : K) (nd : D ≠ 0) (d : v D = 1) (nz : z ≠ 0) (na : z - D ≠ 0)
      (nb : z + D ≠ 0)
    (eq : y ^ 2 = z * (z - D) * (z + D)) : c (z - D) = 1 ∨ c (z - D) = c 2 ∨ c (z - D) = c
      (-D) ∨ c (z - D) = c 2 * c (-D) := by
  have ny : y≠0 := fun h => (mul_ne_zero (mul_ne_zero nz na) nb) (by rw [←eq,h]; ring)
  have cy : c (y^2)=1 := (L.square _ (pow_ne_zero _ ny)).mpr ⟨y,pow_two _⟩
  rw [eq,L.classMul _ _ (mul_ne_zero nz na) nb,L.classMul _ _ nz na] at cy
  have rel : c (z-D)=c z*c (z+D) := by
    calc
      c (z-D) = c (z-D)*(c z*c z)*(c (z+D)*c (z+D)) := by
        rw [exponent L z nz,exponent L _ nb]; simp
      _ = (c z*c (z-D)*c (z+D))*(c z*c (z+D)) := by ac_rfl
      _ = _ := by rw [cy,one_mul]
  rcases lt_trichotomy (v z) 1 with small|one|big
  · left; rw [rel,L.hensel z D nz nd (by omega),exponent L z nz]
  · have va : 1≤v (z-D) := by
      simpa only [L.valNeg,d,one,min_self,sub_eq_add_neg]
        using L.valAdd z (-D) nz (neg_ne_zero.mpr nd) (by simpa [sub_eq_add_neg] using na)
    have vb : 1≤v (z+D) := by simpa only [d,one,min_self] using L.valAdd z D nz nd nb
    have vy := congrArg v eq
    rw [pow_two,L.valMul _ _ ny ny,L.valMul _ _ (mul_ne_zero nz na) nb,L.valMul _ _ nz na] at vy
    have cases : 1<v (z-D) ∨ 1<v (z+D) := by omega
    have n2 : (2:K)≠0 := by norm_num
    rcases cases with a|b
    · right; left
      have close := L.hensel (2*z) (-(z-D)) (mul_ne_zero n2 nz) (neg_ne_zero.mpr na) (by
        rw [L.valMul _ _ n2 nz,L.valTwo,L.valNeg,one]; omega)
      rw [show 2*z+ -(z-D)=z+D by ring,L.classMul _ _ n2 nz] at close
      rw [rel,close,mul_left_comm,exponent L z nz,mul_one]
    · right; right; right
      have close := L.hensel (2*(-D)) (z+D) (mul_ne_zero n2 (neg_ne_zero.mpr nd)) nb (by
        rw [L.valMul _ _ n2 (neg_ne_zero.mpr nd),L.valTwo,L.valNeg,d]; omega)
      rw [show 2*(-D)+(z+D)=z-D by ring,L.classMul _ _ n2 (neg_ne_zero.mpr nd)] at close
      exact close
  · right; right; left
    convert L.hensel (-D) z (neg_ne_zero.mpr nd) nz
      (by rw [L.valNeg,d]; omega) using 1; ring_nf
/-- In characteristic zero with D nonzero, the target Kummer function, equal to 2D²
at the dual kernel point. -/
public def delta {K : Type*} [Field K] [DecidableEq K] (D : K) : (E true D).Point → K
  | .zero => 1
  | .some z _ _ => if z=D then 2*D^2 else z-D
private lemma localImage {K C : Type*} [Field K] [CharZero K] [DecidableEq K] [CommGroup C]
    {v : K → ℤ} {c : K → C}
    (L : LocalRules v c) (D : K) (nd : D ≠ 0) (d : v D = 1) :
    Set.range (fun p : (E true D).Point => c (delta D p))={1,c 2,c (-D),c 2*c (-D)} := by
  have n2 : (2:K)≠0 := by norm_num
  have one : c 1=1 := (L.square _ one_ne_zero).mpr (by exact ⟨1,by simp⟩)
  have val : c (2*D^2)=c 2 := by
    rw [pow_two,L.classMul _ _ n2 (mul_ne_zero nd nd),L.classMul _ _ nd nd,exponent L D nd,mul_one]
  have negClass : c (-(2*D))=c 2*c (-D) := by
    rw [show -(2*D)=2*(-D) by ring,L.classMul _ _ n2 (neg_ne_zero.mpr nd)]
  have good := smoothE D nd true
  let p (z : K) (hz : z=0 ∨ z=D ∨ z= -D) : (E true D).Point :=
    Point.some z 0 ((equation_iff_nonsingular_of_Δ_ne_zero good).mp (by
      rw [equation_iff]; rcases hz with rfl|rfl|rfl <;> simp [E] <;> ring))
  have minus : -D≠D := fun h => nd (by linear_combination -h/2)
  ext a; constructor
  · rintro ⟨x,rfl⟩; cases x with
    | zero => simp [delta,one]
    | some z y h =>
      by_cases e : z=D
      · simp [delta,e,val]
      by_cases e0 : z=0
      · simp [delta,e0,nd.symm]
      by_cases en : z= -D
      · simp [delta,en,minus,show -D-D=2*(-D) by ring,negClass]
      have eq := (equation_iff ..).mp h.1; simp only [E,ite_true,zero_mul,add_zero] at eq
      simpa [delta,e,or_assoc]
        using localUpper L D z y nd d e0 (sub_ne_zero.mpr e)
          (by intro bad; exact en (eq_neg_of_add_eq_zero_left bad)) (by linear_combination eq)
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]; rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,one⟩
    · exact ⟨p D (Or.inr (Or.inl rfl)),by simpa [p,delta] using val⟩
    · exact ⟨p 0 (Or.inl rfl),by simp [p,delta,nd.symm]⟩
    · exact ⟨p (-D) (Or.inr (Or.inr rfl)),by simp [p,delta,minus,show -D-D=2*(-D) by ring,negClass]⟩

private lemma countImage {K C : Type*} [Field K] [CharZero K] [DecidableEq K] [CommGroup C]
    {v : K → ℤ} {c : K → C} (L : LocalRules v c)
      (D : K) (nd : D ≠ 0) (d : v D = 1) [Decidable (IsSquare (2 : K))] :
    Nat.card (Set.range
      (fun p : (E true D).Point => c (delta D p)))=if IsSquare (2:K) then 2 else 4 := by
  classical
  rw [localImage L D nd d]; let a := c 2; let b := c (-D)
  have n2 : (2:K)≠0 := by norm_num
  have bn : b≠1 := oddNotOne L (-D) (neg_ne_zero.mpr nd) (by rw [L.valNeg,d])
  have prod : a*b≠1 := by
    rw [show a*b=c (2*(-D)) from (L.classMul _ _ n2 (neg_ne_zero.mpr nd)).symm]
    exact oddNotOne L _ (mul_ne_zero n2 (neg_ne_zero.mpr nd)) (by
      rw [L.valMul _ _ n2 (neg_ne_zero.mpr nd),L.valNeg,L.valTwo,d,zero_add])
  have adj : a≠b := fun h => prod (by rw [h]; exact exponent L (-D) (neg_ne_zero.mpr nd))
  let S : Finset C := {1,a,b,a*b}
  have setEq : ({1,c 2,c (-D),c 2*c (-D)}:Set C)=↑S := by ext; simp [S,a,b]
  rw [setEq]; change Nat.card ↥S=_; rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_coe]
  by_cases sq : IsSquare (2:K)
  · have ha : a=1 := (L.square _ n2).mpr sq; simp [S,ha,sq,bn.symm]
  · have ha : a≠1 := fun e => sq ((L.square _ n2).mp e)
    have hba : b≠a*b := fun h => ha (mul_right_cancel (show a*b=1*b by simpa using h.symm))
    have hab : a≠a*b := fun h => bn (mul_left_cancel (show a*b=a*1 by simpa using h.symm))
    simp [S,sq,ha.symm,bn.symm,prod.symm,adj,hab,hba]
private lemma auxiliary {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (d : k) (dn : d ≠ 0) (n2 : (2 : k) ≠ 0) :
    Nat.card {x : k // (x+2*d)*(x^2-2*d*x-7*d^2)=0}=(if IsSquare (2:k) then 3 else 1) ∧
    Nat.card {x : k // x*(x-d)*(x+d)=0}=3 := by
  classical
  have root (x : k) (h : x^2-2*d*x-7*d^2=0) : ((x-d)/(2*d))^2=2 := by
    field_simp [n2,dn]; linear_combination h
  have notroot : (-2*d)^2-2*d*(-2*d)-7*d^2≠0 := by
    have id : (-2*d)^2-2*d*(-2*d)-7*d^2=d^2 := by ring
    rw [id]; exact pow_ne_zero _ dn
  constructor
  · by_cases sq : IsSquare (2:k)
    · obtain ⟨s,h⟩ := sq; have h2 : s^2=2 := by rw [pow_two,←h]
      have sn : s≠0 := fun e => n2 (by simp [h,e])
      let a := d+2*d*s; let b := d-2*d*s
      have f (x : k) : (x-a)*(x-b)=x^2-2*d*x-7*d^2 := by
        dsimp [a,b]; linear_combination -4*d^2*h2
      have ab : a≠b :=
        fun e => (mul_ne_zero (mul_ne_zero n2 (mul_ne_zero n2 dn)) sn)
          (by dsimp [a,b] at e; linear_combination e)
      have ra : -2*d≠a := fun e => notroot (by rw [←f,e,sub_self,zero_mul])
      have rb : -2*d≠b := fun e => notroot (by rw [←f,e,sub_self,mul_zero])
      let S : Finset k := {-2*d,a,b}
      have pred (x : k) : (x+2*d)*(x^2-2*d*x-7*d^2)=0 ↔ x∈S := by
        simp [S,←f,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
      rw [Nat.card_congr (Equiv.subtypeEquivRight pred),Nat.card_eq_fintype_card,
        Fintype.card_coe,ite_eq_left ⟨s,h⟩]
      have notA : -2*d∉({a,b}:Finset k) := by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨ra,rb⟩
      have notB : a∉({b}:Finset k) := by simpa using ab
      exact (show S.card=3 by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem notA,
          Finset.card_insert_of_notMem notB,Finset.card_singleton])
    · have pred (x : k) : (x+2*d)*(x^2-2*d*x-7*d^2)=0 ↔ x∈({-2*d}:Finset k) := by
        constructor
        · intro e; rcases mul_eq_zero.mp e with e|e
          · simpa using eq_neg_of_add_eq_zero_left e
          · exact (sq ⟨_,by rw [←pow_two,root x e]⟩).elim
        · intro e; simp only [Finset.mem_singleton] at e; rw [e]; ring
      rw [Nat.card_congr
        (Equiv.subtypeEquivRight pred),Nat.card_eq_fintype_card,Fintype.card_coe,ite_eq_right sq]
      simp
  · let S : Finset k := {0,d,-d}
    have ne : d≠ -d := fun e => mul_ne_zero n2 dn (by linear_combination e)
    have pred (x : k) : x*(x-d)*(x+d)=0 ↔ x∈S := by
      simp [S,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]
    rw [Nat.card_congr (Equiv.subtypeEquivRight pred),Nat.card_eq_fintype_card,Fintype.card_coe]
    simp [S,dn,ne,dn.symm]
private lemma simple {k : Type*} [Field k] (d : k) (dn : d ≠ 0) (n2 : (2 : k) ≠ 0) :
    (∀ x : k,(x+2*d)*(x^2-2*d*x-7*d^2)=0 → (x^2-2*d*x-7*d^2)+(x+2*d)*(2*x-2*d)≠0) ∧
    (∀ x : k,x*(x-d)*(x+d)=0 → 3*x^2-d^2≠0) := by
  constructor
  · intro x hx e; rcases mul_eq_zero.mp hx with a|a
    · have z : x= -2*d := by linear_combination a
      rw [z] at e
      exact pow_ne_zero 2 dn (by linear_combination e)
    · rw [a,zero_add] at e; rcases mul_eq_zero.mp e with b|b
      · rw [eq_neg_of_add_eq_zero_left b] at a; exact pow_ne_zero 2 dn (by linear_combination a)
      · have z : x=d := by apply mul_left_cancel₀ n2; linear_combination b
        rw [z] at a; exact pow_ne_zero 3 (mul_ne_zero n2 dn) (by linear_combination -d*a)
  · intro x hx e; rcases mul_eq_zero.mp hx with h|h
    · rcases mul_eq_zero.mp h with z|z
      · rw [z] at e; exact pow_ne_zero 2 dn (by linear_combination -e)
      · rw [sub_eq_zero.mp z] at e
        exact mul_ne_zero n2 (pow_ne_zero 2 dn) (by linear_combination e)
    · rw [eq_neg_of_add_eq_zero_left h] at e
      exact mul_ne_zero n2 (pow_ne_zero 2 dn) (by linear_combination e)


/-- In characteristic zero with D nonzero, the translated model with the chosen
two-torsion point at the origin. -/
@[expose] public def shifted (F : Type*) [Field F] (D : ℤ) : Affine F := ⟨0,-6*(D:F),0,(D:F)^2,0⟩
private def u {M : Type*} [Field M] (D : ℤ) (x : M) := ((x-D)^2/4)/x
private def ymap {M : Type*} [Field M] (D : ℤ) (x y : M) := y*(1-(D:M)^2/x^2)/8
section Quotient
variable (F : Type*) [Field F] [CharZero F] (D : ℤ) [NeZero D]
public local instance sourceElliptic : (shifted F D).IsElliptic := by
  apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
  have e : (shifted F D).Δ=2^9*(D:F)^6 := by dsimp [shifted,Δ,b₂,b₄,b₆,b₈]; ring
  rw [e]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast NeZero.ne D))
public local instance targetElliptic : (E true (D:F)).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (smoothE _ (by exact_mod_cast NeZero.ne D) true))
attribute [local instance high] Affine.instDecidableEqFunctionField
private abbrev Fld := (shifted F D).toAffine.FunctionField
private local instance cz : CharZero (Fld F D) :=
  charZero_of_injective_algebraMap (algebraMap F (Fld F D)).injective
private noncomputable abbrev xg : Fld F D := Affine.genericX (shifted F D) F
private noncomputable abbrev yg : Fld F D := Affine.genericY (shifted F D) F
private noncomputable def ev : F[X] →+* Fld F D :=
  (algebraMap (shifted F D).CoordinateRing (Fld F D)).comp (AdjoinRoot.of (shifted F D).polynomial)
omit [CharZero F] [NeZero D] in
private lemma valP (p : F[X]) (nz : p ≠ 0) :
    (shifted F D).valuationAtInfinity (ev F D p)=WithZero.exp (2*(p.natDegree:ℤ)) := by
  simpa only [ev,RingHom.comp_apply,ite_eq_right nz]
    using (shifted F D).valuationAtInfinity_polynomial p
private noncomputable def num (F : Type*) [Field F] (D : ℤ) : F[X] := (X-C (D:F))^2*C (1/4)
omit [NeZero D] in
private lemma numDeg : (num F D).natDegree=2 := by dsimp [num]; compute_degree!
omit [NeZero D] in
private lemma evNum : ev F D (num F D)=((xg F D)-D)^2/4 := by
  rw [num,map_mul,map_pow,map_sub]
  change (xg F D-algebraMap F (Fld F D) (D:F))^2*algebraMap F (Fld F D) (1/4)=_
  simp [map_ofNat]; ring
omit [NeZero D] in
private lemma pole : xg F D≠0 ∧
  (shifted F D).valuationAtInfinity (u D (xg F D))=WithZero.exp 2 := by
  have nd := numDeg F D
  have nz : num F D≠0 := by
    intro h; rw [h,Polynomial.natDegree_zero] at nd; contradiction
  have x := valP F D X Polynomial.X_ne_zero; have a := valP F D _ nz; rw [evNum,nd] at a
  change (shifted F D).valuationAtInfinity (xg F D)=_ at x; rw [Polynomial.natDegree_X] at x
  constructor
  · intro e; rw [e,Valuation.map_zero] at x; exact WithZero.exp_ne_zero x.symm
  · unfold u; rw [Valuation.map_div,a,x,←WithZero.exp_sub]; norm_num
omit [CharZero F] [NeZero D] in
private lemma eqOver {M : Type*} [Field M] [Algebra F M] {x y : M}
    (e : ((shifted F D)⁄M).Equation x y) : y^2=x*(x^2-6*(D:M)*x+(D:M)^2) := by
  rw [equation_iff] at e
  change y^2+algebraMap F M 0*x*y+algebraMap F M 0*y=
    x^3+algebraMap F M (-6*(D:F))*x^2+algebraMap F M ((D:F)^2)*x+algebraMap F M 0 at e
  simp only [map_zero,map_mul,map_neg,map_ofNat,map_intCast,map_pow,zero_mul,add_zero] at e
  linear_combination e
private lemma targetPoint : ((E true (D:F))⁄(Fld F D)).Nonsingular (u D (xg F D)) (ymap D
  (xg F D) (yg F D)) := by
  have el : ((E true (D:F))⁄(Fld F D)).IsElliptic :=
    inferInstanceAs (((E true (D:F)).map (algebraMap F (Fld F D))).IsElliptic)
  apply (equation_iff_nonsingular ..).mp
  have h := eqOver F D (M:=Fld F D) (x:=xg F D) (y:=yg F D)
    (Affine.generic_equation (shifted F D) F)
  have m := (equation_iff ..).mp (mapped (D:Fld F D) _ _ (pole F D).1 h)
  rw [equation_iff]; simp only [phi,E,↓reduceIte,zero_mul,add_zero,neg_mul,ymap,
    baseChange_a₁,map_zero,u,baseChange_a₃,baseChange_a₂,baseChange_a₄,map_neg,map_pow,map_intCast,
    baseChange_a₆] at m ⊢; convert m using 1; ring
private noncomputable def isog : Isogeny (shifted F D) (E true (D:F)) :=
  ⟨Point.some _ _ (targetPoint F D),Or.inr <| by
    change 1<(shifted F D).valuationAtInfinity (u D (xg F D))
    rw [(pole F D).2,←WithZero.exp_zero,WithZero.exp_lt_exp]
    decide⟩
private noncomputable abbrev R := u D (RatFunc.X:RatFunc F)
private lemma ratDegrees : (R F D).num.natDegree=2 ∧ (R F D).denom.natDegree=1 := by
  let f := num F D; let g := (X:F[X]); have hg : g≠0 := Polynomial.X_ne_zero
  have eq : R F D=algebraMap F[X] (RatFunc F) f/algebraMap F[X] (RatFunc F) g := by
    simp [R,u,f,g,num,map_ofNat]; ring
  have cp : IsCoprime f g := by
    refine ⟨C (4/(D:F)^2),C (2/(D:F))-C (1/(D:F)^2)*X,?_⟩; dsimp [f,g,num]
    have d0 : C (D:F)≠0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast NeZero.ne D)
    have h1 : C (4/(D:F)^2)*C (1/4)*C (D:F)^2=1 := by
      rw [←map_pow,←map_mul,←map_mul,
        show 4/(D:F)^2*(1/4)*(D:F)^2=1 by
          field_simp [show (D:F)≠0 by exact_mod_cast NeZero.ne D]]; simp
    have h2 : C (4/(D:F)^2)*C (1/4)=C (1/(D:F)^2) := by rw [←map_mul]; congr 1; ring
    have h3 : C (2/(D:F))=2*C (1/(D:F)^2)*C (D:F) := by
      rw [←map_ofNat (C:F →+* F[X]) 2,←map_mul,←map_mul]
      congr 1
      field_simp [show (D:F)≠0 by exact_mod_cast NeZero.ne D]
    linear_combination h1+((X:F[X])^2-2*C (D:F)*X)*h2+X*h3
  have h := (RatFunc.num_mul_eq_mul_denom_iff (x:=R F D) hg).mpr eq
  have gd : g∣(R F D).denom := cp.symm.dvd_of_dvd_mul_left ⟨(R F D).num,by rw [←h,mul_comm]⟩
  have de := Polynomial.eq_of_monic_of_associated Polynomial.monic_X (RatFunc.monic_denom (R F D))
    (associated_of_dvd_dvd gd ((RatFunc.denom_dvd (x:=R F D) hg).mpr ⟨f,eq⟩))
  change g=(R F D).denom at de; rw [←de] at h; have nu := mul_right_cancel₀ hg h
  exact ⟨nu ▸ numDeg F D,de ▸ Polynomial.natDegree_X⟩
end Quotient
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
section Degree
attribute [local instance] cz
variable (F : Type*) [Field F] [CharZero F] (D : ℤ) [NeZero D]
attribute [local instance] sourceElliptic targetElliptic
omit [CharZero F] [NeZero D] in
private lemma transc (hr : (R F D).denom.natDegree = 1) : Transcendental F (R F D) := by
  apply RatFunc.transcendental_of_ne_C; rintro ⟨c,e⟩
  have d := hr; rw [e,RatFunc.denom_C,Polynomial.natDegree_one] at d; contradiction
private noncomputable def substX (hr : (R F D).denom.natDegree = 1) : RatFunc F →ₐ[F] RatFunc F :=
  (IntermediateField.adjoin F ({(R F D)}:Set (RatFunc F))).val.comp
    (RatFunc.algEquivOfTranscendental (R F D) (transc F D hr)).toAlgHom
omit [CharZero F] [NeZero D] in
private lemma subX (hr : (R F D).denom.natDegree = 1) : substX F D hr RatFunc.X = (R F D) := by
  simp [substX,RatFunc.algEquivOfTranscendental_X]
omit [CharZero F] [NeZero D] in
private lemma degSub (hn : (R F D).num.natDegree = 2) (hr : (R F D).denom.natDegree = 1) :
    finrankAlong (substX F D hr) = 2 := by
  rw [←alongRange]; have r : (substX F D hr).fieldRange=IntermediateField.adjoin F {(R F D)} := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ((RatFunc.algEquivOfTranscendental (R F D) (transc F D hr)) y).property
    · intro hx
      obtain ⟨y,e⟩ := (RatFunc.algEquivOfTranscendental (R F D) (transc F D hr)).surjective ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val e⟩
  rw [r]; have eq := RatFunc.finrank_eq_max_natDegree (R F D)
  rw [eq,hn,hr]; decide
private lemma nonzero : isog F D≠0 := fun e =>
  Point.some_ne_zero (targetPoint F D) (congrArg Isogeny.point e)
omit [NeZero D] in
private lemma mapU {K G : Type*} [Field K] [Field G] (f : K →+* G)
    (x : K) : f (u D x)=u D (f x) := by simp [u,map_ofNat]
private lemma degTwo (hn : (R F D).num.natDegree = 2) (hr : (R F D).denom.natDegree = 1) :
    (isog F D).degree = 2 := by
  let f := (isog F D).pullback (nonzero F D)
  have commute : f.comp (xMap (E true (D:F)))=(xMap (shifted F D)).comp (substX F D hr) := by
    apply AlgHom.toRingHom_injective; apply IsFractionRing.ringHom_ext (A:=F[X]); intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
    | monomial n c =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul,map_pow]
      congr 1
      · exact (f.comp (xMap (E true (D:F)))).commutes c |>.trans
          (((xMap (shifted F D)).comp (substX F D hr)).commutes c).symm
      · congr 1; change f (xMap (E true (D:F)) (algebraMap F[X] (RatFunc F) X))=_
        rw [RatFunc.algebraMap_X,xMapX,Isogeny.pullback_genericX]
        change u D (xg F D)=xMap (shifted F D) (substX F D hr RatFunc.X)
        rw [subX]; change u D _=(xMap (shifted F D)).toRingHom (u D RatFunc.X)
        rw [mapU]; exact congrArg (u D) (xMapX (shifted F D)).symm
  have h := congrArg finrankAlong commute
  rw [finrankAlong_comp,finrankAlong_comp,xMapTwo,xMapTwo,degSub F D hn hr] at h
  rw [Isogeny.degree_of_ne_zero (nonzero F D),alongRange]; change finrankAlong f=2; omega

end Degree

private lemma unitDigit (p : ℕ) [Fact p.Prime] (D d : ℤ) (sq : Squarefree D)
  (eq : D = p * d) : ¬(p:ℤ) ∣ d := by
  rintro ⟨a,rfl⟩; have u := sq (p:ℤ) (show (p:ℤ)*p∣D from ⟨a,by rw [eq]; ring⟩)
  exact (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).not_isUnit u
private lemma discVal (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (D d : ℤ)
    (nz : D ≠ 0) (sf : Squarefree D) (eq : D = p * d) (b : Bool) :
    padicValRat p ((E b (D:ℚ)).Δ)=6 := by
  have ud := unitDigit p D d sf eq
  have vd : padicValRat p (d:ℚ)=0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd ud,Int.natCast_zero]
  have n2 : ¬(p:ℤ)∣2 := by
    intro h; have h' : p∣2 := by exact_mod_cast h
    have le := Nat.le_of_dvd (by decide : 0<2) h'; omega
  have v2 : padicValRat p 2=0 := by
    change padicValRat p ((2:ℤ):ℚ)=0
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd n2,Int.natCast_zero]
  have nd : (d:ℚ)≠0 := by exact_mod_cast (fun e => nz (by simp [eq,e]) : d≠0)
  have nD : (D:ℚ)≠0 := by exact_mod_cast nz
  have vp : (p:ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have vD : padicValRat p (D:ℚ)=1 := by
    rw [eq,Int.cast_mul,Int.cast_natCast,padicValRat.mul vp nd,padicValRat.self
      (by omega),vd,add_zero]
  cases b
  · rw [(invariants _ nD).1,padicValRat.mul
    (by norm_num) (pow_ne_zero _ nD),padicValRat.pow,padicValRat.pow,vD,v2]; norm_num
  · rw [(invariants _ nD).2.1,padicValRat.mul
    (by norm_num) (pow_ne_zero _ nD),padicValRat.pow,padicValRat.pow,vD,v2]; norm_num
/-- The separable-cubic I₀* step at p≥5 for a short integral equation y²=x³+ax+b.
The reduced polynomial is t³+At+B when a=p²A and b=p³B. -/
public def Tate (p : ℕ) [Fact p.Prime] (symbol : ℤ → ℤ → Prop) (c : ℤ → ℤ → ℕ) :=
  ∀ (A B : ℤ), let a := (p : ℤ) ^ 2 * A; let b := (p : ℤ) ^ 3 * B
  padicValRat p ((⟨0, 0, 0, (a : ℚ), (b : ℚ)⟩ : Affine ℚ).Δ) = 6 →
    (∀ x : ZMod p,x^3+A*x+B=0 → 3*x^2+A≠0) →
    symbol a b ∧ c a b=1+Nat.card {x : ZMod p // x^3+A*x+B=0}
private lemma localTate (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (D d : ℤ)
    (nz : D ≠ 0) (sf : Squarefree D) (eq : D = p * d)
    (sym : ℤ → ℤ → Prop) (c : ℤ → ℤ → ℕ) (test : Tate p sym c) :
    sym (-11*D^2) (-14*D^3) ∧ sym (-D^2) 0 ∧
      c (-11*D^2) (-14*D^3)=(if IsSquare (2:ZMod p) then 4 else 2) ∧ c (-D^2) 0=4 := by
  let t : ZMod p := d
  have nd : t≠0 := fun e => unitDigit p D d sf eq ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e)
  have n2 : (2:ZMod p)≠0 := fun e => by
    have h := (ZMod.natCast_eq_zero_iff ..).mp (show ((2:ℕ):ZMod p)=0 from e)
    have k := Nat.le_of_dvd (by decide : 0<2) h; omega
  have val (b : Bool) := discVal p hp D d nz sf eq b
  have a1 : (p:ℤ)^2*(-11*d^2)= -11*D^2 := by rw [eq]; ring
  have b1 : (p:ℤ)^3*(-14*d^3)= -14*D^3 := by rw [eq]; ring
  have a2 : (p:ℤ)^2*(-d^2)= -D^2 := by rw [eq]; ring
  have a := test (-11*d^2) (-14*d^3); dsimp only at a; rw [a1,b1] at a
  have b := test (-d^2) 0; dsimp only at b; rw [a2,mul_zero] at b
  have u := simple t nd n2; have q := auxiliary t nd n2
  have f (x : ZMod p) : x^3+((-11*d^2:ℤ):ZMod p)*x+((-14*d^3:ℤ):ZMod p)=(x+2*t)*
      (x^2-2*t*x-7*t^2) := by
    push_cast; dsimp [t]; ring
  have g (x : ZMod p) : x^3+((-d^2:ℤ):ZMod p)*x+(0:ℤ)=x*(x-t)*(x+t) := by push_cast; dsimp [t]; ring
  have va : padicValRat p ((⟨0,0,0,((-11*D^2:ℤ):ℚ),((-14*D^3:ℤ):ℚ)⟩:Affine ℚ).Δ)=6 := by
    simpa [E] using val false
  have vb : padicValRat p ((⟨0,0,0,((-D^2:ℤ):ℚ),0⟩:Affine ℚ).Δ)=6 := by simpa [E] using val true
  obtain ⟨sa,ca⟩ := a va (fun x hx bad => u.1 x ((f x) ▸ hx)
    (by push_cast at bad; dsimp [t]; linear_combination bad))
  obtain ⟨sb,cb⟩ := b (by simpa
    using vb) (fun x hx bad => u.2 x ((g x) ▸ hx) (by
       push_cast at bad; dsimp [t]; linear_combination bad))
  simp_rw [f] at ca; simp_rw [g] at cb; rw [q.1] at ca; rw [q.2] at cb
  refine ⟨sa,sb,?_,cb⟩; split <;> split at ca <;> simp_all
/-- The local Kummer function as a homomorphism on target points whose kernel is the
image of the isogeny. -/
public def Kummer {K C : Type*} [Field K] [CharZero K] [DecidableEq K] [CommGroup C]
    (D : K) (c : K → C) (f : (E false D).Point →+ (E true D).Point) :=
  ∃ g : (E true D).Point →+ Additive C,(∀ x,(g x).toMul=c (delta D x)) ∧ f.range=g.ker
private lemma quotientOrder {K C : Type*} [Field K] [CharZero K] [DecidableEq K] [CommGroup C]
    {v : K → ℤ} {c : K → C}
    (L : LocalRules v c) (D : K) (nd : D ≠ 0) (d : v D = 1) [Decidable (IsSquare (2 : K))]
    (f : (E false D).Point →+ (E true D).Point) (h : Kummer D c f) :
    Nat.card ((E true D).Point ⧸ f.range)=if IsSquare (2:K) then 2 else 4 := by
  obtain ⟨g,coord,ker⟩ := h
  rw [ker,Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]
  have e : g.range ≃ Set.range (fun p : (E true D).Point => c (delta D p)) :=
    Additive.toMul.subtypeEquiv fun z => by
      constructor
      · rintro ⟨x,rfl⟩; exact ⟨x,(coord x).symm⟩
      · rintro ⟨x,eq⟩; exact ⟨x,Additive.toMul.injective ((coord x).trans eq)⟩
  rw [Nat.card_congr e]; exact countImage L D nd d

/-- In characteristic zero with D nonzero, the rational functions of the dual map for
U=4(z−D) ≠ 0, returning the shifted abscissa X. -/
@[expose] public def dual {K : Type*} [Field K] (D z v : K) :=
  let U := 4*(z-D); ((U+12*D+32*D^2/U)/4,v*(1-32*D^2/U^2))
private lemma dualPoint {K : Type*} [Field K] [CharZero K] (D z v : K) (n : z ≠ D)
    (eq : (E true D).Equation z v) :
    let (x,y) := dual D z v; y^2=x*(x^2-6*D*x+D^2) := by
  rw [equation_iff] at eq
  simp only [E,↓reduceIte,zero_mul,add_zero,neg_mul] at eq
  dsimp [dual]
  rw [mul_pow,eq]
  field_simp [sub_ne_zero.mpr n]
  ring
/-- In characteristic zero with D nonzero, the exceptional abscissas are sent to
infinity in both directions. -/
public def forward {K : Type*} [Field K] [DecidableEq K] (D : K) : Option (K × K) → Option (K × K)
  | none => none
  | some (x,y) => if x+2*D=0 then none else some (phi D (x+2*D) y)
/-- In characteristic zero with D nonzero, the dual sends its kernel and infinity to infinity. -/
public def backward {K : Type*} [Field K] [DecidableEq K] (D : K) : Option (K × K) → Option (K × K)
  | none => none
  | some (z,v) => if z=D then none else some ((dual D z v).1-2*D,(dual D z v).2)
private lemma exceptional {K : Type*} [Field K] [CharZero K] [DecidableEq K] (D : K) :
    (∀ x y : K,(E false D).Equation x y → (forward D (some (x,y))=none ↔ x= -2*D ∧ y=0)) ∧
    (∀ z v : K,(E true D).Equation z v → (backward D (some (z,v))=none ↔ z=D ∧ v=0)) := by
  constructor
  · intro x y h; rw [changeVars] at h; by_cases z : x+2*D=0
    · rw [z,zero_mul] at h; exact iff_of_true (by simp [forward,z])
        ⟨by linear_combination z,(by simpa using h)⟩
    · have ne : x≠ -2*D := fun e => z (by rw [e]; ring)
      simp only [forward,ite_eq_right z,Option.some_ne_none,ne,false_and]
  · intro z v h; by_cases eq : z=D
    · subst z; rw [equation_iff] at h; have e : v^2=0 := by simp [E] at h; linear_combination h
      have v0 : v=0 := by simpa using e
      simp [backward,v0]
    · simp [backward,eq]
/-- The degree and generic-coordinate characterization of the quotient map. -/
public def HasQuotient (D : ℤ) [NeZero D] : Prop :=
  letI _src :=  sourceElliptic ℚ D; letI _dst :=  targetElliptic ℚ D
  ∃ f : Isogeny (shifted ℚ D) (E true (D:ℚ)),f.degree=2 ∧
    f.point.xc=u D (xg ℚ D) ∧ f.point.yc=ymap D (xg ℚ D) (yg ℚ D)
private lemma quotient (D : ℤ) [NeZero D] : HasQuotient D :=
  ⟨isog ℚ D,degTwo ℚ D (ratDegrees ℚ D).1 (ratDegrees ℚ D).2,rfl,rfl⟩
/-- Minimal discriminant exponents at a prime dividing a squarefree twist. -/
public def MinimalAt (p : ℕ) (D : ℤ) (b : Bool) :=
  padicValRat p (E b (D : ℚ)).Δ = 6 ∧ ∀ k : ℕ, 0 ≤ padicValRat p (E b (D:ℚ)).Δ - 12 * k → k = 0
/-- The local index identity, using the standard unit-square test and the Kummer kernel theorem. -/
public def IndexIdentity (p : ℕ) [Fact p.Prime] (D : ℤ) (cp : ℤ → ℤ → ℕ) :=
  ∀ (K C : Type) [Field K] [CharZero K] [DecidableEq K] [CommGroup C] (v : K → ℤ) (c : K → C),
    LocalRules v c → v (D : K) = 1 → (IsSquare (2 : K) ↔ IsSquare (2 : ZMod p)) →
    ∀ f : (E false (D:K)).Point →+ (E true (D:K)).Point,Kummer (D:K) c f →
      Set.range (fun x : (E true (D:K)).Point => c (delta (D:K) x))=
        {1,c 2,c (-(D:K)),c 2*c (-(D:K))} ∧
      Nat.card ((E true (D:K)).Point ⧸ f.range)=(if IsSquare (2:ZMod p) then 2 else 4) ∧
      Nat.card ((E true (D:K)).Point ⧸ f.range)*cp (-11*D^2) (-14*D^3)=2*cp (-D^2) 0
private lemma index (p : ℕ) [Fact p.Prime] (D : ℤ) (nd : D ≠ 0) (cp : ℤ → ℤ → ℕ)
    (ca : cp (-11 * D ^ 2) (-14 * D ^ 3) = if IsSquare (2 : ZMod p) then 4 else 2) (cb : cp
      (-D ^ 2) 0 = 4) :
    IndexIdentity p D cp := by
  intro K C _ _ _ _ v c L d sq f k; classical
  have nz : (D:K)≠0 := by exact_mod_cast nd
  have h := quotientOrder L (D:K) nz d f k
  have eq : Nat.card ((E true (D:K)).Point ⧸ f.range)=(if IsSquare (2:ZMod p) then 2 else 4) := by
    simpa only [sq] using h
  refine ⟨localImage L _ nz d,eq,?_⟩; rw [eq,ca,cb]; split <;> decide
public local instance p5 : Fact (Nat.Prime 5) := ⟨by decide⟩
public local instance p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma nonsqFive : ¬IsSquare (2:ZMod 5) := by decide +kernel
private lemma sqSeven : IsSquare (2:ZMod 7) := ⟨3,by decide +kernel⟩
private lemma sample (p : ℕ) [Fact p.Prime]
    (hp : p = 5 ∨ p = 7) (sym : ℤ → ℤ → Prop) (c : ℤ → ℤ → ℕ) (L : Tate p sym c) :
    c (-11*35^2) (-14*35^3)=(if p=5 then 2 else 4) ∧ c (-35^2) 0=4 := by
  have sf : Squarefree (35:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  rcases hp with rfl|rfl
  · obtain ⟨_,_,a,b⟩ := localTate 5 (by decide) 35 7 (by decide) sf (by decide) sym c L
    simpa only [nonsqFive,ite_false,ite_true] using And.intro a b
  · obtain ⟨_,_,a,b⟩ := localTate 7 (by decide) 35 5 (by decide) sf (by decide) sym c L
    simpa only [sqSeven,ite_true,show (7:ℕ)≠5 by decide,ite_false] using And.intro a b
end CubeTwist66
open CubeTwist66 WeierstrassCurve WeierstrassCurve.Affine

/-- **Local squareclasses and Tamagawa quotients for the twists with j-invariant 66 cubed.**
For nonzero squarefree D let E be y²=x³−11D²x−14D³. Setting X=x+2D gives
y²=X(X²−6DX+D²). The quotient by O,(−2D,0) has equation E′: v²=z³−D²z; its degree-two
map is z=(X−D)²/(4X), v=y(1−D²/X²)/8. For the dual put U=4(z−D); then
X=(U+12D+32D²/U)/4, y=v(1−32D²/U²). Its kernel is O,(D,0). The discriminants are
2⁹D⁶ and 2⁶D⁶, and the j-invariants are 66³ and 1728.
Fix a prime p≥5 dividing D and put d=D/p. Both discriminant valuations are six,
so neither integral model admits a further discriminant decrease by a multiple of twelve.
The auxiliary cubics modulo p are t³−11d²t−14d³=(t+2d)(t²−2dt−7d²) and
t³−d²t=t(t−d)(t+d). Both are separable. Tate's separable-cubic step gives type I₀*
and one plus the number of rational roots as the Tamagawa number. Thus cₚ(E′)=4
and cₚ(E)=4 or 2 according as 2 is or is not a square modulo p.
On the target take δ=z−D modulo squares, δ(O)=1, δ((D,0))=2D². Its image is
{1,2,−D,−2D} modulo squares. The proof uses the ordinary valuation and Hensel rules:
a term of strictly greater valuation does not change the squareclass of a nonzero unit
times a uniformizer power. At valuation one, if neither z−D nor z+D has higher valuation,
v²=z(z−D)(z+D) would have odd valuation three. The two-torsion already realizes every class.
Under the local Kummer kernel theorem the cokernel has order two or four respectively,
and its order divided by two equals cₚ(E′)/cₚ(E). For D=35 the Tamagawa numbers are
(2,4) at 5 and (4,4) at 7.

Source: I. Connell, *Elliptic Curve Handbook*, February 1999,
[Corollary 5.6.4, pp. 529–530](https://www.math.rug.nl/~top/ian.pdf#page=307) and
[Lemma 3.6.2, p. 343](https://www.math.rug.nl/~top/ian.pdf#page=196).
The local component and squareclass computations are deductions for these twists. -/
public theorem local_squareclasses_and_tamagawa_quotients_for_the_twists_with_j_invariant_66_cubed :
    (∀ (D : ℤ) [NeZero D],HasQuotient D) ∧
    (∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (D : K),D≠0 →
      (E false D).Δ=2^9*D^6 ∧ (E true D).Δ=2^6*D^6 ∧
      (E false D).c₄^3=66^3*(E false D).Δ ∧ (E true D).c₄^3=1728*(E true D).Δ ∧
      (∀ x y,(E false D).Equation x y ↔ y^2=(x+2*D)*((x+2*D)^2-6*D*(x+2*D)+D^2)) ∧
      (∀ X y,X≠0 → y^2=X*(X^2-6*D*X+D^2) → (E true D).Equation (phi D X y).1 (phi D X y).2) ∧
      (∀ z v,z≠D → (E true D).Equation z v → let (x,y) := dual D z v; y^2=x*(x^2-6*D*x+D^2)) ∧
      (∀ x y,(E false D).Equation x y → (forward D (some (x,y))=none ↔ x= -2*D ∧ y=0)) ∧
      (∀ z v,(E true D).Equation z v → (backward D (some (z,v))=none ↔ z=D ∧ v=0))) ∧
    (∀ (p : ℕ) [Fact p.Prime],5≤p → ∀ (D d : ℤ),D≠0 → Squarefree D → D=p*d →
      (∀ b,MinimalAt p D b) ∧ ∀ (sym : ℤ → ℤ → Prop) (c : ℤ → ℤ → ℕ),Tate p sym c →
      sym (-11*D^2) (-14*D^3) ∧ sym (-D^2) 0 ∧
        c (-11*D^2) (-14*D^3)=(if IsSquare (2:ZMod p) then 4 else 2) ∧
      c (-D^2) 0=4 ∧ IndexIdentity p D c) ∧
    (∀ (p : ℕ) [Fact p.Prime],p=5 ∨ p=7 → ∀ (sym : ℤ → ℤ → Prop) (c : ℤ → ℤ → ℕ),Tate p sym c →
      c (-11*35^2) (-14*35^3)=(if p=5 then 2 else 4) ∧ c (-35^2) 0=4) := by
  refine ⟨fun D _ => quotient D,?_,?_,fun _ _ h _ _ L => sample _ h _ _ L⟩
  · intro K _ _ _ D nd; obtain ⟨a,b,c,e⟩ := invariants D nd
    exact ⟨a,b,c,e,changeVars D,mapped D,dualPoint D,(exceptional D).1,(exceptional D).2⟩
  · intro p _ hp D d nd sf h; refine ⟨fun b => ?_,?_⟩
    · have v := discVal p hp D d nd sf h b; exact ⟨v,fun k e => by rw [v] at e; omega⟩
    · intro sym c L; obtain ⟨sa,sb,a,b⟩ := localTate p hp D d nd sf h sym c L
      exact ⟨sa,sb,a,b,index p D nd c a b⟩
end MetaMathlibExt
