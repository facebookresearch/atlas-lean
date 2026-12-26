/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint
import Mathlib.Tactic

namespace MetaMathlibExt
open WeierstrassCurve Affine Polynomial
noncomputable section
/-- Primality of the characteristic for this Frobenius example. -/
public instance scalarFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The cubic with constant term one over the field of five elements. -/
public def scalarFiveModel : WeierstrassCurve (ZMod 5) := ⟨0,0,0,0,1⟩
private instance scalarFiveElliptic : scalarFiveModel.IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]; decide +kernel
variable {K : Type*} [Field K] [Algebra (ZMod 5) K] [CharP K 5] [DecidableEq K]
private abbrev W := scalarFiveModel.baseChange K
private abbrev G := (W (K := K)).toAffine.Point

/-- The fifth-power Frobenius, acting on points over an extension of the prime field. -/
public def scalarFiveFrob : (scalarFiveModel.baseChange K).toAffine.Point →+
    (scalarFiveModel.baseChange K).toAffine.Point :=
  Point.map (W' := scalarFiveModel) (FiniteField.frobeniusAlgHom (ZMod 5) K)

omit [CharP K 5] in
private lemma frob_some {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h', scalarFiveFrob (.some x y h)=.some (x^5) (y^5) h' := by
  let f := FiniteField.frobeniusAlgHom (ZMod 5) K
  have e := Point.map_some (W' := scalarFiveModel) f h
  simpa only [f,scalarFiveFrob,FiniteField.coe_frobeniusAlgHom,ZMod.card] using
    (show ∃ h', Point.map f (.some x y h)=Point.some (f x) (f y) h' from ⟨_,e⟩)

omit [CharP K 5] [DecidableEq K] in
private lemma model_eq : W = (⟨0,0,0,0,1⟩ : WeierstrassCurve K) := by
  simp [W,scalarFiveModel,WeierstrassCurve.baseChange,WeierstrassCurve.map]

omit [DecidableEq K] in
private lemma polys : (W (K := K)).ΨSq 5=1 ∧ (W (K := K)).Φ 5=X^25 := by
  let E : WeierstrassCurve K := ⟨0,0,0,0,1⟩
  have : CharP K[X] 5 := inferInstance
  rw [model_eq]; change E.ΨSq 5=1 ∧ E.Φ 5=X^25
  have d : E.Ψ₂Sq=4*X^3+4 := by simp [Ψ₂Sq,E,b₂,b₄,b₆,map_ofNat]
  have t : E.Ψ₃=3*X^4+12*X := by simp [Ψ₃,E,b₂,b₄,b₆,b₈,map_ofNat]; ring
  have f : E.preΨ₄=2*X^6-16 := by
    simp [preΨ₄,E,b₂,b₄,b₆,b₈,map_ofNat]; ring_nf; reduce_mod_char!
  have p : E.preΨ 5= -1 := by
    have h := E.preΨ_odd 2
    norm_num only at h
    rw [h]; simp only [preΨ_four,preΨ_two,preΨ_one,preΨ_three,ite_true,
      one_pow,mul_one,one_mul,d,t,f]; ring_nf; reduce_mod_char!
  have s : E.ΨSq 5=1 := by rw [ΨSq,p,ite_eq_right (by decide : ¬Even (5:ℤ))]; ring
  refine ⟨s,?_⟩
  have h := E.preΨ_even 3
  norm_num only at h
  rw [WeierstrassCurve.Φ,s,show (5:ℤ)+1=6 by decide,show (5:ℤ)-1=4 by decide,h,
    ite_eq_right (by decide : ¬Even (5:ℤ))]
  simp only [preΨ_two,preΨ_three,preΨ_four,preΨ_one,p,one_pow,one_mul,mul_one,t,f,d]
  ring_nf; reduce_mod_char!

private lemma sign_cases (P : G (K := K)) :
    (5:ℤ) • P=scalarFiveFrob (scalarFiveFrob P) ∨
      (5:ℤ) • P= -scalarFiveFrob (scalarFiveFrob P) := by
  cases P with
  | zero => exact Or.inl (by change (5:ℤ) • (0:G)=scalarFiveFrob (scalarFiveFrob 0); simp)
  | some x y h =>
    obtain ⟨hh,hF⟩ := frob_some h
    obtain ⟨hhh,hFF⟩ := frob_some hh
    rw [hF,hFF,← Point.xRep_eq_xRep_iff]
    let T := smulEval W x y 5
    have hz : T 2^2=1 := (W.evalEval_ψ_sq h.1 5).trans (by rw [polys.1,eval_one])
    have hX : T 0=x^25 := (W.evalEval_φ h.1 5).trans (by rw [polys.2,eval_pow,eval_X])
    have hn : T 2≠0 := by intro e; simp [e] at hz
    let J := Jacobian.Point.fromAffine (Point.some x y h)
    have key : ((5:ℤ) • J).point=⟦T⟧ := zsmul_eq_smulEval W h 5
    have hv := key ▸ ((5:ℤ) • J).nonsingular
    have hj : (5:ℤ) • J = Jacobian.Point.mk hv := Jacobian.Point.ext key
    have eq := congrArg (Jacobian.Point.toAffineAddEquiv W) hj
    rw [map_zsmul] at eq
    rw [show (Jacobian.Point.toAffineAddEquiv W) J=Point.some x y h from
      (by dsimp only [J]
          rw [← Jacobian.Point.toAffineAddEquiv_symm_apply, AddEquiv.apply_symm_apply]),
      Jacobian.Point.toAffineAddEquiv_apply] at eq
    rw [Jacobian.Point.toAffineLift_of_Z_ne_zero hn] at eq
    rw [eq,Point.xRep_some,Point.xRep_some]
    change ![T 0 / T 2^2,1] = ![(x^5)^5,1]
    rw [hX,hz,div_one,← pow_mul]

private lemma scalar (P : G (K := K)) : (5:ℤ) • P= -scalarFiveFrob (scalarFiveFrob P) := by
  have ht : (W (K := K)).toAffine.Nonsingular 0 1 := by
    apply equation_iff_nonsingular.mp
    rw [model_eq,equation_iff]; norm_num
  let T : G (K := K) := .some 0 1 ht
  have fT : scalarFiveFrob T=T := by
    obtain ⟨_,h⟩ := frob_some ht
    simpa [T] using h
  have neq : (1:K)≠ -1 := by
    intro h; have q : (2:K)=0 := by linear_combination h
    exact (by decide : ¬5∣2) ((CharP.cast_eq_zero_iff K 5 2).mp q)
  have dbl : T+T= -T := by
    change Point.some _ _ _ + Point.some _ _ _ = _
    rw [Point.add_self_of_Y_ne (by
        change (1:K)≠ -(1:K)-W.a₁*0-W.a₃
        rw [model_eq]; simpa using neq),Point.neg_some,
      Point.some.injEq]; simp [model_eq,addX,addY,negAddY,negY,Affine.slope]
  have tneg : (5:ℤ) • T= -T := by
    have h3 : (3:ℤ) • T=0 := by
      rw [show (3:ℤ)=1+1+1 by decide,add_smul,add_smul,one_smul,dbl,neg_add_cancel]
    rw [show (5:ℤ)=2*3-1 by decide,sub_smul,mul_smul,h3,smul_zero,one_smul,zero_sub]
  have notfix : T≠ -T := by
    intro h; change Point.some 0 1 _ = Point.some _ _ _ at h
    have hy := (Point.some.inj h).2
    exact neq (by simpa [model_eq,negY] using hy)
  rcases sign_cases P with pos|neg
  · rcases sign_cases (P+T) with a|b
    · simp only [smul_add,map_add,fT,tneg,pos,add_right_inj] at a
      exact False.elim (notfix a.symm)
    · simpa only [smul_add,map_add,fT,tneg,neg_add_rev,add_comm (-T),add_left_inj] using b
  · exact neg

private def castCurve {U V : WeierstrassCurve K} (h : U = V) :
    U.toAffine.Point ≃+ V.toAffine.Point :=
  h ▸ AddEquiv.refl _

omit [Algebra (ZMod 5) K] [CharP K 5] in
private lemma cast_some {U V : WeierstrassCurve K} (e : U = V) {x y : K}
    (h : U.toAffine.Nonsingular x y) :
    ∃ h', castCurve e (.some x y h) = .some x y h' := by subst V; exact ⟨h,rfl⟩

omit [CharP K 5] in
private lemma rotation (z : K) (hz : IsPrimitiveRoot z 3) :
    ∃ r : G (K := K) ≃+ G, ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ∃ h', r (.some x y h) = .some (z * x) y h' := by
  have nz := hz.ne_zero (by decide : 3≠0)
  let u := Units.mk0 (z^2) (pow_ne_zero _ nz)
  let C : VariableChange K := ⟨u,0,0,0⟩
  have h2 : (u:K)^2=z := by
    change (z^2)^2=z; rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,hz.pow_eq_one,one_mul]
  have h3 : (u:K)^3=1 := by change (z^2)^3=1; rw [pow_right_comm,hz.pow_eq_one,one_pow]
  have h6 : (u:K)⁻¹^6=1 := by rw [inv_pow,show 6=3*2 by decide,pow_mul,h3,one_pow,inv_one]
  have e : C • (W (K := K)) = W (K := K) := by
    rw [model_eq]; ext <;>
      simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
        variableChange_a₆,C,h6]
  refine ⟨(castCurve e.symm).trans (Point.variableChangeAddEquiv C W),?_⟩
  intro x y h
  obtain ⟨h',k⟩ := cast_some e.symm h
  simp only [AddEquiv.trans_apply,k,Point.variableChangeAddEquiv_some]
  have ex : (C.mapAffineCoordinates (x,y)).1=z*x := by
    simp [VariableChange.mapAffineCoordinates,C,h2]
  have ey : (C.mapAffineCoordinates (x,y)).2=y := by simp [VariableChange.mapAffineCoordinates,C,h3]
  generalize_proofs ns
  exact ⟨ex ▸ ey ▸ ns,by rw [Point.some.injEq]; exact ⟨ex,ey⟩⟩

omit [CharP K 5] in
private lemma not_comm (z : K) (hz : IsPrimitiveRoot z 3) (r : G (K := K) ≃+ G)
    (rot : ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ∃ h', r (.some x y h) = .some (z * x) y h') :
    (∀ P, scalarFiveFrob (r P)=r (r (scalarFiveFrob P))) ∧
      ∃ P, scalarFiveFrob (r P)≠r (scalarFiveFrob P) := by
  have z5 : z^5=z^2 := by rw [show 5=3+2 by decide,pow_add,hz.pow_eq_one,one_mul]
  constructor
  · rintro (_ | ⟨x,y,h⟩)
    · change scalarFiveFrob (r 0)=r (r (scalarFiveFrob 0)); simp
    · obtain ⟨h1,e1⟩ := rot x y h
      obtain ⟨_,e2⟩ := frob_some h1
      obtain ⟨h3,e3⟩ := frob_some h
      obtain ⟨h4,e4⟩ := rot _ _ h3
      obtain ⟨_,e5⟩ := rot _ _ h4
      rw [e1,e2,e3,e4,e5,Point.some.injEq]; simp [mul_pow,z5,pow_two,mul_assoc]
  · have ht : (W (K := K)).toAffine.Nonsingular (-1) 0 := by
      apply equation_iff_nonsingular.mp; rw [model_eq,equation_iff]; norm_num
    refine ⟨.some _ _ ht,?_⟩
    obtain ⟨ha,ra⟩ := rot _ _ ht
    obtain ⟨_,fa⟩ := frob_some ha
    obtain ⟨hb,fb⟩ := frob_some ht
    obtain ⟨_,rb⟩ := rot _ _ hb
    rw [ra,fa,fb,rb]; intro he
    have eq := (Point.some.inj he).1
    have q : z^2=z := by rw [mul_pow,z5] at eq; norm_num at eq; exact eq
    exact hz.ne_one (by decide) ((mul_eq_left₀ (hz.ne_zero (by decide))).mp
      (by simpa [pow_two] using q))

/-- **Scalar square Frobenius and noncommuting cubic multiplication on $y^2=x^3+1$ over
$\mathbb F_5$.**
On $E:y^2=x^3+1$ over $\mathbb F_5$, the $25$-power Frobenius equals $[-5]$.
Its fixed points are exactly the six-torsion. In contrast, with $\pi$ the fifth-power map and $r$
the automorphism $(x,y)\mapsto(\zeta x,y)$, $\zeta$ a primitive cube root of unity,
$\pi\circ r=r\circ r\circ\pi$, and $\pi$ and $r$ do not commute.

Source: Andrew Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2017, Lecture 7, Remark 7.7,
p. 3, <https://math.mit.edu/classes/18.783/2017/LectureNotes7.pdf#page=3>; Lecture 14,
Theorems 14.12 and 14.16. These give the model and scalar phenomenon; the sign and
noncommutation calculation are derived here; the division polynomials and torsion structure are
taken as known. -/
public theorem five_squared_scalar_frobenius [IsAlgClosed K] :
    (∀ P : (scalarFiveModel.baseChange K).toAffine.Point,
      scalarFiveFrob (scalarFiveFrob P)=(-5:ℤ) • P) ∧
    (∀ P : (scalarFiveModel.baseChange K).toAffine.Point,
      scalarFiveFrob (scalarFiveFrob P)=P ↔ (6:ℤ) • P=0) ∧
    Nat.card {P : (scalarFiveModel.baseChange K).toAffine.Point //
      scalarFiveFrob (scalarFiveFrob P)=P}=36 ∧
    ∃ z : K, IsPrimitiveRoot z 3 ∧ ∃ r : (scalarFiveModel.baseChange K).toAffine.Point ≃+
        (scalarFiveModel.baseChange K).toAffine.Point,
      (∀ (x y : K) (h : (scalarFiveModel.baseChange K).toAffine.Nonsingular x y),
        ∃ h', r (.some x y h) = .some (z * x) y h') ∧
      (∀ P, scalarFiveFrob (r P)=r (r (scalarFiveFrob P))) ∧
      ∃ P, scalarFiveFrob (r P)≠r (scalarFiveFrob P) := by
  have f (P : G (K := K)) : scalarFiveFrob (scalarFiveFrob P)=(-5:ℤ) • P := by
    simpa using congrArg Neg.neg (scalar P).symm
  have fixed (P : G (K := K)) : scalarFiveFrob (scalarFiveFrob P)=P ↔ (6:ℤ) • P=0 := by
    rw [f,neg_smul,show (6:ℤ)=5+1 by decide,add_smul,one_smul]
    constructor
    · intro h; exact (congrArg ((5:ℤ) • P + ·) h.symm).trans (add_neg_cancel _)
    · intro h; calc
        -((5:ℤ) • P) = -((5:ℤ) • P)+((5:ℤ) • P+P) := by rw [h,add_zero]
        _ = P := neg_add_cancel_left _ _
  refine ⟨f,fixed,?_,?_⟩
  · let e := Equiv.subtypeEquivRight (fun P : G (K := K) ↦ (fixed P).trans
          (Submodule.mem_torsionBy_iff (R := ℤ) 6 P).symm)
    rw [Nat.card_congr e]
    exact scalarFiveModel.card_torsion_of_isAlgClosed (K := K) (n := 6)
      (by reduce_mod_char!; exact one_ne_zero)
  · have hThree : NeZero (3:K) := ⟨fun h ↦ (by decide : ¬5∣3) ((CharP.cast_eq_zero_iff K 5 3).mp h)⟩
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
    obtain ⟨r,hr⟩ := rotation z hz
    exact ⟨z,hz,r,hr,not_comm z hz r hr⟩

private lemma in_base {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L]
    (a : L) (h : a ^ (Fintype.card k) = a) : ∃ r : k, algebraMap k L r=a := by
  classical
  let f : k[X] := X^(Fintype.card k)-X
  have nd : f.natDegree=Fintype.card k := natDegree_X_pow_sub_X Fintype.one_lt_card
  have rr : f.roots=Finset.univ.val := FiniteField.roots_X_pow_card_sub_X k
  have spl : f.Splits := splits_iff_card_roots.mpr (by rw [rr,nd]; simp)
  have nz := (Polynomial.map_ne_zero_iff (algebraMap k L).injective).mpr
    (X_pow_sub_X_ne_zero Fintype.one_lt_card : f≠0)
  have ha : a∈(f.map (algebraMap k L)).roots := by
    rw [mem_roots nz,IsRoot.def]; simp [h]
  rw [spl.roots_map] at ha
  obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp ha
  exact ⟨r,hr⟩

/-- **The curve $y^2=x^3+1$ over $\mathbb F_5$ has 36 points over the field with 25 elements.**
Use the scalar square Frobenius on the geometric points and descend both affine coordinates.

Source: Andrew Sutherland, MIT 18.783, Spring 2017, Lecture 7, Remark 7.7, p. 3,
<https://math.mit.edu/classes/18.783/2017/LectureNotes7.pdf#page=3>. The count for this
particular model is derived from the geometric fixed-point calculation. -/
public theorem scalar_five_card_twenty_five (k : Type*) [Field k] [Fintype k]
    [Algebra (ZMod 5) k] (hcard : Fintype.card k = 25) :
    Nat.card (scalarFiveModel.baseChange k).toAffine.Point=36 := by
  classical
  let L := AlgebraicClosure k
  have hchar : CharP k 5 := charP_of_injective_algebraMap' (ZMod 5) 5
  have hcL : CharP L 5 := charP_of_injective_algebraMap' k 5
  let i : k →ₐ[ZMod 5] L := IsScalarTower.toAlgHom (ZMod 5) k L
  let E := (scalarFiveModel.baseChange k).toAffine.Point
  let lift : E →+ G (K := L) := Point.map (W' := scalarFiveModel) i
  let S := {P : G (K := L) // scalarFiveFrob (scalarFiveFrob P)=P}
  have fixedLift (p : E) : scalarFiveFrob (scalarFiveFrob (lift p))=lift p := by
    cases p with
    | zero => change scalarFiveFrob (scalarFiveFrob (lift 0))=lift 0; simp
    | some x y h =>
      change scalarFiveFrob (scalarFiveFrob (Point.map i (.some x y h)))=Point.map i (.some x y h)
      rw [Point.map_some]
      obtain ⟨h',e⟩ := frob_some
        ((Affine.baseChange_nonsingular scalarFiveModel i.injective x y).mpr h)
      obtain ⟨_,ee⟩ := frob_some h'
      rw [e,ee,Point.some.injEq]; constructor <;>
        simp only [← pow_mul,← map_pow,show 5*5=Fintype.card k from hcard.symm,FiniteField.pow_card]
  let inc (p : E) : S := ⟨lift p,fixedLift p⟩
  have hi : Function.Injective inc := fun _ _ h ↦ Point.map_injective i (congrArg Subtype.val h)
  have hs : Function.Surjective inc := by
    rintro ⟨p,h⟩; cases p with
    | zero => exact ⟨0,Subtype.ext (map_zero lift)⟩
    | some x y hn =>
      obtain ⟨h',e⟩ := frob_some hn
      obtain ⟨_,ee⟩ := frob_some h'
      rw [e,ee,Point.some.injEq] at h
      obtain ⟨x₀,hx⟩ := in_base (k := k) x (by rw [hcard]; exact (pow_mul x 5 5).trans h.1)
      obtain ⟨y₀,hy⟩ := in_base (k := k) y (by rw [hcard]; exact (pow_mul y 5 5).trans h.2)
      subst x y
      let hn₀ := (Affine.baseChange_nonsingular scalarFiveModel i.injective x₀ y₀).mp hn
      exact ⟨.some x₀ y₀ hn₀,Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective inc ⟨hi,hs⟩)).trans
    (five_squared_scalar_frobenius (K := L)).2.2.1

end
end MetaMathlibExt
