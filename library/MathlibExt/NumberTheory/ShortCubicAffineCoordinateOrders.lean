/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.CoordinateRingDVR
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic

/-!
# Orders of the two coordinate functions at finite points

Subtract the curve equation at the marked point from the equation in the coordinate ring.
At nonzero ordinate the sum of the two ordinates is a unit. At zero ordinate the other
factor, which reduces to the derivative of the cubic, is a unit instead.
-/

namespace MathlibExt.NumberTheory
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open IsDiscreteValuationRing IsLocalRing
noncomputable section

/-- **Coordinate orders and uniformizer at a prime.** For a prime ideal $I$ of a domain $R$,
elements $x, y, t$ of $R$ and natural numbers $i, j$: the localization of $R$ at $I$ is a discrete
valuation ring, the images of $x$ and $y$ in it have normalized orders (additive valuations) $i$
and $j$, and the image of $t$ generates its maximal ideal. -/
@[expose] public def HasAffineCoordinateOrders {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) [I.IsPrime] (x y t : R) (i j : ℕ) : Prop :=
  let L := Localization.AtPrime I
  let ι := algebraMap R L
  ∃ hd : IsDiscreteValuationRing L,
    @addVal L _ _ hd (ι x) = i ∧ @addVal L _ _ hd (ι y) = j ∧
      maximalIdeal L = Ideal.span {ι t}

/-- **The affine orders of x and y on a smooth short cubic distinguish the branch points.**
Let $K$ be an algebraically closed field with $2 \ne 0$, let $E : y^2 = x^3 + a_4x + a_6$ be a
smooth (nonzero discriminant) short Weierstrass curve over $K$, and let $(a,b)$ be an affine
point of $E$. Then the ideal $(x-a, y-b)$ of the coordinate ring is prime, and at it (in the
sense of `HasAffineCoordinateOrders`):
* the order of $x$ is $0$ if $a \ne 0$, $1$ if $a = 0$ and $b \ne 0$, and $2$ if $a = b = 0$;
* the order of $y$ is $1$ if $b = 0$ and $0$ if $b \ne 0$;
* $y$ generates the maximal ideal if $b = 0$, and $x - a$ does if $b \ne 0$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 24,
Examples 24.8 and 24.12, pp. 3 and 5, <https://math.mit.edu/classes/18.783/2019/LectureNotes24.pdf>.
Only the affine rows of the tables are asserted; not the pole orders at infinity. -/
public theorem short_cubic_affine_coordinate_orders {K : Type*} [Field K] [IsAlgClosed K]
    [NeZero (2 : K)] [DecidableEq K] (W : Affine K) [W.IsElliptic] [W.IsShortNF]
    (a b : K) (point : W.Equation a b) :
    let I := XYIdeal W a (C b)
    ∃ prime : I.IsPrime, @HasAffineCoordinateOrders W.CoordinateRing _ _ I prime
      (XClass W 0) (YClass W 0) (if b=0 then YClass W 0 else XClass W a)
      (if a=0 then if b=0 then 2 else 1 else 0) (if b=0 then 1 else 0) := by
  classical
  intro I
  let maxI : I.IsMaximal := XYIdeal_isMaximal point
  let prime : I.IsPrime := maxI.isPrime
  refine ⟨prime,?_⟩; unfold HasAffineCoordinateOrders; intro L ι
  let X := XClass W 0; let Y := YClass W 0
  let T := algebraMap K W.CoordinateRing
  let ev : W.CoordinateRing →+* K := AdjoinRoot.evalEval point
  have Xev (k : K) : ev (XClass W k)=a-k := by
    change AdjoinRoot.evalEval point (AdjoinRoot.mk _ _) = _
    rw [AdjoinRoot.evalEval_mk point]; simp [Polynomial.evalEval]
  have Yev (k : K) : ev (YClass W (C k))=b-k := by
    change AdjoinRoot.evalEval point (AdjoinRoot.mk _ _) = _
    rw [AdjoinRoot.evalEval_mk point]; simp [Polynomial.evalEval]
  have tev (k : K) : ev (T k)=k := by
    change AdjoinRoot.evalEval point (AdjoinRoot.mk _ (C (C k)))=_
    rw [AdjoinRoot.evalEval_mk point]; simp [Polynomial.evalEval]
  have unit (z : W.CoordinateRing) (hz : ev z ≠ 0) : IsUnit (ι z) := by
    apply IsLocalization.map_units L (⟨z,?_⟩ : I.primeCompl)
    intro mem; apply hz; change z ∈ RingHom.ker ev
    apply (show I ≤ RingHom.ker ev from Ideal.span_le.mpr (by
      rintro _ (rfl|rfl) <;> simp [RingHom.mem_ker,Xev,Yev])) mem
  have nz : I ≠ ⊥ := fun h ↦ XClass_ne_zero (W' := W) a (by
    have mem : XClass W a ∈ I := Ideal.subset_span (Set.mem_insert ..); simpa [h] using mem)
  let hd := isDiscreteValuationRing_localization (W := W) nz
  refine ⟨hd,?_⟩
  have dx : XClass W a=X-T a := by simp [X,T,XClass,CoordinateRing.mk,map_sub]; rfl
  have dy : YClass W (C b)=Y-T b := by simp [Y,T,YClass,CoordinateRing.mk,map_sub]; rfl
  have maxEq : maximalIdeal L = Ideal.span {ι (XClass W a),ι (YClass W (C b))} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; change Ideal.map ι (Ideal.span _) = _
    rw [Ideal.map_span,Set.image_pair]
  let F := X^2+T a*X+(T a)^2+T W.a₄
  have H : (Y-T b)*(Y+T b)=(X-T a)*F := by
    have eq : b^2 = a^3+W.a₄*a+W.a₆ := by
      simpa only [IsShortNF.a₁,IsShortNF.a₂,IsShortNF.a₃,zero_mul,add_zero,zero_add,sub_eq_zero]
        using (equation_iff' ..).mp point
    have h0 : (T b)^2=(T a)^3+T W.a₄*T a+T W.a₆ := by
      simpa only [map_pow,map_add,map_mul] using congrArg T eq
    have hXY : Y^2=X^3+T W.a₄*X+T W.a₆ := by
      let mk' := AdjoinRoot.mk W.polynomial
      have pol : (Polynomial.X : K[X][X])^2-C (Polynomial.X^3+C W.a₄*Polynomial.X+C W.a₆)
          = W.polynomial := by simp [Affine.polynomial]
      have hW : mk' ((Polynomial.X : K[X][X])^2-C (Polynomial.X^3+C W.a₄*Polynomial.X+C W.a₆))=0 :=
        (congrArg mk' pol).trans AdjoinRoot.mk_self
      simp only [map_sub,map_pow,map_mul,map_add,sub_eq_zero] at hW
      have constants (k : K) : T k = mk' (C (C k)) := rfl
      simpa only [Y,X,XClass,YClass,map_zero,sub_zero,constants,CoordinateRing.mk,mk'] using hW
    dsimp [F]; linear_combination hXY - h0
  have rel := congrArg ι H; simp only [map_mul] at rel
  have xx : ev X=a := by simpa [X] using Xev 0
  have yy : ev Y=b := by simpa [Y] using Yev 0
  by_cases hb : b=0
  · have hb' : T b=0 := by simp [hb]
    have der : 3*a^2+W.a₄ ≠ 0 := by
      have ns := (nonsingular_iff' ..).mp (W.equation_iff_nonsingular.mp point)
      simp [hb] at ns; grind
    have hu : IsUnit (ι F) := unit _ (by
      have e : ev F = 3*a^2+W.a₄ := by
        dsimp only [F]; rw [map_add,map_add,map_add,map_pow,map_mul,map_pow,xx,tev,tev]; ring
      exact e ▸ der)
    simp only [hb',sub_zero,add_zero] at rel
    have divides : ι Y ∣ ι (XClass W a) := hu.dvd_mul_right.mp (dx ▸ rel ▸ dvd_mul_right _ _)
    have hY : maximalIdeal L=Ideal.span {ι Y} := by
      rw [maxEq,dy,hb',sub_zero]
      exact Submodule.span_insert_eq_span (Ideal.mem_span_singleton.mpr divides)
    have oy := addVal_uniformizer ((irreducible_iff_uniformizer _).mpr hY)
    simp only [hb,ite_true]; refine ⟨?_,oy,hY⟩
    split_ifs with ha
    · have hxa : T a=0 := by simp [ha]
      simp only [hxa,sub_zero] at rel
      have e := congrArg (addVal L) rel
      change addVal L (ι X) = 2
      simpa [addVal_mul,oy,addVal_eq_zero_iff.mpr hu,one_add_one_eq_two] using e.symm
    · exact addVal_eq_zero_iff.mpr (unit X (xx ▸ ha))
  · have hu := unit (Y+T b) (by rw [map_add,yy,tev,← two_mul]; exact mul_ne_zero (NeZero.ne _) hb)
    have dv : ι (XClass W a) ∣ ι (YClass W (C b)) := by
      rw [dx,dy]; apply hu.dvd_mul_right.mp; rw [rel]; exact dvd_mul_right _ _
    have hX : maximalIdeal L=Ideal.span {ι (XClass W a)} := by
      rw [maxEq,Set.pair_comm]
      exact Submodule.span_insert_eq_span (Ideal.mem_span_singleton.mpr dv)
    simp only [hb,ite_false]; refine ⟨?_,addVal_eq_zero_iff.mpr (unit Y (yy ▸ hb)),hX⟩
    split_ifs with ha
    · have hx := addVal_uniformizer ((irreducible_iff_uniformizer _).mpr hX)
      change addVal L (ι (XClass W 0)) = 1
      simpa only [ha] using hx
    · exact addVal_eq_zero_iff.mpr (unit X (xx ▸ ha))

end
end MathlibExt.NumberTheory
