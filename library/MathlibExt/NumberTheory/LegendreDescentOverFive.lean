/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.Roots
public import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LegendreFive
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev F := ZMod 5
public local instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
public abbrev Poly := F[X]
public abbrev K := RatFunc F
public abbrev V := Fin 3→ZMod 2
public abbrev Pair := V×V
/-- The squareclass representative with the prescribed constant, zero and one exponents. -/
public def mon (v : V) : Poly := C (2^(v 0).val:F)*X^(v 1).val*(X-1)^(v 2).val
public def rep (v : V) : K := algebraMap Poly K (mon v)
private lemma xnz : (X-1:Poly)≠0 := by simpa using (X_sub_C_ne_zero (1:F))
private lemma nonzero (v : V) : mon v≠0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr
    (pow_ne_zero _ (by decide))) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ xnz)
private lemma multiplicity (v : V) (a : F) : (mon v).rootMultiplicity a=
    (if a=0 then (v 1).val else 0)+(if a=1 then (v 2).val else 0) := by
  have rm (n : ℕ) (b : F) : ((X-C b:Poly)^n).rootMultiplicity a=if a=b then n else 0 := by
    by_cases e : a=b
    · subst a; have one : (1:Poly).rootMultiplicity b=0 := by simp
      simpa [one] using rootMultiplicity_mul_X_sub_C_pow (a:=b) (n:=n) (one_ne_zero (α:=Poly))
    · rw [ite_eq_right e]; apply rootMultiplicity_eq_zero; simp [IsRoot.def,sub_ne_zero.mpr e]
  rw [mon,rootMultiplicity_mul (nonzero v),rootMultiplicity_C_mul (pow_ne_zero _ (by decide))]
  simpa using congrArg₂ (·+·) (rm (v 1).val 0) (rm (v 2).val 1)
private lemma leading (v : V) : (mon v).leadingCoeff=(2:F)^(v 0).val := by
  rw [mon,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,leadingCoeff_pow]
  simp [show (X-1:Poly) = X-C (1:F) by simp,leadingCoeff_X_sub_C]
/-- Two such monomials agree modulo squares of rational functions exactly when the exponents
  agree. -/
private lemma independent (i j : V) : (∃ r : K,rep i=rep j*r^2) ↔ i=j := by
  constructor
  · rintro ⟨r,e⟩
    have rn : r≠0 := fun h => RatFunc.algebraMap_ne_zero (nonzero i) (by simpa [rep,h] using e)
    have nz := RatFunc.num_ne_zero rn; have dz := r.denom_ne_zero
    have pol : mon i*r.denom^2=mon j*r.num^2 := by
      apply RatFunc.algebraMap_injective F; rw [map_mul,map_mul,map_pow,map_pow]
      change rep i*_=rep j*_
      rw [e,(div_eq_iff (RatFunc.algebraMap_ne_zero dz)).mp r.num_div_denom,mul_pow]; ring
    have parity (a : F) := congrArg (Polynomial.rootMultiplicity a) pol
    have valEq (a : F) : (mon i).rootMultiplicity a%2=(mon j).rootMultiplicity a%2 := by
      have e := parity a
      rw [sq,sq,rootMultiplicity_mul (mul_ne_zero (nonzero i) (mul_ne_zero dz dz)),
        rootMultiplicity_mul (mul_ne_zero (nonzero j) (mul_ne_zero nz nz)),
          rootMultiplicity_mul (mul_ne_zero dz dz),rootMultiplicity_mul (mul_ne_zero nz nz)]
            at e; omega
    have k := congrArg Polynomial.leadingCoeff pol
    rw [leadingCoeff_mul,leadingCoeff_mul,leading,leading,leadingCoeff_pow,leadingCoeff_pow] at k
    have dd := Polynomial.leadingCoeff_ne_zero.mpr dz
    have nn := Polynomial.leadingCoeff_ne_zero.mpr nz
    have c0 : i 0=j 0 := (by decide +kernel : ∀ a b : ZMod 2,∀ d n : F,d≠0 → n≠0 →
      2^a.val*d^2=2^b.val*n^2 → a=b) _ _ _ _ dd nn k
    have c1 := valEq 0; have c2 := valEq 1; simp [multiplicity] at c1 c2
    funext k; fin_cases k
    · exact c0
    · apply ZMod.val_injective
      simpa [Nat.mod_eq_of_lt (i 1).val_lt,Nat.mod_eq_of_lt (j 1).val_lt] using c1
    · apply ZMod.val_injective
      simpa [Nat.mod_eq_of_lt (i 2).val_lt,Nat.mod_eq_of_lt (j 2).val_lt] using c2
  · rintro rfl; exact ⟨1,by simp⟩
/-- Unit squareclass and valuation parity at zero, one and infinity. -/
public def localAt (p : Fin 3) (v : V) : ZMod 2×ZMod 2 :=
  if p=0 then (v 0,v 1) else if p=1 then (v 0,v 2) else (v 0,v 1+v 2)
/-- Local conditions for the Legendre Kummer pair. -/
public abbrev survives (p : Pair) : Prop := localAt 0 p.2=0 ∧ localAt 1 p.1=0 ∧
    (localAt 2 p.1).1=0 ∧ (localAt 2 p.2).1=0
public def u : V := ![0,1,0]
public def w : V := ![0,0,1]
public def allowed : Finset Pair := {(0,0),(u,0),(0,w),(u,w)}
/-- Legendre equation over a ring at parameter t. -/
public abbrev W {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R :=
  WeierstrassCurve.legendreCurve t
/-- Integral equation after putting s=1/t and scaling the coordinates. -/
public def I (s : Poly) : WeierstrassCurve Poly := ⟨0,-(s+s^2),0,s^3,0⟩
private lemma delta (t : K) : (W t).Δ=16*t^2*(t-1)^2 := by dsimp [W,legendreCurve,Δ,b₂,b₄,b₆,b₈]; ring
private lemma deltaI : (I X).Δ=16*X^8*(X-1)^2 := by dsimp [I,Δ,b₂,b₄,b₆,b₈]; ring
public abbrev t := (RatFunc.X:K)
public abbrev E := (W t).toAffine
public local instance eqK : DecidableEq K := Classical.decEq _
private lemma tn : t≠0 := RatFunc.X_ne_zero
private lemma t1 : t-1≠0 := by have h := RatFunc.algebraMap_ne_zero xnz; simpa using h
private lemma sixteen : (16:K)≠0 := by
  have g := (RatFunc.C_injective (K:=F)).ne (by decide : (16:F)≠0)
  simpa [map_ofNat] using g
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by
  change (W t).Δ≠0; rw [delta]
  exact mul_ne_zero (mul_ne_zero sixteen (pow_ne_zero _ tn)) (pow_ne_zero _ t1)))
/-- The nonzero rational two-torsion points, ordered by their abscissas 0,1,t. -/
public def tors : Fin 3→E.Point := ![
  Point.some 0 0 (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simp [W,legendreCurve]))),
  Point.some 1 0 (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simp [E,W,legendreCurve]))),
  Point.some t 0 (equation_iff_nonsingular.mp ((equation_iff ..).mpr (by simp [E,W,legendreCurve]; ring)))]
private lemma groupLaw : tors 0+tors 1=tors 2 ∧ ∀ i,2 • tors i=0 := by
  constructor
  · change Point.some (W':=E) 0 0 _+Point.some 1 0 _=Point.some t 0 _
    rw [Point.add_of_X_ne (W:=E) (show (0:K)≠1 from zero_ne_one),Point.some.injEq,
      slope_of_X_ne (show (0:K)≠1 from zero_ne_one)]; dsimp [E,W,legendreCurve,addX,addY,negY,
        negAddY]; constructor <;> ring
  · intro i; rw [two_nsmul]; fin_cases i <;> apply Point.add_self_of_Y_eq <;> simp [W,legendreCurve,negY]
/-- Exceptional Kummer representatives at the three roots of the cubic. -/
public def exceptional (i : Fin 3) : K×K := ![((0-1)*(0-t),0-1),(1,(1-0)*(1-t)),(t,t-1)] i
private lemma kummer : exceptional 0=(t,-1) ∧ exceptional 1=(1,1-t) ∧ exceptional 2=(t,t-1) ∧
    rep u=t ∧ rep w=t-1 ∧ rep 0=1 ∧ (-1:K)=(2:K)^2 := by
  refine ⟨?_,?_,rfl,?_,?_,?_,?_⟩
  · dsimp [exceptional]; ring_nf
  · dsimp [exceptional]; ring_nf
  · simp [rep,mon,u,t,show (1:ZMod 2).val=1 by decide]
  · simp [rep,mon,w,t,show (1:ZMod 2).val=1 by decide]
  · simp [rep,mon]
  · have h := congrArg (RatFunc.C (K:=F)) (by decide +kernel : (-1:F)=2^2)
    simpa [map_ofNat] using h
end
end LegendreFive
open LegendreFive Polynomial
attribute [local instance] LegendreFive.prime LegendreFive.eqK

/-- **Four two-descent classes on the Legendre curve over the rational function field at five.**
Over 𝔽₅(t), E: y²=x(x−1)(x−t) has discriminant 16t²(t−1)². At s=1/t the integral model
y²=x(x−s)(x−s²) has discriminant 16s⁸(s−1)². Each component of a Kummer pair unramified
outside 0,1,∞ is represented by 2ᵃtᵇ(t−1)ᶜ for a,b,c in {0,1}. The eight classes are distinct:
orders at zero and one recover b and c modulo two; leading coefficients recover a.

The local filter requires the second component to be square at zero, the first to be square
at one, and both leading units to be squares at infinity. Since −1 is a square in 𝔽₅, the unit
and valuation parity pairs of one monomial are (a,b),(a,c),(a,b+c). The theorem checks that
exactly (1,1),(t,1),(1,t−1),(t,t−1) survive among 64 pairs. It also checks the point identities
for (0,0),(1,0),(t,0), with the first two points adding to the third. Interpreting the four
survivors as a Selmer group of order four requires standard Kummer descent and the local
two-descent description; that identification is not proved here.

Source: B. H. Gross, *Lectures on the Conjecture of Birch and Swinnerton-Dyer*,
[Lecture 2 §5 and Appendix B, pp. 17,32–34](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=34).
The squareclass and local intersection computations here specialize to five. -/
public theorem
    four_two_descent_classes_on_the_legendre_curve_over_the_rational_function_field_at_five :
    (∀ i j : V,(∃ r : K,rep i=rep j*r^2) ↔ i=j) ∧ Fintype.card Pair=64 ∧
    Finset.univ.filter survives=allowed ∧ allowed.card=4 ∧
    (W t).Δ=16*t^2*(t-1)^2 ∧ (I X).Δ=16*X^8*(X-1)^2 ∧
    tors 0+tors 1=tors 2 ∧ (∀ i,2 • tors i=0) ∧
    exceptional 0=(t,-1) ∧ exceptional 1=(1,1-t) ∧ exceptional 2=(t,t-1) ∧
    rep u=t ∧ rep w=t-1 ∧ rep 0=1 ∧ (-1:K)=(2:K)^2 :=
  ⟨independent,by decide +kernel,by decide +kernel,by decide +kernel,delta t,deltaI,
    groupLaw.1,groupLaw.2,kummer⟩
end MetaMathlibExt
