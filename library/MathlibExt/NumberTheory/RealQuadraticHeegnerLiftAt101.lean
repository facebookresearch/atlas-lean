/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StarkOneOhOne
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev K := QuadraticAlgebra ℚ (101) 0
public local instance noRoot : Fact (∀ t : ℚ,t^2≠(101:ℚ)+0*t) := ⟨by
  intro t; rw [zero_mul,add_zero]; intro e; have h : IsSquare (101:ℚ) := ⟨t,by rw [←e,sq]⟩
  rw [show (101:ℚ)=((101:ℤ):ℚ) by norm_num,Rat.isSquare_intCast_iff] at h
  exact (by decide +kernel : ¬IsSquare (101:ℤ)) h⟩
/-- The Weierstrass model over an arbitrary coefficient ring. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,-1,1,-10,-20⟩
public abbrev E := (W K).toAffine
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private def point (x y : K)
    (h : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : E.Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff x y).mpr h))
/-- One plus the number of affine solutions modulo `p`. For a prime `p` this is the number of points
of the projective curve, with the identity at infinity counted once. -/
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod p =>
  z.2^2+(W (ZMod p)).a₁*z.1*z.2+(W (ZMod p)).a₃*z.2=z.1^3+(W (ZMod p)).a₂*z.1^2+(W
    (ZMod p)).a₄*z.1+(W (ZMod p)).a₆)).card
/-- Good reduction on torsion at split odd primes in the quadratic field. -/
public def GoodReduction := ∀ (p : ℕ) [NeZero p], p.Prime → 2 < p → (W (ZMod p)).Δ ≠ 0 →
  (∃ z : ZMod p, z ^ 2 = (101 : ZMod p)
    ∧ z ≠ 0) → ∀ v : E.Point, IsOfFinAddOrder v → addOrderOf v ∣ count p
/-- For a positive nonsquare quadratic discriminant `D`, the reduced complete quotients
(b+√D)/(2a), each determined by its pair (a,b). -/
public def states (D : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range (D.sqrt+1)).product (Finset.range (D.sqrt+1))).filter fun z =>
    let a := z.1; let b := z.2
    0<a ∧ 0<b ∧ b*b<D ∧ 2*a≤D.sqrt+b ∧ D<(2*a+b)^2 ∧
      (4*a) ∣ D-b*b ∧ Nat.gcd a (Nat.gcd b ((D-b*b)/(4*a)))=1
/-- For a positive nonsquare quadratic discriminant `D`, on the reduced states: taking the
reciprocal after subtracting the integer part. -/
public def step (D : ℕ) (z : ℕ × ℕ) : ℕ×ℕ :=
  let b := 2*z.1*((D.sqrt+z.2)/(2*z.1))-z.2
  ((D-b^2)/(4*z.1),b)
private def key (D : ℕ) (z : ℕ × ℕ) := z.1 * (D.sqrt + 1) + z.2
/-- For a positive nonsquare quadratic discriminant `D`, the least representatives of the reduction
cycles on the reduced states; the search horizon is the state count. -/
public def reps (D : ℕ) := (states D).filter fun z =>
  ∀ i∈Finset.range (states D).card,key D z≤key D ((step D)^[i] z)
private def cycle (D : ℕ) (l : List (ℕ × ℕ)) := l.map (step D) = l.rotate 1 ∧ l.Nodup
private def orbs101 : List (List (ℕ×ℕ)) :=
  [[(1,9), (5,9), (5,1)]]
private lemma class101 : (states 101)=(orbs101.flatten).toFinset ∧
    (∀ l∈orbs101,l.map (step 101)=l.rotate 1) ∧ orbs101.flatten.Nodup ∧
    (reps 101).card=1 := by decide +kernel
/-- The chosen algebraic lift of the reported abscissa. -/
public def P : E.Point :=
    point ⟨(1081624136644692539667084685116849/246846541822770321447579971520100),0⟩ ⟨(-1/2),
      (450348132717625197271325875616860240657045635493 /
        3878292595549843673832197996141240094552431551000)⟩ (by decide +kernel)
/-- The conjugate lift. -/
public def barP : E.Point :=
    point ⟨(1081624136644692539667084685116849/246846541822770321447579971520100),0⟩ ⟨(-1/2),
      (-450348132717625197271325875616860240657045635493 /
        3878292595549843673832197996141240094552431551000)⟩ (by decide +kernel)
private lemma infiniteOrder (H : GoodReduction) : ¬IsOfFinAddOrder P := by
  intro hv
  have k := H 5 (by decide) (by decide) (by decide +kernel) ⟨1,by decide +kernel,
    by decide +kernel⟩ _ hv
  exact (by decide +kernel : 5 • P≠0) (addOrderOf_dvd_iff_nsmul_eq_zero.mp k)
/-- Two rational reconstructions with the same residue modulo `M` coincide if the denominators
are nonzero, the absolute numerators and denominators are bounded by `B`, and `2B² < M`. -/
private lemma reconstruct (M B : ℕ) (bound : 2 * B ^ 2 < M) (a c : ℤ) (b d : ℕ) (bn : b ≠ 0)
    (dn : d ≠ 0)
    (ha : a.natAbs ≤ B) (hc : c.natAbs ≤ B) (hb : b ≤ B) (hd : d ≤ B)
    (cong : (a : ZMod M) * d = (c : ZMod M) * b) : (a:ℚ) / b = (c:ℚ) / d := by
  have dvd : (M:ℤ) ∣ a*(d:ℤ)-c*b := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp
    (by push_cast; exact cong.symm)
  have le : (a*(d:ℤ)-c*b).natAbs≤a.natAbs*d+c.natAbs*b := by
    simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using
      (Int.natAbs_add_le (a*(d:ℤ)) (-(c*(b:ℤ))))
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (show (a*(d:ℤ)-c*b).natAbs<(M:ℤ).natAbs by
    change _<M; calc
      _ ≤ a.natAbs*d+c.natAbs*b := le
      _ ≤ B*B+B*B := Nat.add_le_add (Nat.mul_le_mul ha hd) (Nat.mul_le_mul hc hb)
      _ < M := by nlinarith)
  apply (div_eq_div_iff (by exact_mod_cast bn) (by exact_mod_cast dn)).mpr
  exact_mod_cast sub_eq_zero.mp eq
public abbrev M := 11^100
/-- The rational value and residue for bounded reconstruction. -/
public def val34 : ℚ := 1081624136644692539667084685116849/246846541822770321447579971520100
public def rem34 : ℕ :=
    583746317230061216315886136468232240701573432686974474692 * 10^47 +
      58417121576976026215814798368433233779413593884
private lemma rec34 (a : ℤ) (b : ℕ) (hb : b ≠ 0) (u : a.natAbs ≤ 10 ^ 34) (v : b ≤ 10 ^ 34)
    (w : (a : ZMod M) = (rem34 : ZMod M) * b) : (a:ℚ) / b = val34 := by
  apply reconstruct M (10^34) (by decide +kernel) a 1081624136644692539667084685116849 b
    246846541822770321447579971520100 hb (by decide +kernel) u (by decide +kernel) v
      (by decide +kernel)
  have h : ((1081624136644692539667084685116849:ℤ):ZMod M)=(rem34:ZMod
    M)*(246846541822770321447579971520100:ℕ) := by decide +kernel
  rw [w,h]; ring
/-- The rational value and residue for bounded reconstruction. -/
public def val50 : ℚ :=
    450348132717625197271325875616860240657045635493 /
        1939146297774921836916098998070620047276215775500
public def rem50 : ℕ :=
    1143073016723717801566398803034471427684411750576107099705 * 10^47 +
      20284451620198065520884328930843614385623377365
private lemma rec50 (a : ℤ) (b : ℕ) (hb : b ≠ 0) (u : a.natAbs ≤ 10 ^ 50) (v : b ≤ 10 ^ 50)
    (w : (a : ZMod M) = (rem50 : ZMod M) * b) : (a:ℚ) / b = val50 := by
  apply reconstruct M (10^50) (by decide +kernel) a
    450348132717625197271325875616860240657045635493 b
      1939146297774921836916098998070620047276215775500 hb (by decide +kernel) u
        (by decide +kernel) v (by decide +kernel)
  have h : ((450348132717625197271325875616860240657045635493:ℤ):ZMod M)=(rem50:ZMod
    M)*(1939146297774921836916098998070620047276215775500:ℕ) := by decide +kernel
  rw [w,h]; ring
end
end StarkOneOhOne
open StarkOneOhOne WeierstrassCurve.Affine
attribute [local instance] StarkOneOhOne.noRoot

/-- **A real quadratic Stark–Heegner candidate of discriminant 101 at level eleven.**
On E: y²+y=x³−x²−10x−20 put s²=101. The candidate has abscissa x=N/d with
N=1081624136644692539667084685116849 and d=246846541822770321447579971520100.
Its ordinates satisfy 2y+1=±sA/C, where A=450348132717625197271325875616860240657045635493
and C=1939146297774921836916098998070620047276215775500. The two lifts are conjugate inverses.
The point count at 5 is five and 5P is nonzero. Under `GoodReduction`, the order of P if
torsion would divide five, contradicting this nonzero multiple. Thus the non-torsion conclusion
is conditional on `GoodReduction`. The exponential naive height of the abscissa is N, not the
canonical height of the point.

The prime 11 is inert. For the residues of N/d and A/C modulo 11¹⁰⁰, rational reconstruction is
unique with numerator and denominator at most 10³⁴ and 10⁵⁰ in absolute value, respectively.
The computation checks that the three reduced complete quotients (b+√101)/(2a), each determined
by its pair (a,b), form one cycle, and that the unit 10+s has norm −1. Two further implications
are background: quadratic ideal reduction gives class number one from the single cycle, and the
negative-norm unit makes the narrow class number equal to it. These checks do not identify a
local period.

Source: H. Darmon, *Heegner points, Stark-Heegner points, and values of L-series*,
[§4.2, p. 24](https://www.math.mcgill.ca/darmon/pub/Articles/Research/45.ICM-lecture/paper.pdf#page=24), reports the abscissa from an 11-adic calculation to 100 digits. -/
public theorem a_real_quadratic_stark_heegner_candidate_of_discriminant_101_at_level_eleven :
    (∀ y : K,E.Equation (algebraMap ℚ K val34) y ↔ 2*y+1=⟨0,val50⟩ ∨ 2*y+1= -⟨0,val50⟩) ∧
    P+barP=0 ∧ 5 • P≠0 ∧ count 5=5 ∧ (GoodReduction → ¬IsOfFinAddOrder P) ∧
    max val34.num.natAbs val34.den=1081624136644692539667084685116849 ∧
    (∀ a : ℤ,∀ b : ℕ,b≠0 → a.natAbs≤10^34 → b≤10^34 → (a:ZMod M)=(rem34:ZMod M)*b → (a:ℚ)/b=val34) ∧
    (∀ a : ℤ,∀ b : ℕ,b≠0 → a.natAbs≤10^50 → b≤10^50 → (a:ZMod M)=(rem50:ZMod M)*b → (a:ℚ)/b=val50) ∧
    (¬∃ z : ZMod 11,z^2=101) ∧ (reps 101).card=1 ∧ ((⟨10,1⟩:K).norm= -1) := by
  refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,infiniteOrder,
    by decide +kernel,rec34,rec50,by decide +kernel,class101.2.2.2,by decide +kernel⟩
  intro y; let u : K := algebraMap ℚ K val34; let k : K := ⟨0,val50⟩
  have eq : k^2=1+4*(u^3-u^2-10*u-20) := by decide +kernel
  rw [←sq_eq_sq_iff_eq_or_eq_neg,equation_iff]
  change y^2+0*u*y+1*y=u^3+(-1)*u^2+(-10)*u+(-20) ↔ (2*y+1)^2=k^2
  rw [eq]; constructor <;> intro h
  · linear_combination 4*h
  · linear_combination h/4
end MetaMathlibExt
