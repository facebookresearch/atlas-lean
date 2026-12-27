/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.List.GetD
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FriendlyPowerSums
open Polynomial
/-- Indices $0,\dots,19$, standing for the exponents $k=1,\dots,20$. -/
public abbrev I := Fin 20
/-- The exponent $k=i+1$ of index `i`. -/
public def exponent (i : I) := i.val+1
/-- Table of values for $k=1,\dots,20$; the main theorem shows that `C m * F i` has integer
coefficients exactly when `denominator i` divides `m`. -/
public def denominator : I → ℕ := ![2,6,4,30,12,42,24,90,20,66,24,2730,420,90,48,510,180,3990,
    840,6930]
/-- Table of values for $k=1,\dots,20$; the main theorem shows that each is the product of the
distinct primes of `denominator i`. -/
public def dilation : I → ℕ := ![2,6,2,30,6,42,6,30,10,66,6,2730,210,30,6,510,30,3990,210,2310]
private def coeffs1 : List ℚ := [0,1/2,1/2]
private def coeffs2 : List ℚ := [0,1/6,1/2,1/3]
private def coeffs3 : List ℚ := [0,0,1/4,1/2,1/4]
private def coeffs4 : List ℚ := [0,-1/30,0,1/3,1/2,1/5]
private def coeffs5 : List ℚ := [0,0,-1/12,0,5/12,1/2,1/6]
private def coeffs6 : List ℚ := [0,1/42,0,-1/6,0,1/2,1/2,1/7]
private def coeffs7 : List ℚ := [0,0,1/12,0,-7/24,0,7/12,1/2,1/8]
private def coeffs8 : List ℚ := [0,-1/30,0,2/9,0,-7/15,0,2/3,1/2,1/9]
private def coeffs9 : List ℚ := [0,0,-3/20,0,1/2,0,-7/10,0,3/4,1/2,1/10]
private def coeffs10 : List ℚ := [0,5/66,0,-1/2,0,1,0,-1,0,5/6,1/2,1/11]
private def coeffs11 : List ℚ := [0,0,5/12,0,-11/8,0,11/6,0,-11/8,0,11/12,1/2,1/12]
private def coeffs12 : List ℚ := [0,-691/2730,0,5/3,0,-33/10,0,22/7,0,-11/6,0,1,1/2,1/13]
private def coeffs13 : List ℚ := [0,0,-691/420,0,65/12,0,-143/20,0,143/28,0,-143/60,0,13/12,
    1/2,1/14]
private def coeffs14 : List ℚ := [0,7/6,0,-691/90,0,91/6,0,-143/10,0,143/18,0,-91/30,0,7/6,1/2,1/15]
private def coeffs15 : List ℚ := [0,0,35/4,0,-691/24,0,455/12,0,-429/16,0,143/12,0,-91/24,0,
    5/4,1/2,1/16]
private def coeffs16 : List ℚ := [0,-3617/510,0,140/3,0,-1382/15,0,260/3,0,-143/3,0,52/3,0,
    -14/3,0,4/3,1/2,1/17]
private def coeffs17 : List ℚ := [0,0,-3617/60,0,595/3,0,-11747/45,0,1105/6,0,-2431/30,0,
    221/9,0,-17/3,0,17/12,1/2,1/18]
private def coeffs18 : List ℚ := [0,43867/798,0,-3617/10,0,714,0,-23494/35,0,1105/3,0,-663/5,
    0,34,0,-34/5,0,3/2,1/2,1/19]
private def coeffs19 : List ℚ := [0,0,43867/84,0,-68723/40,0,2261,0,-223193/140,0,4199/6,0,
    -4199/20,0,323/7,0,-323/40,0,19/12,1/2,1/20]
private def coeffs20 : List ℚ := [0,-174611/330,0,219335/63,0,-68723/10,0,6460,0,-223193/63,0,
    41990/33,0,-323,0,1292/21,0,-19/2,0,5/3,1/2,1/21]
private def coeffs (i : I) := (#[coeffs1,coeffs2,coeffs3,coeffs4,coeffs5,coeffs6,coeffs7,
    coeffs8,coeffs9,coeffs10,
    coeffs11,coeffs12,coeffs13,coeffs14,coeffs15,coeffs16,coeffs17,coeffs18,coeffs19,
    coeffs20]:Array (List ℚ))[i.val]!
private noncomputable def pol : List ℚ → ℚ[X]
  | [] => 0
  | a::l => C a+X*pol l
/-- The power-sum polynomial $F_k$ with $k=$ `exponent i`, given by a table of its rational
coefficients. -/
public noncomputable def F (i : I) := pol (coeffs i)
private def add : List ℚ → List ℚ → List ℚ
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::v => (a+b)::add l v
private lemma pAdd (l v : List ℚ) : pol (add l v)=pol l+pol v := by
  induction l generalizing v with
  | nil => simp [pol,add]
  | cons a l ih => cases v <;> simp [pol,add,ih]; ring
private def shift : List ℚ → List ℚ
  | [] => []
  | a::l => add (a::shift l) (shift l)
private lemma pShift (l : List ℚ) : pol (shift l)=(pol l).comp (X+1) := by
  induction l with
  | nil => simp [pol,shift]
  | cons a l ih => rw [shift,pAdd,pol,pol,ih]; simp; ring
private def powers : ℕ → List ℚ
  | 0 => [1]
  | n+1 => add (0::powers n) (powers n)
private lemma pPow (n : ℕ) : pol (powers n)=(X+1)^n := by
  induction n with
  | zero => simp [powers,pol]
  | succ n ih => rw [powers,pAdd,pol,ih,pow_succ]; simp; ring
private lemma step (i : I) : (F i).comp (X+1)-F i=(X+1)^(exponent i) := by
  have q:shift (coeffs i)=add (coeffs i) (powers (exponent i)) :=
    (by decide +kernel : ∀ i:I,shift (coeffs i)=add (coeffs i) (powers (exponent i))) i
  have e:=congrArg pol q; rw [pShift,pAdd,pPow] at e; change _-pol (coeffs i)=_
  change (pol (coeffs i)).comp (X+1)-pol (coeffs i)=_; rw [e]; ring
private lemma nth (l : List ℚ) (j : ℕ) : (pol l).coeff j=l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [pol]
  | cons a l ih => cases j <;> simp [pol,Polynomial.coeff_X_mul,Polynomial.coeff_C,ih]
private lemma zeroAt (i : I) : (F i).eval 0=0 := by
  rw [←coeff_zero_eq_eval_zero,F,nth]; exact (by decide +kernel : ∀ i:I,(coeffs i).getD 0 0=0) i
private lemma sumAt (i : I) (n : ℕ) : (F i).eval (n:ℚ)=∑ j∈Finset.range n,
    ((j:ℚ)+1)^(exponent i) := by
  induction n with
  | zero => simpa using zeroAt i
  | succ n ih =>
    have e:=congrArg (fun q:ℚ[X] => q.eval (n:ℚ)) (step i)
    simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one,eval_pow] at e
    rw [Finset.sum_range_succ,Nat.cast_succ,←ih]; linear_combination e
-- Shorthand for Mathlib's subring of rational polynomials with integer coefficients.
local notation "𝒵" => liftsRing (Int.castRingHom ℚ)
private lemma coefTest (p : ℚ[X]) : p∈𝒵 ↔ ∀ j : ℕ, (p.coeff j).den=1 := by
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
  refine forall_congr' fun j => ⟨?_, fun h => ⟨(p.coeff j).num, ?_⟩⟩
  · rintro ⟨z, hz⟩; rw [← hz]; simp
  · simpa using Rat.intCast_num_of_den_eq_one h
private lemma intC (z : ℤ) : C (z:ℚ)∈𝒵 := by
  rw [coefTest]; intro j; rw [coeff_C]; split <;> simp
private lemma intX : (X:ℚ[X])∈𝒵 := by
  rw [coefTest]; intro j; rw [coeff_X]; split <;> simp
private lemma compMem {f g : ℚ[X]} (hf : f ∈ 𝒵)
    (hg : g ∈ 𝒵) : f.comp g ∈ 𝒵 := by
  rw [← lifts_iff_liftsRing] at *
  obtain ⟨u,rfl⟩:=hf; obtain ⟨v,rfl⟩:=hg; exact ⟨u.comp v,map_comp _ _ _⟩
private lemma denTest (a : ℚ) (m : ℕ) : ((m:ℚ)*a).den=1 ↔ a.den∣m := by
  have nn : (a.den:ℚ)≠0 := by exact_mod_cast a.den_nz
  have eq : (m:ℚ)*a=((a.num*(m:ℤ):ℤ):ℚ)/(a.den:ℤ) := by
    apply (eq_div_iff (by exact_mod_cast nn)).mpr; push_cast
    rw [mul_assoc,Rat.mul_den_eq_num,mul_comm]
  rw [eq,Rat.den_div_intCast_eq_one_iff _ _ (by exact_mod_cast a.den_nz),Int.natCast_dvd,
    Int.natAbs_mul,Int.natAbs_natCast]
  exact ⟨a.reduced.symm.dvd_of_dvd_mul_left,fun t => t.trans (dvd_mul_left _ _)⟩
private lemma scaled (l : List ℚ) (a : ℚ) (j : ℕ) : ((pol l).comp (C a*X)).coeff j=a^j*l.getD
    j 0 := by
  induction l generalizing j with
  | nil => simp [pol]
  | cons b l ih =>
    cases j with
    | zero => simp [pol]
    | succ j =>
      simp only [pol,add_comp,C_comp,mul_comp,X_comp,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
        coeff_C, Nat.succ_ne_zero,ite_false,zero_add,pow_succ,List.getD_cons_succ,ih]; ring
private abbrev J := Fin 22
private def den (i : I) (j : J) := ((coeffs i).getD j.val 0).den
private lemma outside (i : I) (j : ℕ) (h : 22 ≤ j) : (coeffs i).getD j 0=0 :=
  List.getD_eq_default _ _ (le_trans ((by decide +kernel : ∀ i:I,(coeffs i).length≤22) i) h)
private lemma scalar (i : I) (m : ℕ) : C (m:ℚ)*F i∈𝒵 ↔ denominator i∣m := by
  have tab := (by decide +kernel : ∀ i:I, Finset.univ.lcm (den i)=denominator i) i
  rw [coefTest,←tab,Finset.lcm_dvd_iff]
  simp only [Finset.mem_univ,forall_const,coeff_C_mul,F,nth,denTest]
  constructor
  · exact fun h j => h j.val
  · intro h j; by_cases e:j<22
    · exact h ⟨j,e⟩
    · rw [outside _ _ (by omega)]; simp
private lemma mult (i : I) (m : ℕ) (pos : m ≠ 0) : (F i).comp (C (m:ℚ)*X)∈𝒵 ↔ dilation
    i∣m := by
  have fact := (by decide +kernel : ∀ i:I, Finset.univ.lcm (den i)=denominator i ∧
    (∏ p∈(denominator i).primeFactors,p)=dilation i ∧ ∀ j:J, den i j∣(dilation i)^j.val) i
  rw [coefTest]; simp only [F,scaled,←Nat.cast_pow,denTest]; constructor
  · intro h; have all : denominator i∣m^21 := by
      rw [←fact.1,Finset.lcm_dvd_iff]; intro j _
      exact (h j.val).trans (pow_dvd_pow m (by have := j.isLt; omega))
    rw [←fact.2.1,Nat.prod_primeFactors_dvd_iff pos]; intro p hp
    obtain ⟨pp,dp,_⟩:=Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,pp.dvd_of_dvd_pow (dp.trans all),pos⟩
  · intro h j; by_cases e:j<22
    · exact (fact.2.2 ⟨j,e⟩).trans (pow_dvd_pow_of_dvd h j)
    · rw [outside _ _ (by omega)]; simp
private noncomputable def affine (m : ℕ) (r : ℤ) : ℚ[X] := C (m:ℚ)*X+C (r:ℚ)
private lemma affMem (m : ℕ) (r : ℤ) : affine m r∈𝒵 :=
  (𝒵).add_mem ((𝒵).mul_mem (intC (m:ℤ)) intX) (intC r)
/-- The polynomial $F_k(mX+r)-F_k(r)$ with $k=$ `exponent i`. -/
public noncomputable def translated (i : I) (m : ℕ) (r : ℤ) : ℚ[X] :=
  (F i).comp (C (m:ℚ)*X+C (r:ℚ))-C ((F i).eval (r:ℚ))
private lemma translateStep (i : I) (m : ℕ) (r : ℤ) : translated i m (r+1)-translated i m
    r∈𝒵 := by
  have e:=congrArg (fun q:ℚ[X] => q.comp (affine m r)) (step i)
  have v:=congrArg (fun q:ℚ[X] => q.eval (r:ℚ)) (step i)
  simp only [sub_comp,comp_assoc,add_comp,X_comp,one_comp,pow_comp] at e
  simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one,eval_pow] at v
  have w:=congrArg (C : ℚ →+* ℚ[X]) v
  have t : affine m (r+1)=affine m r+1 := by simp [affine]; ring
  have eq : translated i m (r+1)-translated i m r=(affine m r+1)^exponent i-C
    ((r:ℚ)+1)^exponent i := by
    change ((F i).comp (affine m (r+1))-C _) - ((F i).comp (affine m r)-C _)=_
    rw [t]; push_cast; simp only [map_sub,map_pow] at w; linear_combination e-w
  rw [eq]; apply (𝒵).sub_mem ((𝒵).pow_mem ((𝒵).add_mem
    (affMem m r) (𝒵).one_mem) _)
  exact (𝒵).pow_mem (by simpa using intC (r+1)) _
private lemma translatedIff (i : I) (m : ℕ) (r : ℤ) : translated i m r∈𝒵 ↔ translated
    i m 0∈𝒵 := by
  have jump (t : ℤ) : translated i m (t+1)∈𝒵 ↔ translated i m t∈𝒵 := by
    have e:=translateStep i m t; constructor
    · intro h; have q:=(𝒵).sub_mem h e; simpa only [sub_sub_cancel] using q
    · intro h; have q:=(𝒵).add_mem e h; simpa only [sub_add_cancel] using q
  induction r using Int.induction_on with
  | zero => rfl
  | succ n ih => exact (jump n).trans ih
  | pred n ih => exact (show translated i m (-(n:ℤ)-1)∈𝒵 ↔ translated i m
      (-(n:ℤ))∈𝒵 by
      simpa only [sub_add_cancel] using (jump (-(n:ℤ)-1)).symm).trans ih
end FriendlyPowerSums
open FriendlyPowerSums Polynomial

/-- **Least integral dilations of the first twenty power sum polynomials.**
Let $F_k(X)$ sum the first $n$ positive $k$th powers at $X=n$. For $1\le k\le20$
the least positive scalar $d_k$ clearing all its coefficient denominators is, in order,
$2,6,4,30,12,42,24,90,20,66,24,2730,420,90,48,510,180,3990,840,6930$.
For every integer $r$ and positive $h$, the polynomial $F_k(hX+r)-F_k(r)$ has integral
coefficients exactly when $h$ is divisible by the product of the distinct primes of $d_k$.
The least such dilations are $2,6,2,30,6,42,6,30,10,66,6,2730,210,30,6,510,30,3990,210,2310$.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 50, Theorem 50.1 and exercise 50.6, pp. 457 and 461](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=52). -/
public theorem least_integral_dilations_of_the_first_twenty_power_sum_polynomials :
    (∀ (i : I) (n : ℕ), (F i).eval (n:ℚ)=∑ j∈Finset.range n, ((j:ℚ)+1)^exponent i) ∧
    (∀ (i : I) (m : ℕ), C (m:ℚ)*F i∈Polynomial.liftsRing (Int.castRingHom ℚ) ↔ denominator i∣m) ∧
    (∀ i : I, dilation i=∏ p∈(denominator i).primeFactors,p) ∧
    (∀ (i : I) (h : ℕ) (r : ℤ), 0<h →
      (translated i h r∈Polynomial.liftsRing (Int.castRingHom ℚ) ↔ dilation i∣h)) := by
  refine ⟨sumAt,scalar,by decide +kernel,?_⟩
  intro i h r pos; rw [translatedIff,translated]
  simp only [Int.cast_zero,map_zero,add_zero,zeroAt,sub_zero]
  exact mult i h (by omega)
end MetaMathlibExt
