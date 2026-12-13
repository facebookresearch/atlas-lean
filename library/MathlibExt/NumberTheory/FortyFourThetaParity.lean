/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ThetaParity
open WeierstrassCurve WeierstrassCurve.Affine Finset Polynomial
/-- The quadratic forms x²+11y², 3x²+2xy+4y² and x²+xy+3y². -/
@[expose] public def form (i : Fin 3) (x y : ℤ) :=
  if i=0 then x^2+11*y^2 else if i=1 then 3*x^2+2*x*y+4*y^2 else x^2+x*y+3*y^2
/-- A symmetric integral interval containing each coordinate of a representation of n. -/
@[expose] public def box (n : ℕ) := Icc (-(2*(n:ℤ)+1)) (2*(n:ℤ)+1)
private def pos (z : ℤ × ℤ) := 0<z.1 ∨ z.1 = 0 ∧ 0<z.2
private instance dp (z : ℤ × ℤ) : Decidable (pos z) := by unfold pos; infer_instance
/-- All integral representations of n by the chosen positive form. -/
public def reps (i : Fin 3) (n : ℕ) := ((box n) ×ˢ (box n)).filter fun z => form i z.1 z.2=n
private lemma memReps (i : Fin 3) (n : ℕ) (z : ℤ × ℤ) : z ∈ reps i n ↔ form i z.1 z.2 = n := by
  obtain ⟨x,y⟩ := z; simp only [reps,mem_filter,mem_product,box,mem_Icc]
  refine and_iff_right_of_imp ?_
  intro h; have e1 : x^2≤2*(n:ℤ) := by
    fin_cases i <;> norm_num [form] at h <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y),
      sq_nonneg y,sq_nonneg x]
  have e2 : y^2≤2*(n:ℤ) := by
    fin_cases i <;> norm_num [form] at h <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y),
      sq_nonneg y,sq_nonneg x]
  exact ⟨⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩,
    ⟨by nlinarith [sq_nonneg (y+1)],by nlinarith [sq_nonneg (y-1)]⟩⟩
private def half (i : Fin 3) (n : ℕ) := ((reps i n).filter pos).card
private lemma negMem (i : Fin 3) (n : ℕ) (x : ℤ × ℤ) : -x ∈ reps i n ↔ x ∈ reps i n := by
  rw [memReps,memReps]; rcases x with ⟨x,y⟩; fin_cases i <;> simp [form]
private lemma twice (i : Fin 3) (n : ℕ) (hn : 0 < n) : (reps i n).card = 2 * half i n := by
  let s := reps i n; let a := s.filter pos; let b := s.filter (fun z => ¬pos z)
  have opposite (x : ℤ×ℤ) (hx : x∈s) : pos (-x) ↔ ¬pos x := by
    have ex := (memReps i n x).mp hx
    have nz : x.1≠0 ∨ x.2≠0 := by
      by_contra! h; rw [h.1,h.2] at ex; unfold form at ex
      split_ifs at ex <;> norm_num at ex <;> omega
    change (-x.1>0 ∨ -x.1=0 ∧ -x.2>0) ↔ ¬(x.1>0 ∨ x.1=0 ∧ x.2>0); omega
  have eq : b.card=a.card := by
    apply Finset.card_bij (fun z _ => -z)
    · intro z hz; obtain ⟨m,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(negMem ..).mpr m,(opposite z m).mpr h⟩
    · intro z _ w _ eq; exact neg_injective eq
    · intro z hz; obtain ⟨m,h⟩ := mem_filter.mp hz
      exact ⟨-z,mem_filter.mpr ⟨(negMem ..).mpr m,fun p => (opposite z m).mp p h⟩,neg_neg _⟩
  have e : a.card+b.card=s.card := Finset.card_filter_add_card_filter_not ..
  rw [eq] at e; change s.card=2*a.card; omega
/-- The integral coefficient of the weight-one theta difference divided by two. -/
public def g (n : ℕ) : ℤ := (half 0 n:ℤ) - half 1 n
/-- Coefficients of the theta series of discriminant −11. -/
public def u (n : ℕ) : ℤ := (reps 2 n).card
private lemma mass (i : Fin 3) : (reps i 0).card=1 := by fin_cases i <;> decide +kernel
private lemma doubleG (n : ℕ) : 2*g n=((reps 0 n).card:ℤ)-(reps 1 n).card := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · decide +kernel
  · rw [twice 0 n hn,twice 1 n hn]; push_cast; unfold g; ring
private def dropTerm (m : ℕ) (f : ℕ → ℤ) (n : ℕ) := f n - if m ≤ n then f (n - m) else 0
private def pref : ℕ → ℕ → ℤ
  | 0 => fun n => if n=1 then 1 else 0
  | k+1 => let d := k+1; dropTerm (11*d) (dropTerm (11*d) (dropTerm d (dropTerm d (pref k))))
/-- The n-th coefficient of q times the product of (1−qᵐ)²(1−q¹¹ᵐ)² for m≥1. -/
public def h (n : ℕ) := pref n n
/-- Coefficients of the weight-two product of the two theta forms. -/
public def conv (n : ℕ) := ∑ j∈range (n+1), g (n-j)*u j
private theorem thetaUnit (n : ℕ) : (u n:ZMod 2)=if n=0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · decide +kernel
  · rw [ite_eq_right hn.ne',u,twice _ _ hn]; push_cast; rw [show (2:ZMod 2)=0 by decide,zero_mul]
private lemma convEq (n : ℕ) : (conv n:ZMod 2)=g n := by
  simp [conv,thetaUnit,Finset.sum_ite_eq',mul_ite]
/-- The weight-two Sturm implication at level 44 for h and the product of the two theta forms. -/
public def Sturm := (∀ n : Fin 13,(h n:ZMod 2)=conv n) → ∀ n : ℕ,(h n:ZMod 2)=conv n
private lemma firstThirteen (n : Fin 13) : (h n:ZMod 2)=conv n := by
  rw [convEq]; exact (by decide +kernel : ∀ i : Fin 13,(h i:ZMod 2)=g i) n
/-- The conductor-eleven equation reduced in ZMod p, an elliptic curve over the residue field for
prime p ≠ 11. -/
@[expose] public def A (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨0,-1,1,0,0⟩
/-- The cubic detecting nonzero two-torsion at odd good primes, with z=2x. -/
@[expose] public def f {K : Type*} [CommRing K] (z : K) := z^3-2*z^2+2
private lemma parityTrace (p : ℕ) [hp : Fact p.Prime] (not2 : p ≠ 2) (not11 : p ≠ 11) :
    2∣Nat.card (A p).toAffine.Point ↔ ∃ z : ZMod p,f z=0 := by
  let el : (A p).IsElliptic := by
    apply (isElliptic_iff _).mpr; apply isUnit_iff_ne_zero.mpr
    have d : (A p).Δ= -11 := by norm_num [A,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    rw [d,neg_ne_zero]; intro e
    exact not11 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 11 p).mp e))
  have nd : (2:ZMod p)≠0 := fun e => not2 ((Nat.prime_dvd_prime_iff_eq hp.out
    Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp e))
  constructor
  · intro dv; obtain ⟨P,ho⟩ := exists_prime_addOrderOf_dvd_card' 2 dv
    obtain ⟨hz,nz⟩ := addOrderOf_eq_prime_iff.mp ho
    cases P with
    | zero => exact (nz rfl).elim
    | some x y on =>
      rw [two_nsmul,←neg_eq_iff_add_eq_zero,Point.neg_some,Point.some.injEq] at hz
      have hy : -y-1=y := by simpa [A,negY] using hz.2
      have eq : y^2+y=x^3-x^2 := by simpa [A,equation_iff,sub_eq_add_neg] using on.1
      exact ⟨2*x, by unfold f; linear_combination -8*eq+(-4*y-2)*hy⟩
  · rintro ⟨z,hz⟩; let x := z/2; let y : ZMod p := -1/2
    have on : (A p).toAffine.Nonsingular x y := by
      rw [←Affine.equation_iff_nonsingular,equation_iff]; dsimp [A,x,y]; field_simp [nd]
      unfold f at hz
      linear_combination -hz
    suffices ord : addOrderOf (Point.some x y on)=2 by exact ord ▸ addOrderOf_dvd_natCard _
    apply addOrderOf_eq_prime_iff.mpr; refine ⟨?_,fun h => Point.some_ne_zero on h⟩
    rw [two_nsmul,←neg_eq_iff_add_eq_zero,Point.neg_some,Point.some.injEq]; simp [A,negY,y]
    field_simp [nd]; ring

/-- The ordinary normalized Hecke and good-point-count identities for the level-eleven form. -/
public def Hecke := (∀ n : ℕ,n≠0 → h n=∏ p∈n.primeFactors,h (p^(n.factorization p))) ∧
  (∀ (p : ℕ) [Fact p.Prime],p≠11 → h p=(p:ℤ)+1-Nat.card (A p).toAffine.Point) ∧
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),h (p^(n+2))=h p*h (p^(n+1))-(if p=11 then 0 else (p:ℤ))*h (p^n)
/-- Admissible exponents in the parity criterion. -/
public noncomputable def allowed (p e : ℕ) := by
  classical
  exact if p = 2 then e = 0 else if p = 11 then True else
    if (∀ z : ZMod p,f z≠0) then e%3≠2 else Even e
private def paritySeq (x : ZMod 2) (e : ℕ) : ZMod 2 := if x=0 then
    (if e%2=0 then 1 else 0) else if e%3=2 then 0 else 1
private lemma modSix (x : ZMod 2) (e : ℕ) : paritySeq x e=paritySeq x (e%6) := by
  simp only [paritySeq, show e%6%3=e%3 by omega, show e%6%2=e%2 by omega]
private lemma seqRec (x : ZMod 2) (e : ℕ) : paritySeq x (e+2)=x*paritySeq x (e+1)-paritySeq x
    e := by
  let i : Fin 6 := ⟨e%6,Nat.mod_lt _ (by decide)⟩
  rw [modSix x (e+2),modSix x (e+1),modSix x e]
  have h := (by decide +kernel : ∀ (y : ZMod 2) (j : Fin 6),paritySeq y ((j.val+2)%6)=
    y*paritySeq y ((j.val+1)%6)-paritySeq y j.val) x i
  simpa only [i,Nat.mod_add_mod] using h
private lemma twoZero : (2:ZMod 2)=0 := by decide
private lemma negTwoZero : (-2:ZMod 2)=0 := by decide
private lemma chTwo (x : ZMod 2) : 1+1-x=x := (by decide +kernel : ∀ y : ZMod 2,1+1-y=y) x
private lemma seqOne (x : ZMod 2) : x=paritySeq x 1 := (by decide +kernel : ∀ y : ZMod 2,
    y=paritySeq y 1) x
private lemma hpowers (H : Hecke) (p : ℕ) [hp : Fact p.Prime] (e : ℕ) :
    (h (p^e):ZMod 2)≠0 ↔ allowed p e := by
  have h1 : h 1=1 := by decide +kernel
  have recur (n : ℕ) : (h (p^(n+2)):ZMod 2)=(h p:ZMod 2)*(h (p^(n+1)):ZMod 2)-
      ((if p=11 then 0 else (p:ℤ):ℤ):ZMod 2)*(h (p^n):ZMod 2) := by
    rw [H.2.2 p n]; push_cast; rfl
  by_cases two : p=2
  · subst p; have v : h 2= -2 := by decide +kernel
    have z (j : ℕ) : (h (2^(j+1)):ZMod 2)=0 := by
      induction j with
      | zero => rw [pow_one,v]; exact negTwoZero
      | succ j _ => rw [recur,v]; change (-2:ZMod 2)*_-(2:ZMod 2)*_=0
                    rw [negTwoZero,twoZero,zero_mul,zero_mul,sub_zero]
    cases e with
    | zero => simp [allowed,h1]
    | succ j => simp [allowed,z]
  by_cases eleven : p=11
  · subst p; have v : h 11=1 := by decide +kernel
    have z (j : ℕ) : (h (11^j):ZMod 2)=1 := by
      induction j using Nat.twoStepInduction with
      | zero => simp [h1]
      | one => simp [v]
      | more j _ w => rw [recur,v,w]; norm_num
    simp [z,allowed]
  have odd := hp.out.odd_of_ne_two two
  have o : (p:ZMod 2)=1 := by obtain ⟨k,v⟩ := odd; rw [v]; push_cast; rw [twoZero,zero_mul,zero_add]
  have t : (h p:ZMod 2)=(Nat.card (A p).toAffine.Point:ZMod 2) := by
    rw [H.2.1 p eleven]; push_cast; rw [o]; exact chTwo _
  have tr0 : (h p:ZMod 2)=0 ↔ ∃ z : ZMod p,f z=0 := by
    rw [t,ZMod.natCast_eq_zero_iff,parityTrace p two eleven]
  have z (j : ℕ) : (h (p^j):ZMod 2)=paritySeq (h p) j := by
    induction j using Nat.twoStepInduction with
    | zero => simp [h1,paritySeq]
    | one => rw [pow_one]; exact seqOne _
    | more j u v => rw [recur,ite_eq_right eleven,Int.cast_natCast,o,one_mul,u,v,seqRec]
  rw [z]; unfold paritySeq allowed
  by_cases h0 : (h p:ZMod 2)=0
  · have ex := tr0.mp h0
    simp [h0,two,eleven,show ¬∀ z : ZMod p,f z≠0 by simpa using ex,Nat.even_iff]
  · have ex : ∀ z : ZMod p,f z≠0 := fun x hx => h0 (tr0.mpr ⟨x,hx⟩); simp [h0,two,eleven,ex]
private lemma parityAll (H : Hecke) (n : ℕ) (hn : n ≠ 0) : (h n:ZMod 2) ≠ 0 ↔
    ∀ p∈n.primeFactors,allowed p (n.factorization p) := by
  rw [H.1 n hn,Int.cast_prod,prod_ne_zero_iff]; apply forall_congr'; intro p; apply forall_congr'
  intro m
  have pp : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors m⟩; exact hpowers H p _
end ThetaParity
open ThetaParity

/-- **A weight-one theta series detects parity in the level-eleven newform.**
Write θ(a,b,c)=∑q^(ax²+bxy+cy²), summed over integer pairs. The coefficients of
h=q∏_{m≥1}(1−qᵐ)²(1−q¹¹ᵐ)² and g=(θ(1,0,11)−θ(3,2,4))/2 agree modulo 2;
the coefficient of q² in h−g is −2, so the modulus is sharp. The two forms have
different weights. Multiply g by θ(1,1,3), which is 1 modulo 2, before applying Sturm:
both sides then have weight two and trivial character at level 44, of index 72 and
Sturm bound 12. Theta modularity and Sturm’s theorem are inputs, not the congruence.

For n>0, hₙ is odd exactly under these conditions: n is odd; the exponent at 11 is
unrestricted; at every other prime p∣n the exponent is even if Z³−2Z²+2 has a root
modulo p, and is not 2 modulo 3 if the cubic is irreducible. The good-prime trace
formula and Hecke identities are inputs. The cubic comes from nonzero two-torsion on
y²+y=x³−x² by setting y=−1/2 and Z=2x.

Source: Kenneth Ribet, *Galois representations and modular forms*,
[§2, p. 3](https://arxiv.org/pdf/math/9503219#page=3) and
[§§6–7, pp. 13–15](https://arxiv.org/pdf/math/9503219#page=14), describes the
level-eleven form and residual representations. The theta companion and parity rule are
  derived here. -/
public theorem a_weight_one_theta_series_detects_parity_in_the_level_eleven_newform
    (sturm : Sturm) (hecke : Hecke) :
    (∀ n,2*g n=((reps 0 n).card:ℤ)-(reps 1 n).card) ∧ (∀ n,2∣h n-g n) ∧ h 2-g 2= -2 ∧
    (∀ n : ℕ,n≠0 → ((h n:ZMod 2)≠0 ↔ ∀ p∈n.primeFactors,allowed p (n.factorization p))) := by
  refine ⟨doubleG,?_,by decide +kernel,parityAll hecke⟩
  intro n; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; rw [Int.cast_sub,sub_eq_zero]
  exact (sturm firstThirteen n).trans (convEq n)
end MetaMathlibExt
