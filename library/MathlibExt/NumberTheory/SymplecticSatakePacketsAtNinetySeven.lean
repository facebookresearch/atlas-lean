/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.Combinatorics.Coding.FoldedRootParametrization
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GrossSymplectic
open Polynomial
public abbrev I := Fin 91
public abbrev K := ZMod 97
public abbrev Ex := ZMod 24
public abbrev Pair := Ex × Ex
public def atPair (i : I) : Pair :=
  let n := (#[0,1,2,3,4,5,6,7,8,9,10,11,12,25,26,27,28,29,30,31,32,33,34,35,36,50,51,52,53,54,55,56,
    57,58,59,60,75,76,77,78,79,80,81,82,83,84,100,101,102,103,104,105,106,107,108,125,126,
    127,128,129,130,131,132,150,151,152,153,154,155,156,175,176,177,178,179,180,200,201,
    202,203,204,225,226,227,228,250,251,252,275,276,300] : Array ℕ)[i.val]!
  (((n/24:ℕ):Ex),((n%24:ℕ):Ex))
private def idx (p : Pair) : I := let a:=min p.1.val (-p.1).val; let b:=min p.2.val (-p.2).val
  Fin.ofNat 91 ((#[0,1,2,3,4,5,6,7,8,9,10,11,12,0,13,14,15,16,17,18,19,20,21,22,23,24,0,0,25,
    26,27,28,29,
    30,31,32,33,34,35,0,0,0,36,37,38,39,40,41,42,43,44,45,0,0,0,0,46,47,48,49,50,51,52,53,
    54,0,0,0,0,0,55,56,57,58,59,60,61,62,0,0,0,0,0,0,63,64,65,66,67,68,69,0,0,0,0,0,0,0,
    70,71,72,73,74,75,0,0,0,0,0,0,0,0,76,77,78,79,80,0,0,0,0,0,0,0,0,0,81,82,83,84,0,0,0,
    0,0,0,0,0,0,0,85,86,87,0,0,0,0,0,0,0,0,0,0,0,88,89,0,0,0,0,0,0,0,0,0,0,0,0,
      90] : Array ℕ)[13*min a b+max a b]!)
public def orb (p : Pair) : Finset Pair := let (a,b):=p
  {(a,b),(a,-b),(-a,b),(-a,-b),(b,a),(b,-a),(-b,a),(-b,-a)}
set_option maxHeartbeats 900000 in
-- All signed interchange orbits of exponent pairs are checked at modulus 24.
private lemma orbits (p : Pair) : ∃! i,p∈orb (atPair i) := by
  refine ⟨idx p,?_,?_⟩
  · exact (by decide +kernel : ∀ (a b:Ex),(a,b)∈orb (atPair (idx (a,b)))) p.1 p.2
  · intro i hi
    exact (by decide +kernel : ∀ i:I,∀ q∈orb (atPair i),idx q=i) i p hi |>.symm
public def central (i : I) := let p:=atPair i; idx (p.1+12,p.2+12)
public def w (p : Pair) : List K := [4^p.1.val,4^(-p.1).val,4^p.2.val,4^(-p.2).val]
public def v (p : Pair) : List K := [1,4^(p.1+p.2).val,4^(p.1-p.2).val,
  4^(-p.1+p.2).val,4^(-p.1-p.2).val]
public def alpha (i : I) : K := 8*(w (atPair i)).sum
public def beta (i : I) : K := 16*(v (atPair i)).sum-1
public noncomputable def denom (c : K) (l : List K) : K[X] := (l.map fun t => 1-C (c*t)*X).prod
private def entry (c : K) : List K → ℕ → K
  | [],n => if n=0 then 1 else 0
  | _::l,0 => entry c l 0
  | x::l,n+1 => entry c l (n+1)-c*x*entry c l n
private lemma coeffD (c : K) (l : List K) (n : ℕ) : (denom c l).coeff n=entry c l n := by
  induction l generalizing n with
  | nil => simp [denom,entry,coeff_one]
  | cons x l ih =>
    change ((1-C (c*x)*X)*denom c l).coeff n=_
    rw [sub_mul,one_mul,coeff_sub,mul_assoc,mul_comm X _,←mul_assoc]
    cases n <;> simp only [coeff_mul_X,coeff_mul_X_zero,sub_zero,entry,ih,coeff_C_mul]
private lemma van (c : K) (l : List K) (n : ℕ) (h : l.length < n) : entry c l n = 0 := by
  induction l generalizing n with
  | nil => simp [entry,show n≠0 by simpa using Nat.ne_of_gt h]
  | cons x l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      rw [entry,ih _ (by omega),ih _ (by omega),mul_zero,sub_zero]
public def quart (i : I) : Fin 5 → K := let a:=alpha i; let b:=beta i; let q:K:=4
  ![1,-a,q*b+q+q^3,-q^3*a,q^6]
public def quint (i : I) : Fin 6 → K := let a:=alpha i; let b:=beta i; let q:K:=4
  ![1,-(b+1),q*a^2-q^2*b-q^2-q^4,-(q^3*a^2-q^4*b-q^4-q^6),q^6*(b+1),-q^10]
/-- The coefficient-vector polynomial specialized to the packet coefficient field. -/
public noncomputable abbrev toPoly {d : ℕ} (f : Fin d → K) : K[X] :=
  letI : Fact (Nat.Prime 97) := ⟨by decide⟩
  MathlibExt.Coding.FoldedRootParametrization.polynomial f
private lemma dpoly {d : ℕ} (l : List K) (c : K) (f : Fin d → K) (h : l.length < d)
    (eq : ∀ i:Fin d,entry c l i.val=f i) : denom c l=toPoly f := by
  letI : Fact (Nat.Prime 97) := ⟨by decide⟩
  rw [show toPoly f = _ from MathlibExt.Coding.FoldedRootParametrization.polynomial_sum f]
  ext n; rw [coeffD, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn:n<d
  · let j:Fin d:=⟨n,hn⟩; have test (i:Fin d) : n=i.val ↔ i=j := by
      constructor
      · intro e; exact Fin.ext e.symm
      · rintro rfl; rfl
    simp only [test,Finset.sum_ite_eq',Finset.mem_univ,ite_true]; exact eq j
  · rw [van _ _ _ (by omega)]; symm; apply Finset.sum_eq_zero; intro i _
    rw [ite_eq_right (by omega)]
private lemma polys (i : I) : denom 8 (w (atPair i))=toPoly (quart i) ∧ denom 16 (v
    (atPair i))=toPoly (quint i) := by
  constructor
  · apply dpoly _ _ _ (by change 4 < 5; decide)
    exact (by decide +kernel : ∀ (i:I) (j:Fin 5),entry 8 (w (atPair i)) j.val=quart i j) i
  · apply dpoly _ _ _ (by change 5 < 6; decide)
    exact (by decide +kernel : ∀ (i:I) (j:Fin 6),entry 16 (v (atPair i)) j.val=quint i j) i
private def twist (i : I) := let p:=atPair i; let q:=atPair (central i)
  decide (q.1.val=12-p.2.val ∧ q.2.val=12-p.1.val)
private def fib (f : I → K) (x : K) := (Finset.univ.filter (fun i => f i=x)).card
public def hist (f : I → K) (n : ℕ) := (Finset.univ.filter (fun x:K => fib f x=n)).card
private def eqV {n : ℕ} (f g : Fin n → K) := (List.finRange n).all (fun j => decide (f j=g j))
private lemma extIff {n : ℕ} (f g : Fin n → K) : f=g ↔ eqV f g=true := by
  simp [eqV,funext_iff]
private lemma enumOrder : orderOf (4:K)=24 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  · intro p hp h; have bd:=Nat.le_of_dvd (by decide : 0<24) h
    exact (by decide +kernel : ∀ p:Fin 25,p.val.Prime → p.val∣24 → (4:K)^(24/p.val)≠1) ⟨p,
      by omega⟩ hp h
end GrossSymplectic
open GrossSymplectic

/-- **Quartic and quintic Satake polynomials over the field of ninety-seven elements.**
In $\mathbb F_{97}$ the element $z=4$ has order 24. Up to independent inversions and
interchange, the torus pairs $(z^a,z^b)$ correspond to $0\le a\le b\le12$. Put
$W=(z^a,z^{-a},z^b,z^{-b})$, $V=(1,z^{a+b},z^{a-b},z^{-a+b},z^{-a-b})$ and set
$A=8\sum W$, $B=16\sum V-1$. At $q=4$ the quartic and quintic Satake denominators are
$\prod_{w\in W}(1-8wX)$ and $\prod_{v\in V}(1-16vX)$. The pair $(A,B)$ and the quartic
each distinguish all 91 classes. The quintic identifies exactly $(a,b)$ and $(12-b,12-a)$,
with seven singleton and 42 two-element fibers. The $A$-fibers of sizes $1,2,3,7$ occur
$46,16,2,1$ times; the $B$-fibers of sizes $1,2,3,4,13$ occur $4,26,2,4,1$ times.

Source: Benedict H. Gross, *On the Satake Isomorphism*,
[§6, (6.5)–(6.9), pp. 12–13](https://people.math.harvard.edu/~gross/preprints/sat.pdf#page=12). -/
public theorem quartic_and_quintic_satake_polynomials_over_the_field_of_ninety_seven_elements :
    orderOf (4:K)=24 ∧ (∀ p:Pair,∃! i,p∈orb (atPair i)) ∧
    (∀ i:I,denom 8 (w (atPair i))=toPoly (quart i) ∧ denom 16 (v (atPair i))=toPoly (quint i)) ∧
    Function.Injective (fun i:I => (alpha i,beta i)) ∧ Function.Injective quart ∧
    (∀ i j:I,quint i=quint j ↔ j=i ∨ j=central i) ∧
    (∀ i:I,(atPair (central i)).1.val=12-(atPair i).2.val ∧ (atPair
      (central i)).2.val=12-(atPair i).1.val) ∧
    (Finset.univ.filter fun i:I => central i=i).card=7 ∧
    (hist alpha 1,hist alpha 2,hist alpha 3,hist alpha 7)=(46,16,2,1) ∧
    (hist beta 1,hist beta 2,hist beta 3,hist beta 4,hist beta 13)=(4,26,2,4,1) := by
  refine ⟨enumOrder,orbits,polys,?_,?_,?_,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro i j; exact (by decide +kernel : ∀ i j:I,(alpha i,beta i)=(alpha j,beta j) → i=j) _ _
  · intro i j h
    exact (by decide +kernel : ∀ i j:I,eqV (quart i) (quart j)=true → i=j) i j ((extIff ..).mp h)
  · intro i j; rw [extIff]
    exact (by decide +kernel : ∀ i j:I,eqV (quint i) (quint j)=true ↔ j=i ∨ j=central i) i j
  all_goals decide +kernel
end MetaMathlibExt
