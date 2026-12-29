/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace LeidenQuartics
open Polynomial
/-- **Indices of the primes up to 499.** There are 95 such primes. -/
public abbrev I := Fin 95
/-- **The primes up to 499**, listed in increasing order and indexed by `I`. -/
public def primes : I → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
    83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,
      199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,
      337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,
      463,467,479,487,491,499]
/-- **Each listed number is prime**, so that `ZMod (primes i)` is a field. -/
public instance primeAt (i : I) : Fact (primes i).Prime := ⟨(by decide +kernel : ∀ i:I,
    (primes i).Prime) i⟩
/-- **The prime field** $\mathbb F_p$ for the prime $p$ = `primes i`. -/
public abbrev K (i : I) := ZMod (primes i)
private def add {A : Type*} [Semiring A] : List A → List A → List A
  | [],l => l
  | a::l,[] => a::l
  | a::l,b::r => (a+b)::add l r
private def prod {A : Type*} [Semiring A] [DecidableEq A] : List A → List A → List A
  | [],_ => []
  | a::l,r => add (r.map (a*·)) (if l=[] then [] else 0::prod l r)
private noncomputable def pol {A : Type*} [CommRing A] : List A → A[X]
  | [] => 0
  | a::l => C a+X*pol l
private lemma pAdd {A : Type*} [CommRing A] (l r : List A) : pol (add l r)=pol l+pol r := by
  induction l generalizing r with
  | nil => simp [add,pol]
  | cons a l ih => cases r <;> simp [add,pol,ih]; ring
private lemma pScale {A : Type*} [CommRing A] (a : A) (l : List A) :
    pol (l.map (a*·))=C a*pol l := by
  induction l with
  | nil => simp [pol]
  | cons b l ih => simp [pol,ih]; ring
private lemma pProd {A : Type*} [CommRing A] [DecidableEq A] (l r : List A) : pol
    (prod l r)=pol l*pol r := by
  induction l with
  | nil => simp [prod,pol]
  | cons a l ih =>
    rw [prod,pAdd,pScale,pol]; split
    · rename_i eq; subst l; simp [pol]
    · rw [pol,ih]; simp; ring
private def compose {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) := l.foldr prod [1]
private lemma productProof {A : Type*} [CommRing A] [DecidableEq A] (l : List (List A)) : pol
    (compose l)=(l.map pol).prod := by
  induction l with
  | nil => simp [compose,pol]
  | cons a l ih => change pol (prod a (compose l))=_; rw [pProd,ih]; rfl
/-- **Codes of monic polynomials.** A code `(n,a,b,c,d)` with $1\le n\le4$ stands for the
monic polynomial of degree $n$ whose lower coefficients, from the constant term up, are the
first $n$ of $a,b,c,d$; see `list`. -/
public abbrev F := ℕ×ℕ×ℕ×ℕ×ℕ
/-- **Coefficient list of a code** over $\mathbb F_p$, constant term first, ending with the
leading coefficient one: $[a,1]$, $[a,b,1]$, $[a,b,c,1]$ or $[a,b,c,d,1]$ according as the
degree entry is $1$, $2$, $3$ or anything else. -/
public def list (i : I) (f : F) : List (K i) := let (n,a,b,c,d):=f
  if n=1 then [a,1] else if n=2 then [a,b,1] else if n=3 then [a,b,c,1] else [a,b,c,d,1]
/-- **The polynomial of a code** over $\mathbb F_p$, with coefficient list `list i f`. -/
public noncomputable def poly (i : I) (f : F) := pol (list i f)
private def evalL {A : Type*} [CommRing A] (x : A) : List A → A
  | [] => 0
  | a::l => a+x*evalL x l
private lemma ev {A : Type*} [CommRing A] (x : A) (l : List A) : (pol l).eval x=evalL x l := by
  induction l with
  | nil => simp [pol,evalL]
  | cons a l ih => simp [pol,evalL,ih]
private lemma mon (i : I) (f : F) : (poly i f).Monic := by
  rcases f with ⟨n,a,b,c,d⟩; unfold poly list; dsimp only
  split_ifs <;> simp only [pol,map_one,mul_zero,add_zero,mul_one] <;> monicity!
private lemma deg (i : I) (f : F) (h : 1 ≤ f.1 ∧ f.1 ≤ 4) : (poly i f).natDegree=f.1 := by
  rcases f with ⟨n,a,b,c,d⟩; dsimp only at h ⊢; obtain ⟨lo,hi⟩:=h
  interval_cases n <;> norm_num only [poly,list,pol,ite_true,ite_false,
      map_one,mul_zero,add_zero,mul_one] <;> compute_degree!
private def noRoot (i : I) (f : F) := (List.finRange (primes i)).all fun j => evalL (j.val:K i)
    (list i f) != 0
private lemma nor (i : I) (f : F) (h : noRoot i f = true) (x : K i) : ¬(poly i f).IsRoot x := by
  have t:=List.all_eq_true.mp h ⟨x.val,ZMod.val_lt x⟩ (List.mem_finRange _)
  simp only [bne_iff_ne,ne_eq,ZMod.natCast_zmod_val] at t; rwa [Polynomial.IsRoot.def,poly,ev]
private def excludes (i : I) (k l : K i) := (List.finRange (primes i)).all fun t =>
  let b:K i:=t.val; let d:K i:= -1/b
  if b=0 then true else if d=b then
    (List.finRange (primes i)).all fun u => let a:K i:=u.val; decide (a^2≠b+d-k ∨ l≠0)
  else decide ((l/(d-b))^2≠b+d-k)
private lemma forbids (i : I) (k l : K i) (h : excludes i k l = true) (a b d : K i)
    (h1 : b * d = -1) (h2 : b + d - a ^ 2 = k) (h3 : a * (d - b) = l) : False := by
  have bn:b≠0 := by rintro rfl; simp at h1
  have ed: -1/b=d := (div_eq_iff bn).mpr (by rw [mul_comm,h1])
  have t:=List.all_eq_true.mp h ⟨b.val,ZMod.val_lt b⟩ (List.mem_finRange _)
  simp only [ZMod.natCast_zmod_val,ite_eq_right bn,ed] at t
  by_cases e:d=b
  · rw [ite_eq_left e] at t
    have v:=List.all_eq_true.mp t ⟨a.val,ZMod.val_lt a⟩ (List.mem_finRange _)
    simp only [ZMod.natCast_zmod_val,decide_eq_true_eq] at v
    rcases v with bad|bad
    · apply bad; linear_combination -h2
    · apply bad; rw [←h3,e,sub_self,mul_zero]
  · rw [ite_eq_right e,decide_eq_true_eq] at t; apply t
    rw [←h3,mul_div_cancel_right₀ _ (sub_ne_zero.mpr e)]; linear_combination -h2
private lemma quadratic {A : Type*} [Field A] {f : A[X]} (h : f.Monic) (d : f.natDegree = 2) :
    f=X^2+C
    (f.coeff 1)*X+C (f.coeff 0) := by
  have q:=f.as_sum_range_C_mul_X_pow' (show f.natDegree<3 by omega)
  have t:f.coeff 2=1 := d ▸ h.coeff_natDegree
  simpa [Finset.sum_range_succ,t,add_comm,add_left_comm,add_assoc] using q
private lemma compareQuad {A : Type*} [Field A] (k l a b c d : A)
    (eq : (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) = X ^ 4 + C k * X ^ 2 + C l * X - 1) :
    c= -a ∧ b*d= -1 ∧ b+d-a^2=k ∧ a*(d-b)=l := by
  have exp : C (a+c)*X^3+C (a*c+b+d-k)*X^2+C (a*d+b*c-l)*X+C (b*d+1)=0 := by
    simp only [map_add,map_mul,map_sub,map_one]; linear_combination eq
  have e3:=congrArg (fun q:A[X] => q.coeff 3) exp
  have e2:=congrArg (fun q:A[X] => q.coeff 2) exp
  have e1:=congrArg (fun q:A[X] => q.coeff 1) exp
  have e0:=congrArg (fun q:A[X] => q.coeff 0) exp
  simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C,coeff_zero] at e3 e2 e1 e0
  norm_num at e3 e2 e1 e0
  have ec:c= -a := by linear_combination e3
  rw [ec] at e2 e1
  exact ⟨ec,by linear_combination e0,by linear_combination e2,by linear_combination e1⟩
private lemma irr4 (i : I) (f : F) (d : (poly i f).natDegree = 4) (h : noRoot i f = true)
    (k l : K i) (eq : poly i f = X ^ 4 + C k * X ^ 2 + C l * X - 1)
      (e : excludes i k l = true) : Irreducible
      (poly i f) := by
  apply (mon i f).irreducible_iff_natDegree'.mpr
  constructor
  · intro he; rw [he,natDegree_one] at d; omega
  · intro g t hg ht hp small; rw [d,Finset.mem_Ioc] at small
    have sizes:=congrArg Polynomial.natDegree hp; rw [hg.natDegree_mul ht,d] at sizes
    have two:t.natDegree=1 ∨ t.natDegree=2 := by omega
    rcases two with one|two
    · have et:=ht.eq_X_add_C one; have root:=congrArg (fun q:(K i)[X] => q.eval (-(t.coeff 0))) hp
      apply nor i f h (-(t.coeff 0)); rw [Polynomial.IsRoot.def,←root,eval_mul,et]; simp
    · have eg:=quadratic hg (show g.natDegree=2 by omega); have et:=quadratic ht two
      have q:=compareQuad k l _ _ _ _ ((eg ▸ et ▸ hp).trans eq)
      obtain ⟨he,hb,hk,hl⟩:=q; exact forbids i k l e _ _ _ hb hk hl
/-- **The two quartics** over $\mathbb F_p$: $g=X^4-X^2-1$ when `b` is true and
$f=X^4-X-1$ when it is false. -/
public noncomputable def target (i : I) (b : Bool) : (K i)[X] := if b then X^4-X^2-1 else X^4-X-1
private def f0at0 : List F := [(4,1,1,0,0)]
private def f0at1 : List F := [(4,2,2,0,0)]
private def f0at2 : List F := [(4,4,4,0,0)]
private def f0at3 : List F := [(1,4,0,0,0),(3,5,2,3,0)]
private def f0at4 : List F := [(1,8,0,0,0),(3,4,9,3,0)]
private def f0at5 : List F := [(1,11,0,0,0),(3,7,4,2,0)]
private def f0at6 : List F := [(1,2,0,0,0),(1,5,0,0,0),(2,5,10,0,0)]
private def f0at7 : List F := [(4,18,18,0,0)]
private def f0at8 : List F := [(1,11,0,0,0),(3,2,6,12,0)]
private def f0at9 : List F := [(1,7,0,0,0),(3,4,20,22,0)]
private def f0at10 : List F := [(4,30,30,0,0)]
private def f0at11 : List F := [(1,4,0,0,0),(1,5,0,0,0),(2,24,28,0,0)]
private def f0at12 : List F := [(1,19,0,0,0),(3,28,33,22,0)]
private def f0at13 : List F := [(4,42,42,0,0)]
private def f0at14 : List F := [(4,46,46,0,0)]
private def f0at15 : List F := [(1,18,0,0,0),(1,41,0,0,0),(2,40,47,0,0)]
private def f0at16 : List F := [(1,32,0,0,0),(3,35,21,27,0)]
private def f0at17 : List F := [(1,53,0,0,0),(3,23,3,8,0)]
private def f0at18 : List F := [(1,21,0,0,0),(1,59,0,0,0),(2,2,54,0,0)]
private def f0at19 : List F := [(2,32,56,0,0),(2,51,15,0,0)]
private def f0at20 : List F := [(2,16,35,0,0),(2,41,38,0,0)]
private def f0at21 : List F := [(1,15,0,0,0),(1,62,0,0,0),(2,22,2,0,0)]
private def f0at22 : List F := [(1,3,0,0,0),(1,7,0,0,0),(1,14,0,0,0),(1,59,0,0,0)]
private def f0at23 : List F := [(1,46,0,0,0),(3,29,69,43,0)]
private def f0at24 : List F := [(1,34,0,0,0),(3,77,89,63,0)]
private def f0at25 : List F := [(2,21,67,0,0),(2,24,34,0,0)]
private def f0at26 : List F := [(1,85,0,0,0),(3,63,15,18,0)]
private def f0at27 : List F := [(1,64,0,0,0),(1,71,0,0,0),(2,92,79,0,0)]
private def f0at28 : List F := [(4,108,108,0,0)]
private def f0at29 : List F := [(2,8,94,0,0),(2,14,19,0,0)]
private def f0at30 : List F := [(2,71,75,0,0),(2,93,52,0,0)]
private def f0at31 : List F := [(1,27,0,0,0),(1,41,0,0,0),(2,111,63,0,0)]
private def f0at32 : List F := [(1,65,0,0,0),(3,59,115,72,0)]
private def f0at33 : List F := [(4,138,138,0,0)]
private def f0at34 : List F := [(4,148,148,0,0)]
private def f0at35 : List F := [(1,134,0,0,0),(3,80,138,17,0)]
private def f0at36 : List F := [(1,69,0,0,0),(3,91,51,88,0)]
private def f0at37 : List F := [(1,142,0,0,0),(3,132,115,21,0)]
private def f0at38 : List F := [(4,166,166,0,0)]
private def f0at39 : List F := [(4,172,172,0,0)]
private def f0at40 : List F := [(1,123,0,0,0),(3,16,93,56,0)]
private def f0at41 : List F := [(2,24,22,0,0),(2,98,159,0,0)]
private def f0at42 : List F := [(1,48,0,0,0),(1,146,0,0,0),(2,68,188,0,0)]
private def f0at43 : List F := [(1,131,0,0,0),(1,139,0,0,0),(2,72,116,0,0)]
private def f0at44 : List F := [(1,84,0,0,0),(1,175,0,0,0),(2,176,135,0,0)]
private def f0at45 : List F := [(1,35,0,0,0),(3,108,31,164,0)]
private def f0at46 : List F := [(1,30,0,0,0),(3,7,56,181,0)]
private def f0at47 : List F := [(4,222,222,0,0)]
private def f0at48 : List F := [(2,53,93,0,0),(2,197,134,0,0)]
private def f0at49 : List F := [(1,210,0,0,0),(1,214,0,0,0),(2,184,34,0,0)]
private def f0at50 : List F := [(1,170,0,0,0),(3,37,8,63,0)]
private def f0at51 : List F := [(1,104,0,0,0),(1,113,0,0,0),(2,204,22,0,0)]
private def f0at52 : List F := [(1,136,0,0,0),(1,146,0,0,0),(2,141,200,0,0)]
private def f0at53 : List F := [(1,247,0,0,0),(3,63,16,4,0)]
private def f0at54 : List F := [(1,163,0,0,0),(3,216,98,94,0)]
private def f0at55 : List F := [(1,212,0,0,0),(3,98,234,51,0)]
private def f0at56 : List F := [(1,232,0,0,0),(3,80,24,37,0)]
private def f0at57 : List F := [(1,237,0,0,0),(3,8,72,34,0)]
private def f0at58 : List F := [(4,276,276,0,0)]
private def f0at59 : List F := [(2,174,49,0,0),(2,260,232,0,0)]
private def f0at60 : List F := [(1,18,0,0,0),(1,168,0,0,0),(1,190,0,0,0),(1,190,0,0,0)]
private def f0at61 : List F := [(1,133,0,0,0),(3,152,109,160,0)]
private def f0at62 : List F := [(1,186,0,0,0),(3,170,212,121,0)]
private def f0at63 : List F := [(2,26,221,0,0),(2,299,90,0,0)]
private def f0at64 : List F := [(4,312,312,0,0)]
private def f0at65 : List F := [(1,251,0,0,0),(3,293,235,66,0)]
private def f0at66 : List F := [(1,155,0,0,0),(1,245,0,0,0),(2,217,262,0,0)]
private def f0at67 : List F := [(1,82,0,0,0),(3,300,321,255,0)]
private def f0at68 : List F := [(2,124,259,0,0),(2,333,88,0,0)]
private def f0at69 : List F := [(1,30,0,0,0),(3,221,202,319,0)]
private def f0at70 : List F := [(1,69,0,0,0),(3,133,172,284,0)]
private def f0at71 : List F := [(1,144,0,0,0),(1,316,0,0,0),(2,238,258,0,0)]
private def f0at72 : List F := [(1,91,0,0,0),(1,337,0,0,0),(2,212,306,0,0)]
private def f0at73 : List F := [(1,8,0,0,0),(3,233,64,365,0)]
private def f0at74 : List F := [(1,161,0,0,0),(3,266,149,218,0)]
private def f0at75 : List F := [(2,57,303,0,0),(2,215,80,0,0)]
private def f0at76 : List F := [(1,316,0,0,0),(3,16,272,73,0)]
private def f0at77 : List F := [(4,396,396,0,0)]
private def f0at78 : List F := [(1,95,0,0,0),(1,225,0,0,0),(2,23,81,0,0)]
private def f0at79 : List F := [(1,69,0,0,0),(1,271,0,0,0),(2,377,69,0,0)]
private def f0at80 : List F := [(1,235,0,0,0),(3,230,336,184,0)]
private def f0at81 : List F := [(1,303,0,0,0),(3,289,31,118,0)]
private def f0at82 : List F := [(4,430,430,0,0)]
private def f0at83 : List F := [(1,276,0,0,0),(3,171,401,157,0)]
private def f0at84 : List F := [(4,438,438,0,0)]
private def f0at85 : List F := [(1,151,0,0,0),(3,44,208,292,0)]
private def f0at86 : List F := [(4,448,448,0,0)]
private def f0at87 : List F := [(1,263,0,0,0),(3,351,162,194,0)]
private def f0at88 : List F := [(4,460,460,0,0)]
private def f0at89 : List F := [(1,14,0,0,0),(1,354,0,0,0),(2,365,95,0,0)]
private def f0at90 : List F := [(4,466,466,0,0)]
private def f0at91 : List F := [(2,275,380,0,0),(2,425,99,0,0)]
private def f0at92 : List F := [(1,263,0,0,0),(3,437,15,224,0)]
private def f0at93 : List F := [(2,174,115,0,0),(2,285,376,0,0)]
private def f0at94 : List F := [(1,100,0,0,0),(3,494,20,399,0)]
private def ff0 (i : I) : List F := (#[f0at0,f0at1,f0at2,f0at3,f0at4,f0at5,f0at6,f0at7,f0at8,
    f0at9,f0at10,f0at11,f0at12,
    f0at13,f0at14,f0at15,f0at16,f0at17,f0at18,f0at19,f0at20,f0at21,f0at22,f0at23,f0at24,
    f0at25,f0at26,f0at27,f0at28,f0at29,f0at30,f0at31,f0at32,f0at33,f0at34,f0at35,f0at36,
    f0at37,f0at38,f0at39,f0at40,f0at41,f0at42,f0at43,f0at44,f0at45,f0at46,f0at47,f0at48,
    f0at49,f0at50,f0at51,f0at52,f0at53,f0at54,f0at55,f0at56,f0at57,f0at58,f0at59,f0at60,
    f0at61,f0at62,f0at63,f0at64,f0at65,f0at66,f0at67,f0at68,f0at69,f0at70,f0at71,f0at72,
    f0at73,f0at74,f0at75,f0at76,f0at77,f0at78,f0at79,f0at80,f0at81,f0at82,f0at83,f0at84,
    f0at85,f0at86,f0at87,f0at88,f0at89,f0at90,f0at91,f0at92,f0at93,f0at94]:Array (List F))[i.val]!
private def f1at0 : List F := [(2,1,1,0,0),(2,1,1,0,0)]
private def f1at1 : List F := [(4,2,0,2,0)]
private def f1at2 : List F := [(2,2,0,0,0),(2,2,0,0,0)]
private def f1at3 : List F := [(4,6,0,6,0)]
private def f1at4 : List F := [(1,2,0,0,0),(1,9,0,0,0),(2,3,0,0,0)]
private def f1at5 : List F := [(2,8,2,0,0),(2,8,11,0,0)]
private def f1at6 : List F := [(2,4,3,0,0),(2,4,14,0,0)]
private def f1at7 : List F := [(1,9,0,0,0),(1,10,0,0,0),(2,4,0,0,0)]
private def f1at8 : List F := [(4,22,0,22,0)]
private def f1at9 : List F := [(1,8,0,0,0),(1,13,0,0,0),(1,16,0,0,0),(1,21,0,0,0)]
private def f1at10 : List F := [(1,9,0,0,0),(1,22,0,0,0),(2,18,0,0,0)]
private def f1at11 : List F := [(2,31,10,0,0),(2,31,27,0,0)]
private def f1at12 : List F := [(2,6,0,0,0),(2,34,0,0,0)]
private def f1at13 : List F := [(4,42,0,42,0)]
private def f1at14 : List F := [(4,46,0,46,0)]
private def f1at15 : List F := [(2,23,10,0,0),(2,23,43,0,0)]
private def f1at16 : List F := [(1,12,0,0,0),(1,47,0,0,0),(2,25,0,0,0)]
private def f1at17 : List F := [(2,17,0,0,0),(2,43,0,0,0)]
private def f1at18 : List F := [(4,66,0,66,0)]
private def f1at19 : List F := [(1,3,0,0,0),(1,68,0,0,0),(2,8,0,0,0)]
private def f1at20 : List F := [(2,27,36,0,0),(2,27,37,0,0)]
private def f1at21 : List F := [(1,34,0,0,0),(1,45,0,0,0),(2,49,0,0,0)]
private def f1at22 : List F := [(4,82,0,82,0)]
private def f1at23 : List F := [(1,13,0,0,0),(1,30,0,0,0),(1,59,0,0,0),(1,76,0,0,0)]
private def f1at24 : List F := [(2,75,32,0,0),(2,75,65,0,0)]
private def f1at25 : List F := [(1,15,0,0,0),(1,33,0,0,0),(1,68,0,0,0),(1,86,0,0,0)]
private def f1at26 : List F := [(4,102,0,102,0)]
private def f1at27 : List F := [(4,106,0,106,0)]
private def f1at28 : List F := [(2,10,0,0,0),(2,98,0,0,0)]
private def f1at29 : List F := [(2,15,12,0,0),(2,15,101,0,0)]
private def f1at30 : List F := [(4,126,0,126,0)]
private def f1at31 : List F := [(1,55,0,0,0),(1,76,0,0,0),(2,11,0,0,0)]
private def f1at32 : List F := [(2,100,8,0,0),(2,100,129,0,0)]
private def f1at33 : List F := [(1,8,0,0,0),(1,131,0,0,0),(2,63,0,0,0)]
private def f1at34 : List F := [(2,40,0,0,0),(2,108,0,0,0)]
private def f1at35 : List F := [(1,44,0,0,0),(1,107,0,0,0),(2,123,0,0,0)]
private def f1at36 : List F := [(2,28,34,0,0),(2,28,123,0,0)]
private def f1at37 : List F := [(4,162,0,162,0)]
private def f1at38 : List F := [(4,166,0,166,0)]
private def f1at39 : List F := [(2,93,35,0,0),(2,93,138,0,0)]
private def f1at40 : List F := [(1,84,0,0,0),(1,95,0,0,0),(2,74,0,0,0)]
private def f1at41 : List F := [(1,63,0,0,0),(1,75,0,0,0),(1,106,0,0,0),(1,118,0,0,0)]
private def f1at42 : List F := [(1,26,0,0,0),(1,165,0,0,0),(2,102,0,0,0)]
private def f1at43 : List F := [(2,112,15,0,0),(2,112,178,0,0)]
private def f1at44 : List F := [(2,14,63,0,0),(2,14,134,0,0)]
private def f1at45 : List F := [(1,96,0,0,0),(1,103,0,0,0),(2,61,0,0,0)]
private def f1at46 : List F := [(1,50,0,0,0),(1,161,0,0,0),(2,178,0,0,0)]
private def f1at47 : List F := [(4,222,0,222,0)]
private def f1at48 : List F := [(4,226,0,226,0)]
private def f1at49 : List F := [(1,47,0,0,0),(1,51,0,0,0),(1,178,0,0,0),(1,182,0,0,0)]
private def f1at50 : List F := [(2,144,17,0,0),(2,144,216,0,0)]
private def f1at51 : List F := [(1,4,0,0,0),(1,235,0,0,0),(2,15,0,0,0)]
private def f1at52 : List F := [(2,51,0,0,0),(2,189,0,0,0)]
private def f1at53 : List F := [(1,108,0,0,0),(1,143,0,0,0),(2,117,0,0,0)]
private def f1at54 : List F := [(2,241,45,0,0),(2,241,212,0,0)]
private def f1at55 : List F := [(4,262,0,262,0)]
private def f1at56 : List F := [(2,71,0,0,0),(2,197,0,0,0)]
private def f1at57 : List F := [(1,68,0,0,0),(1,203,0,0,0),(2,16,0,0,0)]
private def f1at58 : List F := [(2,60,11,0,0),(2,60,266,0,0)]
private def f1at59 : List F := [(2,37,0,0,0),(2,243,0,0,0)]
private def f1at60 : List F := [(4,282,0,282,0)]
private def f1at61 : List F := [(2,138,34,0,0),(2,138,259,0,0)]
private def f1at62 : List F := [(4,306,0,306,0)]
private def f1at63 : List F := [(1,107,0,0,0),(1,204,0,0,0),(2,252,0,0,0)]
private def f1at64 : List F := [(2,288,138,0,0),(2,288,175,0,0)]
private def f1at65 : List F := [(2,203,93,0,0),(2,203,224,0,0)]
private def f1at66 : List F := [(1,154,0,0,0),(1,177,0,0,0),(2,214,0,0,0)]
private def f1at67 : List F := [(2,189,49,0,0),(2,189,288,0,0)]
private def f1at68 : List F := [(4,346,0,346,0)]
private def f1at69 : List F := [(1,12,0,0,0),(1,105,0,0,0),(1,244,0,0,0),(1,337,0,0,0)]
private def f1at70 : List F := [(2,311,99,0,0),(2,311,254,0,0)]
private def f1at71 : List F := [(1,62,0,0,0),(1,297,0,0,0),(2,253,0,0,0)]
private def f1at72 : List F := [(4,366,0,366,0)]
private def f1at73 : List F := [(2,104,123,0,0),(2,104,250,0,0)]
private def f1at74 : List F := [(1,78,0,0,0),(1,301,0,0,0),(2,19,0,0,0)]
private def f1at75 : List F := [(4,382,0,382,0)]
private def f1at76 : List F := [(2,151,0,0,0),(2,237,0,0,0)]
private def f1at77 : List F := [(2,63,92,0,0),(2,63,305,0,0)]
private def f1at78 : List F := [(1,61,0,0,0),(1,118,0,0,0),(1,283,0,0,0),(1,340,0,0,0)]
private def f1at79 : List F := [(2,129,0,0,0),(2,279,0,0,0)]
private def f1at80 : List F := [(1,46,0,0,0),(1,373,0,0,0),(2,20,0,0,0)]
private def f1at81 : List F := [(2,110,0,0,0),(2,310,0,0,0)]
private def f1at82 : List F := [(1,130,0,0,0),(1,301,0,0,0),(2,90,0,0,0)]
private def f1at83 : List F := [(2,179,35,0,0),(2,179,398,0,0)]
private def f1at84 : List F := [(1,52,0,0,0),(1,387,0,0,0),(2,69,0,0,0)]
private def f1at85 : List F := [(4,442,0,442,0)]
private def f1at86 : List F := [(2,165,0,0,0),(2,283,0,0,0)]
private def f1at87 : List F := [(2,109,26,0,0),(2,109,431,0,0)]
private def f1at88 : List F := [(1,57,0,0,0),(1,169,0,0,0),(1,292,0,0,0),(1,404,0,0,0)]
private def f1at89 : List F := [(4,462,0,462,0)]
private def f1at90 : List F := [(4,466,0,466,0)]
private def f1at91 : List F := [(1,71,0,0,0),(1,408,0,0,0),(2,250,0,0,0)]
private def f1at92 : List F := [(4,486,0,486,0)]
private def f1at93 : List F := [(1,58,0,0,0),(1,433,0,0,0),(2,417,0,0,0)]
private def f1at94 : List F := [(1,15,0,0,0),(1,484,0,0,0),(2,224,0,0,0)]
private def ff1 (i : I) : List F := (#[f1at0,f1at1,f1at2,f1at3,f1at4,f1at5,f1at6,f1at7,f1at8,
    f1at9,f1at10,f1at11,f1at12,
    f1at13,f1at14,f1at15,f1at16,f1at17,f1at18,f1at19,f1at20,f1at21,f1at22,f1at23,f1at24,
    f1at25,f1at26,f1at27,f1at28,f1at29,f1at30,f1at31,f1at32,f1at33,f1at34,f1at35,f1at36,
    f1at37,f1at38,f1at39,f1at40,f1at41,f1at42,f1at43,f1at44,f1at45,f1at46,f1at47,f1at48,
    f1at49,f1at50,f1at51,f1at52,f1at53,f1at54,f1at55,f1at56,f1at57,f1at58,f1at59,f1at60,
    f1at61,f1at62,f1at63,f1at64,f1at65,f1at66,f1at67,f1at68,f1at69,f1at70,f1at71,f1at72,
    f1at73,f1at74,f1at75,f1at76,f1at77,f1at78,f1at79,f1at80,f1at81,f1at82,f1at83,f1at84,
    f1at85,f1at86,f1at87,f1at88,f1at89,f1at90,f1at91,f1at92,f1at93,f1at94]:Array (List F))[i.val]!
/-- **Stored factorization of `target i b` modulo $p$**, as a list of codes; the theorem
proves that their polynomials are monic and irreducible of the recorded degrees, are distinct
for distinct codes, and multiply to the quartic. -/
public def factors (i : I) (b : Bool) := if b then ff1 i else ff0 i
private def tag (i : I) (b : Bool) := (if b then (![4,3,4,3,1,2,2,1,3,0,1,2,2,3,3,2,1,2,3,1,2,1,3,
    0,2,0,3,3,2,2,3,1,2,1,2,1,2,3,3,2,1,0,1,2,2,1,1,3,3,0,2,1,2,1,2,3,2,1,2,2,3,2,3,1,2,2,1,2,
      3,0,2,1,3,2,1,3,2,2,0,2,1,2,1,2,1,3,2,2,0,3,3,1,3,1,1]:I → ℕ) else ![4,4,4,2,2,2,1,4,2,
      2,4,1,2,4,4,1,2,2,1,3,3,1,0,2,2,3,2,1,4,3,3,1,2,4,4,2,2,2,4,4,2,3,1,1,1,2,2,4,3,1,2,1,1,
      2,2,2,2,2,4,3,5,2,2,3,4,2,1,2,3,2,2,1,1,2,2,3,2,4,1,1,2,2,4,2,4,2,4,2,4,1,4,3,2,3,2]) i
private def ok (i : I) (b : Bool) (f : F) := decide (1≤f.1 ∧ f.1≤4) &&
  (if f.1=1 then true else noRoot i f) && (if f.1=4 then decide (list i f=[-1,
    (if b then 0 else -1),(if b then -1 else 0),0,1]) && excludes i (if b then -1 else 0)
      (if b then 0 else -1) else true)
private lemma factorGood (i : I) (b : Bool) (f : F) (h : ok i b f = true) :
    Irreducible (poly i f) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have bounds : 1≤f.1 ∧ f.1≤4 := h.1.1
  have d:=deg i f ⟨bounds.1,by omega⟩
  by_cases one:f.1=1
  · apply irreducible_of_degree_eq_one
    rw [Polynomial.degree_eq_natDegree (mon i f).ne_zero,d,one]; rfl
  have nr : noRoot i f=true := by simpa only [ite_eq_right one] using h.1.2
  by_cases four:f.1=4
  · have ex:=h.2; rw [ite_eq_left four,Bool.and_eq_true,decide_eq_true_eq] at ex
    apply irr4 i f (d.trans four) nr _ _ _ ex.2
    unfold poly; rw [ex.1]; cases b <;> simp [pol] <;> ring
  apply irreducible_of_degree_le_three_of_not_isRoot _ (nor i f nr); rw [d,Finset.mem_Icc]; omega
private def coeffList (i : I) (b : Bool) : List (K i) := [-1,(if b then 0 else -1),(if b then -1
    else 0),0,1]
private lemma targets (i : I) (b : Bool) : pol (coeffList i b)=target i b := by
  cases b <;> simp [coeffList,target,pol] <;> ring
private def check (i : I) (b : Bool) := decide (compose ((factors i b).map (list i))=coeffList i
    b) && (factors i b).all (ok i b)
private lemma cert0 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (0+j.val)) b=true := by
  decide +kernel
private lemma cert8 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (8+j.val)) b=true := by
  decide +kernel
private lemma cert16 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (16+j.val)) b=true := by
  decide +kernel
private lemma cert24 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (24+j.val)) b=true := by
  decide +kernel
private lemma cert32 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (32+j.val)) b=true := by
  decide +kernel
private lemma cert40 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (40+j.val)) b=true := by
  decide +kernel
private lemma cert48 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (48+j.val)) b=true := by
  decide +kernel
private lemma cert56 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (56+j.val)) b=true := by
  decide +kernel
private lemma cert64 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (64+j.val)) b=true := by
  decide +kernel
private lemma cert72 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (72+j.val)) b=true := by
  decide +kernel
private lemma cert80 : ∀ (j:Fin 8) (b:Bool),check (Fin.ofNat 95 (80+j.val)) b=true := by
  decide +kernel
private lemma cert88 : ∀ (j:Fin 7) (b:Bool),check (Fin.ofNat 95 (88+j.val)) b=true := by
  decide +kernel
private lemma checked (i : I) (b : Bool) : check i b=true := by
  by_cases h0:i.val<8
  · let j:Fin 8:=⟨i.val-0,by omega⟩
    have e:Fin.ofNat 95 (0+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert0 j b
  by_cases h8:i.val<16
  · let j:Fin 8:=⟨i.val-8,by omega⟩
    have e:Fin.ofNat 95 (8+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert8 j b
  by_cases h16:i.val<24
  · let j:Fin 8:=⟨i.val-16,by omega⟩
    have e:Fin.ofNat 95 (16+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert16 j b
  by_cases h24:i.val<32
  · let j:Fin 8:=⟨i.val-24,by omega⟩
    have e:Fin.ofNat 95 (24+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert24 j b
  by_cases h32:i.val<40
  · let j:Fin 8:=⟨i.val-32,by omega⟩
    have e:Fin.ofNat 95 (32+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert32 j b
  by_cases h40:i.val<48
  · let j:Fin 8:=⟨i.val-40,by omega⟩
    have e:Fin.ofNat 95 (40+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert40 j b
  by_cases h48:i.val<56
  · let j:Fin 8:=⟨i.val-48,by omega⟩
    have e:Fin.ofNat 95 (48+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert48 j b
  by_cases h56:i.val<64
  · let j:Fin 8:=⟨i.val-56,by omega⟩
    have e:Fin.ofNat 95 (56+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert56 j b
  by_cases h64:i.val<72
  · let j:Fin 8:=⟨i.val-64,by omega⟩
    have e:Fin.ofNat 95 (64+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert64 j b
  by_cases h72:i.val<80
  · let j:Fin 8:=⟨i.val-72,by omega⟩
    have e:Fin.ofNat 95 (72+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert72 j b
  by_cases h80:i.val<88
  · let j:Fin 8:=⟨i.val-80,by omega⟩
    have e:Fin.ofNat 95 (80+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ cert80 j b
  let j:Fin 7:=⟨i.val-88,by omega⟩
  have e:Fin.ofNat 95 (88+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
  exact e ▸ cert88 j b
private lemma fact (i : I) (b : Bool) : ((factors i b).map (poly i)).prod=target i b ∧
    ∀ f∈factors i b,(poly i f).Monic ∧ Irreducible (poly i f) ∧ (poly i f).natDegree=f.1 := by
  have h:=checked i b; simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  constructor
  · have v:=congrArg pol h.1; rw [productProof,List.map_map,targets] at v; exact v
  · intro f hf; have v:=h.2 f hf; refine ⟨mon i f,factorGood i b f v,deg i f ?_⟩
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at v; omega
private lemma coverage (p : ℕ) (hp : p ≤ 499) : p.Prime ↔ ∃ i,primes i=p := by
  exact (by decide +kernel : ∀ p:Fin 500,p.val.Prime ↔ ∃ i,primes i=p.val) ⟨p,by omega⟩
private def unpack (i : I) (l : List (K i)) : F := (l.length-1,
  (l.getD 0 0).val,(if 1<l.length-1 then (l.getD 1 0).val else 0),
  (if 2<l.length-1 then (l.getD 2 0).val else 0),
  (if 3<l.length-1 then (l.getD 3 0).val else 0))
private lemma nth {A : Type*} [CommRing A] (l : List A) (j : ℕ) : (pol l).coeff j=l.getD j 0 := by
  induction l generalizing j with
  | nil => simp [pol]
  | cons a l ih => cases j <;> simp [pol,Polynomial.coeff_X_mul,Polynomial.coeff_C,ih]
private lemma recover (i : I) (f g : F) (df : (poly i f).natDegree = f.1) (dg :
    (poly i g).natDegree = g.1)
    (ef : unpack i (list i f) = f) (eg : unpack i (list i g) = g)
    (e : poly i f = poly i g) : f=g := by
  have nd : (list i f).length-1=(list i g).length-1 := by
    have h:=congrArg Polynomial.natDegree e; rw [df,dg] at h
    exact (congrArg Prod.fst ef).trans (h.trans (congrArg Prod.fst eg).symm)
  have h (j:ℕ) : (list i f).getD j 0=(list i g).getD j 0 := by
    rw [←nth,←nth]; exact congrArg (fun p:(K i)[X] => p.coeff j) e
  rw [←ef,←eg]; unfold unpack; rw [nd,h 0,h 1,h 2,h 3]
private lemma recoverAll (i : I) (b : Bool) : Set.InjOn (poly i) {f | f∈factors i b} := by
  have ok : ∀ f∈factors i b,unpack i (list i f)=f :=
    (by decide +kernel : ∀ (i:I) (b:Bool),∀ f∈factors i b,unpack i (list i f)=f) i b
  intro f hf g hg eq
  exact recover i f g ((fact i b).2 f hf).2.2 ((fact i b).2 g hg).2.2 (ok f hf) (ok g hg) eq
/-- **Degree pattern at $p$**: the list of degrees of the stored factors of `target i b`, or
the empty list when a stored factor repeats. -/
public def pattern (i : I) (b : Bool) :=
  if (factors i b).Nodup then (factors i b).map Prod.fst else []
/-- **Degree patterns for $f$**, in the order of the table: $(1,1,1,1)$, $(1,1,2)$, $(1,3)$,
$(2,2)$, $(4)$, and the empty list for a repeated factor. -/
public def partA : Fin 6 → List ℕ := ![[1,1,1,1],[1,1,2],[1,3],[2,2],[4],[]]
/-- **Degree patterns for $g$**, in the order of the table: $(1,1,1,1)$, $(1,1,2)$, $(2,2)$,
$(4)$, and the empty list for a repeated factor. -/
public def partB : Fin 5 → List ℕ := ![[1,1,1,1],[1,1,2],[2,2],[4],[]]
/-- **The joint table**: entry $(a,b)$ is the number of primes $p\le499$ at which $f$ has the
$a$-th pattern of `partA` and $g$ the $b$-th pattern of `partB`. -/
public def census : Fin 5 → Fin 4 → ℕ := ![![0,0,0,1],![2,6,7,4],![3,11,18,8],![2,4,3,4],![1,5,7,6]]
end LeidenQuartics
open LeidenQuartics

/-- **Joint Frobenius degrees of two quartics through prime 499.**
At the primes $p\le499$ consider $f=X^4-X-1$ and $g=X^4-X^2-1$. Only 283 gives
repeated factors for $f$; only 2 and 5 give repeated factors for $g$. At the other 92
primes, order the degree patterns for $f$ as $(1,1,1,1),(1,1,2),(1,3),(2,2),(4)$ and
for $g$ as $(1,1,1,1),(1,1,2),(2,2),(4)$. The joint multiplicities are
$\begin{pmatrix}0&0&0&1\\2&6&7&4\\3&11&18&8\\2&4&3&4\\1&5&7&6\end{pmatrix}$.
Exactly 15 primes have matching patterns; the first completely splitting primes are 83
and 29, respectively, with no simultaneous complete splitting in this interval.

Source: P. Stevenhagen and H. W. Lenstra, Jr., *Chebotarëv and his density theorem*,
The Mathematical Intelligencer 18 (1996), no. 2, 26–37,
[p. 32, comparison of the five quartics](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/art.pdf#page=7). -/
public theorem joint_frobenius_degrees_of_two_quartics_through_prime_499 :
    (∀ p:ℕ,p≤499 → (p.Prime ↔ ∃ i,primes i=p)) ∧
    (∀ (i:I) (b:Bool),((factors i b).map (poly i)).prod=target i b ∧ ∀ f∈factors i b,
      (poly i f).Monic ∧ Irreducible (poly i f) ∧ (poly i f).natDegree=f.1) ∧
    (∀ (i:I) (b:Bool),Set.InjOn (poly i) {f | f∈factors i b}) ∧
    (∀ (a:Fin 5) (b:Fin 4),(Finset.univ.filter fun i:I => pattern i false=partA a.castSucc ∧
      pattern i true=partB b.castSucc).card=census a b) ∧
    (∀ i:I,(pattern i false=[] ↔ primes i=283) ∧ (pattern i true=[] ↔ primes i=2 ∨ primes i=5)) ∧
    (Finset.univ.filter fun i:I => pattern i false≠[] ∧ pattern i true≠[]).card=92 ∧
    (∀ i:I,¬(pattern i false=[1,1,1,1] ∧ pattern i true=[1,1,1,1])) ∧
    (Finset.univ.filter fun i:I => pattern i false=pattern i true).card=15 ∧
    (∀ i:I,(pattern i false=[1,1,1,1] → 83≤primes i) ∧ (pattern i true=[1,1,1,1] → 29≤primes i)) ∧
    (∃ i:I,primes i=83 ∧ pattern i false=[1,1,1,1]) ∧ (∃ i:I,primes i=29 ∧ pattern i true=[1,
      1,1,1]) := by
  refine ⟨coverage,fact,recoverAll,?_⟩; decide +kernel
end MetaMathlibExt
