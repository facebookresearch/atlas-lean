/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ZagierTwists
open Finset
/-- **Index set** for the nine primes. -/
public abbrev I := Fin 9
/-- **The nine primes** $13,37,61,73,97,109,157,181,193$; the theorem proves that they are the
primes $p<200$ with $p\equiv1\pmod{12}$. -/
public def primes : I → ℕ := ![13,37,61,73,97,109,157,181,193]
/-- **Each listed number is prime**, checked by the kernel. -/
public instance primeFact (i : I) : Fact (primes i).Prime := ⟨(by decide +kernel : ∀ i:I,
    (primes i).Prime) i⟩
/-- **The field** $\mathbb Z/p$ for the $i$-th prime $p$. -/
public abbrev K (i : I) := ZMod (primes i)
/-- **The chosen base residues** $2,2,2,5,5,6,5,2,5$; the theorem proves that each is the least
primitive residue modulo its prime. -/
public def base : I → ℕ := ![2,2,2,5,5,6,5,2,5]
/-- **Right-hand side of the two curves**: `rhs i u x false` $=x^3+ux$ and `rhs i u x true`
$=x^3+u$. -/
public def rhs (i : I) (u x : K i) (sextic : Bool) := x^3+(if sextic then u else u*x)
/-- **Number of projective points** of $y^2=$ `rhs i u x b` over $\mathbb Z/p$: the affine
solutions plus one for the point at infinity. -/
public def points (i : I) (u : K i) (sextic : Bool) := 1+((univ : Finset (K i × K i)).filter
  (fun xy => xy.2^2=rhs i u xy.1 sextic)).card
/-- **The trace** $p+1-$ `points i u b`. -/
public def trace (i : I) (u : K i) (b : Bool) := (primes i:ℤ)+1-(points i u b:ℤ)
/-- **The pair of traces** for $y^2=x^3+ux$ and $y^2=x^3+u$ at the same $u$. -/
public def pair (i : I) (u : K i) := (trace i u false,trace i u true)
private def pair13 : Fin 12 → ℤ × ℤ := ![(-6,2),(4,-5),(6,-7),(-4,-2),(-6,5),(4,7),(6,2),(-4,
    -5),(-6,-7),(4,-2),(6,5),(-4,7)]
private def sq13 : Array ℕ := #[1,2,0,2,2,0,0,0,0,2,2,0,2]
private def pair37 : Fin 12 → ℤ × ℤ := ![(2,-10),(-12,-11),(-2,-1),(12,10),(2,11),(-12,1),(-2,
    -10),(12,-11),(2,-1),(-12,10),(-2,11),(12,1)]
private def sq37 : Array ℕ := #[1,2,0,2,2,0,0,2,0,2,2,2,2,0,0,0,2,0,0,0,0,2,0,0,0,2,2,2,2,0,2,
    0,0,2,2,0,2]
private def pair61 : Fin 12 → ℤ × ℤ := ![(10,14),(-12,1),(-10,-13),(12,-14),(10,-1),(-12,13),
    (-10,14),(12,1),(10,-13),(-12,-14),(-10,-1),(12,13)]
private def sq61 : Array ℕ := #[1,2,0,2,2,2,0,0,0,2,0,0,2,2,2,2,2,0,0,2,2,0,2,0,0,2,0,2,0,0,0,
    0,0,0,2,0,2,0,0,2,0,2,2,
    0,0,2,2,2,2,2,0,0,2,0,0,0,2,2,2,0,2]
private def pair73 : Fin 12 → ℤ × ℤ := ![(-6,-10),(-16,-17),(6,-7),(16,10),(-6,17),(-16,7),(6,
    -10),(16,-17),(-6,-7),(-16,10),(6,17),(16,7)]
private def sq73 : Array ℕ := #[1,2,2,2,2,0,2,0,2,2,0,0,2,0,0,0,2,0,2,2,0,0,0,2,2,2,0,2,0,0,0,
    0,2,0,0,2,2,2,2,0,0,2,0,
    0,0,0,2,0,2,2,2,0,0,0,2,2,0,2,0,0,0,2,0,0,2,2,0,2,0,2,2,2,2]
private def pair97 : Fin 12 → ℤ × ℤ := ![(18,14),(8,19),(-18,5),(-8,-14),(18,-19),(8,-5),(-18,
    14),(-8,19),(18,5),(8,-14),(-18,-19),(-8,-5)]
private def sq97 : Array ℕ := #[1,2,2,2,2,0,2,0,2,2,0,2,2,0,0,0,2,0,2,0,0,0,2,0,2,2,0,2,0,0,0,
    2,2,2,0,2,2,0,0,0,0,0,0,
    2,2,0,0,2,2,2,2,0,0,2,2,0,0,0,0,0,0,2,2,0,2,2,2,0,0,0,2,0,2,2,0,2,0,0,0,2,0,2,0,0,0,2,
    2,0,2,2,0,2,0,2,2,2,2]
private def pair109 : Fin 12 → ℤ × ℤ := ![(-6,2),(20,19),(6,17),(-20,-2),(-6,-19),(20,-17),(6,
    2),(-20,19),(-6,17),(20,-2),(6,-19),(-20,-17)]
private def sq109 : Array ℕ := #[1,2,0,2,2,2,0,2,0,2,0,0,2,0,0,2,2,0,0,0,2,2,2,0,0,2,2,2,2,2,
    0,2,0,0,2,2,2,0,2,0,0,0,0,
    2,0,2,2,0,2,2,0,0,0,0,0,0,0,0,0,0,2,2,0,2,2,0,2,0,0,0,0,2,0,2,2,2,0,0,2,0,2,2,2,2,2,0,
    0,2,2,2,0,0,0,2,2,0,0,2,0,0,2,0,2,0,2,2,2,0,2]
private def pair157 : Fin 12 → ℤ × ℤ := ![(-22,14),(-12,25),(22,11),(12,-14),(-22,-25),(-12,
    -11),(22,14),(12,25),(-22,11),(-12,-14),(22,-25),(12,-11)]
private def sq157 : Array ℕ := #[1,2,0,2,2,0,0,0,0,2,2,2,2,2,2,0,2,2,0,2,0,0,0,0,0,2,0,2,0,0,
    2,2,0,2,0,2,2,2,0,2,2,0,2,
    0,2,0,2,2,2,2,0,2,2,0,0,0,2,2,2,0,0,0,0,0,2,0,0,2,2,0,0,2,0,0,0,2,2,0,0,0,0,2,2,0,0,0,
    2,0,0,2,2,0,0,2,0,0,0,0,0,2,2,2,0,0,0,2,2,0,2,2,2,2,0,2,0,2,0,2,2,0,2,2,2,0,2,0,2,2,0,
    0,2,0,2,0,0,0,0,0,2,0,2,2,0,2,2,2,2,2,2,0,0,0,0,2,2,0,2]
private def pair181 : Fin 12 → ℤ × ℤ := ![(18,26),(20,7),(-18,-19),(-20,-26),(18,-7),(20,19),
    (-18,26),(-20,7),(18,-19),(20,-26),(-18,-7),(-20,19)]
private def sq181 : Array ℕ := #[1,2,0,2,2,2,0,0,0,2,0,2,2,2,2,2,2,0,0,0,2,0,0,0,0,2,0,2,0,2,
    0,0,0,2,2,0,2,2,2,2,0,0,2,
    2,2,2,2,0,2,2,0,0,2,0,0,2,2,0,0,2,2,0,2,0,2,2,0,2,0,0,2,0,0,2,0,2,0,0,0,2,2,2,2,0,0,0,
    0,2,0,0,0,0,0,0,2,0,0,0,0,2,2,2,2,0,0,0,2,0,2,0,0,2,0,0,2,0,2,2,0,2,0,2,2,0,0,2,2,0,0,
    2,0,0,2,2,0,2,2,2,2,2,0,0,2,2,2,2,0,2,2,0,0,0,2,0,2,0,2,0,0,0,0,2,0,0,0,2,2,2,2,2,2,0,
    2,0,0,0,2,2,2,0,2]
private def pair193 : Fin 12 → ℤ × ℤ := ![(-14,2),(-24,-23),(14,-25),(24,-2),(-14,23),(-24,
    25),(14,2),(24,-23),(-14,-25),(-24,-2),(14,23),(24,25)]
private def sq193 : Array ℕ := #[1,2,2,2,2,0,2,2,2,2,0,0,2,0,2,0,2,0,2,0,0,2,0,2,2,2,0,2,2,0,
    0,2,2,0,0,0,2,0,0,0,0,0,2,
    2,0,0,2,0,2,2,2,0,0,0,2,2,2,0,0,2,0,0,2,2,2,2,0,2,0,2,0,0,2,0,0,2,0,0,0,0,0,2,0,2,2,2,
    2,0,0,0,0,0,2,2,0,2,2,2,2,0,2,2,0,0,0,0,0,2,2,2,2,0,2,0,0,0,0,0,2,0,0,2,0,0,2,0,2,0,2,
    2,2,2,0,0,2,0,0,2,2,2,0,0,0,2,2,2,0,2,0,0,2,2,0,0,0,0,0,2,0,0,0,2,2,0,0,2,2,0,2,2,2,0,
    2,0,0,2,0,2,0,2,0,2,0,0,2,2,2,2,0,2,2,2,2]
/-- **Table of the twelve joint traces** at each prime: `answer i s` is the pair of traces at
$u=g^s$ for the base $g$ = `base i`; the theorem proves this for every exponent read modulo 12. -/
public def answer : I → Fin 12 → ℤ × ℤ := ![pair13,pair37,pair61,pair73,pair97,pair109,
    pair157,pair181,pair193]
private def sq (i : I) (x : K i) : ℕ := ((![sq13,sq37,sq61,sq73,sq97,sq109,sq157,sq181,sq193]:I →
    Array ℕ) i).getD x.val 0
private lemma fast (i : I) (u : K i) (b : Bool) : trace i u b=(primes i:ℤ)-(∑ x:K i,sq i
    (rhs i u x b):ℕ) := by
  have h (x:K i) : (univ.filter (fun y:K i => y^2=x)).card=sq i x :=
    (by decide +kernel : ∀ (i:I) (x:K i),(univ.filter (fun y:K i => y^2=x)).card=sq i x) i x
  have eq : ((univ : Finset (K i × K i)).filter (fun v => v.2^2=rhs i u v.1 b)).card=
      ∑ x:K i,(univ.filter (fun y:K i => y^2=rhs i u x b)).card := by
    simp_rw [Finset.card_filter]; rw [Fintype.sum_prod_type]
  unfold trace points; rw [eq]; simp_rw [h]; push_cast; ring
private def calcT (i : I) (u : K i) (b : Bool) := (primes i:ℤ)-(∑ x:K i,sq i (rhs i u x b):ℕ)
/-- **Exponents** $0,\dots,p-2$ for the $i$-th prime $p$. -/
public abbrev J (i : I) := Fin (primes i-1)
/-- **Primitive residue**: every nonzero residue modulo the $i$-th prime is a power of $a$. -/
public def primitive (i : I) (a : ℕ) := ∀ u:K i,u≠0 → ∃ j:J i,(a:K i)^j.val=u
private def log13 : Array ℕ := #[0,0,1,4,2,9,5,11,3,8,10,7,6]
private def missing13 : Array ℕ := #[2,2]
private def log37 : Array ℕ := #[0,0,1,26,2,23,27,32,3,16,24,30,28,11,33,13,4,7,17,35,25,22,
    31,15,29,10,12,6,34,21,14,
    9,5,20,8,19,18]
private def missing37 : Array ℕ := #[2,2]
private def log61 : Array ℕ := #[0,0,1,6,2,22,7,49,3,12,23,15,8,40,50,28,4,47,13,26,24,55,16,
    57,9,44,41,18,51,35,29,59,
    5,21,48,11,14,39,27,46,25,54,56,43,17,34,58,20,10,38,45,53,42,33,19,37,52,32,36,31,30]
private def missing61 : Array ℕ := #[2,2]
private def log73 : Array ℕ := #[0,0,8,6,16,1,14,33,24,12,9,55,22,59,41,7,32,21,20,62,17,39,
    63,46,30,2,67,18,49,35,15,
    11,40,61,29,34,28,64,70,65,25,4,47,51,71,13,54,31,38,66,10,27,3,53,26,56,57,68,43,5,
    23,58,19,45,48,60,69,50,37,52,42,44,36]
private def missing73 : Array ℕ := #[2,2,3,2,3]
private def log97 : Array ℕ := #[0,0,34,70,68,1,8,31,6,44,35,86,42,25,65,71,40,89,78,81,69,5,
    24,77,76,2,59,18,3,13,9,
    46,74,60,27,32,16,91,19,95,7,85,39,4,58,45,15,84,14,62,36,63,93,10,52,87,37,55,47,67,
    43,64,80,75,12,26,94,57,61,51,66,11,50,28,29,72,53,21,33,30,41,88,23,17,73,90,38,83,
    92,54,79,56,49,20,22,82,48]
private def missing97 : Array ℕ := #[2,2,5,5,2]
private def log109 : Array ℕ := #[0,0,57,52,6,76,1,40,63,104,25,83,58,67,97,20,12,93,53,75,82,
    92,32,33,7,44,16,48,46,34,
    77,14,69,27,42,8,2,5,24,11,31,45,41,30,89,72,90,17,64,80,101,37,73,49,105,51,103,19,
    91,47,26,10,71,36,18,35,84,95,99,85,65,78,59,56,62,96,81,15,68,23,88,100,102,70,98,61,
    87,86,38,28,21,107,39,66,74,43,13,4,29,79,50,9,94,55,22,60,106,3,54]
private def missing109 : Array ℕ := #[2,2,3,2,2,2]
private def log157 : Array ℕ := #[0,0,141,82,126,1,67,147,111,8,142,28,52,26,132,83,96,40,149,
    124,127,73,13,135,37,2,11,
    90,117,129,68,62,81,110,25,148,134,116,109,108,112,21,58,113,154,9,120,92,22,138,143,
    122,152,59,75,29,102,50,114,45,53,85,47,155,66,27,95,72,10,61,133,20,119,121,101,84,
    94,19,93,15,97,16,6,23,43,41,98,55,139,88,150,17,105,144,77,125,7,131,123,36,128,24,
    107,153,137,74,44,65,60,100,14,42,87,76,35,136,99,34,30,31,38,56,70,103,32,3,140,146,
    51,39,12,89,80,115,57,91,151,49,46,71,118,18,5,54,104,130,106,64,86,33,69,145,79,48,4,
    63,78]
private def missing157 : Array ℕ := #[2,2,3,2,2]
private def log181 : Array ℕ := #[0,0,1,56,2,156,57,15,3,112,157,62,58,164,16,32,4,175,113,
    135,158,71,63,53,59,132,165,
    168,17,48,33,99,5,118,176,171,114,26,136,40,159,83,72,20,64,88,54,13,60,30,133,51,166,
    97,169,38,18,11,49,36,34,125,100,127,6,140,119,102,177,109,172,129,115,80,27,8,137,77,
    41,142,160,44,84,121,73,151,21,104,65,145,89,179,55,155,14,111,61,163,31,174,134,70,
    52,131,167,47,98,117,170,25,39,82,19,87,12,29,50,96,37,10,35,124,126,139,101,108,128,
    79,7,76,141,43,120,150,103,144,178,154,110,162,173,69,130,46,116,24,81,86,28,95,9,123,
    138,107,78,75,42,149,143,153,161,68,45,23,85,94,122,106,74,148,152,67,22,93,105,147,
    66,92,146,91,90]
private def missing181 : Array ℕ := #[2,2]
private def log193 : Array ℕ := #[0,0,34,84,68,1,118,104,102,168,35,183,152,141,138,85,136,31,
    10,145,69,188,25,162,186,
    2,175,60,172,123,119,82,170,75,65,105,44,5,179,33,103,151,30,24,59,169,4,29,28,16,36,
    115,17,77,94,184,14,37,157,148,153,47,116,80,12,142,109,18,99,54,139,177,78,91,39,86,
    21,95,67,167,137,144,185,122,64,32,58,15,93,147,11,53,38,166,63,146,62,158,50,159,70,
    134,149,107,51,189,111,154,128,160,26,89,48,41,71,163,191,117,182,135,187,174,81,43,
    150,3,114,13,46,108,176,20,143,57,52,61,133,110,88,190,173,113,19,132,112,124,125,100,
    73,155,120,126,55,7,129,83,101,140,9,161,171,74,178,23,27,76,156,79,98,90,66,121,92,
    165,49,106,127,40,181,42,45,56,87,131,72,6,8,22,97,164,180,130,96]
private def missing193 : Array ℕ := #[2,2,5,2,2]
private instance neLen (i : I) : NeZero (primes i-1) := ⟨(by decide +kernel : ∀ i:I,primes i-1≠0) i⟩
private def lookup (i : I) (u : K i) : J i := Fin.ofNat _ (((![log13,log37,log61,log73,log97,
    log109,log157,log181,log193]:I → Array ℕ) i).getD u.val 0)
private def missing (i : I) (a : ℕ) : K i := (((![missing13,missing37,missing61,missing73,
    missing97,missing109,missing157,missing181,missing193]:I → Array ℕ) i).getD a 0:ℕ)
private lemma valid (i : I) (u : K i) (ne : u ≠ 0) : (base i:K i) ^ (lookup i u).val = u :=
  (by decide +kernel : ∀ (i:I) (u:K i),u≠0 → (base i:K i)^(lookup i u).val=u) i u ne
private lemma leastBase (i : I) : primitive i (base i) ∧ ∀ a:Fin (base i),¬primitive i a.val := by
  refine ⟨fun u h => ⟨lookup i u,valid i u h⟩,?_⟩
  intro a h
  have v := (by decide +kernel : ∀ (i:I) (a:Fin (base i)),missing i a.val≠0 ∧ ∀ j:J i,
    (a.val:K i)^j.val≠missing i a.val) i a
  obtain ⟨j,e⟩:=h (missing i a.val) v.1; exact v.2 j e
private lemma scale (i : I) (u h : K i) (hn : h ≠ 0)
    (b : Bool) : points i (u*h^12) b=points i u b := by
  let a:K i:=if b then h^4 else h^6
  let c:K i:=if b then h^6 else h^9
  have a0:a≠0 := by cases b <;> simp [a,hn]
  have c0:c≠0 := by cases b <;> simp [c,hn]
  have eq (x:K i) : rhs i (u*h^12) (a*x) b=c^2*rhs i u x b := by cases b <;> simp [rhs,a,c] <;> ring
  unfold points; congr 1; symm; apply Finset.card_bij (fun xy _ => (a*xy.1,c*xy.2))
  · intro xy hx; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; dsimp only
    rw [eq,mul_pow,(mem_filter.mp hx).2]
  · intro x hx y hy e; have ex:=congrArg Prod.fst e; have ey:=congrArg Prod.snd e
    exact Prod.ext (mul_left_cancel₀ a0 ex) (mul_left_cancel₀ c0 ey)
  · rintro ⟨x,y⟩ hy; refine ⟨(x/a,y/c),?_,?_⟩
    · apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; dsimp only
      apply mul_left_cancel₀ (pow_ne_zero 2 c0)
      rw [←eq,mul_div_cancel₀ x a0,←mul_pow,mul_div_cancel₀ y c0]; exact (mem_filter.mp hy).2
    · simp [mul_div_cancel₀ _ a0,mul_div_cancel₀ _ c0]
private lemma at0 : ∀ k:Fin 12, let u:=(base 0:K 0)^k.val
(calcT 0 u false,calcT 0 u true)=answer 0 k := by decide +kernel
private lemma at1 : ∀ k:Fin 12, let u:=(base 1:K 1)^k.val
(calcT 1 u false,calcT 1 u true)=answer 1 k := by decide +kernel
private lemma at2 : ∀ k:Fin 12, let u:=(base 2:K 2)^k.val
(calcT 2 u false,calcT 2 u true)=answer 2 k := by decide +kernel
private lemma at3 : ∀ k:Fin 12, let u:=(base 3:K 3)^k.val
(calcT 3 u false,calcT 3 u true)=answer 3 k := by decide +kernel
private lemma at4 : ∀ k:Fin 12, let u:=(base 4:K 4)^k.val
(calcT 4 u false,calcT 4 u true)=answer 4 k := by decide +kernel
private lemma at5 : ∀ k:Fin 12, let u:=(base 5:K 5)^k.val
(calcT 5 u false,calcT 5 u true)=answer 5 k := by decide +kernel
private lemma at6 : ∀ k:Fin 12, let u:=(base 6:K 6)^k.val
(calcT 6 u false,calcT 6 u true)=answer 6 k := by decide +kernel
set_option maxHeartbeats 800000 in
-- Compare the two point counts for all twelve twist classes of this prime field.
private lemma at7 : ∀ k:Fin 12, let u:=(base 7:K 7)^k.val
(calcT 7 u false,calcT 7 u true)=answer 7 k := by decide +kernel
set_option maxHeartbeats 800000 in
-- Compare the two point counts for all twelve twist classes of this prime field.
private lemma at8 : ∀ k:Fin 12, let u:=(base 8:K 8)^k.val
(calcT 8 u false,calcT 8 u true)=answer 8 k := by decide +kernel
private lemma cases12 (i : I) (j : Fin 12) : let u:=(base i:K i) ^ j.val
(calcT i u false,calcT i u true)=answer i j := by
  fin_cases i
  · exact at0 _
  · exact at1 _
  · exact at2 _
  · exact at3 _
  · exact at4 _
  · exact at5 _
  · exact at6 _
  · exact at7 _
  · exact at8 _
private lemma classes (i : I) (j : J i) : pair i ((base i:K i)^j.val)=answer i
    (Fin.ofNat 12 j.val) := by
  let s:=Fin.ofNat 12 j.val; let h:K i:=(base i:K i)^(j.val/12)
  have base0:(base i:K i)≠0 := (by decide +kernel : ∀ i:I,(base i:K i)≠0) i
  have h0:h≠0 := pow_ne_zero _ base0
  have eq:(base i:K i)^j.val=(base i:K i)^s.val*h^12 := by
    unfold h; rw [←pow_mul,←pow_add]; congr 1; dsimp [s,Fin.ofNat]; omega
  unfold pair trace; rw [eq,scale _ _ _ h0 false,scale _ _ _ h0 true]
  change (trace _ _ _,trace _ _ _)=_
  rw [fast,fast]; exact cases12 i s
private lemma fibers (i : I) (s : Fin 12) : ((univ.erase 0).filter (fun u:K i => pair i u=answer
    i s)).card=(primes i-1)/12 := by
  have eq : (univ.erase 0).filter (fun u:K i => pair i u=answer i s)=(univ.erase 0).filter
      (fun u:K i => answer i (Fin.ofNat 12 (lookup i u).val)=answer i s) := by
    apply Finset.filter_congr; intro u hu; have ne: u≠0 := (mem_erase.mp hu).1
    have v:=classes i (lookup i u); rw [valid i u ne] at v; rw [v]
  rw [eq]; exact (by decide +kernel : ∀ (i:I) (s:Fin 12),((univ.erase 0).filter
    (fun u:K i => answer i (Fin.ofNat 12 (lookup i u).val)=answer i s)).card=(primes i-1)/12) i s
end ZagierTwists
open ZagierTwists

/-- **Joint quartic and sextic twist traces at primes under two hundred.**
Let $p<200$ be prime with $p\equiv1\pmod {12}$. For the same nonzero parameter $u$
count the points, including infinity, on $y^2=x^3+ux$ and $y^2=x^3+u$. For
$p=13,37,61,73,97,109,157,181,193$, the least primitive residues are respectively
$2,2,2,5,5,6,5,2,5$. Writing $u=g^j$, the first trace depends on $j\bmod4$ and the
second on $j\bmod6$. All twelve joint traces are distinct, each occurs $(p-1)/12$
times, and the two traces never equal one another. At 193 the first four pairs are
$(-14,2),(-24,-23),(14,-25),(24,-2)$.

Source: D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular
Forms*, Universitext, Springer (2008),
[§6.4, Proposition 29, eq. (103) and the following paragraph, pp. 91–92](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=91). -/
public theorem joint_quartic_and_sextic_twist_traces_at_primes_below_two_hundred :
    (∀ p:Fin 200, (p.val.Prime ∧ p.val%12=1) ↔ ∃ i,primes i=p.val) ∧
    (∀ i:I, primitive i (base i) ∧ ∀ a:Fin (base i),¬primitive i a.val) ∧
    (∀ (i:I) (j:J i),pair i ((base i:K i)^j.val)=answer i (Fin.ofNat 12 j.val)) ∧
    (∀ i:I,Function.Injective (answer i) ∧ ∀ s:Fin 12,(answer i s).1≠(answer i s).2) ∧
    (∀ (i:I) (s:Fin 12),((Finset.univ.erase 0).filter (fun u:K i => pair i u=answer i
      s)).card=(primes i-1)/12) ∧
    (∀ (i:I) (s t:Fin 12), (s.val%4=t.val%4 → (answer i s).1=(answer i t).1) ∧
      (s.val%6=t.val%6 → (answer i s).2=(answer i t).2)) := by
  exact ⟨by decide +kernel,leastBase,classes,by decide +kernel,fibers,by decide +kernel⟩
end MetaMathlibExt
