/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FriendlyPrimeCycles
/-- Indices of the twenty-five primes below $100$. -/
public abbrev I := Fin 25
/-- The primes below $100$, in increasing order. -/
public def primeAt : I → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97]
/-- Each `primeAt i` is prime. -/
public instance primeFact (i : I) : Fact (primeAt i).Prime :=
  ⟨(by decide +kernel : ∀ i : I, (primeAt i).Prime) i⟩
/-- Table of the pre-periods of the triples modulo `primeAt i`. -/
public def first : I → ℕ := ![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
/-- Table of the least periods of the triples modulo `primeAt i`. -/
public def period : I → ℕ := ![1, 6, 20, 6, 10, 12, 16, 18, 22, 28, 15, 36, 40, 42, 46, 52,
    58, 60, 66, 70, 72, 39, 82, 88, 96]
/-- Table of the numbers of zero terms in one period modulo `primeAt i`. -/
public def zeros : I → ℕ := ![0, 2, 4, 1, 0, 0, 1, 0, 0, 2, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2,
    1, 0, 0, 3]
/-- Triples of consecutive terms. -/
public abbrev V (A : Type*) := A × A × A
/-- One step of the recurrence: $(x,y,z)\mapsto(y,z,4z+11y-30x)$. -/
public def step {A : Type*} [CommRing A] (s : V A) : V A :=
  (s.2.1, s.2.2, 4*s.2.2+11*s.2.1-30*s.1)
/-- The triple $(c_{n+1},c_{n+2},c_{n+3})$ in a commutative ring, starting from $(1,1,1)$. -/
public def state (A : Type*) [CommRing A] : ℕ → V A
  | 0 => (1,1,1)
  | n+1 => step (state A n)
/-- The integer term $c_{n+1}$. -/
public def term (n : ℕ) : ℤ := (state ℤ n).1
private lemma relation (n : ℕ) : term (n+3)=4*term (n+2)+11*term (n+1)-30*term n := rfl
private def formula (n : ℕ) : ℤ := 32*2^n+3*(-3)^n-5*5^n
private lemma fm (n : ℕ) : 30*term n=formula n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _|n; · decide +kernel
    rcases n with _|n; · decide +kernel
    rcases n with _|n; · decide +kernel
    have h0:=ih n (by omega); have h1:=ih (n+1) (by omega); have h2:=ih (n+2) (by omega)
    rw [relation]; unfold formula at *
    simp only [pow_succ] at h1 h2 ⊢; linear_combination 4*h2+11*h1-30*h0
/-- The triple `state` in `ZMod (primeAt i)`. -/
public abbrev orbit (i : I) (n : ℕ) := state (ZMod (primeAt i)) n
private lemma red (i : I) (n : ℕ) : (term n : ZMod (primeAt i))=(orbit i n).1 := by
  have e : (Int.castRingHom (ZMod (primeAt i)) (state ℤ n).1,
      Int.castRingHom (ZMod (primeAt i)) (state ℤ n).2.1,
      Int.castRingHom (ZMod (primeAt i)) (state ℤ n).2.2)=orbit i n := by
    induction n with
    | zero => simp [state,orbit]
    | succ n ih =>
      rw [show orbit i (n+1)=step (orbit i n) by rfl,←ih]
      simp [state,step]
  exact congrArg Prod.fst e
private def cycleTest (i : I) : Prop := 0<period i ∧ orbit i (first i+period i)=orbit i (first i) ∧
    ((List.range (first i+period i)).map (orbit i)).Nodup ∧
    ((List.range (period i)).filter (fun k => (orbit i (first i+k)).1=0)).length=zeros i
private instance testDec (i : I) : Decidable (cycleTest i) := by unfold cycleTest; infer_instance
private lemma tests : ∀ i : I, cycleTest i := by decide +kernel
private lemma returning (i : I) (k : ℕ) : orbit i (first i+k+period i)=orbit i (first i+k) := by
  induction k with
  | zero => simpa using (tests i).2.1
  | succ k ih =>
    rw [show first i+(k+1)+period i=(first i+k+period i)+1 by omega]
    exact congrArg step ih
private lemma minimal (i : I) (j k : ℕ) (hj : j < k) (hk : k < first i + period i) : orbit i
    j≠orbit i k := by
  have nd:((List.range (first i+period i)).map (orbit i)).Nodup := (tests i).2.2.1
  have h:=List.pairwise_iff_getElem.mp nd (i:=j) (j:=k) (by simpa using hj.trans hk)
    (by simpa using hk) hj
  simpa using h
end FriendlyPrimeCycles
open FriendlyPrimeCycles

/-- **Periods and zero terms of a three-root recurrence at small primes.**
Let $c_1=c_2=c_3=1$ and $c_{n+3}=4c_{n+2}+11c_{n+1}-30c_n$. For each prime
$p<100$, take successive triples modulo $p$. Only 3 and 5 have a transient step, one
each. The least period is $p-1$ except at $3,5,31,79$, where it is respectively
$6,20,15,39$. The periodic part has no zero exactly at
$2,11,13,19,23,31,37,43,53,67,71,83,89$. It has four zeros at 5 and three at 97.
Over the integers, $30c_{n+1}=32\cdot2^n+3(-3)^n-5\cdot5^n$ for every $n\ge0$.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 49, exercises 49.10(c) and 49.11(c), p. 450](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=41). -/
public theorem periods_and_zero_terms_of_a_three_root_recurrence_at_small_primes :
    (∀ n : ℕ, 30*term n=32*2^n+3*(-3)^n-5*5^n) ∧
    (∀ p : Fin 100, p.val.Prime ↔ ∃ i, primeAt i=p.val) ∧
    (∀ (i : I) (n : ℕ), (term n : ZMod (primeAt i))=(orbit i n).1) ∧
    (∀ (i : I) (k : ℕ), orbit i (first i+k+period i)=orbit i (first i+k)) ∧
    (∀ (i : I) (j k : ℕ), j<k → k<first i+period i → orbit i j≠orbit i k) ∧
    (∀ i : I, 0<period i ∧ ((List.range (period i)).filter
      (fun k => (orbit i (first i+k)).1=0)).length=zeros i) ∧
    (∀ i : I, (first i=if primeAt i∈[3,5] then 1 else 0) ∧
      (period i=match primeAt i with | 3 => 6 | 5 => 20 | 31 => 15 | 79 => 39 | p => p-1) ∧
      (zeros i=0 ↔ primeAt i∈[2,11,13,19,23,31,37,43,53,67,71,83,89]) ∧
      (primeAt i=5 → zeros i=4) ∧ (primeAt i=97 → zeros i=3)) := by
  exact ⟨fm,by decide +kernel,red,returning,minimal,fun i => ⟨(tests i).1,(tests i).2.2.2⟩,
    by decide +kernel⟩
end MetaMathlibExt
