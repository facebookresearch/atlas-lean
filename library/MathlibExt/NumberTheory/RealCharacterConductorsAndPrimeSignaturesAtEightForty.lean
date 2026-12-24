/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ElkiesSigns
open Finset
public abbrev K := ZMod 840
public abbrev I := Fin 32
public abbrev J := Fin 5
public def place : J → ℕ := ![4,8,3,5,7]
private instance placeNe (j : J) : NeZero (place j) := ⟨(by decide : ∀ j : J, place j ≠ 0) j⟩
public abbrev L (j : J) := ZMod (place j)
public def positive : J → List ℕ := ![[1],[1,7],[1],[1,4],[1,2,4]]
public def localSign (j : J) (v : L j) : ℤ :=
  if ¬v.val.Coprime (place j) then 0 else if v.val ∈ positive j then 1 else -1
public def chosen (m : I) (j : J) := (m.val.testBit j.val).toNat
private def red (j : J) := ZMod.castHom ((by decide : ∀ j : J, place j ∣ 840) j) (L j)
public def good (v : K) : Bool := decide (v.val.Coprime 840)
private lemma unit (v : K) : good v ↔ IsUnit v := by
  simp only [good,decide_eq_true_eq]; simpa using (ZMod.isUnit_iff_coprime v.val 840).symm
public def productSign (m : I) (x : K) : ℤ := ∏ j : J, localSign j (red j x) ^ chosen m j
public def eval (m : I) (x : K) : ℤ := if good x then productSign m x else 0
private lemma local_mul (j : J) (x y : L j) : localSign j (x*y) = localSign j x * localSign j y :=
  (by decide +kernel : ∀ (j : J) (x y : L j), localSign j (x*y) = localSign j x * localSign j
    y) j x y
private lemma emul (m : I) (x y : K) : eval m (x*y) = eval m x * eval m y := by
  by_cases X : good x <;> by_cases Y : good y
  · have G := (unit _).mpr (((unit _).mp X).mul ((unit _).mp Y))
    simp only [eval, G, X, Y, ite_true, productSign, map_mul, local_mul, mul_pow, prod_mul_distrib]
  all_goals
    have ng : ¬good (x*y) := by
      intro g; have H := (unit _).mp g
      have A := (unit x).mpr (isUnit_of_mul_isUnit_left H)
      have B := (unit y).mpr (isUnit_of_mul_isUnit_right H)
      contradiction
    simp [eval,ng,X,Y]
public def character (m : I) : DirichletCharacter ℝ 840 :=
  { toFun := fun x => (eval m x : ℝ)
    map_one' := by exact_mod_cast ((by decide +kernel : ∀ m : I, eval m 1 = 1) m)
    map_mul' := fun x y => by exact_mod_cast emul m x y
    map_nonunit' := fun x h => by simp [eval,show ¬good x from fun g => h ((unit x).mp g)] }
public def primes : J → K := ![11,13,17,19,23]
private def bits (m : I) (j : J) : Bool := decide (eval m (primes j) = -1)
public noncomputable def sig (χ : DirichletCharacter ℝ 840) (j : J) : Bool := decide (χ
    (primes j) = -1)
private lemma unitValues (χ : DirichletCharacter ℝ 840) (x : K) (hx : good x) : χ x = 1 ∨
    χ x = -1 := by
  have h := (by decide +kernel : ∀ x : K, good x → x^12 = 1) x hx
  have E : (χ x ^ 2)^6 = 1^6 := by rw [←pow_mul]; simpa using congrArg χ h
  have q : χ x ^ 2 = 1 := (pow_left_inj₀ (sq_nonneg _) (by norm_num) (by decide : 6 ≠ 0)).mp E
  exact sq_eq_one_iff.mp q
private def unitList : List K := [1,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,
    89,97,101,103,107,109,113,121,127,131,137,139,143,149,151,157,163,167,169,173,179,181,187,
      191,193,197,199,209,211,221,223,227,229,233,239,241,247,251,253,257,263,269,271,277,281,
      283,289,293,299,307,311,313,317,319,323,331,337,341,347,349,353,359,361,367,373,377,379,
      383,389,391,397,401,403,407,409,419,421,431,433,437,439,443,449,451,457,461,463,467,473,
      479,481,487,491,493,499,503,509,517,521,523,527,529,533,541,547,551,557,559,563,569,571,
      577,583,587,589,593,599,601,607,611,613,617,619,629,631,641,643,647,649,653,659,661,667,
      671,673,677,683,689,691,697,701,703,709,713,719,727,731,733,737,739,743,751,757,761,767,
      769,773,779,781,787,793,797,799,803,809,811,817,821,823,827,829,839]
private def rt (x : K) : K := ((#[0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,
    17,0,19,0,0,0,0,0,17,0,0,0,
    13,0,1,0,0,0,23,0,0,0,0,0,23,0,0,0,0,0,11,0,23,0,0,0,0,0,23,0,0,0,13,0,17,0,0,0,0,0,
    13,0,0,0,13,0,0,0,0,0,11,0,0,0,0,0,0,0,19,0,0,0,1,0,13,0,0,0,17,0,11,0,0,0,11,0,0,0,0,
    0,0,0,11,0,0,0,0,0,19,0,0,0,13,0,0,0,0,0,13,0,19,0,0,0,1,0,0,0,0,0,23,0,11,0,0,0,0,0,
    23,0,0,0,0,0,11,0,0,0,17,0,13,0,0,0,23,0,0,0,0,0,13,0,17,0,0,0,0,0,1,0,0,0,17,0,1,0,0,
    0,1,0,23,0,0,0,0,0,0,0,0,0,1,0,19,0,0,0,0,0,0,0,0,0,1,0,23,0,0,0,19,0,19,0,0,0,19,0,0,
    0,0,0,1,0,23,0,0,0,0,0,1,0,0,0,23,0,1,0,0,0,19,0,0,0,0,0,11,0,0,0,0,0,13,0,11,0,0,0,0,
    0,23,0,0,0,11,0,17,0,0,0,0,0,17,0,0,0,17,0,0,0,0,0,1,0,0,0,0,0,0,0,19,0,0,0,23,0,13,0,
    0,0,11,0,17,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,17,0,0,0,19,0,0,0,0,0,23,0,11,0,0,0,13,
    0,0,0,0,0,11,0,19,0,0,0,0,0,11,0,0,0,0,0,11,0,0,0,11,0,23,0,0,0,19,0,0,0,0,0,13,0,1,0,
    0,0,0,0,17,0,0,0,19,0,19,0,0,0,23,0,19,0,0,0,0,0,0,0,0,0,19,0,23,0,0,0,0,0,0,0,0,0,23,
    0,23,0,0,0,1,0,17,0,0,0,11,0,0,0,0,0,17,0,17,0,0,0,0,0,23,0,0,0,11,0,23,0,0,0,11,0,0,
    0,0,0,1,0,0,0,0,0,19,0,17,0,0,0,0,0,11,0,0,0,11,0,19,0,0,0,0,0,13,0,0,0,11,0,0,0,0,0,
    23,0,0,0,0,0,0,0,13,0,0,0,23,0,13,0,0,0,13,0,23,0,0,0,13,0,0,0,0,0,0,0,13,0,0,0,0,0,
    13,0,0,0,17,0,0,0,0,0,19,0,13,0,0,0,23,0,0,0,0,0,23,0,11,0,0,0,0,0,11,0,0,0,0,0,13,0,
    0,0,1,0,19,0,0,0,23,0,0,0,0,0,19,0,13,0,0,0,0,0,1,0,0,0,19,0,19,0,0,0,17,0,11,0,0,0,0,
    0,0,0,0,0,17,0,19,0,0,0,0,0,0,0,0,0,1,0,23,0,0,0,13,0,11,0,0,0,17,0,0,0,0,0,17,0,13,0,
    0,0,0,0,17,0,0,0,13,0,11,0,0,0,19,0,0,0,0,0,19,0,0,0,0,0,19,0,13,0,0,0,0,0,13,0,0,0,
    11,0,17,0,0,0,0,0,1,0,0,0,17,0,0,0,0,0,11,0,0,0,0,0,0,0,19,0,0,0,17,0,11,0,0,0,23,0,
    17,0,0,0,19,0,0,0,0,0,0,0,1,0,0,0,0,0,13,0,0,0,17,0,0,0,0,0,17,0,1,0,0,0,13,0,0,0,0,0,
    23,0,17,0,0,0,0,0,11,0,0,0,0,0,19,0,0,0,11,0,23,0,0,0,17,0,0,0,0,0,13,0,23,0,0,0,0,0,
    1,0,0,0,19,0,17,0,0,0,13,0,1,0,0,0,0,0,0,0,0,0,1] : Array ℕ).getD x.val 0 : ℕ)
private def coset (x : K) : I := Fin.ofNat 32 ((#[0,0,0,0,0,0,0,0,0,0,0,1,0,2,0,0,0,4,0,8,0,0,
    0,16,0,0,0,0,0,6,0,20,0,0,0,0,0,17,0,0,0,
    9,0,22,0,0,0,3,0,0,0,0,0,11,0,0,0,0,0,18,0,15,0,0,0,0,0,22,0,0,0,29,0,30,0,0,0,0,0,7,
    0,0,0,31,0,0,0,0,0,9,0,0,0,0,0,0,0,30,0,0,0,21,0,25,0,0,0,12,0,28,0,0,0,23,0,0,0,0,0,
    0,0,0,0,0,0,0,0,10,0,0,0,18,0,0,0,0,0,23,0,8,0,0,0,3,0,0,0,0,0,6,0,7,0,0,0,0,0,2,0,0,
    0,0,0,22,0,0,0,3,0,0,0,0,0,24,0,0,0,0,0,1,0,15,0,0,0,0,0,5,0,0,0,29,0,13,0,0,0,11,0,
    20,0,0,0,0,0,0,0,0,0,9,0,27,0,0,0,0,0,0,0,0,0,6,0,25,0,0,0,31,0,15,0,0,0,23,0,0,0,0,0,
    29,0,19,0,0,0,0,0,10,0,0,0,18,0,17,0,0,0,4,0,0,0,0,0,16,0,0,0,0,0,21,0,20,0,0,0,0,0,
    17,0,0,0,26,0,5,0,0,0,0,0,0,0,0,0,24,0,0,0,0,0,18,0,0,0,0,0,0,0,5,0,0,0,14,0,30,0,0,0,
    11,0,7,0,0,0,12,0,0,0,0,0,0,0,27,0,0,0,0,0,13,0,0,0,21,0,0,0,0,0,12,0,15,0,0,0,4,0,0,
    0,0,0,29,0,0,0,0,0,0,0,25,0,0,0,0,0,17,0,0,0,4,0,27,0,0,0,3,0,0,0,0,0,6,0,20,0,0,0,0,
    0,2,0,0,0,26,0,22,0,0,0,16,0,19,0,0,0,0,0,0,0,0,0,18,0,28,0,0,0,0,0,0,0,0,0,29,0,30,0,
    0,0,24,0,20,0,0,0,12,0,0,0,0,0,26,0,8,0,0,0,0,0,13,0,0,0,21,0,10,0,0,0,31,0,0,0,0,0,
    23,0,0,0,0,0,14,0,19,0,0,0,0,0,10,0,0,0,1,0,2,0,0,0,0,0,27,0,0,0,3,0,0,0,0,0,21,0,0,0,
    0,0,0,0,2,0,0,0,9,0,5,0,0,0,16,0,0,0,0,0,11,0,0,0,0,0,0,0,28,0,0,0,0,0,22,0,0,0,14,0,
    0,0,0,0,11,0,20,0,0,0,31,0,0,0,0,0,26,0,27,0,0,0,0,0,30,0,0,0,0,0,10,0,0,0,31,0,28,0,
    0,0,4,0,0,0,0,0,29,0,19,0,0,0,0,0,25,0,0,0,1,0,17,0,0,0,23,0,8,0,0,0,0,0,0,0,0,0,21,0,
    7,0,0,0,0,0,0,0,0,0,26,0,5,0,0,0,3,0,19,0,0,0,11,0,0,0,0,0,1,0,15,0,0,0,0,0,22,0,0,0,
    14,0,13,0,0,0,24,0,0,0,0,0,12,0,0,0,0,0,9,0,8,0,0,0,0,0,13,0,0,0,6,0,25,0,0,0,0,0,28,
    0,0,0,4,0,0,0,0,0,14,0,0,0,0,0,0,0,25,0,0,0,18,0,2,0,0,0,23,0,27,0,0,0,16,0,0,0,0,0,0,
    0,7,0,0,0,0,0,17,0,0,0,9,0,0,0,0,0,16,0,19,0,0,0,24,0,0,0,0,0,1,0,28,0,0,0,0,0,5,0,0,
    0,0,0,13,0,0,0,24,0,7,0,0,0,31,0,0,0,0,0,26,0,8,0,0,0,0,0,30,0,0,0,6,0,10,0,0,0,12,0,
    15,0,0,0,0,0,0,0,0,0,14] : Array ℕ).getD x.val 0)
private def monomial (m : I) : K := ∏ j : J, primes j ^ chosen m j
private lemma same (χ ψ : DirichletCharacter ℝ 840) (h : sig χ = sig ψ) : χ = ψ := by
  have E (j : J) : χ (primes j) = ψ (primes j) := by
    have e := congrFun h j
    have g := (by decide +kernel : ∀ j : J, good (primes j) = true) j
    change decide (χ (primes j) = -1) = decide (ψ (primes j) = -1) at e
    rcases unitValues χ _ g with a|a <;> rcases unitValues ψ _ g with b|b <;>
      rw [a,b] at e ⊢ <;> norm_num at *
  apply MulChar.ext'; intro x
  by_cases hx : good x
  · have H := (by decide +kernel : ∀ x : K, good x → good (rt x) ∧ x = rt x ^ 2 * monomial
    (coset x)) x hx
    have W (f : DirichletCharacter ℝ 840) : f (rt x)^2 = 1 := by
      rcases unitValues f _ H.1 with a|a <;> rw [a] <;> norm_num
    calc
      χ x = χ (rt x ^ 2 * monomial (coset x)) := congrArg χ H.2
      _ = ψ (rt x ^ 2 * monomial (coset x)) := by simp [monomial, map_prod, W, E]
      _ = ψ x := congrArg ψ H.2.symm
  · have H : ¬IsUnit x := fun g => hx ((unit _).mpr g)
    rw [χ.map_nonunit H, ψ.map_nonunit H]
private lemma sigChar (m : I) : sig (character m) = bits m := by
  funext j; unfold sig bits; congr 1; apply propext
  change (eval m (primes j) : ℝ) = -1 ↔ eval m (primes j) = -1
  norm_cast
private lemma spec : Function.Bijective bits := by
  constructor
  · intro a b h
    exact (by decide +kernel : ∀ a b : I, (∀ j : J, bits a j = bits b j) → a = b) a b (congrFun h)
  · exact (by decide +kernel : ∀ f : J → Bool, ∃ m : I, bits m = f)
public def conductorValue (m : I) :=
  (if chosen m 1 = 1 then 8 else if chosen m 0 = 1 then 4 else 1) *
  3 ^ chosen m 2 * 5 ^ chosen m 3 * 7 ^ chosen m 4
private lemma red_nat (j : J) (x : K) : red j x = (x.val : L j) := by
  exact (congrArg (red j) (ZMod.natCast_zmod_val x).symm).trans (map_natCast _ _)
private lemma kerEquiv (m : I) (d : ℕ) (hd : d ∣ 840) :
    (character m).FactorsThrough d ↔ ∀ x : K, good x → x.val ≡ 1 [MOD d] → eval m x = 1 := by
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  have src (u : Kˣ) : u ∈ (ZMod.unitsMap hd).ker ↔ (u : K).val ≡ 1 [MOD d] := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, ←ZMod.natCast_val,
      Units.val_one, ←Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  have tgt (u : Kˣ) : u ∈ (character m).toUnitHom.ker ↔ eval m (u : K) = 1 := by
    rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one]
    change (eval m u : ℝ) = 1 ↔ _; norm_cast
  constructor
  · intro h x hx eq; let u := ((unit x).mp hx).unit
    exact (tgt u).mp (h ((src u).mpr eq))
  · intro h u hu; exact (tgt u).mpr (h _ ((unit _).mpr u.isUnit) ((src u).mp hu))
private def divisors : List ℕ := [1,2,3,4,5,6,7,8,10,12,14,15,20,21,24,28,30,35,40,42,56,60,
    70,84,105,120,140,168,210,280,420,840]
private def witPart0 : Array ℕ := #[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
    1,1,1,11,11,19,1,11,19,43,1,
    11,1,43,31,1,43,1,1,31,71,1,43,1,1,71,1,211,1,1,1,211,1,1,1]
private def witPart1 : Array ℕ := #[11,11,13,13,11,13,29,1,11,13,29,61,61,43,1,29,61,211,1,43,
    1,61,211,253,211,1,421,1,
    211,1,421,1,13,13,13,13,31,13,29,1,31,13,29,31,61,127,1,29,31,71,1,127,1,61,71,253,
    421,1,421,1,421,1,421,1]
private def witPart2 : Array ℕ := #[11,11,1,17,11,1,29,17,11,1,29,1,41,1,1,29,1,71,41,1,113,1,
    71,1,1,1,281,1,1,281,1,1,17,
    17,19,17,31,19,29,17,31,1,29,31,41,43,1,29,31,211,41,43,113,1,211,1,211,1,281,1,211,
    281,1,1]
private def witPart3 : Array ℕ := #[13,13,13,13,41,13,43,17,41,13,43,61,41,43,1,113,61,71,41,
    43,113,61,71,253,211,1,281,1,
    211,281,421,1,11,11,13,13,11,13,113,17,11,13,113,31,41,127,1,113,31,281,41,127,113,61,
    281,253,421,1,281,1,421,281,421,1]
private def witPart4 : Array ℕ := #[13,13,13,13,1,13,43,17,1,13,43,1,1,43,73,113,1,1,1,43,113,
    1,1,253,1,1,1,337,1,1,1,1,
    11,11,13,13,11,13,71,17,11,13,71,31,1,211,73,113,31,71,1,211,113,1,71,253,211,1,1,337,
    211,1,1,1]
private def witPart5 : Array ℕ := #[11,11,19,17,11,19,29,17,11,61,29,61,61,127,73,29,61,211,1,
    127,113,61,211,337,211,1,
    421,337,211,1,421,1,17,17,31,17,31,31,29,17,31,61,29,31,61,43,73,29,31,71,1,43,113,61,
    71,337,421,1,421,337,421,1,421,1]
private def witPart6 : Array ℕ := #[11,11,13,13,11,13,29,41,11,13,29,1,41,43,73,29,1,71,41,43,
    281,1,71,253,1,1,281,337,1,
    281,1,1,13,13,13,13,31,13,29,41,31,13,29,31,41,211,73,29,31,211,41,211,281,1,211,253,
    211,1,281,337,211,281,1,1]
private def witPart7 : Array ℕ := #[19,19,19,41,41,19,71,41,41,61,71,61,41,127,73,197,61,71,
    41,127,281,61,71,337,211,1,
    281,337,211,281,421,1,11,11,31,41,11,31,43,41,11,61,43,31,41,43,73,197,31,281,41,43,
    281,61,281,337,421,1,281,337,421,281,421,1]
private def witPart8 : Array ℕ := #[13,13,13,13,31,13,1,17,31,13,1,31,41,1,73,1,31,1,41,1,1,
    61,1,1,1,241,1,1,1,1,1,1,11,
    11,13,13,11,13,43,17,11,13,43,61,41,43,73,1,61,71,41,43,1,61,71,1,211,241,1,1,211,1,1,
    1]
private def witPart9 : Array ℕ := #[11,11,31,17,11,31,29,17,11,37,29,31,41,43,73,29,31,211,41,
    43,1,241,211,253,211,241,
    421,1,211,1,421,1,17,17,19,17,41,19,29,17,41,37,29,151,41,127,73,29,151,71,41,127,1,
    241,71,253,421,241,421,1,421,1,421,1]
private def witPart10 : Array ℕ := #[11,11,13,13,11,13,29,73,11,13,29,31,61,1,73,29,31,71,241,
    1,113,61,71,1,1,241,281,1,1,
    281,1,1,13,13,13,13,61,13,29,73,61,13,29,61,61,43,73,29,61,211,241,43,113,61,211,1,
    211,241,281,1,211,281,1,1]
private def witPart11 : Array ℕ := #[23,23,31,37,31,31,43,73,31,37,43,31,101,43,73,113,31,71,
    241,43,113,241,71,253,211,241,
    281,1,211,281,421,1,11,11,19,37,11,19,113,73,11,37,113,151,101,127,73,113,151,281,241,
    127,113,241,281,253,421,241,281,1,421,281,421,1]
private def witPart12 : Array ℕ := #[19,19,19,37,31,19,43,41,31,37,43,31,41,43,193,113,31,1,
    41,43,113,61,1,253,1,241,1,337,
    1,1,1,1,11,11,37,37,11,37,71,41,11,37,71,61,41,211,193,113,61,71,41,211,113,61,71,253,
    211,241,1,337,211,1,1,1]
private def witPart13 : Array ℕ := #[11,11,13,13,11,13,29,41,11,13,29,31,41,127,193,29,31,211,
    41,127,113,241,211,337,211,
    241,421,337,211,1,421,1,13,13,13,13,41,13,29,41,41,13,29,151,41,43,193,29,151,71,41,
    43,113,241,71,337,421,241,421,337,421,1,421,1]
private def witPart14 : Array ℕ := #[11,11,19,17,11,19,29,17,11,37,29,31,61,43,193,29,31,71,
    241,43,281,61,71,253,1,241,281,
    337,1,281,1,1,17,17,37,17,61,37,29,17,61,37,29,61,61,211,193,29,61,211,241,211,281,61,
    211,253,211,241,281,337,211,281,1,1]
private def witPart15 : Array ℕ := #[13,13,13,13,31,13,71,17,31,13,71,31,101,127,193,197,31,
    71,241,127,281,241,71,337,211,
    241,281,337,211,281,421,1,11,11,13,13,11,13,43,17,11,13,43,151,101,43,193,197,151,281,
    241,43,281,241,281,337,421,241,281,337,421,281,421,1]
private def wit (n : ℕ) : ℕ := ((#[witPart0,witPart1,witPart2,witPart3,witPart4,witPart5,
    witPart6,witPart7,witPart8,
    witPart9,witPart10,witPart11,witPart12,witPart13,witPart14,witPart15] : Array
      (Array ℕ))[n/64]!).getD (n%64) 0
private def witness (m : I) (d : ℕ) : K := (wit (m.val*32+divisors.idxOf d) : ℕ)
private lemma factor (m : I) (d : ℕ) (hd : d ∣ 840) :
    (character m).FactorsThrough d ↔ conductorValue m ∣ d := by
  rw [kerEquiv m d hd]; constructor
  · intro h; by_contra bad
    have di : d ∈ divisors := (by decide +kernel : ∀ d ∈ Nat.divisors 840, d ∈ divisors) d
      (Nat.mem_divisors.mpr ⟨hd,by decide⟩)
    have v := (by decide +kernel : ∀ m : I, divisors.all (fun d => decide (¬conductorValue m ∣ d →
      good (witness m d) ∧ (witness m d).val ≡ 1 [MOD d] ∧ eval m (witness m d) ≠ 1)) = true) m
    obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp v d di) bad
    exact c (h _ a b)
  · intro dv x gx hx; unfold eval; rw [ite_eq_left gx]; unfold productSign
    apply prod_eq_one; intro j _; by_cases z : chosen m j = 0
    · rw [z,pow_zero]
    · have u := (by decide +kernel : ∀ (m : I) (j : J), chosen m j ≠ 0 →
      place j ∣ conductorValue m) m j z
      have e := hx.of_dvd (u.trans dv); rw [red_nat, (ZMod.natCast_eq_natCast_iff ..).mpr e]
      rw [Nat.cast_one, (by decide +kernel : ∀ j : J, localSign j (1 : L j) = 1) j]; exact one_pow _
private lemma cond (m : I) : (character m).conductor = conductorValue m := by
  have t := (character m).conductor_dvd_level
  apply Nat.dvd_antisymm
  · apply (character m).conductor_dvd_of_mem_conductorSet
    exact (factor m _ ((by decide +kernel : ∀ m : I, conductorValue m ∣ 840) m)).mpr (dvd_refl _)
  · exact (factor m _ t).mp (character m).factorsThrough_conductor
public def squares : Finset K := {1,121,169,289,361,529}
private lemma sq (x : K) : x ∈ squares ↔ ∃ r : K, good r ∧ r ^ 2 = x := by
  constructor
  · intro h
    exact (by decide +kernel : ∀ x ∈ squares, ∃ r : K, good r ∧ r^2 = x) x h
  · rintro ⟨r,hr,rfl⟩; exact (by decide +kernel : ∀ r : K, good r → r^2 ∈ squares) r hr
public def separates (n : ℕ) := ∀ χ ψ : DirichletCharacter ℝ 840,
  (∀ p : ℕ, p.Prime → p ≤ n → χ (p : K) = ψ (p : K)) → χ = ψ
private lemma sep : separates 23 := by
  intro χ ψ h; apply same; funext j; unfold sig
  have v := (by decide +kernel : ∀ j : J, (primes j).val.Prime ∧ (primes j).val ≤ 23) j
  have e := h _ v.1 v.2; rw [ZMod.natCast_zmod_val] at e; rw [e]
private lemma notsep : ¬separates 22 := by
  intro h
  have e : character 16 = character 6 := h _ _ (fun p hp lim => by
    change (eval 16 (p : K) : ℝ) = eval 6 (p : K)
    exact_mod_cast ((by decide +kernel : ∀ t : Fin 23, t.val.Prime →
      eval 16 (t.val : K) = eval 6 (t.val : K)) ⟨p,by omega⟩ hp))
  have ne : bits 16 ≠ bits 6 := fun h => (by decide : (16 : I) ≠ 6) (spec.1 h)
  exact ne (by rw [←sigChar,←sigChar,e])
end ElkiesSigns
open ElkiesSigns

/-- **Conductors and separating primes for the real characters modulo 840.**
The real Dirichlet characters modulo 840 are the 32 products on units of the two signs at 4
and 8 and the quadratic signs at 3, 5 and 7, each with exponent zero or one. Write these
exponents $a,b,c,d,e$. The conductor is $2^h3^c5^d7^e$, with $h=3$ if $b=1$, $h=2$ if only
$a=1$ at 2, and $h=0$ otherwise. Precisely two conductors are 840. The six unit squares have
residues $1,121,169,289,361,529$. Values at $11,13,17,19,23$ realize all sign choices and
distinguish the characters; 23 is the least prime cutoff for separation. The descriptions of
real characters and conductors are posed as exercises in Elkies; this classification and the
least prime cutoff are derived here.

Source: Noam Elkies, *Primes in arithmetic progressions: Dirichlet characters and L-functions*,
[Exercises 6–8, p. 10](https://people.math.harvard.edu/~elkies/M229.20/dirichlet.pdf#page=10). -/
public theorem conductors_and_separating_primes_for_the_real_characters_modulo_840 :
    (∀ x : K, x ∈ squares ↔ ∃ r : K, good r ∧ r^2 = x) ∧
    Function.Bijective character ∧ Function.Bijective (fun m : I => sig (character m)) ∧
    (∀ m : I, (character m).conductor = conductorValue m ∧
      ∀ d : ℕ, d ∣ 840 → ((character m).FactorsThrough d ↔ conductorValue m ∣ d)) ∧
    ((Finset.univ : Finset I).filter (fun m => conductorValue m = 840)).card = 2 ∧
    (∀ n : ℕ, separates n ↔ 23 ≤ n) := by
  refine ⟨sq, ⟨?_,?_⟩, ?_, fun m => ⟨cond m,factor m⟩, by decide +kernel, ?_⟩
  · intro a b h; exact spec.1 (by rw [←sigChar,←sigChar,h])
  · intro χ; obtain ⟨m,h⟩ := spec.2 (sig χ); exact ⟨m,same _ _ ((sigChar m).trans h)⟩
  · simpa only [sigChar] using spec
  · intro n; constructor
    · intro h; by_contra! lt
      exact notsep (fun χ ψ he => h χ ψ (fun p hp lim => he p hp (by omega)))
    · intro h χ ψ eq; exact sep χ ψ (fun p hp lim => eq p hp (lim.trans h))
end MetaMathlibExt
