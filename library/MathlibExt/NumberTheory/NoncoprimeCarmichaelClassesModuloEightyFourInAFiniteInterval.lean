/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Noncoprime Carmichael classes modulo eighty-four in a finite interval -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def g (a : ℕ) : ℕ :=
  a.gcd 84

private def adm (a : ℕ) : Prop :=
  1 < g a ∧ ((ArithmeticFunction.carmichael (2 * g a)).gcd 84 : ℤ) ∣ (a : ℤ) - 1

private def res : List ℕ :=
  [3, 7, 9, 15, 27, 33, 39, 45, 49, 51, 57, 69, 75, 81]

private def hits : List ℕ :=
  [41041, 52633, 62745, 63973, 101101, 126217, 172081, 188461]

private def proofs : List (List ℕ × List ℕ) :=
  [([7, 11, 13, 41], [6840, 4104, 3420, 1026]), ([7, 73, 103], [8772, 731, 516]),
    ([3, 5, 47, 89], [31372, 15686, 1364, 713]), ([7, 13, 19, 37], [10662, 5331, 3554, 1777]),
    ([7, 11, 13, 101], [16850, 10110, 8425, 1011]),
    ([7, 13, 19, 73], [21036, 10518, 7012, 1753]),
    ([7, 13, 31, 61], [28680, 14340, 5736, 2868]),
    ([7, 13, 19, 109], [31410, 15705, 10470, 1745])]

private def primeExponent (p k : ℕ) :=
  if p = 2 then if k ≤ 2 then 2 ^ (k - 1) else 2 ^ (k - 2) else p ^ (k - 1) * (p - 1)

private def localExponent (n : ℕ) :=
  if n = 0 then 0 else n.primeFactors.lcm (fun p ↦ primeExponent p (n.factorization p))

private theorem exponentEq (n : ℕ) : ArithmeticFunction.carmichael n = localExponent n := by
  by_cases hn : n = 0
  · subst n; rfl
  · let inst : NeZero n := ⟨hn⟩
    rw [localExponent, ite_eq_right hn, ArithmeticFunction.carmichael_factorization];
    apply Finset.lcm_congr rfl; intro p hp; have facts := Nat.mem_primeFactors.mp hp
    have kp : 0 < n.factorization p := by
      have z := Nat.factorization_eq_zero_iff n p
      by_contra! e;
      exact
        (z.mp (by omega)).elim (fun w ↦ w facts.1) (fun t ↦ t.elim (fun w ↦ w facts.2.1) hn)
    by_cases eq : p = 2
    · subst p; unfold primeExponent; rw [ite_eq_left rfl]; split <;> rename_i h
      · exact ArithmeticFunction.carmichael_two_pow_of_le_two h
      · exact ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)
    · rw [primeExponent, ite_eq_right eq,
        ArithmeticFunction.carmichael_pow_of_prime_ne_two _ facts.1 eq,
        Nat.totient_prime_pow facts.1 kp]

private theorem permitted : ∀ a : Fin 84, adm a ↔ a.val ∈ res := by
  unfold adm
  simp_rw [exponentEq]; decide +kernel

private theorem necessary (n : ℕ) (h : n.IsCarmichael) (hg : 1 < g n) : adm (n % 84) := by
  have gg : g (n % 84) = g n := by unfold g; rw [← Nat.gcd_rec, Nat.gcd_comm 84 n]
  have dv : g n ∣ n := Nat.gcd_dvd_left _ _;
  have cop : Nat.Coprime 2 (g n) := (Nat.coprime_two_left.mpr h.odd).of_dvd_right dv
  have la : ArithmeticFunction.carmichael (2 * g n) = ArithmeticFunction.carmichael (g n) := by
    rw [ArithmeticFunction.carmichael_mul cop, ArithmeticFunction.carmichael_two,
      Nat.lcm_one_left]
  unfold adm; rw [gg, la]; refine ⟨hg, ?_⟩;
  let t := (ArithmeticFunction.carmichael (g n)).gcd 84
  have hn : t ∣ n - 1 :=
    (Nat.gcd_dvd_left _ _).trans
      ((ArithmeticFunction.carmichael_dvd dv).trans h.carmichael_dvd_sub_one)
  have hm : t ∣ 84 := Nat.gcd_dvd_right _ _; have low := h.two_lt
  have hz : (t : ℤ) ∣ (n : ℤ) - 1 := by
    have sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [← sub]; exact_mod_cast hn
  have h84 : (t : ℤ) ∣ 84 := by exact_mod_cast hm
  have e : (n % 84 : ℕ) + 84 * (n / 84) = n := Nat.mod_add_div n 84
  have ez : ((n % 84 : ℕ) : ℤ) + 84 * ((n / 84 : ℕ) : ℤ) = n := by exact_mod_cast e
  convert dvd_sub hz (dvd_mul_of_dvd_left h84 ((n / 84 : ℕ) : ℤ)) using 1; linarith

private def checkN (n : ℕ) : Bool :=
  (2 : ℕ).powMod (n - 1) n == 1 && decide n.primeFactorsList.Nodup &&
    n.primeFactorsList.all (fun p ↦ (n - 1) % (p - 1) == 0)

private theorem sound {n : ℕ} (h : n.IsCarmichael) : checkN n = true := by
  have hs := Nat.isCarmichael_iff_korselt_primeFactorsList.mp h;
  have z :=
    (Nat.probablePrime_iff_modEq n (by decide : 1 ≤ 2)).mp
      (h.probablePrime_of_coprime (Nat.coprime_two_left.mpr h.odd));
  have lt := h.two_lt
  have eq : (2 : ℕ).powMod (n - 1) n = 1 := by
    rw [Nat.powMod_def]
    change 2 ^ (n - 1) % n = 1 % n at z;
    simpa only [Nat.mod_eq_of_lt (by omega : 1 < n)] using z
  simp only [checkN, eq, beq_self_eq_true, true_and, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq];
  exact ⟨hs.2.2.1, fun p hp ↦ Nat.mod_eq_zero_of_dvd (hs.2.2.2 p hp)⟩

private def checkBlock (j : ℕ) : Bool :=
  (List.range' (357 + j * 64) 64).all
    (fun k ↦
      res.all
        (fun a ↦
          let n := 84 * k + a;
          decide ((30000 < n ∧ n ≤ 400000 ∧ checkN n = true) → n ∈ hits)))

private theorem block0 : checkBlock 0 = true := by decide +kernel

private theorem block1 : checkBlock 1 = true := by decide +kernel

private theorem block2 : checkBlock 2 = true := by decide +kernel

private theorem block3 : checkBlock 3 = true := by decide +kernel

private theorem block4 : checkBlock 4 = true := by decide +kernel

private theorem block5 : checkBlock 5 = true := by decide +kernel

private theorem block6 : checkBlock 6 = true := by decide +kernel

private theorem block7 : checkBlock 7 = true := by decide +kernel

private theorem block8 : checkBlock 8 = true := by decide +kernel

private theorem block9 : checkBlock 9 = true := by decide +kernel

private theorem block10 : checkBlock 10 = true := by decide +kernel

private theorem block11 : checkBlock 11 = true := by decide +kernel

private theorem block12 : checkBlock 12 = true := by decide +kernel

private theorem block13 : checkBlock 13 = true := by decide +kernel

private theorem block14 : checkBlock 14 = true := by decide +kernel

private theorem block15 : checkBlock 15 = true := by decide +kernel

private theorem block16 : checkBlock 16 = true := by decide +kernel

private theorem block17 : checkBlock 17 = true := by decide +kernel

private theorem block18 : checkBlock 18 = true := by decide +kernel

private theorem block19 : checkBlock 19 = true := by decide +kernel

private theorem block20 : checkBlock 20 = true := by decide +kernel

private theorem block21 : checkBlock 21 = true := by decide +kernel

private theorem block22 : checkBlock 22 = true := by decide +kernel

private theorem block23 : checkBlock 23 = true := by decide +kernel

private theorem block24 : checkBlock 24 = true := by decide +kernel

private theorem block25 : checkBlock 25 = true := by decide +kernel

private theorem block26 : checkBlock 26 = true := by decide +kernel

private theorem block27 : checkBlock 27 = true := by decide +kernel

private theorem block28 : checkBlock 28 = true := by decide +kernel

private theorem block29 : checkBlock 29 = true := by decide +kernel

private theorem block30 : checkBlock 30 = true := by decide +kernel

private theorem block31 : checkBlock 31 = true := by decide +kernel

private theorem block32 : checkBlock 32 = true := by decide +kernel

private theorem block33 : checkBlock 33 = true := by decide +kernel

private theorem block34 : checkBlock 34 = true := by decide +kernel

private theorem block35 : checkBlock 35 = true := by decide +kernel

private theorem block36 : checkBlock 36 = true := by decide +kernel

private theorem block37 : checkBlock 37 = true := by decide +kernel

private theorem block38 : checkBlock 38 = true := by decide +kernel

private theorem block39 : checkBlock 39 = true := by decide +kernel

private theorem block40 : checkBlock 40 = true := by decide +kernel

private theorem block41 : checkBlock 41 = true := by decide +kernel

private theorem block42 : checkBlock 42 = true := by decide +kernel

private theorem block43 : checkBlock 43 = true := by decide +kernel

private theorem block44 : checkBlock 44 = true := by decide +kernel

private theorem block45 : checkBlock 45 = true := by decide +kernel

private theorem block46 : checkBlock 46 = true := by decide +kernel

private theorem block47 : checkBlock 47 = true := by decide +kernel

private theorem block48 : checkBlock 48 = true := by decide +kernel

private theorem block49 : checkBlock 49 = true := by decide +kernel

private theorem block50 : checkBlock 50 = true := by decide +kernel

private theorem block51 : checkBlock 51 = true := by decide +kernel

private theorem block52 : checkBlock 52 = true := by decide +kernel

private theorem block53 : checkBlock 53 = true := by decide +kernel

private theorem block54 : checkBlock 54 = true := by decide +kernel

private theorem block55 : checkBlock 55 = true := by decide +kernel

private theorem block56 : checkBlock 56 = true := by decide +kernel

private theorem block57 : checkBlock 57 = true := by decide +kernel

private theorem block58 : checkBlock 58 = true := by decide +kernel

private theorem block59 : checkBlock 59 = true := by decide +kernel

private theorem block60 : checkBlock 60 = true := by decide +kernel

private theorem block61 : checkBlock 61 = true := by decide +kernel

private theorem block62 : checkBlock 62 = true := by decide +kernel

private theorem block63 : checkBlock 63 = true := by decide +kernel

private theorem block64 : checkBlock 64 = true := by decide +kernel

private theorem block65 : checkBlock 65 = true := by decide +kernel

private theorem block66 : checkBlock 66 = true := by decide +kernel

private theorem block67 : checkBlock 67 = true := by decide +kernel

private theorem block68 : checkBlock 68 = true := by decide +kernel

private theorem allBlocks (i : Fin 69) : checkBlock i = true := by
  fin_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68

private theorem positive : ∀ n ∈ hits, n.IsCarmichael ∧ 1 < g n := by
  intro n hn;
  have z :=
    (by decide +kernel :
        ∀ x ∈ hits,
          30000 < x ∧
            1 < g x ∧ x.primeFactorsList.Nodup ∧ ∀ p ∈ x.primeFactorsList, p - 1 ∣ x - 1)
      n hn
  have gd : g n ∣ n := Nat.gcd_dvd_left _ _;
  have gb : g n ≤ 84 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 84)
  refine ⟨Nat.isCarmichael_iff_korselt_primeFactorsList.mpr ⟨by omega, ?_, z.2.2⟩, z.2.1⟩;
  intro p; have eq := (p.dvd_iff_eq (by omega : g n ≠ 1)).mp gd; omega

private theorem scan :
    (∀ n : ℕ, 30000 < n → n ≤ 400000 → ((n.IsCarmichael ∧ 1 < g n) ↔ n ∈ hits)) := by
  intro n lo hi; constructor
  · rintro ⟨h, gp⟩;
    have a := (permitted ⟨n % 84, Nat.mod_lt _ (by decide)⟩).mp (necessary n h gp)
    let j : Fin 69 := ⟨(n / 84 - 357) / 64, by omega⟩; have v := allBlocks j;
    have m : n / 84 ∈ List.range' (357 + j.val * 64) 64 :=
      List.mem_range'_1.mpr (by
    dsimp [j]; constructor <;> omega)
    have t := List.all_eq_true.mp (List.all_eq_true.mp v _ m) _ a
    have w := of_decide_eq_true t; dsimp only at w;
    rw [show 84 * (n / 84) + n % 84 = n by omega] at w; exact w ⟨lo, hi, sound h⟩
  · exact positive n

/-- **Noncoprime Carmichael classes modulo eighty-four in a finite interval**

For $0\le a<84$ put $g=\gcd(a,84)$ and let $\lambda$ denote the unit-group exponent.
Requiring $g>1$ and $\gcd(\lambda(2g),84)\mid a-1$ gives the residues
$3,7,9,15,27,33,39,45,49,51,57,69,75,81$. This condition is necessary only.
For $30000<n\le400000$ exactly eight Carmichael numbers have $\gcd(n,84)>1$.
In class 49 they are $41041,52633,63973,101101,126217,172081,188461$;
in class 81 the sole number is $62745=3\cdot5\cdot47\cdot89$. Its Korselt quotients
$(62745-1)/(p-1)$ are $31372,15686,1364,713$. The finite census checks the
prime factors and all the Korselt quotients of each of the eight numbers.

Source: Carl Pomerance, [A note on Carmichael numbers in residue classes](https://math.dartmouth.edu/~carlp/carmapIntegers.pdf#page=2),
§1, p. 2 and §2, pp. 2–3. The modulus and interval calculation are derived here. -/
public theorem noncoprime_carmichael_classes_modulo_eighty_four_in_a_finite_interval :
    let g (a : ℕ) : ℕ := a.gcd 84
    let adm (a : ℕ) : Prop :=
      1 < g a ∧ ((ArithmeticFunction.carmichael (2 * g a)).gcd 84 : ℤ) ∣ (a : ℤ) - 1
    let res : List ℕ := [3, 7, 9, 15, 27, 33, 39, 45, 49, 51, 57, 69, 75, 81]
    let hits : List ℕ := [41041, 52633, 62745, 63973, 101101, 126217, 172081, 188461]
    let proofs : List (List ℕ × List ℕ) :=
      [([7, 11, 13, 41], [6840, 4104, 3420, 1026]), ([7, 73, 103], [8772, 731, 516]),
        ([3, 5, 47, 89], [31372, 15686, 1364, 713]),
        ([7, 13, 19, 37], [10662, 5331, 3554, 1777]),
        ([7, 11, 13, 101], [16850, 10110, 8425, 1011]),
        ([7, 13, 19, 73], [21036, 10518, 7012, 1753]),
        ([7, 13, 31, 61], [28680, 14340, 5736, 2868]),
        ([7, 13, 19, 109], [31410, 15705, 10470, 1745])]
    ((∀ a : Fin 84, adm a ↔ a.val ∈ res) ∧
        (∀ n : ℕ, n.IsCarmichael → 1 < g n → adm (n % 84))) ∧
      (∀ n : ℕ, 30000 < n → n ≤ 400000 → ((n.IsCarmichael ∧ 1 < g n) ↔ n ∈ hits)) ∧
        (hits.filter (fun n ↦ n % 84 == 49) =
            [41041, 52633, 63973, 101101, 126217, 172081, 188461] ∧
          hits.filter (fun n ↦ n % 84 == 81) = [62745] ∧
            hits.length = 8 ∧
              hits.map
                  (fun n ↦
                    (n.primeFactorsList,
                      n.primeFactorsList.map (fun p ↦ (n - 1) / (p - 1)))) =
                proofs) := by
  intro g adm res hits proofs
  exact ⟨⟨permitted, necessary⟩, scan, by decide +kernel⟩

end MetaMathlibExt
