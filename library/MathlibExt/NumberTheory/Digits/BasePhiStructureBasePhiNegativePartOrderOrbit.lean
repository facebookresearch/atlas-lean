/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Destutter
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
public import MathlibExt.NumberTheory.Digits.BasePhiLucasFib
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentationsComplete
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BasePhiLucasSplitting
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoEndBlockOneZerosOne
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructure
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNoBlockOneZerosDot
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureLucasIntervals
public import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiPropagationPrinciple
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.Digits.BasePhiLucasPowers
import Mathlib.Data.Int.ModEq

/-!
# The codes of the negative parts of base phi expansions

This module proves `MetaMathlibExt.basePhi_negative_part_order_orbit`, Theorem 11 of
F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24 (2024), Article A24: on
the interval `Ξ_n = [L_{2n-1} + 1, L_{2n+1}]`, the codes of the negative parts of the base phi
expansions, with runs of equal values merged, follow the orbit of `F_{2n} - 1` under addition of
`F_{2n-2}` modulo `F_{2n}`.

The expansions of all numbers of the Lucas intervals `Λ_{2k}`, `Λ_{2k+1}`, `Λ_{2k+2}` are built
explicitly, following the recursive structure of the Lucas intervals. For each expansion `S` the
proof tracks the number `A(S) = ∑_{i ∈ S, i ≥ 0} F_i`. Along `Ξ_n` it increases by `0` or `1` at
each step, from `F_{2n-1}` to `F_{2n+1} - 1`. Because the value of `S` is an integer,
`A(S) = ∑_{i ∈ S, i < 0} (-1)^i F_{-i}`, and a d'Ocagne identity for Fibonacci numbers then gives
code `= A(S) F_{2n-2} mod F_{2n}`.
-/

open scoped goldenRatio

namespace MetaMathlibExt

@[expose] public section

section Helpers

/-! ### Fibonacci and Lucas identities -/

private theorem lucas_rec (m : ℕ) : lucasNumber (m + 2) = lucasNumber (m + 1) + lucasNumber m :=
  rfl

private theorem lucas_pos : ∀ m, 1 ≤ lucasNumber m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have := lucas_pos (m + 1)
    rw [lucas_rec]
    omega

/-- A d'Ocagne-type identity for Fibonacci numbers. -/
private theorem fib_dOcagne (j : ℕ) : ∀ k : ℕ,
    ((-1 : ℤ) ^ (k + 1)) * Nat.fib j =
      Nat.fib (j + k + 1) * Nat.fib k - Nat.fib (j + k) * Nat.fib (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := fib_dOcagne j k
    have h1 : (Nat.fib (j + (k + 1) + 1) : ℤ) = Nat.fib (j + k) + Nat.fib (j + k + 1) := by
      rw [show j + (k + 1) + 1 = (j + k) + 2 by ring, Nat.fib_add_two]
      push_cast
      ring
    have h2 : (Nat.fib (k + 1 + 1) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      rw [Nat.fib_add_two]
      push_cast
      ring
    rw [show j + (k + 1) = j + k + 1 by ring] at h1 ⊢
    linear_combination -ih - (Nat.fib (k + 1) : ℤ) * h1 + (Nat.fib (j + k + 1) : ℤ) * h2

private theorem mod_eq_of_dvd_sub {a b m : ℕ} (h : (m : ℤ) ∣ (a : ℤ) - b) : a % m = b % m := by
  have h2 : (b : ℤ) % m = (a : ℤ) % m := Int.modEq_iff_dvd.mpr h
  exact_mod_cast h2.symm

/-! ### Weights of positions -/

/-- The Fibonacci weight of a nonnegative position. -/
private def wA (i : ℤ) : ℕ := if 0 ≤ i then Nat.fib i.toNat else 0

/-- The signed Fibonacci weight of a negative position. -/
private def wN (i : ℤ) : ℤ := if i < 0 then (-1) ^ i.natAbs * (Nat.fib i.natAbs : ℤ) else 0

/-- The Fibonacci weight of the positive part. -/
private def posA (S : Finset ℤ) : ℕ := ∑ i ∈ S, wA i

/-- The signed Fibonacci weight of the negative part. -/
private def negA (S : Finset ℤ) : ℤ := ∑ i ∈ S, wN i

private theorem wA_eq (i : ℤ) (m : ℕ) (h : i = m) : wA i = Nat.fib m := by
  subst h
  simp [wA]

private theorem wA_zero (i : ℤ) (h : i ≤ 0) : wA i = 0 := by
  unfold wA
  split_ifs with h'
  · rw [show i = ((0 : ℕ) : ℤ) by omega]
    simp
  · rfl

private theorem wN_zero (i : ℤ) (h : 0 ≤ i) : wN i = 0 := by
  simp [wN, not_lt.mpr h]

private theorem wN_eq (i : ℤ) (m : ℕ) (h : i = -(m : ℤ)) : wN i = (-1) ^ m * Nat.fib m := by
  subst h
  unfold wN
  split_ifs with h'
  · simp
  · have : m = 0 := by omega
    subst this
    simp

private theorem wN_even (i : ℤ) (m : ℕ) (hm : Even m) (h : i = -(m : ℤ)) :
    wN i = Nat.fib m := by
  rw [wN_eq i m h, hm.neg_one_pow, one_mul]

private theorem wN_odd (i : ℤ) (m : ℕ) (hm : Odd m) (h : i = -(m : ℤ)) :
    wN i = -(Nat.fib m : ℤ) := by
  rw [wN_eq i m h, hm.neg_one_pow, neg_one_mul]

/-! ### Powers of the golden ratio -/

private theorem phi_facts (k : ℕ) :
    φ ^ (2 * (k : ℤ) + 3) = φ ^ (2 * (k : ℤ) + 2) * φ ∧
    φ ^ (2 * (k : ℤ) + 1) = φ ^ (2 * (k : ℤ) + 2) * (φ - 1) ∧
    φ ^ (2 * (k : ℤ) + 4) = φ ^ (2 * (k : ℤ) + 2) * (φ + 1) ∧
    φ ^ (-2 * (k : ℤ) - 1) = φ ^ (-2 * (k : ℤ) - 2) * φ ∧
    φ ^ (-2 * (k : ℤ)) = φ ^ (-2 * (k : ℤ) - 2) * (φ + 1) ∧
    φ ^ (-2 * (k : ℤ) - 4) = φ ^ (-2 * (k : ℤ) - 2) * (2 - φ) ∧
    (lucasNumber (2 * k + 2) : ℝ) = φ ^ (2 * (k : ℤ) + 2) + φ ^ (-2 * (k : ℤ) - 2) ∧
    (lucasNumber (2 * k + 3) : ℝ) =
      φ ^ (2 * (k : ℤ) + 2) * φ + φ ^ (-2 * (k : ℤ) - 2) * (1 - φ) ∧
    (lucasNumber (2 * k + 4) : ℝ) =
      φ ^ (2 * (k : ℤ) + 2) * (φ + 1) + φ ^ (-2 * (k : ℤ) - 2) * (2 - φ) := by
  have hz : ∀ m j : ℤ, φ ^ (m + j) = φ ^ m * φ ^ j := fun m j =>
    zpow_add₀ Real.goldenRatio_ne_zero m j
  have e1 : φ ^ (1 : ℤ) = φ := zpow_one φ
  have e2 : φ ^ (2 : ℤ) = φ + 1 := by
    rw [zpow_two, ← sq, Real.goldenRatio_sq]
  have em1 : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
    ring
  have em2 : φ ^ (-2 : ℤ) = 2 - φ := by
    rw [show (-2 : ℤ) = -1 + -1 by norm_num, hz, em1]
    linear_combination Real.goldenRatio_sq
  have hx3 : φ ^ (2 * (k : ℤ) + 3) = φ ^ (2 * (k : ℤ) + 2) * φ := by
    have h := hz (2 * k + 2) 1
    rw [show (2 * (k : ℤ) + 2) + 1 = 2 * k + 3 by ring, e1] at h
    exact h
  have hx1 : φ ^ (2 * (k : ℤ) + 1) = φ ^ (2 * (k : ℤ) + 2) * (φ - 1) := by
    have h := hz (2 * k + 2) (-1)
    rw [show (2 * (k : ℤ) + 2) + -1 = 2 * k + 1 by ring, em1] at h
    exact h
  have hx4 : φ ^ (2 * (k : ℤ) + 4) = φ ^ (2 * (k : ℤ) + 2) * (φ + 1) := by
    have h := hz (2 * k + 2) 2
    rw [show (2 * (k : ℤ) + 2) + 2 = 2 * k + 4 by ring, e2] at h
    exact h
  have hy1 : φ ^ (-2 * (k : ℤ) - 1) = φ ^ (-2 * (k : ℤ) - 2) * φ := by
    have h := hz (-2 * k - 2) 1
    rw [show (-2 * (k : ℤ) - 2) + 1 = -2 * k - 1 by ring, e1] at h
    exact h
  have hy0 : φ ^ (-2 * (k : ℤ)) = φ ^ (-2 * (k : ℤ) - 2) * (φ + 1) := by
    have h := hz (-2 * k - 2) 2
    rw [show (-2 * (k : ℤ) - 2) + 2 = -2 * k by ring, e2] at h
    exact h
  have hy4 : φ ^ (-2 * (k : ℤ) - 4) = φ ^ (-2 * (k : ℤ) - 2) * (2 - φ) := by
    have h := hz (-2 * k - 2) (-2)
    rw [show (-2 * (k : ℤ) - 2) + -2 = -2 * k - 4 by ring, em2] at h
    exact h
  have hp1 := BasePhiLucasPowers.pair_value (k + 1)
  rw [show (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 by push_cast; ring,
    show -(2 * (k : ℤ) + 2) = -2 * (k : ℤ) - 2 by ring,
    show 2 * (k + 1) = 2 * k + 2 by ring] at hp1
  have hp2 := BasePhiLucasPowers.pair_value (k + 2)
  rw [show (2 * ((k + 2 : ℕ) : ℤ)) = 2 * (k : ℤ) + 4 by push_cast; ring,
    show -(2 * (k : ℤ) + 4) = -2 * (k : ℤ) - 4 by ring,
    show 2 * (k + 2) = 2 * k + 4 by ring, hx4, hy4] at hp2
  have hrec :
      (lucasNumber (2 * k + 4) : ℝ) = lucasNumber (2 * k + 3) + lucasNumber (2 * k + 2) := by
    exact_mod_cast lucas_rec (2 * k + 2)
  refine ⟨hx3, hx1, hx4, hy1, hy0, hy4, hp1.symm, ?_, hp2.symm⟩
  linear_combination -hrec - hp2 + hp1

/-! ### Bergman expansions under insertion -/

private theorem bergman_erase {U : Finset ℤ} (hU : IsBergmanExpansion U) (x : ℤ) :
    IsBergmanExpansion (U.erase x) :=
  fun i hi hj => hU i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)

/-! ### A Zeckendorf-type bound -/

private theorem zeck_bound : ∀ (j : ℕ) (a : ℤ) (V : Finset ℤ), IsBergmanExpansion V →
    (∀ i ∈ V, a ≤ i ∧ i < a + j) → ∑ i ∈ V, Nat.fib (i - a + 2).toNat < Nat.fib (j + 2)
  | 0, a, V, _, hV => by
    rw [Finset.sum_eq_zero (fun i hi => absurd (hV i hi) (by omega))]
    exact Nat.fib_pos.mpr (by omega)
  | 1, a, V, _, hV => by
    by_cases ha : a ∈ V
    · rw [← Finset.add_sum_erase V _ ha, Finset.sum_eq_zero (fun i hi => ?_)]
      · rw [show a - a + 2 = ((2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
        decide
      · have h1 := hV i (Finset.mem_of_mem_erase hi)
        have h2 := Finset.ne_of_mem_erase hi
        exfalso
        push_cast at h1
        omega
    · rw [Finset.sum_eq_zero (fun i hi => ?_)]
      · decide
      · have h1 := hV i hi
        push_cast at h1
        have h2 : i = a := by omega
        exact absurd (h2 ▸ hi) ha
  | m + 2, a, V, hB, hV => by
    by_cases ht : a + (m : ℤ) + 1 ∈ V
    · have hU : ∀ i ∈ V.erase (a + (m : ℤ) + 1), a ≤ i ∧ i < a + (m : ℕ) := by
        intro i hi
        have h1 := hV i (Finset.mem_of_mem_erase hi)
        have h2 := Finset.ne_of_mem_erase hi
        have h3 : i + 1 ≠ a + (m : ℤ) + 1 := fun e =>
          hB i (Finset.mem_of_mem_erase hi) (by rw [e]; exact ht)
        push_cast at h1
        omega
      have ih := zeck_bound m a _ (bergman_erase hB _) hU
      rw [← Finset.add_sum_erase V _ ht,
        show a + (m : ℤ) + 1 - a + 2 = ((m + 3 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      have f1 : Nat.fib (m + 2 + 2) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      omega
    · have hU : ∀ i ∈ V, a ≤ i ∧ i < a + ((m + 1 : ℕ) : ℤ) := by
        intro i hi
        have h1 := hV i hi
        have h2 : i ≠ a + (m : ℤ) + 1 := fun e => ht (e ▸ hi)
        push_cast at h1 ⊢
        omega
      have ih := zeck_bound (m + 1) a V hB hU
      have f1 : Nat.fib (m + 1 + 2) ≤ Nat.fib (m + 2 + 2) := Nat.fib_mono (by omega)
      omega

/-! ### The operations of the recursive structure -/

/-- `(A)(a)`: from `Λ_{2k+1}` to `Λ_{2k+3}`, adding `L_{2k+2}`. -/
private def opA (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  insert (2 * (k : ℤ) + 3) (insert (-2 * (k : ℤ) - 1) (insert (-2 * (k : ℤ) - 4)
    ((S.erase (2 * (k : ℤ) + 1)).erase (-2 * (k : ℤ) - 2))))

/-- `(A)(b)`: from `Λ_{2k}` to `Λ_{2k+3}`, adding `L_{2k+3}`. -/
private def opB (k : ℕ) (T : Finset ℤ) : Finset ℤ :=
  insert (2 * (k : ℤ) + 3) (insert (-2 * (k : ℤ) - 1) (insert (-2 * (k : ℤ) - 4)
    (T.erase (-2 * (k : ℤ)))))

/-- `(A)(c)`: from `Λ_{2k+1}` to `Λ_{2k+3}`, adding `L_{2k+3}`. -/
private def opC (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  insert (2 * (k : ℤ) + 3) (insert (-2 * (k : ℤ) - 4) (S.erase (-2 * (k : ℤ) - 2)))

/-- `(B)(a)`: from `Λ_{2k+2}` to `Λ_{2k+4}`, adding `L_{2k+3}`. -/
private def opD (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  insert (2 * (k : ℤ) + 4) (insert (-2 * (k : ℤ) - 4)
    ((S.erase (2 * (k : ℤ) + 2)).erase (-2 * (k : ℤ) - 2)))

/-- `(B)(b)` and `(B)(c)`: to `Λ_{2k+4}`, adding `L_{2k+4}`. -/
private def opG (k : ℕ) (S : Finset ℤ) : Finset ℤ :=
  insert (2 * (k : ℤ) + 4) (insert (-2 * (k : ℤ) - 4) S)

/-! ### Invariants of the three Lucas intervals -/

/-- Expansions in `Λ_{2k}`. -/
private def InvX (k N : ℕ) (T : Finset ℤ) : Prop :=
  IsBergmanExpansion T ∧ basePhiValue T = N ∧ (posA T : ℤ) = negA T ∧
    (∀ i ∈ T, -2 * (k : ℤ) ≤ i ∧ i ≤ 2 * k) ∧ -2 * (k : ℤ) ∈ T ∧ 2 * (k : ℤ) ∈ T

/-- Expansions in `Λ_{2k+1}`. -/
private def InvY (k N : ℕ) (S : Finset ℤ) : Prop :=
  IsBergmanExpansion S ∧ basePhiValue S = N ∧ (posA S : ℤ) = negA S ∧
    (∀ i ∈ S, -2 * (k : ℤ) - 2 ≤ i ∧ i ≤ 2 * k + 1) ∧ -2 * (k : ℤ) - 2 ∈ S ∧
    2 * (k : ℤ) + 1 ∈ S ∧ -2 * (k : ℤ) ∉ S

/-- Expansions in `Λ_{2k+2}`. -/
private def InvZ (k N : ℕ) (S : Finset ℤ) : Prop :=
  IsBergmanExpansion S ∧ basePhiValue S = N ∧ (posA S : ℤ) = negA S ∧
    (∀ i ∈ S, -2 * (k : ℤ) - 2 ≤ i ∧ i ≤ 2 * k + 2) ∧ -2 * (k : ℤ) - 2 ∈ S ∧
    2 * (k : ℤ) + 2 ∈ S

private theorem coreX {k N : ℕ} {T : Finset ℤ} (h : InvX k N T) :
    ∀ i ∈ T, i = -2 * (k : ℤ) ∨ (-2 * (k : ℤ) + 2 ≤ i ∧ i ≤ 2 * k) := by
  obtain ⟨hB, -, -, hb, hlo, -⟩ := h
  intro i hi
  have h1 := hb i hi
  have h2 : i ≠ -2 * (k : ℤ) + 1 := fun e =>
    hB _ hlo (by rw [show -2 * (k : ℤ) + 1 = i by omega]; exact hi)
  omega

private theorem coreY {k N : ℕ} {S : Finset ℤ} (h : InvY k N S) :
    ∀ i ∈ S, i = 2 * (k : ℤ) + 1 ∨ i = -2 * (k : ℤ) - 2 ∨
      (-2 * (k : ℤ) + 1 ≤ i ∧ i ≤ 2 * k - 1) := by
  obtain ⟨hB, -, -, hb, hlo, hhi, hnot⟩ := h
  intro i hi
  have h1 := hb i hi
  have h2 : i ≠ 2 * (k : ℤ) := fun e =>
    hB i hi (by rw [show i + 1 = 2 * (k : ℤ) + 1 by omega]; exact hhi)
  have h3 : i ≠ -2 * (k : ℤ) - 1 := fun e =>
    hB _ hlo (by rw [show -2 * (k : ℤ) - 2 + 1 = i by omega]; exact hi)
  have h4 : i ≠ -2 * (k : ℤ) := fun e => hnot (e ▸ hi)
  omega

private theorem coreZ {k N : ℕ} {S : Finset ℤ} (h : InvZ k N S) :
    ∀ i ∈ S, i = 2 * (k : ℤ) + 2 ∨ i = -2 * (k : ℤ) - 2 ∨
      (-2 * (k : ℤ) ≤ i ∧ i ≤ 2 * k) := by
  obtain ⟨hB, -, -, hb, hlo, hhi⟩ := h
  intro i hi
  have h1 := hb i hi
  have h2 : i ≠ 2 * (k : ℤ) + 1 := fun e =>
    hB i hi (by rw [show i + 1 = 2 * (k : ℤ) + 2 by omega]; exact hhi)
  have h3 : i ≠ -2 * (k : ℤ) - 1 := fun e =>
    hB _ hlo (by rw [show -2 * (k : ℤ) - 2 + 1 = i by omega]; exact hi)
  omega

/-! ### Sums over the transformed expansions -/

private theorem not_mem_insert_of {U : Finset ℤ} {x a : ℤ} (h1 : x ≠ a) (h2 : x ∉ U) :
    x ∉ insert a U := by
  rw [Finset.mem_insert, not_or]
  exact ⟨h1, h2⟩

private theorem not_mem_of_bound {U : Finset ℤ} {x lo hi : ℤ} (hU : ∀ i ∈ U, lo ≤ i ∧ i ≤ hi)
    (h : x < lo ∨ hi < x) : x ∉ U := fun hm => by
  have := hU x hm
  omega

private theorem sum_opA {M : Type*} [AddCommMonoid M] (w : ℤ → M) {k : ℕ} {S : Finset ℤ}
    (h1 : 2 * (k : ℤ) + 1 ∈ S) (h2 : -2 * (k : ℤ) - 2 ∈ S)
    (core : ∀ i ∈ S, i = 2 * (k : ℤ) + 1 ∨ i = -2 * (k : ℤ) - 2 ∨
      (-2 * (k : ℤ) + 1 ≤ i ∧ i ≤ 2 * k - 1)) :
    ∑ i ∈ opA k S, w i + (w (2 * k + 1) + w (-2 * k - 2)) =
      ∑ i ∈ S, w i + (w (2 * k + 3) + w (-2 * k - 1) + w (-2 * k - 4)) := by
  have h2' : -2 * (k : ℤ) - 2 ∈ S.erase (2 * k + 1) := Finset.mem_erase.mpr ⟨by omega, h2⟩
  have e1 := Finset.add_sum_erase S w h1
  have e2 := Finset.add_sum_erase _ w h2'
  have hU : ∀ i ∈ (S.erase (2 * (k : ℤ) + 1)).erase (-2 * k - 2),
      -2 * (k : ℤ) + 1 ≤ i ∧ i ≤ 2 * k - 1 := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    rcases core i hi.2.2 with c | c | c <;> omega
  have n1 : -2 * (k : ℤ) - 4 ∉ (S.erase (2 * (k : ℤ) + 1)).erase (-2 * k - 2) :=
    not_mem_of_bound hU (by omega)
  have n2 : -2 * (k : ℤ) - 1 ∉
      insert (-2 * (k : ℤ) - 4) ((S.erase (2 * (k : ℤ) + 1)).erase (-2 * k - 2)) :=
    not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega))
  have n3 : 2 * (k : ℤ) + 3 ∉ insert (-2 * (k : ℤ) - 1)
      (insert (-2 * (k : ℤ) - 4) ((S.erase (2 * (k : ℤ) + 1)).erase (-2 * k - 2))) :=
    not_mem_insert_of (by omega) (not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega)))
  unfold opA
  rw [Finset.sum_insert n3, Finset.sum_insert n2, Finset.sum_insert n1, ← e1, ← e2]
  abel

private theorem sum_opB {M : Type*} [AddCommMonoid M] (w : ℤ → M) {k : ℕ} {T : Finset ℤ}
    (h0 : -2 * (k : ℤ) ∈ T)
    (core : ∀ i ∈ T, i = -2 * (k : ℤ) ∨ (-2 * (k : ℤ) + 2 ≤ i ∧ i ≤ 2 * k)) :
    ∑ i ∈ opB k T, w i + w (-2 * k) =
      ∑ i ∈ T, w i + (w (2 * k + 3) + w (-2 * k - 1) + w (-2 * k - 4)) := by
  have e1 := Finset.add_sum_erase T w h0
  have hU : ∀ i ∈ T.erase (-2 * (k : ℤ)), -2 * (k : ℤ) + 2 ≤ i ∧ i ≤ 2 * k := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    rcases core i hi.2 with c | c <;> omega
  have n1 : -2 * (k : ℤ) - 4 ∉ T.erase (-2 * (k : ℤ)) := not_mem_of_bound hU (by omega)
  have n2 : -2 * (k : ℤ) - 1 ∉ insert (-2 * (k : ℤ) - 4) (T.erase (-2 * (k : ℤ))) :=
    not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega))
  have n3 : 2 * (k : ℤ) + 3 ∉ insert (-2 * (k : ℤ) - 1)
      (insert (-2 * (k : ℤ) - 4) (T.erase (-2 * (k : ℤ)))) :=
    not_mem_insert_of (by omega) (not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega)))
  unfold opB
  rw [Finset.sum_insert n3, Finset.sum_insert n2, Finset.sum_insert n1, ← e1]
  abel

private theorem sum_opC {M : Type*} [AddCommMonoid M] (w : ℤ → M) {k : ℕ} {S : Finset ℤ}
    (h2 : -2 * (k : ℤ) - 2 ∈ S)
    (core : ∀ i ∈ S, i = 2 * (k : ℤ) + 1 ∨ i = -2 * (k : ℤ) - 2 ∨
      (-2 * (k : ℤ) + 1 ≤ i ∧ i ≤ 2 * k - 1)) :
    ∑ i ∈ opC k S, w i + w (-2 * k - 2) =
      ∑ i ∈ S, w i + (w (2 * k + 3) + w (-2 * k - 4)) := by
  have e1 := Finset.add_sum_erase S w h2
  have hU : ∀ i ∈ S.erase (-2 * (k : ℤ) - 2), -2 * (k : ℤ) + 1 ≤ i ∧ i ≤ 2 * k + 1 := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    rcases core i hi.2 with c | c | c <;> omega
  have n1 : -2 * (k : ℤ) - 4 ∉ S.erase (-2 * (k : ℤ) - 2) := not_mem_of_bound hU (by omega)
  have n2 : 2 * (k : ℤ) + 3 ∉ insert (-2 * (k : ℤ) - 4) (S.erase (-2 * (k : ℤ) - 2)) :=
    not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega))
  unfold opC
  rw [Finset.sum_insert n2, Finset.sum_insert n1, ← e1]
  abel

private theorem sum_opD {M : Type*} [AddCommMonoid M] (w : ℤ → M) {k : ℕ} {S : Finset ℤ}
    (h1 : 2 * (k : ℤ) + 2 ∈ S) (h2 : -2 * (k : ℤ) - 2 ∈ S)
    (core : ∀ i ∈ S, i = 2 * (k : ℤ) + 2 ∨ i = -2 * (k : ℤ) - 2 ∨
      (-2 * (k : ℤ) ≤ i ∧ i ≤ 2 * k)) :
    ∑ i ∈ opD k S, w i + (w (2 * k + 2) + w (-2 * k - 2)) =
      ∑ i ∈ S, w i + (w (2 * k + 4) + w (-2 * k - 4)) := by
  have h2' : -2 * (k : ℤ) - 2 ∈ S.erase (2 * k + 2) := Finset.mem_erase.mpr ⟨by omega, h2⟩
  have e1 := Finset.add_sum_erase S w h1
  have e2 := Finset.add_sum_erase _ w h2'
  have hU : ∀ i ∈ (S.erase (2 * (k : ℤ) + 2)).erase (-2 * k - 2),
      -2 * (k : ℤ) ≤ i ∧ i ≤ 2 * k := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    rcases core i hi.2.2 with c | c | c <;> omega
  have n1 : -2 * (k : ℤ) - 4 ∉ (S.erase (2 * (k : ℤ) + 2)).erase (-2 * k - 2) :=
    not_mem_of_bound hU (by omega)
  have n2 : 2 * (k : ℤ) + 4 ∉
      insert (-2 * (k : ℤ) - 4) ((S.erase (2 * (k : ℤ) + 2)).erase (-2 * k - 2)) :=
    not_mem_insert_of (by omega) (not_mem_of_bound hU (by omega))
  unfold opD
  rw [Finset.sum_insert n2, Finset.sum_insert n1, ← e1, ← e2]
  abel

private theorem sum_opG {M : Type*} [AddCommMonoid M] (w : ℤ → M) {k : ℕ} {S : Finset ℤ}
    (hb : ∀ i ∈ S, -2 * (k : ℤ) - 2 ≤ i ∧ i ≤ 2 * k + 2) :
    ∑ i ∈ opG k S, w i = ∑ i ∈ S, w i + (w (2 * k + 4) + w (-2 * k - 4)) := by
  have n1 : -2 * (k : ℤ) - 4 ∉ S := not_mem_of_bound hb (by omega)
  have n2 : 2 * (k : ℤ) + 4 ∉ insert (-2 * (k : ℤ) - 4) S :=
    not_mem_insert_of (by omega) (not_mem_of_bound hb (by omega))
  unfold opG
  rw [Finset.sum_insert n2, Finset.sum_insert n1]
  abel

/-! ### The operations preserve the invariants -/

private theorem fib_facts (k : ℕ) :
    Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) ∧
    Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) ∧
    Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) ∧
    Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) :=
  ⟨Nat.fib_add_two, Nat.fib_add_two, Nat.fib_add_two, Nat.fib_add_two⟩

private theorem opA_inv {k N : ℕ} {S : Finset ℤ} (h : InvY k N S) :
    InvY (k + 1) (N + lucasNumber (2 * k + 2)) (opA k S) ∧
      posA (opA k S) = posA S + Nat.fib (2 * k + 2) := by
  have core := coreY h
  obtain ⟨hB, hv, hA, hb, hlo, hhi, hnot⟩ := h
  have hmem : ∀ i, i ∈ opA k S ↔ i = 2 * (k : ℤ) + 3 ∨ i = -2 * (k : ℤ) - 1 ∨
      i = -2 * (k : ℤ) - 4 ∨ (i ≠ -2 * (k : ℤ) - 2 ∧ i ≠ 2 * (k : ℤ) + 1 ∧ i ∈ S) := by
    intro i
    simp only [opA, Finset.mem_insert, Finset.mem_erase]
  obtain ⟨f2, f3, f4, -⟩ := fib_facts k
  have hsA := sum_opA wA hhi hlo core
  rw [wA_eq (2 * (k : ℤ) + 1) (2 * k + 1) (by push_cast; ring), wA_zero (-2 * (k : ℤ) - 2)
    (by omega), wA_eq (2 * (k : ℤ) + 3) (2 * k + 3) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 1) (by omega), wA_zero (-2 * (k : ℤ) - 4) (by omega)] at hsA
  have hposA : posA (opA k S) = posA S + Nat.fib (2 * k + 2) := by
    unfold posA
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hposA⟩
  · intro i hi hi1
    rw [hmem] at hi hi1
    rcases hi with hi | hi | hi | ⟨hi', hi'', hi⟩ <;>
      rcases hi1 with hi1 | hi1 | hi1 | ⟨hi1', hi1'', hi1⟩
    all_goals first
      | exact hB i hi hi1
      | omega
      | (rcases core _ hi with c | c | c <;> omega)
      | (rcases core _ hi1 with c | c | c <;> omega)
  · have hs := sum_opA (fun i : ℤ => φ ^ i) hhi hlo core
    obtain ⟨p3, p1, -, pm1, -, pm4, hL2, -, -⟩ := phi_facts k
    rw [p3, p1, pm1, pm4] at hs
    unfold basePhiValue at hv ⊢
    rw [hv] at hs
    push_cast
    rw [hL2]
    linear_combination hs
  · have hsN := sum_opA wN hhi hlo core
    rw [wN_zero (2 * (k : ℤ) + 1) (by omega),
      wN_even (-2 * (k : ℤ) - 2) (2 * k + 2) ⟨k + 1, by ring⟩ (by push_cast; ring),
      wN_zero (2 * (k : ℤ) + 3) (by omega),
      wN_odd (-2 * (k : ℤ) - 1) (2 * k + 1) ⟨k, by ring⟩ (by push_cast; ring),
      wN_even (-2 * (k : ℤ) - 4) (2 * k + 4) ⟨k + 2, by ring⟩ (by push_cast; ring)] at hsN
    change negA _ + _ = negA S + _ at hsN
    rw [hposA]
    push_cast
    omega
  · intro i hi
    rw [hmem] at hi
    rcases hi with hi | hi | hi | ⟨-, -, hi⟩
    all_goals first | omega | (rcases core _ hi with c | c | c <;> omega)
  · exact (hmem _).mpr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact (hmem _).mpr (Or.inl (by omega))
  · intro hc
    rw [hmem] at hc
    rcases hc with hc | hc | hc | ⟨hc, -, -⟩ <;> omega

private theorem opB_inv {k N : ℕ} {T : Finset ℤ} (h : InvX k N T) :
    InvY (k + 1) (N + lucasNumber (2 * k + 3)) (opB k T) ∧
      posA (opB k T) = posA T + Nat.fib (2 * k + 3) := by
  have core := coreX h
  obtain ⟨hB, hv, hA, hb, hlo, hhi⟩ := h
  have hmem : ∀ i, i ∈ opB k T ↔ i = 2 * (k : ℤ) + 3 ∨ i = -2 * (k : ℤ) - 1 ∨
      i = -2 * (k : ℤ) - 4 ∨ (i ≠ -2 * (k : ℤ) ∧ i ∈ T) := by
    intro i
    simp only [opB, Finset.mem_insert, Finset.mem_erase]
  obtain ⟨f2, f3, f4, -⟩ := fib_facts k
  have hsA := sum_opB wA hlo core
  rw [wA_zero (-2 * (k : ℤ)) (by omega), wA_eq (2 * (k : ℤ) + 3) (2 * k + 3) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 1) (by omega), wA_zero (-2 * (k : ℤ) - 4) (by omega)] at hsA
  have hposA : posA (opB k T) = posA T + Nat.fib (2 * k + 3) := by
    unfold posA
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hposA⟩
  · intro i hi hi1
    rw [hmem] at hi hi1
    rcases hi with hi | hi | hi | ⟨hi', hi⟩ <;> rcases hi1 with hi1 | hi1 | hi1 | ⟨hi1', hi1⟩
    all_goals first
      | exact hB i hi hi1
      | omega
      | (rcases core _ hi with c | c <;> omega)
      | (rcases core _ hi1 with c | c <;> omega)
  · have hs := sum_opB (fun i : ℤ => φ ^ i) hlo core
    obtain ⟨p3, -, -, pm1, pm0, pm4, -, hL3, -⟩ := phi_facts k
    rw [p3, pm1, pm0, pm4] at hs
    unfold basePhiValue at hv ⊢
    rw [hv] at hs
    push_cast
    rw [hL3]
    linear_combination hs
  · have hsN := sum_opB wN hlo core
    rw [wN_even (-2 * (k : ℤ)) (2 * k) ⟨k, by ring⟩ (by push_cast; ring),
      wN_zero (2 * (k : ℤ) + 3) (by omega),
      wN_odd (-2 * (k : ℤ) - 1) (2 * k + 1) ⟨k, by ring⟩ (by push_cast; ring),
      wN_even (-2 * (k : ℤ) - 4) (2 * k + 4) ⟨k + 2, by ring⟩ (by push_cast; ring)] at hsN
    change negA _ + _ = negA T + _ at hsN
    rw [hposA]
    push_cast
    omega
  · intro i hi
    rw [hmem] at hi
    rcases hi with hi | hi | hi | ⟨-, hi⟩
    all_goals first | omega | (rcases core _ hi with c | c <;> omega)
  · exact (hmem _).mpr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact (hmem _).mpr (Or.inl (by omega))
  · intro hc
    rw [hmem] at hc
    rcases hc with hc | hc | hc | ⟨-, hc⟩
    all_goals first | omega | (rcases core _ hc with c | c <;> omega)

private theorem opC_inv {k N : ℕ} {S : Finset ℤ} (h : InvY k N S) :
    InvY (k + 1) (N + lucasNumber (2 * k + 3)) (opC k S) ∧
      posA (opC k S) = posA S + Nat.fib (2 * k + 3) := by
  have core := coreY h
  obtain ⟨hB, hv, hA, hb, hlo, hhi, hnot⟩ := h
  have hmem : ∀ i, i ∈ opC k S ↔ i = 2 * (k : ℤ) + 3 ∨ i = -2 * (k : ℤ) - 4 ∨
      (i ≠ -2 * (k : ℤ) - 2 ∧ i ∈ S) := by
    intro i
    simp only [opC, Finset.mem_insert, Finset.mem_erase]
  obtain ⟨f2, f3, f4, -⟩ := fib_facts k
  have hsA := sum_opC wA hlo core
  rw [wA_zero (-2 * (k : ℤ) - 2) (by omega),
    wA_eq (2 * (k : ℤ) + 3) (2 * k + 3) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 4) (by omega)] at hsA
  have hposA : posA (opC k S) = posA S + Nat.fib (2 * k + 3) := by
    unfold posA
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hposA⟩
  · intro i hi hi1
    rw [hmem] at hi hi1
    rcases hi with hi | hi | ⟨hi', hi⟩ <;> rcases hi1 with hi1 | hi1 | ⟨hi1', hi1⟩
    all_goals first
      | exact hB i hi hi1
      | omega
      | (rcases core _ hi with c | c | c <;> omega)
      | (rcases core _ hi1 with c | c | c <;> omega)
  · have hs := sum_opC (fun i : ℤ => φ ^ i) hlo core
    obtain ⟨p3, -, -, -, -, pm4, -, hL3, -⟩ := phi_facts k
    rw [p3, pm4] at hs
    unfold basePhiValue at hv ⊢
    rw [hv] at hs
    push_cast
    rw [hL3]
    linear_combination hs
  · have hsN := sum_opC wN hlo core
    rw [wN_even (-2 * (k : ℤ) - 2) (2 * k + 2) ⟨k + 1, by ring⟩ (by push_cast; ring),
      wN_zero (2 * (k : ℤ) + 3) (by omega),
      wN_even (-2 * (k : ℤ) - 4) (2 * k + 4) ⟨k + 2, by ring⟩ (by push_cast; ring)] at hsN
    change negA _ + _ = negA S + _ at hsN
    rw [hposA]
    push_cast
    omega
  · intro i hi
    rw [hmem] at hi
    rcases hi with hi | hi | ⟨-, hi⟩
    all_goals first | omega | (rcases core _ hi with c | c | c <;> omega)
  · exact (hmem _).mpr (Or.inr (Or.inl (by omega)))
  · exact (hmem _).mpr (Or.inl (by omega))
  · intro hc
    rw [hmem] at hc
    rcases hc with hc | hc | ⟨hc, -⟩ <;> omega

private theorem opD_inv {k N : ℕ} {S : Finset ℤ} (h : InvZ k N S) :
    InvZ (k + 1) (N + lucasNumber (2 * k + 3)) (opD k S) ∧
      posA (opD k S) = posA S + Nat.fib (2 * k + 3) := by
  have core := coreZ h
  obtain ⟨hB, hv, hA, hb, hlo, hhi⟩ := h
  have hmem : ∀ i, i ∈ opD k S ↔ i = 2 * (k : ℤ) + 4 ∨ i = -2 * (k : ℤ) - 4 ∨
      (i ≠ -2 * (k : ℤ) - 2 ∧ i ≠ 2 * (k : ℤ) + 2 ∧ i ∈ S) := by
    intro i
    simp only [opD, Finset.mem_insert, Finset.mem_erase]
  obtain ⟨f2, f3, f4, -⟩ := fib_facts k
  have hsA := sum_opD wA hhi hlo core
  rw [wA_eq (2 * (k : ℤ) + 2) (2 * k + 2) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 2) (by omega),
    wA_eq (2 * (k : ℤ) + 4) (2 * k + 4) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 4) (by omega)] at hsA
  have hposA : posA (opD k S) = posA S + Nat.fib (2 * k + 3) := by
    unfold posA
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hposA⟩
  · intro i hi hi1
    rw [hmem] at hi hi1
    rcases hi with hi | hi | ⟨hi', hi'', hi⟩ <;> rcases hi1 with hi1 | hi1 | ⟨hi1', hi1'', hi1⟩
    all_goals first
      | exact hB i hi hi1
      | omega
      | (rcases core _ hi with c | c | c <;> omega)
      | (rcases core _ hi1 with c | c | c <;> omega)
  · have hs := sum_opD (fun i : ℤ => φ ^ i) hhi hlo core
    obtain ⟨-, -, p4, -, -, pm4, -, hL3, -⟩ := phi_facts k
    rw [p4, pm4] at hs
    unfold basePhiValue at hv ⊢
    rw [hv] at hs
    push_cast
    rw [hL3]
    linear_combination hs
  · have hsN := sum_opD wN hhi hlo core
    rw [wN_zero (2 * (k : ℤ) + 2) (by omega),
      wN_even (-2 * (k : ℤ) - 2) (2 * k + 2) ⟨k + 1, by ring⟩ (by push_cast; ring),
      wN_zero (2 * (k : ℤ) + 4) (by omega),
      wN_even (-2 * (k : ℤ) - 4) (2 * k + 4) ⟨k + 2, by ring⟩ (by push_cast; ring)] at hsN
    change negA _ + _ = negA S + _ at hsN
    rw [hposA]
    push_cast
    omega
  · intro i hi
    rw [hmem] at hi
    rcases hi with hi | hi | ⟨-, -, hi⟩
    all_goals first | omega | (rcases core _ hi with c | c | c <;> omega)
  · exact (hmem _).mpr (Or.inr (Or.inl (by omega)))
  · exact (hmem _).mpr (Or.inl (by omega))

private theorem opG_inv {k N : ℕ} {S : Finset ℤ} (hB : IsBergmanExpansion S)
    (hv : basePhiValue S = N) (hA : (posA S : ℤ) = negA S)
    (hb : ∀ i ∈ S, -2 * (k : ℤ) - 2 ≤ i ∧ i ≤ 2 * k + 2) :
    InvZ (k + 1) (N + lucasNumber (2 * k + 4)) (opG k S) ∧
      posA (opG k S) = posA S + Nat.fib (2 * k + 4) := by
  have hmem : ∀ i, i ∈ opG k S ↔ i = 2 * (k : ℤ) + 4 ∨ i = -2 * (k : ℤ) - 4 ∨ i ∈ S := by
    intro i
    simp only [opG, Finset.mem_insert]
  have hsA := sum_opG wA hb
  rw [wA_eq (2 * (k : ℤ) + 4) (2 * k + 4) (by push_cast; ring),
    wA_zero (-2 * (k : ℤ) - 4) (by omega)] at hsA
  have hposA : posA (opG k S) = posA S + Nat.fib (2 * k + 4) := by
    unfold posA
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hposA⟩
  · intro i hi hi1
    rw [hmem] at hi hi1
    rcases hi with hi | hi | hi <;> rcases hi1 with hi1 | hi1 | hi1
    all_goals first
      | exact hB i hi hi1
      | omega
      | (have := hb _ hi; omega)
      | (have := hb _ hi1; omega)
  · have hs := sum_opG (fun i : ℤ => φ ^ i) hb
    obtain ⟨-, -, p4, -, -, pm4, -, -, hL4⟩ := phi_facts k
    rw [p4, pm4] at hs
    unfold basePhiValue at hv ⊢
    rw [hv] at hs
    push_cast
    rw [hL4]
    linear_combination hs
  · have hsN := sum_opG wN hb
    rw [wN_zero (2 * (k : ℤ) + 4) (by omega),
      wN_even (-2 * (k : ℤ) - 4) (2 * k + 4) ⟨k + 2, by ring⟩ (by push_cast; ring)] at hsN
    change negA _ = negA S + _ at hsN
    rw [hposA]
    push_cast
    omega
  · intro i hi
    rw [hmem] at hi
    rcases hi with hi | hi | hi
    all_goals first | omega | (have := hb _ hi; omega)
  · exact (hmem _).mpr (Or.inr (Or.inl (by omega)))
  · exact (hmem _).mpr (Or.inl (by omega))

/-! ### The lists of expansions -/

private def pa (k : ℕ) (p : ℕ × Finset ℤ) : ℕ × Finset ℤ :=
  (p.1 + lucasNumber (2 * k + 2), opA k p.2)

private def pb (k : ℕ) (p : ℕ × Finset ℤ) : ℕ × Finset ℤ :=
  (p.1 + lucasNumber (2 * k + 3), opB k p.2)

private def pc (k : ℕ) (p : ℕ × Finset ℤ) : ℕ × Finset ℤ :=
  (p.1 + lucasNumber (2 * k + 3), opC k p.2)

private def pd (k : ℕ) (p : ℕ × Finset ℤ) : ℕ × Finset ℤ :=
  (p.1 + lucasNumber (2 * k + 3), opD k p.2)

private def pg (k : ℕ) (p : ℕ × Finset ℤ) : ℕ × Finset ℤ :=
  (p.1 + lucasNumber (2 * k + 4), opG k p.2)

/-- The numbers of `Λ_{2k}`, `Λ_{2k+1}` and `Λ_{2k+2}` in increasing order, each with its
expansion. -/
private def R : ℕ → List (ℕ × Finset ℤ) × List (ℕ × Finset ℤ) × List (ℕ × Finset ℤ)
  | 0 => ([], [(2, {1, -2})], [(3, {2, -2}), (4, {2, 0, -2})])
  | k + 1 => ((R k).2.2,
      (R k).2.1.map (pa k) ++ (R k).1.map (pb k) ++ (R k).2.1.map (pc k),
      (R k).2.2.map (pd k) ++ (R k).2.1.map (pg k) ++ (R k).2.2.map (pg k))

/-! ### Chains of consecutive numbers -/

/-- Starting after the pair `s`, the numbers increase by one and the weights `posA` by zero or
one, ending at the pair `e`. -/
private def G : ℕ × ℕ → List (ℕ × Finset ℤ) → ℕ × ℕ → Prop
  | s, [], e => s = e
  | s, p :: l, e => p.1 = s.1 + 1 ∧ (posA p.2 = s.2 ∨ posA p.2 = s.2 + 1) ∧ G (p.1, posA p.2) l e

/-- A chain whose first weight step is one. -/
private def G1 : ℕ × ℕ → List (ℕ × Finset ℤ) → ℕ × ℕ → Prop
  | _, [], _ => False
  | s, p :: l, e => p.1 = s.1 + 1 ∧ posA p.2 = s.2 + 1 ∧ G (p.1, posA p.2) l e

private theorem G_append : ∀ (l₁ l₂ : List (ℕ × Finset ℤ)) (s e f : ℕ × ℕ),
    G s l₁ e → G e l₂ f → G s (l₁ ++ l₂) f
  | [], _, _, _, _, h₁, h₂ => by
    simp only [G] at h₁
    subst h₁
    exact h₂
  | p :: l, l₂, s, e, f, h₁, h₂ => by
    obtain ⟨a, b, c⟩ := h₁
    exact ⟨a, b, G_append l l₂ _ e f c h₂⟩

private theorem G1_append {l₁ l₂ : List (ℕ × Finset ℤ)} {s e f : ℕ × ℕ}
    (h₁ : G1 s l₁ e) (h₂ : G e l₂ f) : G1 s (l₁ ++ l₂) f := by
  cases l₁ with
  | nil => exact h₁.elim
  | cons p l =>
    obtain ⟨a, b, c⟩ := h₁
    exact ⟨a, b, G_append l l₂ _ e f c h₂⟩

private theorem G1_toG {l : List (ℕ × Finset ℤ)} {s e : ℕ × ℕ} (h : G1 s l e) : G s l e := by
  cases l with
  | nil => exact h.elim
  | cons p l =>
    obtain ⟨a, b, c⟩ := h
    exact ⟨a, Or.inr b, c⟩

private theorem G_congr {l : List (ℕ × Finset ℤ)} {a b c d a' b' c' d' : ℕ}
    (h : G (a, b) l (c, d)) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    G (a', b') l (c', d') := by
  subst ha hb hc hd
  exact h

private theorem G1_congr {l : List (ℕ × Finset ℤ)} {a b c d a' b' c' d' : ℕ}
    (h : G1 (a, b) l (c, d)) (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
    G1 (a', b') l (c', d') := by
  subst ha hb hc hd
  exact h

private theorem G_map (f : ℕ × Finset ℤ → ℕ × Finset ℤ) (d c : ℕ) :
    ∀ (l : List (ℕ × Finset ℤ)) (s₁ s₂ e₁ e₂ : ℕ), G (s₁, s₂) l (e₁, e₂) →
      (∀ p ∈ l, (f p).1 = p.1 + d ∧ posA (f p).2 = posA p.2 + c) →
      G (s₁ + d, s₂ + c) (l.map f) (e₁ + d, e₂ + c)
  | [], s₁, s₂, e₁, e₂, h, _ => by
    simp only [G, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact rfl
  | p :: l, s₁, s₂, e₁, e₂, h, hf => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hf1, hf2⟩ := hf p (List.mem_cons_self ..)
    have ih := G_map f d c l p.1 (posA p.2) e₁ e₂ h3
      (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    refine ⟨by simp only [hf1, h1]; omega, by rw [hf2]; omega, ?_⟩
    rw [hf1, hf2]
    exact ih

private theorem G1_map (f : ℕ × Finset ℤ → ℕ × Finset ℤ) (d c : ℕ)
    (l : List (ℕ × Finset ℤ)) (s₁ s₂ e₁ e₂ : ℕ) (h : G1 (s₁, s₂) l (e₁, e₂))
    (hf : ∀ p ∈ l, (f p).1 = p.1 + d ∧ posA (f p).2 = posA p.2 + c) :
    G1 (s₁ + d, s₂ + c) (l.map f) (e₁ + d, e₂ + c) := by
  cases l with
  | nil => exact h.elim
  | cons p l =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hf1, hf2⟩ := hf p (List.mem_cons_self ..)
    have ih := G_map f d c l p.1 (posA p.2) e₁ e₂ h3
      (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    refine ⟨by simp only [hf1, h1]; omega, by rw [hf2]; omega, ?_⟩
    rw [hf1, hf2]
    exact ih

private theorem G_fst : ∀ (t : List (ℕ × Finset ℤ)) (x a y b : ℕ), G (x, a) t (y, b) →
    t.map Prod.fst = List.range' (x + 1) (y - x) ∧ x ≤ y
  | [], x, a, y, b, h => by
    simp only [G, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | p :: t, x, a, y, b, h => by
    obtain ⟨h1, -, ht⟩ := h
    obtain ⟨ih, hle⟩ := G_fst t p.1 (posA p.2) y b ht
    refine ⟨?_, by omega⟩
    rw [List.map_cons, ih, show y - x = (y - p.1) + 1 by omega, List.range'_succ, h1]

private theorem destutter_G (g : ℕ → ℕ) : ∀ (t : List (ℕ × Finset ℤ)) (x a y b : ℕ),
    G (x, a) t (y, b) → (∀ z, a ≤ z → z < b → g z ≠ g (z + 1)) →
    List.destutter' (· ≠ ·) (g a) (t.map (fun p => g (posA p.2))) =
      (List.range' a (b + 1 - a)).map g ∧ a ≤ b
  | [], x, a, y, b, h, _ => by
    simp only [G, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp [List.destutter'_nil]
  | p :: t, x, a, y, b, h, hg => by
    obtain ⟨-, hA, ht⟩ := h
    dsimp only at hA ht
    rcases hA with hA | hA
    · rw [hA] at ht
      obtain ⟨ih, hle⟩ := destutter_G g t p.1 a y b ht hg
      refine ⟨?_, hle⟩
      rw [List.map_cons, hA, List.destutter'_cons_neg]
      · exact ih
      · simp
    · rw [hA] at ht
      obtain ⟨ih, hle⟩ := destutter_G g t p.1 (a + 1) y b ht
        (fun z h1 h2 => hg z (by omega) h2)
      have hne : g a ≠ g (a + 1) := hg a le_rfl (by omega)
      refine ⟨?_, by omega⟩
      rw [List.map_cons, hA, List.destutter'_cons_pos, ih,
        show b + 1 - a = (b - a) + 1 by omega, List.range'_succ, List.map_cons,
        show b + 1 - (a + 1) = b - a by omega]
      exact hne

/-! ### The invariant of the recursion -/

private def InvT (k : ℕ) (X Y Z : List (ℕ × Finset ℤ)) : Prop :=
  (∀ p ∈ X, InvX k p.1 p.2) ∧ (∀ p ∈ Y, InvY k p.1 p.2) ∧ (∀ p ∈ Z, InvZ k p.1 p.2) ∧
    G (lucasNumber (2 * k) - 1, Nat.fib (2 * k)) X
      (lucasNumber (2 * k + 1), Nat.fib (2 * k + 1) - 1) ∧
    G1 (lucasNumber (2 * k + 1), Nat.fib (2 * k + 1) - 1) Y
      (lucasNumber (2 * k + 2) - 1, Nat.fib (2 * k + 2)) ∧
    G (lucasNumber (2 * k + 2) - 1, Nat.fib (2 * k + 2)) Z
      (lucasNumber (2 * k + 3), Nat.fib (2 * k + 3) - 1)

private theorem inv_step (k : ℕ) (X Y Z : List (ℕ × Finset ℤ)) (h : InvT k X Y Z) :
    InvT (k + 1) Z (Y.map (pa k) ++ X.map (pb k) ++ Y.map (pc k))
      (Z.map (pd k) ++ Y.map (pg k) ++ Z.map (pg k)) := by
  obtain ⟨hX, hY, hZ, gX, gY, gZ⟩ := h
  have l0 := lucas_pos (2 * k)
  have l1 := lucas_pos (2 * k + 1)
  have l2 := lucas_pos (2 * k + 2)
  have r2 : lucasNumber (2 * k + 2) = lucasNumber (2 * k + 1) + lucasNumber (2 * k) :=
    lucas_rec (2 * k)
  have r3 : lucasNumber (2 * k + 3) = lucasNumber (2 * k + 2) + lucasNumber (2 * k + 1) :=
    lucas_rec (2 * k + 1)
  have r4 : lucasNumber (2 * k + 4) = lucasNumber (2 * k + 3) + lucasNumber (2 * k + 2) :=
    lucas_rec (2 * k + 2)
  have r5 : lucasNumber (2 * k + 5) = lucasNumber (2 * k + 4) + lucasNumber (2 * k + 3) :=
    lucas_rec (2 * k + 3)
  obtain ⟨f2, f3, f4, f5⟩ := fib_facts k
  have p1 : 0 < Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
  have p3 : 0 < Nat.fib (2 * k + 3) := Nat.fib_pos.mpr (by omega)
  change (∀ p ∈ Z, InvX (k + 1) p.1 p.2) ∧
    (∀ p ∈ Y.map (pa k) ++ X.map (pb k) ++ Y.map (pc k), InvY (k + 1) p.1 p.2) ∧
    (∀ p ∈ Z.map (pd k) ++ Y.map (pg k) ++ Z.map (pg k), InvZ (k + 1) p.1 p.2) ∧
    G (lucasNumber (2 * k + 2) - 1, Nat.fib (2 * k + 2)) Z
      (lucasNumber (2 * k + 3), Nat.fib (2 * k + 3) - 1) ∧
    G1 (lucasNumber (2 * k + 3), Nat.fib (2 * k + 3) - 1)
      (Y.map (pa k) ++ X.map (pb k) ++ Y.map (pc k))
      (lucasNumber (2 * k + 4) - 1, Nat.fib (2 * k + 4)) ∧
    G (lucasNumber (2 * k + 4) - 1, Nat.fib (2 * k + 4))
      (Z.map (pd k) ++ Y.map (pg k) ++ Z.map (pg k))
      (lucasNumber (2 * k + 5), Nat.fib (2 * k + 5) - 1)
  refine ⟨?_, ?_, ?_, gZ, ?_, ?_⟩
  · intro p hp
    obtain ⟨hB, hv, hA, hb, hlo, hhi⟩ := hZ p hp
    refine ⟨hB, hv, hA, fun i hi => ?_, ?_, ?_⟩
    · have := hb i hi
      push_cast
      omega
    · convert hlo using 1
      push_cast
      ring
    · convert hhi using 1
      push_cast
      ring
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact (opA_inv (hY q hq)).1
    · exact (opB_inv (hX q hq)).1
    · exact (opC_inv (hY q hq)).1
  · intro p hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact (opD_inv (hZ q hq)).1
    · obtain ⟨hB, hv, hA, hb, -⟩ := hY q hq
      exact (opG_inv hB hv hA (fun i hi => ⟨(hb i hi).1, by have := (hb i hi).2; omega⟩)).1
    · obtain ⟨hB, hv, hA, hb, -⟩ := hZ q hq
      exact (opG_inv hB hv hA hb).1
  · have c1 := G1_map (pa k) (lucasNumber (2 * k + 2)) (Nat.fib (2 * k + 2)) Y _ _ _ _ gY
      (fun p hp => ⟨rfl, (opA_inv (hY p hp)).2⟩)
    have c2 := G_map (pb k) (lucasNumber (2 * k + 3)) (Nat.fib (2 * k + 3)) X _ _ _ _ gX
      (fun p hp => ⟨rfl, (opB_inv (hX p hp)).2⟩)
    have c3 := G_map (pc k) (lucasNumber (2 * k + 3)) (Nat.fib (2 * k + 3)) Y _ _ _ _
      (G1_toG gY) (fun p hp => ⟨rfl, (opC_inv (hY p hp)).2⟩)
    refine G1_append (G1_append (G1_congr c1 ?_ ?_ rfl rfl) (G_congr c2 ?_ ?_ rfl rfl))
      (G_congr c3 rfl rfl ?_ ?_) <;> omega
  · have d1 := G_map (pd k) (lucasNumber (2 * k + 3)) (Nat.fib (2 * k + 3)) Z _ _ _ _ gZ
      (fun p hp => ⟨rfl, (opD_inv (hZ p hp)).2⟩)
    have d2 := G_map (pg k) (lucasNumber (2 * k + 4)) (Nat.fib (2 * k + 4)) Y _ _ _ _
      (G1_toG gY) (fun p hp => ⟨rfl, by
        obtain ⟨hB, hv, hA, hb, -⟩ := hY p hp
        exact (opG_inv hB hv hA (fun i hi => ⟨(hb i hi).1, by have := (hb i hi).2; omega⟩)).2⟩)
    have d3 := G_map (pg k) (lucasNumber (2 * k + 4)) (Nat.fib (2 * k + 4)) Z _ _ _ _ gZ
      (fun p hp => ⟨rfl, by
        obtain ⟨hB, hv, hA, hb, -⟩ := hZ p hp
        exact (opG_inv hB hv hA hb).2⟩)
    refine G_append _ _ _ _ _ (G_append _ _ _ _ _ (G_congr d1 ?_ ?_ rfl rfl)
      (G_congr d2 ?_ ?_ rfl rfl)) (G_congr d3 rfl rfl ?_ ?_) <;> omega

private theorem pair_one : φ ^ (2 : ℤ) + φ ^ (-2 : ℤ) = 3 := by
  have hp := BasePhiLucasPowers.pair_value 1
  rw [show (2 * ((1 : ℕ) : ℤ)) = 2 by norm_num, show lucasNumber (2 * 1) = 3 from rfl] at hp
  exact_mod_cast hp

private theorem value_two_two : basePhiValue {2, -2} = ((3 : ℕ) : ℝ) := by
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_singleton, pair_one]
  norm_num

private theorem value_two_zero_two : basePhiValue {2, 0, -2} = ((4 : ℕ) : ℝ) := by
  rw [basePhiValue_eq_sum, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, zpow_zero]
  have hp := pair_one
  push_cast
  linarith

private theorem inv_base : InvT 0 (R 0).1 (R 0).2.1 (R 0).2.2 := by
  have hA1 : posA {1, -2} = 1 := by decide
  have hA2 : posA {2, -2} = 1 := by decide
  have hA3 : posA {2, 0, -2} = 1 := by decide
  have hN1 : negA {1, -2} = 1 := by decide
  have hN2 : negA {2, -2} = 1 := by decide
  have hN3 : negA {2, 0, -2} = 1 := by decide
  refine ⟨by simp [R], ?_, ?_, rfl, ?_, ?_⟩
  · intro p hp
    simp only [R, List.mem_singleton] at hp
    subst hp
    refine ⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num,
      by rw [hA1, hN1]; rfl, ?_, by decide, by decide, by decide⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> omega
  · intro p hp
    simp only [R, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨isBergmanExpansion_iff.mpr (by decide), value_two_two,
        by rw [hA2, hN2]; rfl, ?_, by decide, by decide⟩
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega
    · refine ⟨isBergmanExpansion_iff.mpr (by decide), value_two_zero_two,
        by rw [hA3, hN3]; rfl, ?_, by decide, by decide⟩
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> omega
  · simp only [R, G1, G, hA1]
    decide
  · simp only [R, G, hA2, hA3]
    decide

private theorem inv_all (k : ℕ) : InvT k (R k).1 (R k).2.1 (R k).2.2 := by
  induction k with
  | zero => exact inv_base
  | succ k ih => exact inv_step k _ _ _ ih

/-! ### The code of a negative part -/

private theorem code_eq (k : ℕ) (S : Finset ℤ) (hB : IsBergmanExpansion S)
    (hmem : -2 * (k : ℤ) - 2 ∈ S) (hlo : ∀ i ∈ S, -2 * (k : ℤ) - 2 ≤ i)
    (hA : (posA S : ℤ) = negA S) :
    ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat =
      (posA S * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) := by
  have hmemU : -2 * (k : ℤ) - 2 ∈ S.filter (· < 0) := Finset.mem_filter.mpr ⟨hmem, by omega⟩
  have hbound : ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat <
      Nat.fib (2 * k + 2) := by
    rw [← Finset.add_sum_erase _ _ hmemU]
    have h0 : (-2 * (k : ℤ) - 2 + 2 * ((k + 1 : ℕ) : ℤ)).toNat = 0 := by
      rw [show -2 * (k : ℤ) - 2 + 2 * ((k + 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    rw [h0, Nat.fib_zero, zero_add]
    have hz := zeck_bound (2 * k) (-2 * (k : ℤ)) ((S.filter (· < 0)).erase (-2 * k - 2))
      (bergman_erase (fun i hi hj => hB i (Finset.mem_of_mem_filter i hi)
        (Finset.mem_of_mem_filter _ hj)) _) (by
        intro i hi
        have h1 := Finset.ne_of_mem_erase hi
        have h2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)
        have h3 := hlo i h2.1
        have h4 : i ≠ -2 * (k : ℤ) - 1 := fun e =>
          hB _ hmem (by rw [show -2 * (k : ℤ) - 2 + 1 = i by omega]; exact h2.1)
        have h5 : i < 0 := h2.2
        push_cast
        omega)
    calc _ = ∑ i ∈ (S.filter (· < 0)).erase (-2 * k - 2), Nat.fib (i - -2 * (k : ℤ) + 2).toNat :=
          Finset.sum_congr rfl (fun i _ => by congr 2; push_cast; ring)
      _ < _ := hz
  have hneg : negA S = ∑ i ∈ S.filter (· < 0), wN i := by
    unfold negA
    refine (Finset.sum_filter_of_ne (fun x _ hx => ?_)).symm
    by_contra h
    exact hx (wN_zero x (by omega))
  have hdvd : (Nat.fib (2 * k + 2) : ℤ) ∣
      ((∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) +
        Nat.fib (2 * k + 1) * negA S := by
    rw [hneg, Finset.mul_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hlo' := hlo i hi'.1
    have hneg' : i < 0 := hi'.2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, i = -((m : ℤ) + 1) := ⟨(-i - 1).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j + m + 1 = 2 * k + 2 := ⟨2 * k + 1 - m, by omega⟩
    have e1 : (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat = j := by
      rw [show i + 2 * ((k + 1 : ℕ) : ℤ) = ((j : ℕ) : ℤ) by push_cast; omega, Int.toNat_natCast]
    have e2 : wN i = (-1) ^ (m + 1) * Nat.fib (m + 1) := wN_eq i (m + 1) (by push_cast; omega)
    rw [e1, e2]
    have hD := fib_dOcagne j m
    rw [hj, show j + m = 2 * k + 1 by omega] at hD
    refine ⟨(-1) ^ (m + 1) * Nat.fib m, ?_⟩
    have hs : ((-1 : ℤ) ^ (m + 1)) * (-1) ^ (m + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination ((-1 : ℤ) ^ (m + 1)) * hD - (Nat.fib j : ℤ) * hs
  have hfib : (Nat.fib (2 * k + 2) : ℤ) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have hmod : (∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat) %
      Nat.fib (2 * k + 2) = (posA S * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) := by
    apply mod_eq_of_dvd_sub
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q - posA S, ?_⟩
    rw [← hA] at hq
    generalize (∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * ((k + 1 : ℕ) : ℤ)).toNat) = C at hq ⊢
    push_cast
    linear_combination hq + (posA S : ℤ) * hfib
  rw [← hmod, Nat.mod_eq_of_lt hbound]

/-- `F_{2k+1} F_{2k} ≡ F_{2k+2} - 1` modulo `F_{2k+2}`. -/
private theorem orbit_mod (k j : ℕ) :
    ((Nat.fib (2 * k + 1) + j) * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) =
      (Nat.fib (2 * k + 2) - 1 + j * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) := by
  apply mod_eq_of_dvd_sub
  have hD := fib_dOcagne 1 (2 * k)
  rw [show 1 + 2 * k + 1 = 2 * k + 2 by ring, show 1 + 2 * k = 2 * k + 1 by ring,
    pow_succ, pow_mul] at hD
  norm_num at hD
  have hfib : (Nat.fib (2 * k + 2) : ℤ) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  have hpos : 1 ≤ Nat.fib (2 * k + 2) := Nat.fib_pos.mpr (by omega)
  refine ⟨Nat.fib (2 * k + 1) - Nat.fib (2 * k) - 1, ?_⟩
  push_cast [hpos]
  linear_combination -hD - (Nat.fib (2 * k + 1) : ℤ) * hfib

end Helpers

/-- **The codes of the negative parts follow an orbit of addition modulo a Fibonacci number.**
Let $n \ge 1$, write $F_k$ for the Fibonacci numbers and $L_k$ for the Lucas numbers, and let
$c$ be a function from the natural numbers to the natural numbers such that
$c(N) = \sum_{i \in S,\, i < 0} F_{i+2n}$ (with $F_k$ read as $0$ for $k < 0$) whenever $S$ is a
base phi expansion of $N$. List the values $c(N)$ for $N = L_{2n-1} + 1, \dots, L_{2n+1}$ (the
interval $\Xi_n$) in increasing order of $N$, and merge every run of equal consecutive values
into a single entry. The resulting list is $(F_{2n} - 1 + j F_{2n-2}) \bmod F_{2n}$ for
$j = 0, 1, \dots, F_{2n} - 1$: the orbit of $F_{2n} - 1$ under addition of $F_{2n-2}$ in
$\mathbb{Z}/F_{2n}\mathbb{Z}$.

Here $c(N)$ is the paper's code $C(N)$ of the negative part $\beta^-(N)$ (the digits of $N$ at
negative positions), and the merged runs are its tridents.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 11 (`integers-2024-A24-thm-11`). -/
public theorem basePhi_negative_part_order_orbit (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℕ)
    (hc : ∀ N S, IsBasePhiExpansion N S →
      c N = ∑ i ∈ S.filter (· < 0), Nat.fib (i + 2 * n).toNat) :
    ((List.range' (lucasNumber (2 * n - 1) + 1) (lucasNumber (2 * n))).map c).destutter
        (· ≠ ·) =
      (List.range (Nat.fib (2 * n))).map
        (fun j => (Nat.fib (2 * n) - 1 + j * Nat.fib (2 * n - 2)) % Nat.fib (2 * n))
    := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, hY, hZ, -, gY, gZ⟩ := inv_all k
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega,
    show 2 * (k + 1) = 2 * k + 2 by ring]
  have gl := G1_append gY gZ
  have hcode : ∀ p ∈ (R k).2.1 ++ (R k).2.2,
      c p.1 = (posA p.2 * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨hB, hv, hA, hb, hlo, -, -⟩ := hY p hp
      rw [hc p.1 p.2 ⟨hB, hv⟩]
      exact code_eq k p.2 hB hlo (fun i hi => (hb i hi).1) hA
    · obtain ⟨hB, hv, hA, hb, hlo, -⟩ := hZ p hp
      rw [hc p.1 p.2 ⟨hB, hv⟩]
      exact code_eq k p.2 hB hlo (fun i hi => (hb i hi).1) hA
  generalize (R k).2.1 ++ (R k).2.2 = l at gl hcode
  cases l with
  | nil => exact gl.elim
  | cons p t =>
    obtain ⟨hp1, hpA, ht⟩ := gl
    obtain ⟨hfst, hle⟩ := G_fst t _ _ _ _ ht
    have r3 : lucasNumber (2 * k + 3) = lucasNumber (2 * k + 2) + lucasNumber (2 * k + 1) :=
      lucas_rec (2 * k + 1)
    have l2 := lucas_pos (2 * k + 2)
    obtain ⟨f2, f3, -, -⟩ := fib_facts k
    have p1 : 0 < Nat.fib (2 * k + 1) := Nat.fib_pos.mpr (by omega)
    set g : ℕ → ℕ := fun a => (a * Nat.fib (2 * k)) % Nat.fib (2 * k + 2) with hg_def
    have hrange : List.range' (lucasNumber (2 * k + 1) + 1) (lucasNumber (2 * k + 2)) =
        (p :: t).map Prod.fst := by
      rw [List.map_cons, hfst, show lucasNumber (2 * k + 2) =
        (lucasNumber (2 * k + 3) - p.1) + 1 by omega, List.range'_succ, hp1]
    have hmapc : (p :: t).map (c ∘ Prod.fst) = (p :: t).map (fun q => g (posA q.2)) :=
      List.map_congr_left (fun q hq => hcode q hq)
    have hgne : ∀ z, posA p.2 ≤ z → z < Nat.fib (2 * k + 3) - 1 → g z ≠ g (z + 1) := by
      intro z hz1 hz2 heq
      have h2 : 2 ≤ Nat.fib (2 * k + 2) := by omega
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0
          norm_num at h2
        · exact h0
      have q0 : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
      have hlt : Nat.fib (2 * k) < Nat.fib (2 * k + 2) := by omega
      have h1 : (z * Nat.fib (2 * k) + 0) % Nat.fib (2 * k + 2) =
          (z * Nat.fib (2 * k) + Nat.fib (2 * k)) % Nat.fib (2 * k + 2) := by
        simpa [g, add_mul] using heq
      have h2 := Nat.ModEq.add_left_cancel' _ h1
      unfold Nat.ModEq at h2
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h2
      omega
    obtain ⟨hd, -⟩ := destutter_G g t _ _ _ _ ht hgne
    rw [hrange, List.map_map, hmapc, List.map_cons, List.destutter_cons', hd,
      show posA p.2 = Nat.fib (2 * k + 1) by omega,
      show Nat.fib (2 * k + 3) - 1 + 1 - Nat.fib (2 * k + 1) = Nat.fib (2 * k + 2) by omega,
      List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left (fun j _ => ?_)
    exact orbit_mod k j

end

end MetaMathlibExt
