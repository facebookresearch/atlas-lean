/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PartitionGenus
public import MathlibExt.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import all MathlibExt.Combinatorics.Enumerative.ZagierCyclicPermutationProduct
import all MathlibExt.Combinatorics.Enumerative.LinearChordBubbles
import Mathlib.Tactic.Group
import all MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The positive-genus generating functions of pairings

Slicing a marked face preserves the pairing and gives a recurrence for its face-count polynomial.
The central difference in the color variable determines this polynomial in the binomial basis.
Writing its coefficients as powers of the odd logarithm then gives the rational numerator;
reduction modulo two shows that its highest coefficient does not cancel.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial Finset

-- Coloring a face permutation amounts to choosing one color per orbit, even on the empty set.
private theorem cycleColorings_card {n : ℕ} (π : Equiv.Perm (Fin n)) (N : ℕ) :
    Nat.card {f : Fin n → Fin N // ∀ i, f (π i) = f i} = N ^ cycleQuotientCount π := by
  classical
  let e : {f : Fin n → Fin N // ∀ i, f (π i) = f i} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid π) → Fin N) :=
    { toFun := fun f => Quotient.lift f.val (fun _ _ h =>
        ((sameCycle_setoid_le_iff (τ := π) (s := Setoid.ker f.val)).mpr
          (fun i => (f.property i).symm)) h)
      invFun := fun h => ⟨fun i => h ⟦i⟧, fun i => congrArg h (Quotient.sound
        (Equiv.Perm.SameCycle.refl π i).apply_right.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun h => funext (fun q => Quotient.inductionOn q (fun _ => rfl)) }
  rw [Nat.card_congr e]
  simp [cycleQuotientCount]

private theorem parts_card_eq_cycles {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.partition.parts.card = cycleQuotientCount π := by
  simp only [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType,
    Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate]

-- Positive genus avoids any ambiguity from truncated subtraction; parity removes the floor.
private theorem pairing_genus_iff_faces {k g : ℕ} (hg : 0 < g) (hkg : 2 * g ≤ k)
    {τ : Equiv.Perm (Fin (2 * k))} (ht : τ.partition.parts = Multiset.replicate k 2) :
    setPartitionGenus τ = g ↔ (finRotate (2 * k) * τ⁻¹).partition.parts.card = k + 1 - 2 * g := by
  let π := finRotate (2 * k) * τ⁻¹
  let c := π.partition.parts.card
  have ht' : τ.partition.parts.card = k := by rw [ht, Multiset.card_replicate]
  have hrot : (finRotate (2 * k)).sign = -1 := by
    rw [sign_finRotate, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
    simp
  have hs (p : Equiv.Perm (Fin (2 * k))) :
      p.sign = (-1 : ℤˣ) ^ (2 * k + p.partition.parts.card) := by
    rw [parts_card_eq_cycles, sign_eq_neg_one_pow_card_add_cycleQuotientCount, Fintype.card_fin]
  have hmul : π * τ = finRotate (2 * k) := by simp [π, mul_assoc]
  have hsign := congrArg Equiv.Perm.sign hmul
  rw [map_mul, hs π, hs τ, ht', hrot, ← pow_add] at hsign
  have hp : (-1 : ℤˣ) ^ ((2 * k + c + (2 * k + k)) + 1) = 1 := by
    rw [pow_succ]
    change (-1 : ℤˣ) ^ (2 * k + π.partition.parts.card + (2 * k + k)) * (-1) = 1
    rw [hsign, neg_one_mul, neg_neg]
  have hh := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hp
  rw [Nat.even_iff] at hh
  change (2 * k + 1 - τ.partition.parts.card - c) / 2 = g ↔ c = k + 1 - 2 * g
  rw [ht']
  omega

private theorem count_vanishes_below_twice_genus (g k : ℕ) (hk : k < 2 * g) :
    partitionGenusCount (2 * k) (Multiset.replicate k 2) g = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro τ _ hτ
  obtain ⟨_, ht, h⟩ := hτ
  rw [setPartitionGenus, ht, Multiset.card_replicate] at h
  by_cases hpos : k = 0
  · subst k
    omega
  · have hne : (finRotate (2 * k) * τ⁻¹).partition.parts ≠ 0 := by
      intro he
      have hs := (finRotate (2 * k) * τ⁻¹).partition.parts_sum
      rw [he, Multiset.sum_zero, Fintype.card_fin] at hs
      omega
    have := Multiset.card_pos.mpr hne
    omega

private def pairingPerms (k : ℕ) : Finset (Equiv.Perm (Fin (2 * k))) :=
  univ.filter fun τ => IsIncreasingCyclePerm τ ∧ τ.partition.parts = Multiset.replicate k 2

private noncomputable def facePolynomial (k : ℕ) : Polynomial ℕ :=
  ∑ τ ∈ pairingPerms k, Polynomial.X ^ (finRotate (2 * k) * τ⁻¹).partition.parts.card

private theorem facePolynomial_coeff (k g : ℕ) (hg : 0 < g) (hkg : 2 * g ≤ k) :
    (facePolynomial k).coeff (k + 1 - 2 * g) =
      partitionGenusCount (2 * k) (Multiset.replicate k 2) g := by
  classical
  rw [facePolynomial, Polynomial.finsetSum_coeff, pairingPerms, sum_filter,
    partitionGenusCount, card_filter]
  apply sum_congr rfl
  intro τ _
  by_cases h : τ.partition.parts = Multiset.replicate k 2
  · by_cases hi : IsIncreasingCyclePerm τ
    · simp only [hi, h, true_and, and_true, ite_true, Polynomial.coeff_X_pow,
        pairing_genus_iff_faces hg hkg h]
      split_ifs <;> simp_all
    · simp [hi]
  · simp [h]

private theorem facePolynomial_eval (k N : ℕ) :
    (facePolynomial k).eval N = Nat.card (Σ τ : pairingPerms k,
      {f : Fin (2 * k) → Fin N // ∀ i, f ((finRotate (2 * k) * τ.val⁻¹) i) = f i}) := by
  classical
  rw [facePolynomial, Polynomial.eval_finsetSum, Nat.card_sigma]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, cycleColorings_card, ← parts_card_eq_cycles]
  exact (Finset.sum_coe_sort _ _).symm

private def den (s : ℕ) : ℕ := ∏ h ∈ range (s + 1), (2 * h + 3)

private def dropFactor (s h : ℕ) : ℕ := ∏ t ∈ (range (s + 1)).erase h, (2 * t + 3)

private theorem mul_dropFactor (s h : ℕ) (hh : h ≤ s) :
    (2 * h + 3) * dropFactor s h = den s :=
  mul_prod_erase _ (fun t => 2 * t + 3) (mem_range.mpr (by omega))

private theorem den_pos (s : ℕ) : 0 < den s :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by omega)

private theorem factorial_twice (n : ℕ) :
    (2 * n).factorial = 2 ^ n * n.factorial * (2 * n - 1).doubleFactorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.doubleFactorial_two_mul_succ_sub_one, show 2 * (n + 1) = 2 * n + 2 by omega,
      Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), ih, Nat.factorial_succ n, pow_succ]
    ring

-- Truncation of `D * (atanh(√z)/√z - 1)/z` through degree `s`, with `D = den s`.
private noncomputable def harmonicInt (s : ℕ) : Polynomial ℕ :=
  ∑ h ∈ range (s + 1), monomial h (dropFactor s h)

private theorem harmonicInt_coeff (s h : ℕ) (hh : h ≤ s) :
    (harmonicInt s).coeff h = dropFactor s h := by
  rw [harmonicInt, finsetSum_coeff, sum_eq_single_of_mem h (mem_range.mpr (by omega))]
  · simp
  · intro b _ hne
    simp [coeff_monomial, Ne.symm hne]

private noncomputable def integerWeight (s i : ℕ) : ℕ :=
  (2 * (2 * (s + 1) + i) - 1).doubleFactorial * ((s + 1).factorial / (i + 1).factorial) *
    ((harmonicInt s) ^ (i + 1)).coeff (s - i) * den s ^ (s - i)

private noncomputable def numeratorInt (s : ℕ) : Polynomial ℤ :=
  ∑ i ∈ range (s + 1), C (integerWeight s i : ℤ) *
    (X ^ i * (1 - C 2 * X) ^ (s - i))

private theorem numeratorInt_degree_le (s : ℕ) : (numeratorInt s).natDegree ≤ s := by
  have hd : (1 - C 2 * X : Polynomial ℤ).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_mul_le.trans
  have h₁ := natDegree_X_pow_le (R := ℤ) i
  have h₂ := natDegree_pow_le_of_le (s - i) hd
  simp only [Nat.mul_one] at h₂
  have := mem_range.mp hi
  omega

private theorem integerWeight_last_mod (s : ℕ) : (integerWeight s s : ZMod 2) = 1 := by
  have h₀ : (harmonicInt s).eval 0 = dropFactor s 0 := by
    rw [← coeff_zero_eq_eval_zero, harmonicInt_coeff s 0 (by omega)]
  rw [integerWeight, Nat.doubleFactorial_two_mul_sub_one, Nat.sub_self,
    Nat.div_self (Nat.factorial_pos _), pow_zero, mul_one,
    mul_one, coeff_zero_eq_eval_zero, eval_pow, h₀]
  push_cast
  simp [dropFactor, Nat.cast_prod, Nat.cast_add, Nat.cast_mul,
    show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide]

-- Modulo two the factor `1 - 2 X` is one. Only the final summand can then contribute to `X^s`.
private theorem numeratorInt_degree (s : ℕ) : (numeratorInt s).natDegree = s := by
  let φ := Int.castRingHom (ZMod 2)
  have hmap : (numeratorInt s).map φ =
      ∑ i ∈ range (s + 1), C (integerWeight s i : ZMod 2) * X ^ i := by
    have htwo : (2 : Polynomial (ZMod 2)) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (Polynomial.C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    simp [numeratorInt, φ, Polynomial.map_sum, htwo]
  have hc : ((numeratorInt s).map φ).coeff s = 1 := by
    rw [hmap, finsetSum_coeff, sum_eq_single_of_mem s (mem_range.mpr (by omega))]
    · simp [integerWeight_last_mod]
    · intro b _ hne
      simp [coeff_X_pow, Ne.symm hne]
  apply (numeratorInt_degree_le s).antisymm
  apply le_natDegree_of_ne_zero
  intro h
  rw [coeff_map, h, map_zero] at hc
  exact zero_ne_one hc

private noncomputable def denomQ (s : ℕ) : ℚ :=
  ((s + 1).factorial : ℚ) * (den s : ℚ) ^ (s + 1)

private theorem denomQ_ne (s : ℕ) : denomQ s ≠ 0 := by
  have hd : (0 : ℚ) < den s := by exact_mod_cast den_pos s
  unfold denomQ
  positivity

-- The integer numerator is in `Y = 2X`. Undo the denominator and the change of variable.
private noncomputable def directNumerator (s : ℕ) : Polynomial ℚ :=
  C (denomQ s)⁻¹ * ((numeratorInt s).map (Int.castRingHom ℚ)).comp (C 2 * X)

private theorem directNumerator_degree (s : ℕ) : (directNumerator s).natDegree = s := by
  rw [directNumerator, natDegree_C_mul (inv_ne_zero (denomQ_ne s)), natDegree_comp,
    natDegree_C_mul_X _ (by norm_num : (2 : ℚ) ≠ 0), mul_one,
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), numeratorInt_degree]

private theorem numeratorInt_at_zero (s : ℕ) : (numeratorInt s).eval 0 = integerWeight s 0 := by
  rw [numeratorInt, eval_finsetSum, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  · intro b _ hne
    simp [hne]

private theorem directNumerator_constant (s : ℕ) :
    (directNumerator s).eval 0 = ((4 * (s + 1)).factorial : ℚ) /
      (2 ^ (2 * (s + 1)) * ((2 * (s + 1) + 1).factorial : ℚ)) := by
  have hd : (den s : ℚ) ≠ 0 := by exact_mod_cast (den_pos s).ne'
  have hf : (((s + 1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have htw : (2 * (s : ℚ) + 3) * (dropFactor s s : ℚ) = den s := by
    exact_mod_cast mul_dropFactor s s le_rfl
  have h0 : (directNumerator s).eval 0 = (denomQ s)⁻¹ * (integerWeight s 0 : ℚ) := by
    simp only [directNumerator, eval_mul, eval_C, eval_comp, eval_X, mul_zero]
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, numeratorInt_at_zero]
    rfl
  rw [h0]
  calc
    _ = (integerWeight s 0 : ℚ) / denomQ s := by rw [div_eq_mul_inv, mul_comm]
    _ = ((2 * (2 * (s + 1)) - 1).doubleFactorial : ℚ) / (2 * (s : ℚ) + 3) := by
      apply (div_eq_div_iff (denomQ_ne s) (by positivity)).2
      simp only [integerWeight, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Nat.factorial_one,
        Nat.div_one, pow_one, harmonicInt_coeff s s le_rfl, denomQ, Nat.cast_mul, Nat.cast_pow]
      rw [pow_succ (den s : ℚ)]
      linear_combination
        ((2 * (2 * (s + 1)) - 1).doubleFactorial : ℚ) * ((s + 1).factorial : ℚ) *
          (den s : ℚ) ^ s * htw
    _ = _ := by
      rw [show 4 * (s + 1) = 2 * (2 * (s + 1)) by omega, factorial_twice,
        Nat.factorial_succ (2 * (s + 1))]
      push_cast
      field_simp
      ring

private noncomputable def binomFactor (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale (-4 : ℚ) (PowerSeries.binomialSeries ℚ r)

private theorem binomFactor_add (r t : ℚ) :
    binomFactor (r + t) = binomFactor r * binomFactor t := by
  simp only [binomFactor, PowerSeries.binomialSeries_add, map_mul]

private theorem binomFactor_nat (a : ℕ) :
    binomFactor a = (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) ^ a := by
  simp only [binomFactor, PowerSeries.binomialSeries_nat, map_pow, map_add, map_one,
    PowerSeries.rescale_X, map_neg, neg_mul, sub_eq_add_neg]

-- The mth shifted half-integral binomial series, with its denominator cleared.
private theorem coeff_binomFactor (m j : ℕ) :
    PowerSeries.coeff j (binomFactor (-(m + 1 / 2 : ℚ))) * ((2 * m - 1).doubleFactorial : ℚ) *
        (j.factorial : ℚ) =
      (2 : ℚ) ^ j * ((2 * (m + j) - 1).doubleFactorial : ℚ) := by
  simp only [binomFactor, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one]
  induction j with
  | zero => simp
  | succ j ih =>
    let r : ℚ := -(m + 1 / 2 : ℚ)
    have hc : ((j : ℚ) + 1) * Ring.choose r (j + 1) = Ring.choose r j * (r - j) := by
      simpa [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add] using
        Ring.choose_smul_choose r (Nat.le_succ j)
    have hf : ((2 * (m + (j + 1)) - 1).doubleFactorial : ℚ) =
        (2 * (m + j) - 1).doubleFactorial * (2 * ((m : ℚ) + j) + 1) := by
      rw [← Nat.add_assoc, Nat.doubleFactorial_two_mul_succ_sub_one]
      push_cast
      ring
    change (-4 : ℚ) ^ (j + 1) * Ring.choose r (j + 1) * _ * _ = _
    rw [hf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
    change (-4 : ℚ) ^ j * (-4) * Ring.choose r (j + 1) * _ * (((j : ℚ) + 1) * _) = _
    calc
      _ = (-4 : ℚ) ^ j * ((2 * m - 1).doubleFactorial : ℚ) * (j.factorial : ℚ) * (-4) *
          (((j : ℚ) + 1) * Ring.choose r (j + 1)) := by ring
      _ = 2 * (2 * ((m : ℚ) + j) + 1) *
          ((-4 : ℚ) ^ j * Ring.choose r j * ((2 * m - 1).doubleFactorial : ℚ) *
            (j.factorial : ℚ)) := by
            rw [hc]
            dsimp [r]
            ring
      _ = _ := by dsimp [r]; rw [ih]; ring

/-- The weight of the `i`-th term of `closedCoeff s k`; `weightQ_formula` makes it explicit. -/
@[no_expose] noncomputable def weightQ (s i : ℕ) : ℚ :=
  (denomQ s)⁻¹ * (integerWeight s i : ℚ) * 2 ^ i

-- Collect all powers of `1 - 4X` over one denominator.
private theorem numerator_expansion (s : ℕ) :
    PowerSeries.X ^ (2 * (s + 1)) * (directNumerator s : PowerSeries ℚ) *
        binomFactor (-((6 * ((s : ℚ) + 1) - 1) / 2)) =
      ∑ i ∈ range (s + 1), PowerSeries.C (weightQ s i) * PowerSeries.X ^ (2 * (s + 1) + i) *
        binomFactor (-(((2 * (s + 1) + i : ℕ) : ℚ) + 1 / 2)) := by
  let ψ : Polynomial ℤ →+* PowerSeries ℚ := coeToPowerSeries.ringHom.comp
    ((compRingHom (C 2 * X : Polynomial ℚ)).comp (mapRingHom (Int.castRingHom ℚ)))
  have hC (z : ℤ) : ψ (C z) = PowerSeries.C (z : ℚ) := by simp [ψ]
  have hX : ψ X = PowerSeries.C (2 : ℚ) * PowerSeries.X := by simp [ψ]
  have hcast : (directNumerator s : PowerSeries ℚ) =
      PowerSeries.C (denomQ s)⁻¹ * ψ (numeratorInt s) := by
    simp [directNumerator, ψ]
  rw [hcast, numeratorInt, map_sum, mul_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hie : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
  have hb : (1 - PowerSeries.C (4 : ℚ) * PowerSeries.X) ^ (s - i) *
        binomFactor (-((6 * ((s : ℚ) + 1) - 1) / 2)) =
      binomFactor (-(((2 * (s + 1) + i : ℕ) : ℚ) + 1 / 2)) := by
    rw [← binomFactor_nat, ← binomFactor_add]
    congr 1
    rw [Nat.cast_sub hie]
    push_cast
    ring
  have htwo : PowerSeries.C (2 : ℚ) * (PowerSeries.C 2 * PowerSeries.X) =
      PowerSeries.C 4 * PowerSeries.X := by rw [← mul_assoc, ← map_mul]; norm_num
  simp only [map_mul, map_sub, map_pow, map_one, hC, hX, Int.cast_natCast, Int.cast_ofNat,
    htwo, weightQ, mul_pow, pow_add, ← hb]
  ring

-- The remaining assertion about the counting series can be checked coefficientwise, entirely
-- in rational arithmetic and without divisions by possibly vanishing polynomial factors.
/-- The finite sum, with weights `weightQ s i`, on the right-hand side of `pairing_closed_coeff`. -/
noncomputable def closedCoeff (s k : ℕ) : ℚ :=
  ∑ i ∈ range (s + 1),
    let m := 2 * (s + 1) + i
    if m ≤ k then weightQ s i * ((2 : ℚ) ^ (k - m) * ((2 * k - 1).doubleFactorial : ℚ) /
      (((2 * m - 1).doubleFactorial : ℚ) * ((k - m).factorial : ℚ))) else 0

private theorem coeff_numerator_series (s k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X ^ (2 * (s + 1)) * (directNumerator s : PowerSeries ℚ) *
      binomFactor (-((6 * ((s : ℚ) + 1) - 1) / 2))) = closedCoeff s k := by
  rw [numerator_expansion, map_sum, closedCoeff]
  apply sum_congr rfl
  intro i _
  dsimp only
  let m := 2 * (s + 1) + i
  change PowerSeries.coeff k (PowerSeries.C _ * PowerSeries.X ^ m * binomFactor _) = _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hm : m ≤ k
  · rw [ite_eq_left hm, ite_eq_left hm]
    congr 1
    apply (eq_div_iff
      (mul_ne_zero (by exact_mod_cast (Nat.doubleFactorial_pos _).ne') (by positivity))).2
    rw [← mul_assoc]
    simpa only [Nat.add_sub_of_le hm] using coeff_binomFactor m (k - m)
  · simp [hm, m] at *

-- Restrict the map-slicing bijection to the diagonal conjugacy class of pairings. Slicing
-- preserves the whole diagonal permutation, not merely its number of cycles.
private abbrev DartPerm (k : ℕ) := Equiv.Perm (Fin (2 * k))

private abbrev isMatching {k : ℕ} (a : DartPerm k) := a.cycleType = Multiset.replicate k 2

private abbrev layout (k v : ℕ) := {q : DartPerm k × DartPerm k //
  isMatching (zagDiagonal q.1 q.2) ∧ cycleQuotientCount q.2 = v}

private abbrev markedTip {k v : ℕ} (q : layout k v) :=
  {x : Fin (2 * k) // zagNontrivialAntiExceedance q.1.1 q.1.2 x}

private abbrev markedCycles {k v : ℕ} (q : layout k v) (d : ℕ) :=
  {m : Σ root, ZagOddMarks q.1.1 q.1.2 root // m.2.depth = d}

private theorem matching_exceedances {k : ℕ} (e a : DartPerm k) (ha : isMatching a) :
    Nat.card {x // zagExceedance e a x} = k := by
  classical
  have hm := (sum_mul_bubbleCount.diagram_iff_cycleType a).mpr ha
  let flip : {x // zagExceedance e a x} ≃ {x // ¬zagExceedance e a x} :=
    Equiv.subtypeEquiv a fun x => by
      rw [zagExceedance, zagExceedance, (hm x).2, not_lt]
      exact lt_iff_le_and_ne.trans (and_iff_left (e.symm.injective.ne (hm x).1.symm))
  have h := Fintype.card_congr flip
  rw [Fintype.card_subtype_compl, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card]
  omega

private theorem tip_count (k v : ℕ) (hk : 0 < k) (q : layout k v) :
    Nat.card (markedTip q) = k + 1 - v := by
  have hr := zagCard_reflected_exceedances (by omega : 0 < 2 * k) q.1.1 q.1.2
  have hm : isMatching (zagDiagonal q.1.1 q.1.2)⁻¹ :=
    (Equiv.Perm.cycleType_inv _).trans q.2.1
  rw [matching_exceedances _ _ hm] at hr
  rw [markedTip, zagCard_nontrivialAntiExceedances, q.2.2]
  omega

private abbrev tipPlanes (k v : ℕ) := {p : ZagPointedPlane (2 * k) //
  isMatching (zagDiagonal p.order p.vertical) ∧ cycleQuotientCount p.vertical = v}

private abbrev oddPlanes (k v : ℕ) := {q : ZagOddMarkedPlane (2 * k) //
  isMatching (zagDiagonal q.order q.vertical) ∧
    cycleQuotientCount q.vertical = v + 2 * (q.marks.depth + 1)}

private def tipEquiv (k v : ℕ) : (Σ q : layout k v, markedTip q) ≃ tipPlanes k v where
  toFun q := ⟨⟨q.1.1.1, q.1.1.2, q.2.1, q.2.2⟩, q.1.2⟩
  invFun p := ⟨⟨(p.1.order, p.1.vertical), p.2⟩, ⟨p.1.point, p.1.point_property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def sliceMatching (k v : ℕ) : tipPlanes k v ≃ oddPlanes k v := by
  let E : ZagPointedPlane (2 * k) ≃ ZagOddMarkedPlane (2 * k) :=
    ⟨fun p => (zagFullSlice p).out, fun q => (zagFullMerge q).out,
      zagFullMerge_fullSlice, zagFullSlice_fullMerge⟩
  exact Equiv.subtypeEquiv E (fun p => by
    dsimp only [E, Equiv.coe_fn_mk]
    rw [zagFullSlice_diagonal, zagFullSlice_cycleCount, Nat.add_right_cancel_iff])

private noncomputable def splitMarks (k v : ℕ) : oddPlanes k v ≃
    Σ d : Fin (2 * k), Σ q : layout k (v + 2 * (d.val + 1)), markedCycles q d.val where
  toFun p := ⟨⟨p.1.marks.depth, p.1.marks.depth_lt⟩,
    ⟨(p.1.order, p.1.vertical), p.2⟩, ⟨⟨p.1.root, p.1.marks⟩, rfl⟩⟩
  invFun x := ⟨⟨x.2.1.1.1, x.2.1.1.2, x.2.2.1.1, x.2.2.1.2⟩, x.2.1.2.1,
    x.2.2.2.symm ▸ x.2.1.2.2⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨d, hd⟩, ⟨⟨e, π⟩, he⟩, ⟨⟨r, marks⟩, hm⟩⟩
    change ZagOddMarks e π r at marks
    change marks.depth = d at hm
    subst d
    rfl

private theorem layout_recurrence (k v : ℕ) (hk : 0 < k) :
    (k + 1 - v) * Nat.card (layout k v) = ∑ d : Fin (2 * k),
      (v + 2 * (d.val + 1)).choose (2 * d.val + 3) * Nat.card (layout k (v + 2 * (d.val + 1))) := by
  classical
  let E := (tipEquiv k v).trans ((sliceMatching k v).trans (splitMarks k v))
  have h := Nat.card_congr E
  rw [Nat.card_sigma, Nat.card_sigma] at h
  simp_rw [tip_count k v hk] at h
  have hmarks {w : ℕ} (q : layout k w) (d : ℕ) : Nat.card (markedCycles q d) =
      w.choose (2 * d + 3) := (zagCard_oddMarks_depth _ _ d).trans (by rw [q.2.2])
  simp_rw [Nat.card_sigma, hmarks] at h
  simpa only [sum_const, card_univ, Nat.nsmul_eq_mul, Nat.card_eq_fintype_card,
    mul_comm] using h

private abbrev faceMatch (k v : ℕ) :=
  {a : DartPerm k // isMatching a ∧ cycleQuotientCount (finRotate (2 * k) * a⁻¹) = v}

private theorem cycles_conjugate {n : ℕ} (e a : Equiv.Perm (Fin n)) :
    cycleQuotientCount (e * a * e⁻¹) = cycleQuotientCount a := by
  simp only [cycleQuotientCount_eq, Equiv.Perm.card_fixedPoints, Equiv.Perm.cycleType_conj]

private noncomputable def relabelLayout (k v : ℕ) : (DartPerm k × faceMatch k v) ≃ layout k v := by
  let r := finRotate (2 * k)
  let vert (e a : DartPerm k) := e * (r * a⁻¹) * e⁻¹
  let edge (e π : DartPerm k) := (e⁻¹ * π * e)⁻¹ * r
  have hdiag (e a) : zagDiagonal e (vert e a) = (e * r) * a * (e * r)⁻¹ := by
    simp only [zagDiagonal, zagHorizontal, vert, r]
    group
  have h₁ (e a) : edge e (vert e a) = a := by dsimp [edge, vert]; group
  have h₂ (e π) : vert e (edge e π) = π := by dsimp [edge, vert]; group
  refine ⟨fun ⟨e, a⟩ => ⟨(e, vert e a.1), ?_, ?_⟩,
    fun q => (q.1.1, ⟨edge q.1.1 q.1.2, ?_, ?_⟩), ?_, ?_⟩
  · change (zagDiagonal e (vert e a.1)).cycleType = _
    rw [hdiag, Equiv.Perm.cycleType_conj]
    exact a.2.1
  · exact (cycles_conjugate _ _).trans a.2.2
  · have h := hdiag q.1.1 (edge q.1.1 q.1.2)
    rw [h₂] at h
    have ht := q.2.1
    change (zagDiagonal q.1.1 q.1.2).cycleType = _ at ht
    rwa [h, Equiv.Perm.cycleType_conj] at ht
  · have h := cycles_conjugate q.1.1 (r * (edge q.1.1 q.1.2)⁻¹)
    change cycleQuotientCount (vert q.1.1 (edge q.1.1 q.1.2)) = _ at h
    rw [h₂] at h
    exact h.symm.trans q.2.2
  · rintro ⟨e, a⟩
    exact Prod.ext rfl (Subtype.ext (h₁ e a.1))
  · intro q
    exact Subtype.ext (Prod.ext rfl (h₂ q.1.1 q.1.2))

private theorem faceMatch_recurrence (k v : ℕ) (hk : 0 < k) :
    (k + 1 - v) * Nat.card (faceMatch k v) = ∑ d : Fin (2 * k),
      (v + 2 * (d.val + 1)).choose (2 * d.val + 3) *
        Nat.card (faceMatch k (v + 2 * (d.val + 1))) := by
  have h := layout_recurrence k v hk
  have he (w : ℕ) : Nat.card (layout k w) = Nat.card (DartPerm k) * Nat.card (faceMatch k w) := by
    rw [← Nat.card_congr (relabelLayout k w), Nat.card_prod]
  simp_rw [he, mul_left_comm _ (Nat.card (DartPerm k))] at h
  rw [← mul_sum] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

-- On two-element cycles the increasing order is automatic. Conversely, the prescribed
-- partition contains no singleton, hence it consists entirely of nontrivial cycles.
private theorem matching_iff {k : ℕ} (a : DartPerm k) :
    isMatching a ↔ IsIncreasingCyclePerm a ∧ a.partition.parts = Multiset.replicate k 2 := by
  constructor
  · intro ha
    have hi := (sum_mul_bubbleCount.diagram_iff_cycleType a).2 ha
    have hs : a.support = univ := eq_univ_of_forall fun i => Equiv.Perm.mem_support.mpr (hi i).1
    refine ⟨?_, ?_⟩
    · intro x y hx hxy
      obtain ⟨m, rfl⟩ := hxy.exists_nat_pow_eq
      have h (m : ℕ) : (a ^ m) x = x ∨ (a ^ m) x = a x := by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · exact Or.inr (congrArg a h)
          · exact Or.inl ((congrArg a h).trans (hi x).2)
      rcases h m with h | h
      · simpa only [h] using hx
      · rw [h]
    · simp [Equiv.Perm.parts_partition, hs, ha]
  · rintro ⟨_, hp⟩
    rw [Equiv.Perm.parts_partition] at hp
    have hone : 1 ∉ Multiset.replicate k (2 : ℕ) := fun h => by
      have := Multiset.eq_of_mem_replicate h
      omega
    have h0 : Fintype.card (Fin (2 * k)) - a.support.card = 0 := by
      by_contra hn
      apply hone
      rw [← hp, Multiset.mem_add]
      exact Or.inr (Multiset.mem_replicate.mpr ⟨hn, rfl⟩)
    simpa only [h0, Multiset.replicate_zero, add_zero] using hp

private theorem facePolynomial_coeff_card (k v : ℕ) :
    (facePolynomial k).coeff v = Nat.card (faceMatch k v) := by
  classical
  have hc : Nat.card (faceMatch k v) = #{a : DartPerm k | isMatching a ∧
      cycleQuotientCount (finRotate (2 * k) * a⁻¹) = v} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [hc, facePolynomial, finsetSum_coeff, pairingPerms, sum_filter, card_filter]
  apply sum_congr rfl
  intro a _
  simp only [← matching_iff, parts_card_eq_cycles, coeff_X_pow]
  split_ifs <;> grind only

private theorem faceMatch_le {k v : ℕ} (hk : 0 < k) (a : faceMatch k v) : v ≤ k + 1 := by
  classical
  let q := relabelLayout k v (1, a)
  let e := q.1.1
  let π := q.1.2
  have hr := zagCard_reflected_exceedances (by omega : 0 < 2 * k) e π
  have hm : isMatching (zagDiagonal e π)⁻¹ := (Equiv.Perm.cycleType_inv _).trans q.2.1
  rw [matching_exceedances _ _ hm] at hr
  have ht := zagCard_trivialAntiExceedances e π
  have hu : Nat.card {x // zagTrivialAntiExceedance e π x} ≤
      Nat.card {x // ¬zagExceedance e π x} :=
    Nat.card_le_card_of_injective
      (fun x => ⟨x.val, zagTrivialAntiExceedance_not_exceedance e π x.2⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun y : {x // ¬zagExceedance e π x} => y.val) h))
  rw [ht, show cycleQuotientCount π = v from q.2.2] at hu
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin] at hu hr
  omega

private noncomputable def row (k : ℕ) := (facePolynomial k).map (Nat.castRingHom ℤ)

private theorem row_coeff (k v : ℕ) : (row k).coeff v = Nat.card (faceMatch k v) := by
  simp [row, coeff_map, facePolynomial_coeff_card]

private theorem row_bound (k : ℕ) (hk : 0 < k) : (row k).natDegree ≤ k + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro v hv
  let : IsEmpty (faceMatch k v) := ⟨fun a => (faceMatch_le hk a).not_gt hv⟩
  simp [row_coeff]

private theorem row_zero (k : ℕ) (hk : 0 < k) : (row k).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, row_coeff]
  let : IsEmpty (faceMatch k 0) := ⟨fun a => by
    have h := a.2.2
    rw [← parts_card_eq_cycles, Multiset.card_eq_zero] at h
    have hs := (finRotate (2 * k) * a.val⁻¹).partition.parts_sum
    rw [h, Multiset.sum_zero, Fintype.card_fin] at hs
    omega⟩
  simp

private theorem row_one (k : ℕ) (hk : 0 < k) : (row k).eval 1 = (2 * k - 1).doubleFactorial := by
  classical
  have hf : pairingPerms k = univ.filter (fun a : DartPerm k => isMatching a) := by
    ext a
    simp only [pairingPerms, mem_filter, mem_univ, true_and, matching_iff]
  have h : (pairingPerms k).card * (2 ^ k * k.factorial) = (2 * k).factorial := by
    rw [hf]
    simpa [isMatching, Multiset.toFinset_replicate, Multiset.mem_replicate, hk.ne', mul_comm k 2]
      using Equiv.Perm.card_of_cycleType_mul_eq (Fin (2 * k)) (Multiset.replicate k 2)
  rw [factorial_twice, mul_comm (2 ^ k * k.factorial)] at h
  have hn := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ k * k.factorial) h
  simp [row, facePolynomial, Polynomial.map_sum, eval_finsetSum, hn]

private theorem row_taylor (k v : ℕ) (hk : 0 < k) (z : ℤ) :
    (taylor z (row k)).coeff v = ∑ m ∈ range (2 * k + 2),
      ((m + v).choose v : ℤ) * (row k).coeff (m + v) * z ^ m := by
  rw [taylor_coeff]
  have hd := natDegree_hasseDeriv_le (row k) v
  have hb := row_bound k hk
  rw [eval_eq_sum_range' (by omega : (hasseDeriv v (row k)).natDegree < 2 * k + 2)]
  simp only [hasseDeriv_coeff]

-- Double-counting marked faces says exactly that this polynomial is an eigenfunction of
-- the central difference operator multiplied by the number of colors.
private theorem row_difference (k : ℕ) (hk : 0 < k) :
    C (2 * ((k : ℤ) + 1)) * row k =
      X * (taylor (1 : ℤ) (row k) - taylor (-1 : ℤ) (row k)) := by
  ext v
  cases v with
  | zero => simp [coeff_zero_eq_eval_zero, row_zero k hk]
  | succ v =>
    simp only [coeff_C_mul, coeff_X_mul, coeff_sub, row_taylor k v hk, one_pow]
    let A (m : ℕ) := ((m + v).choose v : ℤ) * (row k).coeff (m + v)
    have hdiff := zagOddDifferenceSum (2 * k) A (fun d _ hd => by
      have hz := coeff_eq_zero_of_natDegree_lt (p := row k) (n := 2 * d + 1 + v)
        (lt_of_le_of_lt (row_bound k hk) (by omega))
      simp [A, hz])
    rw [← sum_sub_distrib]
    have he : (∑ m ∈ range (2 * k + 2), (A m * 1 - A m * (-1) ^ m)) =
        2 * ∑ d : Fin (2 * k + 1), A (2 * d.val + 1) := by
      rw [← hdiff]
      exact sum_congr rfl (fun _ _ => by ring)
    change _ = ∑ m ∈ range (2 * k + 2), (A m * 1 - A m * (-1) ^ m)
    rw [he, Fin.sum_univ_succ]
    have h1 : A (2 * (0 : Fin (2 * k + 1)).val + 1) =
        (v + 1 : ℤ) * Nat.card (faceMatch k (v + 1)) := by
      simp [A, add_comm 1 v, row_coeff, Nat.choose_succ_self_right]
    rw [h1, row_coeff]
    have hh := faceMatch_recurrence k (v + 1) hk
    have hadd : (∑ d : Fin (2 * k), A (2 * d.succ.val + 1)) =
        (((k + 1 - (v + 1)) * Nat.card (faceMatch k (v + 1)) : ℕ) : ℤ) := by
      rw [hh, Nat.cast_sum]
      apply sum_congr rfl
      intro d _
      have hi : 2 * d.succ.val + 1 + v = v + 1 + 2 * (d.val + 1) := by simp; omega
      have hc := Nat.choose_symm (n := v + 1 + 2 * (d.val + 1)) (k := v) (by omega)
      rw [show v + 1 + 2 * (d.val + 1) - v = 2 * d.val + 3 by omega] at hc
      simp only [A, hi, row_coeff, Nat.cast_mul, hc]
    rw [hadd, Nat.cast_mul]
    by_cases hv : v + 1 ≤ k + 1
    · rw [Nat.cast_sub hv]
      push_cast
      ring
    · have hz := coeff_eq_zero_of_natDegree_lt (p := row k)
        (lt_of_le_of_lt (row_bound k hk) (lt_of_not_ge hv))
      rw [row_coeff] at hz
      simp only [hz, mul_zero, add_zero]

-- The binomial basis makes the central difference triangular; the neighboring terms
-- cancel after multiplication by the weights `2^i * k.choose i`.
private def binWeight (k i : ℕ) : ℤ := 2 ^ i * (k.choose i : ℤ)

private def chromatic (k N : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), binWeight k i * (N.choose (i + 1) : ℤ)

private theorem choose_step_int (n i : ℕ) :
    ((i : ℤ) + 1) * n.choose (i + 1) = ((n : ℤ) - i) * n.choose i := by
  by_cases hi : i ≤ n
  · have h := Nat.choose_succ_right_eq n i
    zify [hi] at h
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i + 1),
      Nat.choose_eq_zero_of_lt (by omega : n < i)]
    simp

private theorem binWeight_step (k i : ℕ) :
    ((i : ℤ) + 1) * binWeight k (i + 1) = 2 * ((k : ℤ) - i) * binWeight k i := by
  simp only [binWeight, pow_succ]
  linear_combination 2 * (2 : ℤ) ^ i * choose_step_int k i

private theorem chromatic_step (k n : ℕ) :
    ((n : ℤ) + 1) * (chromatic k (n + 2) - chromatic k n) =
      2 * ((k : ℤ) + 1) * chromatic k (n + 1) := by
  let D (i : ℕ) := binWeight k i * (i : ℤ) * (n + 1).choose i
  have step (i : ℕ) :
      ((n : ℤ) + 1) * (binWeight k i * (n + 2).choose (i + 1) -
        binWeight k i * n.choose (i + 1)) -
        2 * ((k : ℤ) + 1) * (binWeight k i * (n + 1).choose (i + 1)) = D i - D (i + 1) := by
    have h₁ : ((n : ℤ) + 1) * n.choose i = (n + 1).choose (i + 1) * ((i : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n i
    have h₂ := choose_step_int (n + 1) i
    push_cast at h₂
    have h₃ : ((n + 2).choose (i + 1) : ℤ) - n.choose (i + 1) =
        (n + 1).choose i + (n.choose i : ℤ) := by
      rw [Nat.choose_succ_succ (n + 1) i, Nat.choose_succ_succ n i]
      push_cast
      ring
    dsimp only [D]
    push_cast
    linear_combination binWeight k i * ((n + 1 : ℤ) * h₃ + h₁ - h₂) +
      ((n + 1).choose (i + 1) : ℤ) * binWeight_step k i
  have tel (r : ℕ) : (∑ i ∈ range r, (D i - D (i + 1))) = D 0 - D r := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_range_succ, ih]; ring
  apply sub_eq_zero.mp
  simp only [chromatic, ← sum_sub_distrib, mul_sum, step]
  rw [tel]
  simp [D, binWeight]

private theorem colored_enumeration (k N : ℕ) (hk : 0 < k) :
    (row k).eval (N : ℤ) = (2 * k - 1).doubleFactorial * chromatic k N := by
  have h₀ : chromatic k 0 = 0 := by simp [chromatic]
  have h₁ : chromatic k 1 = 1 := by
    rw [chromatic, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [binWeight]
    · intro i _ hi
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < i + 1)]
  suffices h : ∀ n : ℕ, (row k).eval (n : ℤ) = (2 * k - 1).doubleFactorial * chromatic k n ∧
      (row k).eval ((n : ℤ) + 1) = (2 * k - 1).doubleFactorial * chromatic k (n + 1) from (h N).1
  intro n
  induction n with
  | zero => simp [row_zero k hk, row_one k hk, h₀, h₁]
  | succ n ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have h := congrArg (eval ((n : ℤ) + 1)) (row_difference k hk)
    simp only [eval_mul, eval_C, eval_X, eval_sub, taylor_apply, eval_comp, eval_add,
      add_neg_cancel_right] at h
    rw [ih.1, ih.2] at h
    push_cast
    apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by positivity)
    linear_combination -h - ((2 * k - 1).doubleFactorial : ℤ) * chromatic_step k n

section Moments

open scoped ENat

local notation "T" => (PowerSeries.X : PowerSeries ℚ)

private noncomputable def cayley : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then 1 else 2

private noncomputable def oddLog : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n % 2 = 1 then 2 / (n : ℚ) else 0

private theorem cayley_rel : cayley * (1 - T) = 1 + T := by
  rw [mul_sub, mul_one, mul_comm cayley]
  ext n
  cases n with
  | zero => simp [cayley]
  | succ n =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, map_add]
    cases n <;> norm_num [cayley, PowerSeries.coeff_X, PowerSeries.coeff_one]

private theorem oddLog_deriv : PowerSeries.derivative oddLog * (1 - T ^ 2) = 2 := by
  rw [mul_sub, mul_one, mul_comm _ (T ^ 2)]
  ext n
  conv_rhs => rw [show (2 : PowerSeries ℚ) = 1 + 1 by ring, map_add]
  rw [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_derivative]
  rcases n with _ | n
  · norm_num [oddLog]
  rcases n with _ | n
  · norm_num [oddLog]
  simp only [show 2 ≤ n + 2 by omega, ite_true,
    PowerSeries.coeff_derivative, oddLog, PowerSeries.coeff_mk]
  by_cases h : (n + 1) % 2 = 1
  · have hn : (n + 2 + 1) % 2 = 1 := by omega
    simp [h, hn, Nat.cast_add]
    field_simp
    ring
  · have hn : (n + 2 + 1) % 2 ≠ 1 := by omega
    simp [h, hn]

private theorem cayley_deriv_id : PowerSeries.derivative cayley * (1 - T) = 1 + cayley := by
  have h := congrArg (PowerSeries.derivative (R := ℚ)) cayley_rel
  simp [Derivation.leibniz, smul_eq_mul] at h
  linear_combination h

private theorem cayley_square : cayley ^ 2 - 1 = 2 * T * PowerSeries.derivative cayley := by
  have h := cayley_deriv_id
  have hrel := cayley_rel
  linear_combination (cayley + 1 + T * PowerSeries.derivative cayley) * hrel -
    T * (cayley + 1) * h

private theorem cayley_log :
    PowerSeries.derivative cayley = cayley * PowerSeries.derivative oddLog := by
  have hne : 1 - T ^ 2 ≠ 0 := fun h => by
    have := congrArg PowerSeries.constantCoeff h
    norm_num at this
  apply mul_right_cancel₀ hne
  linear_combination (1 + T) * cayley_deriv_id - cayley_rel - cayley * oddLog_deriv

private theorem exp_color (N : ℕ) :
    PowerSeries.subst (PowerSeries.C (N : ℚ) * oddLog) (PowerSeries.exp ℚ) = cayley ^ N := by
  apply exp_subst_eq_of_derivative
  · simp [oddLog, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [map_pow]
    have h : PowerSeries.constantCoeff cayley = 1 := rfl
    simp [h]
  · cases N with
    | zero => simp
    | succ N =>
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, cayley_log, pow_succ]
      simp [Derivation.leibniz, smul_eq_mul, Nat.cast_succ]
      ring

private theorem cayley_moment_step (k n : ℕ) :
    ((n : ℚ) + 1) * (PowerSeries.coeff (k + 1) (cayley ^ (n + 2)) -
      PowerSeries.coeff (k + 1) (cayley ^ n)) =
      2 * ((k : ℚ) + 1) * PowerSeries.coeff (k + 1) (cayley ^ (n + 1)) := by
  have h : PowerSeries.C ((n : ℚ) + 1) * (cayley ^ (n + 2) - cayley ^ n) =
      T * PowerSeries.derivative (cayley ^ (n + 1)) +
        T * PowerSeries.derivative (cayley ^ (n + 1)) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
    simp only [Nat.cast_succ, map_add, map_one, map_natCast]
    rw [show cayley ^ (n + 2) - cayley ^ n = cayley ^ n * (cayley ^ 2 - 1) by
      rw [pow_add]; ring, cayley_square]
    ring
  have hc := congrArg (PowerSeries.coeff (k + 1)) h
  rw [PowerSeries.coeff_C_mul, map_sub, map_add] at hc
  simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hc
  linarith

private theorem color_moment (k N : ℕ) (hk : 0 < k) :
    2 * (((row k).eval (N : ℤ) : ℤ) : ℚ) =
      (2 * k - 1).doubleFactorial * PowerSeries.coeff (k + 1) (cayley ^ N) := by
  have hc (n : ℕ) : (((row k).eval (n : ℤ) : ℤ) : ℚ) =
      (2 * k - 1).doubleFactorial * (chromatic k n : ℚ) := by
    exact_mod_cast colored_enumeration k n hk
  suffices h : ∀ n : ℕ, (2 : ℚ) * (chromatic k n : ℚ) =
      PowerSeries.coeff (k + 1) (cayley ^ n) ∧
      (2 : ℚ) * (chromatic k (n + 1) : ℚ) = PowerSeries.coeff (k + 1) (cayley ^ (n + 1)) by
    rw [hc, ← (h N).1]; ring
  intro n
  induction n with
  | zero =>
    constructor
    · simp [chromatic]
    · have h1 := hc 1
      simp [row_one k hk] at h1
      have ho : ((2 * k - 1).doubleFactorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      have h' : (chromatic k 1 : ℚ) = 1 := by apply mul_left_cancel₀ ho; simpa using h1.symm
      simp [h', cayley]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hz := chromatic_step k n
    have h : ((n : ℚ) + 1) * ((chromatic k (n + 2) : ℚ) - chromatic k n) =
        2 * ((k : ℚ) + 1) * (chromatic k (n + 1) : ℚ) := by exact_mod_cast hz
    have hh := cayley_moment_step k n
    rw [← ih.1, ← ih.2] at hh
    apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
    linear_combination 2 * h - hh

private theorem exp_color_coeff (N n : ℕ) :
    PowerSeries.coeff n (cayley ^ N) = ∑ j ∈ range (n + 1),
      (j.factorial : ℚ)⁻¹ * PowerSeries.coeff n (oddLog ^ j) * (N : ℚ) ^ j := by
  let f := PowerSeries.C (N : ℚ) * oddLog
  have h0 : PowerSeries.constantCoeff f = 0 := by simp [f, oddLog]
  rw [← exp_color, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  have hs : Function.support (fun j : ℕ => PowerSeries.coeff j (PowerSeries.exp ℚ) •
      PowerSeries.coeff n (f ^ j)) ⊆ (range (n + 1) : Set ℕ) := by
    intro j hj
    by_contra hn
    have hlt : n < j := by simpa [mem_range] using hn
    have hz : PowerSeries.coeff n (f ^ j) = 0 := by
      apply PowerSeries.coeff_of_lt_order
      exact (show (n : ℕ∞) < j by exact_mod_cast hlt).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero j h0)
    change PowerSeries.coeff j (PowerSeries.exp ℚ) • PowerSeries.coeff n (f ^ j) ≠ 0 at hj
    exact hj (by rw [hz, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs]
  apply sum_congr rfl
  intro j _
  have hb : PowerSeries.coeff n (f ^ j) = (N : ℚ) ^ j * PowerSeries.coeff n (oddLog ^ j) := by
    dsimp only [f]
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
  rw [hb, PowerSeries.coeff_exp]
  simp only [smul_eq_mul, one_div, Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem face_moment (k v : ℕ) (hk : 0 < k) (hv : v ≤ k + 1) :
    2 * ((facePolynomial k).coeff v : ℚ) =
      (2 * k - 1).doubleFactorial * (v.factorial : ℚ)⁻¹ *
        PowerSeries.coeff (k + 1) (oddLog ^ v) := by
  let F := (row k).map (Int.castRingHom ℚ)
  let a (j : ℕ) : ℚ :=
    (2 * k - 1).doubleFactorial * (j.factorial : ℚ)⁻¹ * PowerSeries.coeff (k + 1) (oddLog ^ j)
  let P : Polynomial ℚ := ∑ j ∈ range (k + 2), monomial j (a j)
  have h : C 2 * F - P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨N, rfl⟩
    change (C 2 * F - P).eval (N : ℚ) = 0
    have he : F.eval (N : ℚ) = (((row k).eval (N : ℤ) : ℤ) : ℚ) := by
      simp [F]
    rw [eval_sub, eval_mul, eval_C, he, sub_eq_zero, color_moment k N hk, exp_color_coeff, mul_sum]
    simp only [P, eval_finsetSum, eval_monomial]
    apply sum_congr rfl
    intro j _
    dsimp [a]
    ring
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff v) (sub_eq_zero.mp h)
  have hP : P.coeff v = a v := by
    dsimp only [P]
    rw [finsetSum_coeff, sum_eq_single_of_mem v (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [coeff_monomial, Ne.symm hj]
  simpa only [coeff_C_mul, hP, F, row, coeff_map, Int.coe_castRingHom, Nat.coe_castRingHom,
    Int.cast_natCast, a] using hc

-- Separate the odd power series into its linear term and a series in the square.
/-- The power series `∑ n, xⁿ / (2n + 3)` with rational coefficients. -/
noncomputable def tailH : PowerSeries ℚ := PowerSeries.mk fun n => (2 * (n : ℚ) + 3)⁻¹

private theorem oddLog_factor : oddLog = PowerSeries.C (2 : ℚ) *
    (T * PowerSeries.subst (T ^ 2) (1 + T * tailH)) := by
  ext n
  rw [PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [oddLog]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0)]
    by_cases hd : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hd
      cases m with
      | zero => norm_num [oddLog]
      | succ m =>
        simp [oddLog, PowerSeries.coeff_succ_X_mul, tailH, Nat.add_mod,
          Algebra.algebraMap_self, div_eq_mul_inv]
        ring_nf
    · have h : (n + 1) % 2 ≠ 1 := by omega
      simp [oddLog, hd, h]

private theorem harmonic_moment (g l : ℕ) :
    PowerSeries.coeff (2 * g + l + 1) (oddLog ^ (l + 1)) =
      (2 : ℚ) ^ (l + 1) * PowerSeries.coeff g ((1 + T * tailH) ^ (l + 1)) := by
  rw [oddLog_factor, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, mul_pow,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    ← PowerSeries.subst_pow (PowerSeries.HasSubst.X_pow (by decide : 2 ≠ 0)),
    PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0),
    show 2 * g + l + 1 - (l + 1) = 2 * g by omega]
  simp

private theorem harmonic_binomial (s l : ℕ) :
    PowerSeries.coeff (s + 1) ((1 + T * tailH) ^ (l + 1)) =
      ∑ i ∈ range (s + 1), ((l + 1).choose (i + 1) : ℚ) *
        PowerSeries.coeff (s - i) (tailH ^ (i + 1)) := by
  let A (j : ℕ) : ℚ := if j ≤ s + 1 then
    ((l + 1).choose j : ℚ) * PowerSeries.coeff (s + 1 - j) (tailH ^ j) else 0
  have hz (j : ℕ) (h : l + 1 < j ∨ s + 1 < j) : A j = 0 := by
    rcases h with h | h
    · simp [A, Nat.choose_eq_zero_of_lt h]
    · simp [A, not_le.mpr h]
  have extend (m : ℕ) (hm : m ≤ max (l + 1) (s + 1))
      (h : m = l + 1 ∨ m = s + 1) :
      (∑ j ∈ range (m + 1), A j) = ∑ j ∈ range (max (l + 1) (s + 1) + 1), A j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    apply hz
    omega
  rw [add_comm 1, add_pow, map_sum]
  calc
    _ = ∑ j ∈ range (l + 1 + 1), A j := by
      apply sum_congr rfl
      intro j _
      simp only [one_pow, mul_one, mul_pow, PowerSeries.coeff_mul_natCast,
        PowerSeries.coeff_X_pow_mul', A]
      split_ifs <;> ring
    _ = ∑ j ∈ range (s + 1 + 1), A j :=
      (extend _ (le_max_left ..) (Or.inl rfl)).trans (extend _ (le_max_right ..) (Or.inr rfl)).symm
    _ = _ := by
      rw [sum_range_succ']
      have h0 : A 0 = 0 := by simp [A]
      rw [h0, add_zero]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp [A, show i + 1 ≤ s + 1 by omega]

private theorem power_coeff_congr (p q : PowerSeries ℚ) (s : ℕ)
    (h : ∀ j ≤ s, PowerSeries.coeff j p = PowerSeries.coeff j q) (n j : ℕ) (hj : j ≤ s) :
    PowerSeries.coeff j (p ^ n) = PowerSeries.coeff j (q ^ n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro b hb
    have he := mem_antidiagonal.mp hb
    rw [ih b.1 (by omega), h b.2 (by omega)]

private theorem harmonic_power (s n j : ℕ) (hj : j ≤ s) :
    (((harmonicInt s ^ n).coeff j : ℕ) : ℚ) =
      (den s : ℚ) ^ n * PowerSeries.coeff j (tailH ^ n) := by
  let I := (harmonicInt s).map (Nat.castRingHom ℚ)
  have hi (r : ℕ) (hr : r ≤ s) : PowerSeries.coeff r (I : PowerSeries ℚ) =
      PowerSeries.coeff r (PowerSeries.C (den s : ℚ) * tailH) := by
    have ht : (2 * (r : ℚ) + 3) * (dropFactor s r : ℚ) = den s := by
      exact_mod_cast mul_dropFactor s r hr
    simp only [I, Polynomial.coeff_coe, coeff_map, Nat.coe_castRingHom,
      harmonicInt_coeff s r hr, PowerSeries.coeff_C_mul, tailH, PowerSeries.coeff_mk]
    field_simp
    linear_combination ht
  have h := power_coeff_congr _ _ s hi n j hj
  simpa only [I, ← Polynomial.coe_pow, ← Polynomial.map_pow, Polynomial.coeff_coe, coeff_map,
    Nat.coe_castRingHom, mul_pow, ← map_pow, PowerSeries.coeff_C_mul] using h

/-- For `i ≤ s`, `weightQ s i = (2(2s + 2 + i) - 1)!! * 2^i * [x^(s-i)] tailH^(i+1) / (i+1)!`. -/
theorem weightQ_formula (s i : ℕ) (hi : i ≤ s) : weightQ s i =
    ((2 * (2 * (s + 1) + i) - 1).doubleFactorial : ℚ) * 2 ^ i *
        PowerSeries.coeff (s - i) (tailH ^ (i + 1)) /
      ((i + 1).factorial : ℚ) := by
  have hf : (i + 1).factorial ∣ (s + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have hd : (den s : ℚ) ≠ 0 := by exact_mod_cast (den_pos s).ne'
  have hpow : (den s : ℚ) ^ (s + 1) = (den s : ℚ) ^ (i + 1) * (den s : ℚ) ^ (s - i) := by
    rw [← pow_add, show i + 1 + (s - i) = s + 1 by omega]
  rw [weightQ, integerWeight, denomQ]
  simp only [Nat.cast_mul, Nat.cast_pow,
    Nat.cast_div hf (by positivity : ((i + 1).factorial : ℚ) ≠ 0),
    harmonic_power s (i + 1) (s - i) (Nat.sub_le ..), hpow]
  field_simp

/-- The number of genus-`(s + 1)` set partitions of `2k` points into pairs is `closedCoeff s k`. -/
theorem pairing_closed_coeff (s k : ℕ) :
    (partitionGenusCount (2 * k) (Multiset.replicate k 2) (s + 1) : ℚ) = closedCoeff s k := by
  by_cases h : 2 * (s + 1) ≤ k
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    let K := 2 * (s + 1) + l
    have hf := face_moment K (l + 1) (by dsimp [K]; omega) (by dsimp [K]; omega)
    have he := facePolynomial_coeff K (s + 1) (by omega) (by dsimp [K]; omega)
    rw [show K + 1 - 2 * (s + 1) = l + 1 by dsimp [K]; omega] at he
    dsimp only [K] at hf he
    rw [he, harmonic_moment, harmonic_binomial] at hf
    apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    rw [hf, closedCoeff]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i hi
    have his := mem_range.mp hi
    by_cases hil : i ≤ l
    · have him : 2 * (s + 1) + i ≤ 2 * (s + 1) + l := by omega
      rw [ite_eq_left him, weightQ_formula s i (by omega)]
      have hfac := Nat.choose_mul_factorial_mul_factorial (show i + 1 ≤ l + 1 by omega)
      have hq : ((l + 1).choose (i + 1) : ℚ) = ((l + 1).factorial : ℚ) /
          (((i + 1).factorial : ℚ) * (l - i).factorial) := by
        apply (eq_div_iff (by positivity)).2
        rw [← mul_assoc]
        rw [show l + 1 - (i + 1) = l - i by omega] at hfac
        exact_mod_cast hfac
      have heq : 2 * (s + 1) + l - (2 * (s + 1) + i) = l - i := by omega
      have hp : (2 : ℚ) ^ l = 2 ^ i * 2 ^ (l - i) := by
        rw [← pow_add, show i + (l - i) = l by omega]
      rw [heq, pow_succ (2 : ℚ) l, hp, hq]
      have hom : ((2 * (2 * (s + 1) + i) - 1).doubleFactorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.doubleFactorial_pos _).ne'
      field_simp [hom]
    · simp [show ¬2 * (s + 1) + i ≤ 2 * (s + 1) + l by omega,
        Nat.choose_eq_zero_of_lt (by omega : l + 1 < i + 1)]
  · rw [count_vanishes_below_twice_genus _ _ (by omega), Nat.cast_zero, closedCoeff]
    symm
    apply sum_eq_zero
    intro i _
    simp [show ¬2 * (s + 1) + i ≤ k by omega]

end Moments

/-- **Genus generating function of pairings.** Let $g \ge 1$, and for $k \ge 0$ let
$C_{2k,[2^k]}^{(g)}$ be the number of genus-$g$ set partitions of $\{0, \dots, 2k-1\}$ into $k$
blocks of size $2$. There is a polynomial $Q^{(g)}$ with rational coefficients, of degree
$g - 1$, with $Q^{(g)}(0) = \frac{(4g)!}{2^{2g}\,(2g+1)!}$, such that, as formal power series
in $u$ over $\mathbb{Q}$,
$$\sum_{k \ge 0} C_{2k,[2^k]}^{(g)}\, u^k = u^{2g}\, Q^{(g)}(u)\, (1 - 4u)^{-(6g-1)/2}.$$

Here $(1 - 4u)^{-(6g-1)/2}$ is the binomial series $(1 + X)^r = \sum_{m \ge 0} \binom{r}{m} X^m$
with $r = -(6g-1)/2$, evaluated at $X = -4u$.

Source: Coquereaux and Zuber, *Counting Partitions by Genus: a Compendium of Results*,
Journal of Integer Sequences 27 (2024), Article 24.2.6, Proposition 11
(`jis-2024-24.2.6-prop-11`). -/
public theorem pairing_genus_generatingFunction (g : ℕ) (hg : 0 < g) :
    ∃ Q : Polynomial ℚ, Q.natDegree = g - 1 ∧
      Q.eval 0 = ((4 * g).factorial : ℚ) / (2 ^ (2 * g) * ((2 * g + 1).factorial : ℚ)) ∧
      PowerSeries.mk (fun k => (partitionGenusCount (2 * k) (Multiset.replicate k 2) g : ℚ)) =
        PowerSeries.X ^ (2 * g) * (Q : PowerSeries ℚ) *
          PowerSeries.rescale (-4 : ℚ)
            (PowerSeries.binomialSeries ℚ (-((6 * (g : ℚ) - 1) / 2))) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  refine ⟨directNumerator s, directNumerator_degree s, directNumerator_constant s, ?_⟩
  ext k
  rw [PowerSeries.coeff_mk, pairing_closed_coeff]
  simpa only [Nat.cast_succ, binomFactor] using (coeff_numerator_series s k).symm

end MetaMathlibExt
