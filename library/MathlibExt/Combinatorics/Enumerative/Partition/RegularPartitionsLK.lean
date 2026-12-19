/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Topology.Instances.ZMod
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence

/-!
# Parity of regular partition counts

This file defines the number of `(ℓ, k)`-regular partitions and proves parity congruences
for `(2, p)`- and `(4, p)`-regular partitions in nonresidue progressions.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

/-- **Number of $(\ell, k)$-regular partitions.** For natural numbers $\ell$, $k$ and $n$,
$b_{\ell,k}(n)$ is the number of $(\ell, k)$-regular partitions of $n$, that is, partitions of
$n$ none of whose parts is divisible by $\ell$ or by $k$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Section 1 (definition of `b_{ℓ,k}(n)`). -/
public def regularPartitionCount (l k n : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter fun p => ∀ i ∈ p.parts, ¬ l ∣ i ∧ ¬ k ∣ i).card

/-- **The $(4, 9)$-regular partition count at zero.** The number $b_{4,9}(0)$ of
$(4, 9)$-regular partitions of $0$, that is, partitions of $0$ none of whose parts is divisible by
$4$ or by $9$, equals $1$: the only such partition is the empty partition.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Section 1 (definition of `b_{ℓ,k}(n)`). -/
public theorem regularPartitionCount_four_nine_zero : regularPartitionCount 4 9 0 = 1 := by
  decide

/-- **For small $n$ every partition is $(\ell, k)$-regular.** Let $\ell$, $k$ and $n$ be natural
numbers with $n < \ell$ and $n < k$, and write $b_{\ell,k}(n)$ for the number of
$(\ell, k)$-regular partitions of $n$ (partitions none of whose parts is divisible by $\ell$ or by
$k$) and $p(n)$ for the number of all partitions of $n$. Then every partition of $n$ is
$(\ell, k)$-regular, so $b_{\ell,k}(n) = p(n)$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Section 1 (definition of `b_{ℓ,k}(n)`). -/
public theorem regularPartitionCount_of_lt {l k n : ℕ} (hl : n < l) (hk : n < k) :
    regularPartitionCount l k n = Fintype.card n.Partition := by
  rw [regularPartitionCount, Finset.filter_true_of_mem, Finset.card_univ]
  intro p _ i hi
  have hpos := p.parts_pos hi
  have hle : i ≤ n := by
    rw [← p.parts_sum]
    exact Multiset.le_sum_of_mem hi
  exact ⟨fun h => absurd (Nat.le_of_dvd hpos h) (by omega),
    fun h => absurd (Nat.le_of_dvd hpos h) (by omega)⟩

namespace RegularPartitionParity

open PowerSeries.WithPiTopology

local notation "𝓔" => pentagonalSeries (ZMod 2)

private lemma euler_constantCoeff : constantCoeff 𝓔 = 1 := by
  rw [← coeff_zero_eq_constantCoeff, show (0 : ℕ) = pentagonal 0 by simp [pentagonal_def],
    coeff_pentagonalSeries_pentagonal]
  simp

private lemma hasProd_euler_expand (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ (k * (i + 1))) (expand k hk 𝓔) := by
  have hcont : Continuous (expand k hk (R := ZMod 2)) := by
    apply continuous_iff_continuousAt.mpr
    intro f
    rw [ContinuousAt, tendsto_iff_coeff_tendsto]
    intro d
    by_cases hd : k ∣ d
    · obtain ⟨i, rfl⟩ := hd
      simpa only [coeff_expand_mul, ContinuousAt] using
        (continuous_coeff (ZMod 2) i).continuousAt (x := f)
    · simp only [coeff_expand_of_not_dvd _ _ _ hd]
      exact tendsto_const_nhds
  simpa only [Function.comp_def, map_sub, map_one, map_pow, expand_X, ← pow_mul]
    using (hasProd_one_sub_X_pow (ZMod 2)).map (expand k hk (R := ZMod 2)) hcont

private lemma hasProd_euler_multiples (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => if k ∣ i + 1 then (1 : (ZMod 2)⟦X⟧) - X ^ (i + 1) else 1)
      (expand k hk 𝓔) := by
  let shift (i : ℕ) := k * (i + 1) - 1
  have hshift (i : ℕ) : shift i + 1 = k * (i + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pos_of_ne_zero hk) (Nat.succ_pos i))
  have hinj : Function.Injective shift := by
    intro i j hij
    have h : shift i + 1 = shift j + 1 := congrArg (· + 1) hij
    rw [hshift, hshift, mul_right_inj' hk, Nat.add_right_cancel_iff] at h
    exact h
  refine (hinj.hasProd_iff ?_).mp ?_
  · intro i hi
    have hnd : ¬ k ∣ i + 1 := by
      rintro ⟨j, hj⟩
      refine hi ⟨j - 1, ?_⟩
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      rw [← Nat.add_right_cancel_iff (n := 1), hshift,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), hj]
    simp [hnd]
  · simpa [Function.comp_def, hshift] using hasProd_euler_expand k hk

private lemma euler_expand_two_mul (k : ℕ) (hk : k ≠ 0) :
    expand (2 * k) (mul_ne_zero two_ne_zero hk) 𝓔 = (expand k hk 𝓔) ^ 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [expand_mul]
  simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (expand k hk 𝓔)

-- Clear the Euler product denominators in the restricted-partition generating function.
private lemma generatingFunction_mul_euler_mul_expand {k p : ℕ} (hk : k ≠ 0) (hp : p ≠ 0)
    (hcop : k.Coprime p) :
    (mk fun n => (regularPartitionCount k p n : ZMod 2)) * 𝓔 *
        expand (k * p) (mul_ne_zero hk hp) 𝓔 = expand k hk 𝓔 * expand p hp 𝓔 := by
  let G := mk fun n => (regularPartitionCount k p n : ZMod 2)
  have hG := Nat.Partition.hasProd_powerSeriesMk_card_restricted (ZMod 2)
    (fun i => ¬ k ∣ i ∧ ¬ p ∣ i)
  change HasProd (fun i : ℕ => if ¬ k ∣ i + 1 ∧ ¬ p ∣ i + 1 then
    ∑' j : ℕ, X ^ ((i + 1) * j) else 1) G at hG
  -- The Euler factor occurs twice at part sizes divisible by both k and p.
  refine ((hG.mul (hasProd_one_sub_X_pow (ZMod 2))).mul
    (hasProd_euler_multiples _ _)).unique
    (((hasProd_euler_multiples k hk).mul (hasProd_euler_multiples p hp)).congr_fun ?_)
  intro i
  have hboth : k * p ∣ i + 1 ↔ k ∣ i + 1 ∧ p ∣ i + 1 :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hk' : k ∣ i + 1 <;> by_cases hp' : p ∣ i + 1 <;> simp [hboth, hk', hp']
  simpa only [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
    (f := (X : (ZMod 2)⟦X⟧) ^ (i + 1)) (by simp)

/-- For `p ≠ 0`, cancel the unit `𝓔 * expand p 𝓔`: if
`G * 𝓔 * (expand p 𝓔) ^ (n + 1)` equals `𝓔 ^ (n + 1) * expand p 𝓔`, then `G * (expand p 𝓔) ^ n = 𝓔 ^ n`. -/
private lemma mul_expand_euler_pow_eq {p n : ℕ} (hp : p ≠ 0) {G : (ZMod 2)⟦X⟧}
    (h : G * 𝓔 * expand p hp 𝓔 ^ (n + 1) = 𝓔 ^ (n + 1) * expand p hp 𝓔) :
    G * expand p hp 𝓔 ^ n = 𝓔 ^ n := by
  have hunit : IsUnit (𝓔 * expand p hp 𝓔) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [euler_constantCoeff]
  apply hunit.mul_right_cancel
  calc
    G * expand p hp 𝓔 ^ n * (𝓔 * expand p hp 𝓔) = G * 𝓔 * expand p hp 𝓔 ^ (n + 1) := by ring
    _ = 𝓔 ^ (n + 1) * expand p hp 𝓔 := h
    _ = 𝓔 ^ n * (𝓔 * expand p hp 𝓔) := by ring

private lemma generatingFunction_mul_euler {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (mk fun n => (regularPartitionCount 2 p n : ZMod 2)) * expand p hp.ne_zero 𝓔 = 𝓔 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hprod := generatingFunction_mul_euler_mul_expand two_ne_zero hp.ne_zero hcop
  rw [euler_expand_two_mul p hp.ne_zero, show expand 2 two_ne_zero 𝓔 = 𝓔 ^ 2 by
    simpa using euler_expand_two_mul 1 one_ne_zero] at hprod
  simpa using mul_expand_euler_pow_eq (n := 1) hp.ne_zero hprod

/-- Let `F * expand p G = H` hold with `p ≠ 0` and `constantCoeff G = 1`. If the coefficients
of `H` vanish at every index congruent to `r` modulo `p`, then so do the coefficients of `F`. -/
private lemma coeff_eq_zero_of_mul_expand {p r : ℕ} (hp : p ≠ 0) {G H F : (ZMod 2)⟦X⟧}
    (hG : constantCoeff G = 1) (hH : ∀ m : ℕ, (m : ZMod p) = r → coeff m H = 0)
    (hF : F * expand p hp G = H) (m : ℕ) (hm : (m : ZMod p) = r) : F.coeff m = 0 := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (hG ▸ isUnit_one)
  -- Expand the inverse of G, so its support is contained in the multiples of p.
  let Q := expand p hp (↑(u⁻¹) : (ZMod 2)⟦X⟧)
  have hinv : expand p hp G * Q = 1 := by
    dsimp only [Q]
    rw [← hu, ← map_mul, Units.mul_inv, map_one]
  have hquot : F = H * Q := by
    rw [← hF, mul_assoc, hinv, mul_one]
  rw [hquot, coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases hd : p ∣ a.2
  · have ha' := Finset.mem_antidiagonal.mp ha
    have hcast := congrArg (fun k : ℕ => (k : ZMod p)) ha'
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hd, add_zero, hm] at hcast
    rw [hH a.1 hcast, zero_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

private lemma coeff_eq_zero_of_nonresidue {p r : ℕ} (hp : p ≠ 0)
    (hr : ¬ IsSquare ((24 * r + 1 : ℕ) : ZMod p))
    {F : (ZMod 2)⟦X⟧} (hF : F * expand p hp 𝓔 = 𝓔) (m : ℕ)
    (hm : (m : ZMod p) = r) : F.coeff m = 0 := by
  refine coeff_eq_zero_of_mul_expand hp euler_constantCoeff ?_ hF m hm
  -- At a pentagonal index k ≡ r, completing the square makes 24r + 1 a square.
  intro k hk
  apply coeff_pentagonalSeries_eq_zero
  rintro ⟨j, rfl⟩
  apply hr
  refine ⟨(6 * j - 1 : ℤ), ?_⟩
  have hsquare : 24 * (pentagonal j : ℤ) + 1 = (6 * j - 1) * (6 * j - 1) := by
    linear_combination 12 * two_mul_natCast_pentagonal j
  have hcast := congrArg (fun a : ℤ => (a : ZMod p)) hsquare
  push_cast at hcast ⊢
  rwa [hk] at hcast

private lemma map_pentagonalSeries :
    map (Int.castRingHom (ZMod 2)) (pentagonalSeries ℤ) = 𝓔 := by
  ext n
  rw [coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨i, rfl⟩ := h
    simp only [coeff_pentagonalSeries_pentagonal, Int.coe_castRingHom, Int.coe_negOnePow,
      Int.cast_pow, Int.cast_neg, Int.cast_one, ZMod.neg_one_eq_one_iff.mpr (Or.inr rfl)]
  · simp [coeff_pentagonalSeries_eq_zero _ h]

private lemma euler_expand_four_mul (k : ℕ) (hk : k ≠ 0) :
    expand (4 * k) (mul_ne_zero (by decide) hk) 𝓔 = (expand k hk 𝓔) ^ 4 := by
  have h := euler_expand_two_mul (2 * k) (mul_ne_zero two_ne_zero hk)
  rw [euler_expand_two_mul k hk] at h
  simpa only [← Nat.mul_assoc, show (2 : ℕ) * 2 = 4 by decide, ← pow_mul] using h

private lemma generatingFunction_four_mul_euler_cube {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (mk fun n => (regularPartitionCount 4 p n : ZMod 2)) * expand p hp.ne_zero (𝓔 ^ 3) =
      𝓔 ^ 3 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hprod := generatingFunction_mul_euler_mul_expand (show (4 : ℕ) ≠ 0 by decide)
    hp.ne_zero (show Nat.Coprime 4 p from hcop.pow_left 2)
  rw [euler_expand_four_mul p hp.ne_zero, show expand 4 (by decide) 𝓔 = 𝓔 ^ 4 by
    simpa using euler_expand_four_mul 1 one_ne_zero] at hprod
  rw [map_pow]
  exact mul_expand_euler_pow_eq (n := 3) hp.ne_zero hprod

private lemma coeff_euler_cube_eq_zero {p r m : ℕ}
    (hr : ¬ IsSquare ((8 * r + 1 : ℕ) : ZMod p)) (hm : (m : ZMod p) = r) :
    coeff m (𝓔 ^ 3) = 0 := by
  rw [← map_pentagonalSeries, ← map_pow, pentagonalSeries_pow_three, coeff_map]
  suffices h : ∀ k : ℕ, (k + 1).choose 2 ≠ m by
    rw [coeff_jacobiCubeSeries_eq_zero h, map_zero]
  intro k hk
  apply hr
  refine ⟨((2 * k + 1 : ℕ) : ZMod p), ?_⟩
  have htriangle := two_mul_choose_two_succ k
  rw [hk] at htriangle
  have hsquare : 8 * m + 1 = (2 * k + 1) * (2 * k + 1) := by nlinarith
  have hcast := congrArg (fun a : ℕ => (a : ZMod p)) hsquare
  push_cast at hcast ⊢
  rwa [hm] at hcast

private lemma coeff_eq_zero_of_nonresidue_four {p r : ℕ} (hp : p ≠ 0)
    (hr : ¬ IsSquare ((8 * r + 1 : ℕ) : ZMod p))
    {F : (ZMod 2)⟦X⟧} (hF : F * expand p hp (𝓔 ^ 3) = 𝓔 ^ 3) (m : ℕ)
    (hm : (m : ZMod p) = r) : F.coeff m = 0 :=
  coeff_eq_zero_of_mul_expand hp (by simp [euler_constantCoeff])
    (fun k hk => coeff_euler_cube_eq_zero hr hk) hF m hm

end RegularPartitionParity

open RegularPartitionParity in
/-- **Parity of $(2, p)$-regular partitions in nonresidue progressions.** Let $p \ge 5$ be a
prime and let $r$ be a natural number such that $24r + 1$ is not a square modulo $p$ (a quadratic
nonresidue). Write $b_{2,p}(m)$ for the number of $(2, p)$-regular partitions of $m$, that is,
partitions of $m$ none of whose parts is divisible by $2$ or by $p$. Then
$b_{2,p}(pn + r) \equiv 0 \pmod 2$ for every natural number $n$.

Restricting $r$ to natural numbers loses nothing: every residue class modulo $p$ has a
natural-number representative.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 2 (`jis-2025-25.6.1-thm-2`). -/
public theorem regularPartitionCount_two_prime_mod_two {p r : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hr : ¬ IsSquare ((24 * r + 1 : ℕ) : ZMod p)) (n : ℕ) :
    regularPartitionCount 2 p (p * n + r) ≡ 0 [MOD 2] := by
  have hm : ((p * n + r : ℕ) : ZMod p) = r := by
    simp [Nat.cast_add, Nat.cast_mul]
  have hz := coeff_eq_zero_of_nonresidue hp.ne_zero hr
    (generatingFunction_mul_euler hp h5) (p * n + r) hm
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz))

open RegularPartitionParity in
/-- **Parity of $(4, p)$-regular partitions in nonresidue progressions.** Let $p \ge 5$ be a
prime and let $r$ be a natural number such that $8r + 1$ is not a square modulo $p$ (a quadratic
nonresidue). Write $b_{4,p}(m)$ for the number of $(4, p)$-regular partitions of $m$, that is,
partitions of $m$ none of whose parts is divisible by $4$ or by $p$. Then
$b_{4,p}(pn + r) \equiv 0 \pmod 2$ for every natural number $n$.

Restricting $r$ to natural numbers loses nothing: every residue class modulo $p$ has a
natural-number representative.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 1 (`jis-2025-25.6.1-thm-1`). -/
public theorem regularPartitionCount_four_prime_mod_two {p r : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hr : ¬ IsSquare ((8 * r + 1 : ℕ) : ZMod p)) (n : ℕ) :
    regularPartitionCount 4 p (p * n + r) ≡ 0 [MOD 2] := by
  have hm : ((p * n + r : ℕ) : ZMod p) = r := by
    simp [Nat.cast_add, Nat.cast_mul]
  have hz := coeff_eq_zero_of_nonresidue_four hp.ne_zero hr
    (generatingFunction_four_mul_euler_cube hp h5) (p * n + r) hm
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz))

end

end MetaMathlibExt
