/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PowerSeries.Expand
import MathlibExt.Combinatorics.Enumerative.PentagonalNumber
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.GeneralizedTauRegularPartitionCardPrimeRegularModEqGeneralizedTauPred


/-!
# Partition composition sums vanishing modulo a prime

For a prime `l ≥ 5`, partition composition sums vanish in any nonzero residue class
excluded by the signed binomial coefficients in Corollary 7. The proof uses Jacobi's
cube identity, the partition generating series, and Frobenius in `ZMod l`.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition
Functions, a Generalized Tau Function, and Partition Function Weighted Composition Sums*,
INTEGERS 24 (2024), Article A39 (arXiv:2509.26559), Corollary 7.
-/

namespace MetaMathlibExt

open PowerSeries

private theorem triangular_residue (l : ℕ) (hl : l.Prime) (h5 : 5 ≤ l) (t : ℕ) :
    ∃ u ≤ (l - 1) / 2,
      (((t + 1).choose 2 : ℕ) : ZMod l) = (((u + 1).choose 2 : ℕ) : ZMod l) := by
  let : Fact l.Prime := ⟨hl⟩
  let q := t % l
  have hq : q < l := Nat.mod_lt t hl.pos
  have ht : (t : ZMod l) = (q : ZMod l) := (ZMod.natCast_mod t l).symm
  have htwo : (2 : ZMod l) ≠ 0 := by
    intro h
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have htri (a : ℕ) :
      (2 : ZMod l) * (((a + 1).choose 2 : ℕ) : ZMod l) =
        (a : ZMod l) * ((a : ZMod l) + 1) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      congrArg (fun b : ℕ => (b : ZMod l)) (two_mul_choose_two_succ a)
  by_cases hhalf : 2 * q ≤ l - 1
  · refine ⟨q, by omega, ?_⟩
    apply mul_left_cancel₀ htwo
    rw [htri, htri, ht]
  · refine ⟨l - 1 - q, by omega, ?_⟩
    have hu : ((l - 1 - q : ℕ) : ZMod l) = -(q : ZMod l) - 1 := by
      rw [Nat.cast_sub (by omega : q ≤ l - 1), Nat.cast_sub (by omega : 1 ≤ l)]
      simp
      ring
    apply mul_left_cancel₀ htwo
    rw [htri, htri, ht, hu]
    ring

private theorem triangular_not_modEq (l : ℕ) (hl : l.Prime) (h5 : 5 ≤ l)
    (m : ℕ) (hm0 : ¬ (m : ℤ) ≡ 0 [ZMOD l])
    (hm : ∀ r ≤ (l - 3) / 2,
      ¬ (m : ℤ) ≡ (-1 : ℤ) ^ r * ((l - 3).choose r : ℤ) [ZMOD l]) (t : ℕ) :
    ¬ ((t + 1).choose 2 : ℤ) ≡ m [ZMOD l] := by
  let : Fact l.Prime := ⟨hl⟩
  intro h
  obtain ⟨u, hu, he⟩ := triangular_residue l hl h5 t
  have hmu : (m : ℤ) ≡ ((u + 1).choose 2 : ℤ) [ZMOD l] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ l).mp
    simpa only [Int.cast_natCast] using
      ((ZMod.intCast_eq_intCast_iff _ _ l).mpr h).symm.trans
        (by simpa only [Int.cast_natCast] using he)
  by_cases hu0 : u = 0
  · subst u
    exact hm0 (by simpa using hmu)
  · let r := u - 1
    have hr : r ≤ (l - 3) / 2 := by omega
    have hrl : r < l := by omega
    have hchoose := choose_add_modEq_prime l hl
      (hl.odd_of_ne_two (by omega)) 2 (by decide) (by omega) r
    have hres : (m : ℤ) ≡ (-1 : ℤ) ^ r * ((l - 3).choose r : ℤ) [ZMOD l] := by
      have hbound : r ≤ l - 2 - 1 := by omega
      have hu_eq : u + 1 = r + 2 := by omega
      rw [Nat.mod_eq_of_lt hrl, ite_eq_left hbound, ← hu_eq] at hchoose
      simpa only [Nat.sub_sub] using hmu.trans hchoose
    exact hm r hr hres

private theorem coeff_partition_power (k n : ℕ) :
    coeff n (PowerSeries.mk (fun i => (partitionFunction i : ℤ)) ^ k) =
      ∑ a ∈ Finset.Nat.antidiagonalTuple k n,
        ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ) := by
  classical
  have hp : (∏ _ : Fin k, PowerSeries.mk (fun i => (partitionFunction i : ℤ))) =
      PowerSeries.mk (fun i => (partitionFunction i : ℤ)) ^ k := by simp
  rw [← hp, coeff_prod]
  apply Finset.sum_equiv Finsupp.equivFunOnFinite
  · intro d
    simp [Finset.mem_finsuppAntidiag, Finset.Nat.mem_antidiagonalTuple]
  · intro d _
    simp only [coeff_mk, partitionFunction]
    rfl

@[expose] public section

/-- **Partition composition sums vanishing modulo a prime.** Let $p(a)$ be the number of
partitions of $a$. Let $\ell \ge 5$ be a prime and $m \ge 0$ an integer such that
$m \not\equiv 0 \pmod{\ell}$ and $m \not\equiv (-1)^r \binom{\ell - 3}{r} \pmod{\ell}$ for every
integer $r$ with $0 \le r \le (\ell - 3)/2$. Then every integer $n \ge 0$ with
$n \equiv m \pmod{\ell}$ satisfies
$$\sum_{a_1 + \cdots + a_{\ell - 3} = n} p(a_1) \cdots p(a_{\ell - 3}) \equiv 0 \pmod{\ell},$$
the sum running over all $(\ell - 3)$-tuples $(a_1, \dots, a_{\ell - 3})$ of nonnegative integers
with sum $n$.

Source: S. Sriram and A. David Christopher, *Congruences Relating Regular Partition Functions, a
Generalized Tau Function, and Partition Function Weighted Composition Sums*, INTEGERS 24 (2024),
Article A39, Corollary 7 (`integers-2024-A39-cor-7`). -/
public theorem partition_composition_sum_modEq_zero (l : ℕ) (hl : l.Prime) (h5 : 5 ≤ l)
    (m : ℕ) (hm0 : ¬ (m : ℤ) ≡ 0 [ZMOD l])
    (hm : ∀ r ≤ (l - 3) / 2, ¬ (m : ℤ) ≡ (-1 : ℤ) ^ r * ((l - 3).choose r : ℤ) [ZMOD l])
    (n : ℕ) (hn : n ≡ m [MOD l]) :
    (∑ a ∈ Finset.Nat.antidiagonalTuple (l - 3) n,
        ∏ i, (Fintype.card (Nat.Partition (a i)) : ℤ)) ≡ 0 [ZMOD l]
    := by
  let : Fact l.Prime := ⟨hl⟩
  let P := PowerSeries.mk (fun i => (partitionFunction i : ℤ))
  let E := pentagonalSeries ℤ
  let f := PowerSeries.map (Int.castRingHom (ZMod l))
  have hPE : f P * f E = 1 := by
    rw [← map_mul]
    exact (congrArg f mk_partitionFunction_mul_pentagonalSeries).trans (map_one f)
  have hF : expand l hl.ne_zero (f P) = f P ^ l := by
    simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card (f P)
  have hseries : f (P ^ (l - 3)) = f (E ^ 3) * expand l hl.ne_zero (f P) := by
    rw [map_pow, map_pow, hF]
    have hexp : l = (l - 3) + 3 := by omega
    have hp : f P ^ l = f P ^ (l - 3) * f P ^ 3 :=
      (congrArg (fun k : ℕ => f P ^ k) hexp).trans (pow_add _ _ _)
    rw [hp]
    calc
      f P ^ (l - 3) = f P ^ (l - 3) * (f P * f E) ^ 3 := by rw [hPE, one_pow, mul_one]
      _ = f E ^ 3 * (f P ^ (l - 3) * f P ^ 3) := by rw [mul_pow]; ring
  have hzero : coeff n (f (E ^ 3) * expand l hl.ne_zero (f P)) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have habn : a + b = n := Finset.mem_antidiagonal.mp hab
    by_cases hb : l ∣ b
    · have ha : a ≡ m [MOD l] := by
        have hb0 : b ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr hb
        have hn' : a + b ≡ m [MOD l] := habn ▸ hn
        simpa using hn'.sub (by omega : b ≤ a + b) (Nat.zero_le m) hb0
      have hJ : coeff a jacobiCubeSeries = 0 := by
        apply coeff_jacobiCubeSeries_eq_zero
        intro t ht
        have htm : ((t + 1).choose 2 : ℤ) ≡ m [ZMOD l] := by
          exact_mod_cast ht ▸ ha
        exact triangular_not_modEq l hl h5 m hm0 hm t htm
      have hz : coeff a (f (E ^ 3)) = 0 := by
        rw [coeff_map]
        change ((coeff a (pentagonalSeries ℤ ^ 3) : ℤ) : ZMod l) = 0
        rw [pentagonalSeries_pow_three, hJ, Int.cast_zero]
      rw [hz, zero_mul]
    · rw [coeff_expand_of_not_dvd l hl.ne_zero (f P) hb, mul_zero]
  have hc : ((coeff n (P ^ (l - 3)) : ℤ) : ZMod l) = 0 := by
    have h := (congrArg (coeff n) hseries).trans hzero
    change coeff n (PowerSeries.map (Int.castRingHom (ZMod l)) (P ^ (l - 3))) = 0 at h
    rw [coeff_map] at h
    exact h
  apply (ZMod.intCast_eq_intCast_iff _ _ l).mp
  simpa only [P, coeff_partition_power, Int.cast_zero] using hc

end

end MetaMathlibExt
