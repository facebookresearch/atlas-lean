/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.DoubleAscentDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.AscentDescent132321
import MathlibExt.Combinatorics.Enumerative.AscentDescent213231

/-!
# Counts of permutations avoiding pairs of length-three patterns

For positive lengths, `twoPatternAvoiderCount_length_three` enumerates all fifteen pairs.
Three representative counts follow by evaluating the statistic variables in public generating
functions at one. The first entry of a permutation avoiding `123` and `132` is the largest or
second-largest value, giving a doubling recurrence. Reversal, complementation, and inversion
transport these counts to the other pairs. A permutation avoiding `123` and `321` has at most
four entries: each entry receives a distinct pair of Boolean labels recording whether an earlier
smaller value and an earlier larger value exist.

Tian Han, *Joint Distributions of 10 Classical Statistics over Permutations Avoiding Two
Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

@[expose] public section

/-- **Number of permutations avoiding two patterns of length three.** For a natural number $n$
and permutations $\tau$ and $\rho$ of $\{0, 1, 2\}$, $A_n(\tau, \rho)$ is the number of
permutations of $\{0, 1, \dots, n - 1\}$ that contain neither $\tau$ nor $\rho$ as a classical
pattern.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1. -/
public def twoPatternAvoiderCount (n : ℕ) (τ ρ : Equiv.Perm (Fin 3)) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    ¬ HasPattern σ τ ∧ ¬ HasPattern σ ρ).card

private noncomputable def countGF (τ ρ : Equiv.Perm (Fin 3)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (twoPatternAvoiderCount n τ ρ : ℚ)

private noncomputable def evaluate : MvPolynomial (Fin 2) ℚ →+* ℚ :=
  MvPolynomial.eval₂Hom (RingHom.id ℚ) fun _ => 1

private theorem map_ascDesGF (τ ρ : Equiv.Perm (Fin 3)) :
    PowerSeries.map evaluate (ascDesGF τ ρ) = countGF τ ρ := by
  ext n
  simp [ascDesGF, countGF, evaluate, twoPatternAvoiderCount, map_sum]

private theorem map_dascDdesGF (τ ρ : Equiv.Perm (Fin 3)) :
    PowerSeries.map evaluate (dascDdesGF τ ρ) = countGF τ ρ := by
  ext n
  simp [dascDdesGF, countGF, evaluate, twoPatternAvoiderCount, map_sum]

private theorem countGF_213_231 :
    (1 - 2 * PowerSeries.X) * countGF (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) =
      1 - PowerSeries.X := by
  have h := congrArg (PowerSeries.map evaluate) ascDesGF_213_231
  simp only [map_mul, map_sub, map_add, map_one, PowerSeries.map_C,
    PowerSeries.map_X, map_ascDesGF] at h
  simp only [evaluate, Fin.isValue, MvPolynomial.eval₂Hom_X', map_one, one_mul,
    add_sub_cancel_right] at h
  convert h using 1; ring

private theorem countGF_231_312 :
    (1 - 2 * PowerSeries.X) * countGF (pattern3 ![1, 2, 0]) (pattern3 ![2, 0, 1]) =
      1 - PowerSeries.X := by
  have h := congrArg (PowerSeries.map evaluate) dascDdesGF_231_312
  simp only [map_mul, map_sub, map_add, map_one, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, map_dascDdesGF] at h
  simp only [evaluate, Fin.isValue, MvPolynomial.eval₂Hom_X', map_one, mul_one, sub_self,
    mul_zero, sub_zero, add_zero, zero_sub, mul_neg] at h
  convert h using 1 <;> ring

private theorem geometric_count (τ ρ : Equiv.Perm (Fin 3))
    (h : (1 - 2 * PowerSeries.X) * countGF τ ρ = 1 - PowerSeries.X)
    {n : ℕ} (hn : 1 ≤ n) : twoPatternAvoiderCount n τ ρ = 2 ^ (n - 1) := by
  have hzero : twoPatternAvoiderCount 0 τ ρ = 1 := by
    have hz := congrArg (PowerSeries.coeff 0) h
    rw [sub_mul, one_mul, mul_assoc] at hz
    simpa [countGF, PowerSeries.coeff_one] using hz
  have hbase : (twoPatternAvoiderCount 1 τ ρ : ℚ) -
      2 * twoPatternAvoiderCount 0 τ ρ = -1 := by
    have hb := congrArg (PowerSeries.coeff 1) h
    rw [sub_mul, one_mul, mul_assoc] at hb
    simpa [countGF, PowerSeries.coeff_one] using hb
  have hc1 : twoPatternAvoiderCount 1 τ ρ = 1 := by
    have hbase' : (twoPatternAvoiderCount 1 τ ρ : ℚ) = 1 := by
      norm_num [hzero] at hbase
      linarith
    exact_mod_cast hbase'
  have hrec (k : ℕ) : twoPatternAvoiderCount (k + 2) τ ρ =
      2 * twoPatternAvoiderCount (k + 1) τ ρ := by
    have hk : (twoPatternAvoiderCount (k + 2) τ ρ : ℚ) -
        2 * twoPatternAvoiderCount (k + 1) τ ρ = 0 := by
      have hh := congrArg (PowerSeries.coeff (k + 2)) h
      rw [sub_mul, one_mul, mul_assoc] at hh
      simpa [countGF, PowerSeries.coeff_one, PowerSeries.coeff_X,
        Nat.add_eq_zero_iff] using hh
    have hk' : (twoPatternAvoiderCount (k + 2) τ ρ : ℚ) =
        2 * twoPatternAvoiderCount (k + 1) τ ρ := by linarith
    exact_mod_cast hk'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => simpa using hc1
  | succ k ih =>
    rw [Nat.add_comm 1 k] at ih
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, pow_succ, Nat.mul_comm] using
      (hrec k).trans (congrArg (2 * ·) ih)

private theorem countGF_132_321 :
    (1 - PowerSeries.X) ^ 3 * countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
      1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
  have h := congrArg (PowerSeries.map evaluate) ascDesGF_132_321
  simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, PowerSeries.map_C,
    PowerSeries.map_X, map_ascDesGF] at h
  simp only [evaluate, Fin.isValue, MvPolynomial.eval₂Hom_X', map_one, one_mul, mul_one,
    one_pow, add_sub_cancel_right] at h
  convert h using 1; ring

private theorem quadratic_count (n : ℕ) :
    twoPatternAvoiderCount n (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
      1 + n.choose 2 := by
  have h := countGF_132_321
  have he : (1 - PowerSeries.X) ^ 3 *
      countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) =
      countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) -
        3 * (PowerSeries.X * countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])) +
        3 * (PowerSeries.X ^ 2 * countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])) -
        PowerSeries.X ^ 3 * countGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) := by ring
  rw [he] at h
  have h0 : twoPatternAvoiderCount 0 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 1 := by
    simpa [countGF, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 0) h
  have h1 : (twoPatternAvoiderCount 1 (pattern3 ![0, 2, 1])
      (pattern3 ![2, 1, 0]) : ℚ) = 1 := by
    have hh : (twoPatternAvoiderCount 1 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) : ℚ) -
        3 * twoPatternAvoiderCount 0 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = -2 := by
      simpa [countGF, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 1) h
    norm_num [h0] at hh
    linarith
  have h2 : (twoPatternAvoiderCount 2 (pattern3 ![0, 2, 1])
      (pattern3 ![2, 1, 0]) : ℚ) = 2 := by
    have hh : (twoPatternAvoiderCount 2 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) : ℚ) -
        3 * twoPatternAvoiderCount 1 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) +
        3 * twoPatternAvoiderCount 0 (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 2 := by
      simpa [countGF, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_one] using congrArg (PowerSeries.coeff 2) h
    norm_num [h0, h1] at hh
    linarith
  have hrec (k : ℕ) :
      (twoPatternAvoiderCount (k + 3) (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) : ℚ) -
        3 * twoPatternAvoiderCount (k + 2) (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) +
        3 * twoPatternAvoiderCount (k + 1) (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) -
        twoPatternAvoiderCount k (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 0 := by
    simpa [countGF, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_one, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show k + 3 ≠ 2 by omega, show k + 3 ≠ 0 by omega] using
      congrArg (PowerSeries.coeff (k + 3)) h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact_mod_cast h0
    · simpa using (show twoPatternAvoiderCount 1 (pattern3 ![0, 2, 1])
        (pattern3 ![2, 1, 0]) = 1 by exact_mod_cast h1)
    · simpa using (show twoPatternAvoiderCount 2 (pattern3 ![0, 2, 1])
        (pattern3 ![2, 1, 0]) = 2 by exact_mod_cast h2)
    · have hk := hrec k
      rw [ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega)] at hk
      have hc : (twoPatternAvoiderCount (k + 3) (pattern3 ![0, 2, 1])
          (pattern3 ![2, 1, 0]) : ℚ) = 1 + ((k + 3).choose 2 : ℚ) := by
        simp only [Fin.isValue, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.succ_eq_add_one,
          zero_add, Nat.choose_one_right, Nat.reduceAdd, Nat.add_assoc, Nat.cast_add,
          Nat.cast_one] at hk ⊢
        linarith
      exact_mod_cast hc

private theorem hasPattern_complement {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) :
    HasPattern (σ.trans Fin.revPerm) (τ.trans Fin.revPerm) ↔ HasPattern σ τ := by
  simp only [HasPattern, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  constructor <;> rintro ⟨e, he, hv⟩
  · exact ⟨e, he, fun i j => hv j i⟩
  · exact ⟨e, he, fun i j => hv j i⟩

private theorem hasPattern_reverse {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) :
    HasPattern (Fin.revPerm.trans σ) (Fin.revPerm.trans τ) ↔ HasPattern σ τ := by
  constructor <;> rintro ⟨e, he, hv⟩
  · refine ⟨fun i => (e i.rev).rev, ?_, ?_⟩
    · intro i j hij
      exact Fin.rev_lt_rev.mpr (he _ _ (Fin.rev_lt_rev.mpr hij))
    · intro i j
      simpa using hv i.rev j.rev
  · refine ⟨fun i => (e i.rev).rev, ?_, ?_⟩
    · intro i j hij
      exact Fin.rev_lt_rev.mpr (he _ _ (Fin.rev_lt_rev.mpr hij))
    · intro i j
      simpa using hv i.rev j.rev

private theorem count_comm (n : ℕ) (τ ρ : Equiv.Perm (Fin 3)) :
    twoPatternAvoiderCount n τ ρ = twoPatternAvoiderCount n ρ τ := by
  simp only [twoPatternAvoiderCount, and_comm]

private theorem count_complement (n : ℕ) (τ ρ : Equiv.Perm (Fin 3)) :
    twoPatternAvoiderCount n (τ.trans Fin.revPerm) (ρ.trans Fin.revPerm) =
      twoPatternAvoiderCount n τ ρ := by
  unfold twoPatternAvoiderCount
  apply Finset.card_equiv (Equiv.mulLeft Fin.revPerm)
  intro σ
  have hd : (σ.trans Fin.revPerm).trans Fin.revPerm = σ := by ext i; simp
  have hm : (Equiv.mulLeft Fin.revPerm) σ = σ.trans Fin.revPerm := by ext i; rfl
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hd, hm] using
    (and_congr (not_congr (hasPattern_complement (σ.trans Fin.revPerm) τ))
      (not_congr (hasPattern_complement (σ.trans Fin.revPerm) ρ)))

private theorem count_reverse (n : ℕ) (τ ρ : Equiv.Perm (Fin 3)) :
    twoPatternAvoiderCount n (Fin.revPerm.trans τ) (Fin.revPerm.trans ρ) =
      twoPatternAvoiderCount n τ ρ := by
  unfold twoPatternAvoiderCount
  apply Finset.card_equiv (Equiv.mulRight Fin.revPerm)
  intro σ
  have hd : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by ext i; simp
  have hm : (Equiv.mulRight Fin.revPerm) σ = Fin.revPerm.trans σ := by ext i; rfl
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hd, hm] using
    (and_congr (not_congr (hasPattern_reverse (Fin.revPerm.trans σ) τ))
      (not_congr (hasPattern_reverse (Fin.revPerm.trans σ) ρ)))

private theorem hasPattern_inverse_forward {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) (h : HasPattern σ τ) : HasPattern σ.symm τ.symm := by
  rcases h with ⟨e, he, hv⟩
  have hm : StrictMono e := fun _ _ hij => he _ _ hij
  refine ⟨fun i => σ (e (τ.symm i)), ?_, ?_⟩
  · intro i j hij
    exact (hv _ _).mpr (by simpa using hij)
  · intro i j
    simpa using hm.lt_iff_lt (a := τ.symm i) (b := τ.symm j)

private theorem hasPattern_inverse {n k : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin k)) : HasPattern σ.symm τ.symm ↔ HasPattern σ τ := by
  constructor
  · intro h
    simpa using hasPattern_inverse_forward σ.symm τ.symm h
  · exact hasPattern_inverse_forward σ τ

private theorem count_inverse (n : ℕ) (τ ρ : Equiv.Perm (Fin 3)) :
    twoPatternAvoiderCount n τ.symm ρ.symm = twoPatternAvoiderCount n τ ρ := by
  unfold twoPatternAvoiderCount
  apply Finset.card_equiv (Equiv.inv (Equiv.Perm (Fin n)))
  intro σ
  have hm : (Equiv.inv (Equiv.Perm (Fin n))) σ = σ.symm := by ext i; rfl
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_symm, hm] using
    (and_congr (not_congr (hasPattern_inverse σ.symm τ))
      (not_congr (hasPattern_inverse σ.symm ρ)))


private theorem hasPattern_increasing {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (hij' : σ i < σ j) (hjk' : σ j < σ k) :
    HasPattern σ (pattern3 ![0, 1, 2]) := by
  refine ⟨![i, j, k], ?_, ?_⟩
  · have he : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro a
      fin_cases a <;> assumption
    exact fun _ _ h => he h
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [pattern3, hij', hjk', hij'.trans hjk', hij'.not_gt, hjk'.not_gt,
        (hij'.trans hjk').not_gt]

private def FirstNotMinimum {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i < j → j < k → ¬(σ i < σ j ∧ σ i < σ k)

private theorem firstNotMinimum_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    FirstNotMinimum σ ↔
      ¬HasPattern σ (pattern3 ![0, 1, 2]) ∧ ¬HasPattern σ (pattern3 ![0, 2, 1]) := by
  constructor
  · intro h
    constructor <;> rintro ⟨e, he, hv⟩ <;>
      exact h _ _ _ (he 0 1 (by decide)) (he 1 2 (by decide))
        ⟨(hv 0 1).mpr (by decide), (hv 0 2).mpr (by decide)⟩
  · rintro ⟨h123, h132⟩ i j k hij hjk ⟨hij', hik'⟩
    rcases lt_or_gt_of_ne (σ.injective.ne hjk.ne) with hjk' | hkj'
    · exact h123 (hasPattern_increasing σ i j k hij hjk hij' hjk')
    · apply h132
      refine ⟨![i, j, k], ?_, ?_⟩
      · have he : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
          apply Fin.strictMono_iff_lt_succ.mpr
          intro a
          fin_cases a <;> assumption
        exact fun _ _ h => he h
      · intro a b
        fin_cases a <;> fin_cases b <;>
          simp [pattern3, hij', hik', hkj', hij'.not_gt, hik'.not_gt, hkj'.not_gt]

private theorem first_high {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (h : FirstNotMinimum σ) :
    σ 0 = Fin.last (n + 1) ∨ σ 0 = (Fin.last n).castSucc := by
  by_contra! hp
  have hlow : σ 0 < (Fin.last n).castSucc := by
    have hv := (σ 0).isLt
    have hmax := Fin.val_injective.ne hp.1
    have hnext := Fin.val_injective.ne hp.2
    change (σ 0).val ≠ n + 1 at hmax
    change (σ 0).val ≠ n at hnext
    change (σ 0).val < n
    omega
  let i := σ.symm (Fin.last (n + 1))
  let j := σ.symm ((Fin.last n).castSucc)
  have hi : 0 < i := Fin.pos_iff_ne_zero.mpr (fun hi =>
    hp.1 ((σ.symm_apply_eq.mp hi).symm))
  have hj : 0 < j := Fin.pos_iff_ne_zero.mpr (fun hj =>
    hp.2 ((σ.symm_apply_eq.mp hj).symm))
  have htop : σ 0 < Fin.last (n + 1) := hlow.trans (by
    change n < n + 1
    omega)
  have hne : i ≠ j := σ.symm.injective.ne (by
    intro he
    have hv := congrArg Fin.val he
    change n + 1 = n at hv
    omega)
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact h 0 i j hi hij (by simpa [i, j] using And.intro htop hlow)
  · exact h 0 j i hj hji (by simpa [i, j] using And.intro hlow htop)

private theorem firstNotMinimum_insert {n : ℕ} (p : Fin (n + 2))
    (σ : Equiv.Perm (Fin (n + 1))) :
    FirstNotMinimum (Equiv.Perm.decomposeFin'Symm p σ) ↔
      FirstNotMinimum σ ∧ (p = Fin.last (n + 1) ∨ p = (Fin.last n).castSucc) := by
  constructor
  · intro h
    refine ⟨?_, by simpa only [Equiv.Perm.decomposeFin'Symm_zero] using first_high _ h⟩
    intro i j k hij hjk
    simpa only [Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_lt_succAbove_iff] using
      h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk)
  · rintro ⟨h, hp⟩ i j k hij hjk hv
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hjk).elim
    | succ k =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | succ i =>
          exact h i j k (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)
            (by simpa only [Equiv.Perm.decomposeFin'Symm_succ,
              Fin.succAbove_lt_succAbove_iff] using hv)
        | zero =>
          rcases hp with rfl | rfl
          · rw [Equiv.Perm.decomposeFin'Symm_zero] at hv
            exact (not_lt_of_ge (Fin.le_last _)) hv.1
          · have hjv := (Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ j.succ).isLt
            have hkv := (Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ k.succ).isLt
            have hfirst : Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ 0 =
                (Fin.last n).castSucc := Equiv.Perm.decomposeFin'Symm_zero _ _
            rw [hfirst] at hv
            rcases hv with ⟨hy, hz⟩
            have he : Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ j.succ =
                Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ k.succ := by
              apply Fin.ext
              change n < _ at hy hz
              omega
            exact hjk.ne
              ((Equiv.Perm.decomposeFin'Symm (Fin.last n).castSucc σ).injective he)

private theorem firstNotMinimum_count_rec (n : ℕ) :
    twoPatternAvoiderCount (n + 2) (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) =
      2 * twoPatternAvoiderCount (n + 1) (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) := by
  classical
  unfold twoPatternAvoiderCount
  rw [Finset.card_filter, Finset.card_filter, ← (Equiv.Perm.decomposeFin' (n := n)).symm.sum_comp,
    Fintype.sum_prod_type_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.Perm.decomposeFin'_symm, ← firstNotMinimum_iff, firstNotMinimum_insert]
  by_cases h : FirstNotMinimum σ
  · simp only [h, true_and, ite_true]
    have hne : Fin.last (n + 1) ≠ (Fin.last n).castSucc := by
      intro he
      have hv := congrArg Fin.val he
      change n + 1 = n at hv
      omega
    calc
      _ = ∑ p : Fin (n + 2), ((if p = Fin.last (n + 1) then 1 else 0) +
          (if p = (Fin.last n).castSucc then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p = Fin.last (n + 1) <;>
          by_cases hq : p = (Fin.last n).castSucc <;> simp_all
      _ = _ := by simp [Finset.sum_add_distrib]
  · simp [h]

private theorem firstNotMinimum_count {n : ℕ} (hn : 1 ≤ n) :
    twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) =
      2 ^ (n - 1) := by
  have hc (k : ℕ) :
      twoPatternAvoiderCount (k + 1) (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 1 = k + 2 by omega, firstNotMinimum_count_rec, ih, pow_succ]
      exact Nat.mul_comm _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm] using hc k

private theorem no_123_321 {n : ℕ} (hn : 5 ≤ n) (σ : Equiv.Perm (Fin n)) :
    HasPattern σ (pattern3 ![0, 1, 2]) ∨ HasPattern σ (pattern3 ![2, 1, 0]) := by
  classical
  by_contra! h
  let f (i : Fin n) : Bool × Bool :=
    (decide (∃ j, j < i ∧ σ j < σ i), decide (∃ j, j < i ∧ σ i < σ j))
  have hp : (pattern3 ![0, 1, 2]).trans Fin.revPerm = pattern3 ![2, 1, 0] := by
    ext i
    fin_cases i <;> rfl
  have hs : (σ.trans Fin.revPerm).trans Fin.revPerm = σ := by ext x; simp
  have hne (i j : Fin n) (hij : i < j) : f i ≠ f j := by
    intro he
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hv | hv
    · have hj : decide (∃ k, k < j ∧ σ k < σ j) = true := by
        simp [show ∃ k, k < j ∧ σ k < σ j from ⟨i, hij, hv⟩]
      have he' := congrArg Prod.fst he
      change decide (∃ k, k < i ∧ σ k < σ i) = decide (∃ k, k < j ∧ σ k < σ j) at he'
      rw [← he'] at hj
      obtain ⟨k, hki, hkv⟩ := of_decide_eq_true hj
      exact h.1 (hasPattern_increasing σ k i j hki hij hkv hv)
    · have hj : decide (∃ k, k < j ∧ σ j < σ k) = true := by
        simp [show ∃ k, k < j ∧ σ j < σ k from ⟨i, hij, hv⟩]
      have he' := congrArg Prod.snd he
      change decide (∃ k, k < i ∧ σ i < σ k) = decide (∃ k, k < j ∧ σ j < σ k) at he'
      rw [← he'] at hj
      obtain ⟨k, hki, hkv⟩ := of_decide_eq_true hj
      have hi' := hasPattern_increasing (σ.trans Fin.revPerm) k i j hki hij
        (Fin.rev_lt_rev.mpr hkv) (Fin.rev_lt_rev.mpr hv)
      have hd' := (hasPattern_complement (σ.trans Fin.revPerm)
        (pattern3 ![0, 1, 2])).mpr hi'
      exact h.2 (by simpa only [hs, hp] using hd')
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hne i j hij he
    · exact hne j i hji he.symm
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hc
  omega

private theorem count_123_321 {n : ℕ} (hn : 1 ≤ n) :
    twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) =
      if n ≤ 2 then n else if n ≤ 4 then 4 else 0 := by
  by_cases h : 5 ≤ n
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold twoPatternAvoiderCount
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact (no_123_321 h σ).elim hσ.1 hσ.2
  · have hn4 : n ≤ 4 := by omega
    interval_cases n <;> decide +kernel

/-- **Simion–Schmidt enumeration of permutations avoiding two patterns of length three.** For
every $n \ge 1$, writing $A_n(\tau, \rho)$ for the number of permutations of
$\{0, 1, \dots, n - 1\}$ avoiding both patterns $\tau$ and $\rho$:
(a) $A_n(123, 132) = A_n(123, 213) = A_n(321, 231) = A_n(321, 312) = 2^{n-1}$;
(b) $A_n(231, 312) = A_n(132, 213) = 2^{n-1}$;
(c) $A_n(213, 312) = A_n(132, 231) = 2^{n-1}$;
(d) $A_n(213, 231) = A_n(132, 312) = 2^{n-1}$;
(e) $A_n(132, 321) = A_n(123, 231) = A_n(123, 312) = A_n(213, 321) = 1 + \binom{n}{2}$;
(f) $A_n(123, 321)$ equals $n$ if $n \le 2$, equals $4$ if $n \in \{3, 4\}$, and equals $0$ if
$n \ge 5$.

Source: Han, *Joint Distributions of 10 Classical Statistics over Permutations
Avoiding Two Patterns of Length 3*, INTEGERS 26 (2026), Article A18, Theorem 1
(`integers-2026-A18-thm-1`), citing Simion and Schmidt. -/
public theorem twoPatternAvoiderCount_length_three {n : ℕ} (hn : 1 ≤ n) :
    (twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![1, 0, 2]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![2, 1, 0]) (pattern3 ![1, 2, 0]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![2, 1, 0]) (pattern3 ![2, 0, 1]) = 2 ^ (n - 1)) ∧
    (twoPatternAvoiderCount n (pattern3 ![1, 2, 0]) (pattern3 ![2, 0, 1]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![0, 2, 1]) (pattern3 ![1, 0, 2]) = 2 ^ (n - 1)) ∧
    (twoPatternAvoiderCount n (pattern3 ![1, 0, 2]) (pattern3 ![2, 0, 1]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![0, 2, 1]) (pattern3 ![1, 2, 0]) = 2 ^ (n - 1)) ∧
    (twoPatternAvoiderCount n (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) = 2 ^ (n - 1) ∧
      twoPatternAvoiderCount n (pattern3 ![0, 2, 1]) (pattern3 ![2, 0, 1]) = 2 ^ (n - 1)) ∧
    (twoPatternAvoiderCount n (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0]) = 1 + n.choose 2 ∧
      twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![1, 2, 0]) = 1 + n.choose 2 ∧
      twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![2, 0, 1]) = 1 + n.choose 2 ∧
      twoPatternAvoiderCount n (pattern3 ![1, 0, 2]) (pattern3 ![2, 1, 0]) = 1 + n.choose 2) ∧
    twoPatternAvoiderCount n (pattern3 ![0, 1, 2]) (pattern3 ![2, 1, 0]) =
      if n ≤ 2 then n else if n ≤ 4 then 4 else 0
    := by
  have hr123 : Fin.revPerm.trans (pattern3 ![0, 1, 2]) = (pattern3 ![2, 1, 0]) := by
    ext i
    fin_cases i <;> rfl
  have hc123 : (pattern3 ![0, 1, 2]).trans Fin.revPerm = (pattern3 ![2, 1, 0]) := by
    ext i
    fin_cases i <;> rfl
  have hr132 : Fin.revPerm.trans (pattern3 ![0, 2, 1]) = (pattern3 ![1, 2, 0]) := by
    ext i
    fin_cases i <;> rfl
  have hc132 : (pattern3 ![0, 2, 1]).trans Fin.revPerm = (pattern3 ![2, 0, 1]) := by
    ext i
    fin_cases i <;> rfl
  have hr213 : Fin.revPerm.trans (pattern3 ![1, 0, 2]) = (pattern3 ![2, 0, 1]) := by
    ext i
    fin_cases i <;> rfl
  have hc213 : (pattern3 ![1, 0, 2]).trans Fin.revPerm = (pattern3 ![1, 2, 0]) := by
    ext i
    fin_cases i <;> rfl
  have hr231 : Fin.revPerm.trans (pattern3 ![1, 2, 0]) = (pattern3 ![0, 2, 1]) := by
    ext i
    fin_cases i <;> rfl
  have hc231 : (pattern3 ![1, 2, 0]).trans Fin.revPerm = (pattern3 ![1, 0, 2]) := by
    ext i
    fin_cases i <;> rfl
  have hr312 : Fin.revPerm.trans (pattern3 ![2, 0, 1]) = (pattern3 ![1, 0, 2]) := by
    ext i
    fin_cases i <;> rfl
  have hc312 : (pattern3 ![2, 0, 1]).trans Fin.revPerm = (pattern3 ![0, 2, 1]) := by
    ext i
    fin_cases i <;> rfl
  have hr321 : Fin.revPerm.trans (pattern3 ![2, 1, 0]) = (pattern3 ![0, 1, 2]) := by
    ext i
    fin_cases i <;> rfl
  have hc321 : (pattern3 ![2, 1, 0]).trans Fin.revPerm = (pattern3 ![0, 1, 2]) := by
    ext i
    fin_cases i <;> rfl
  have hi213 : (pattern3 ![1, 0, 2]).symm = (pattern3 ![1, 0, 2]) := by
    apply Equiv.ext
    intro i
    apply (Equiv.symm_apply_eq (pattern3 ![1, 0, 2])).mpr
    fin_cases i <;> rfl
  have hi231 : (pattern3 ![1, 2, 0]).symm = (pattern3 ![2, 0, 1]) := by
    apply Equiv.ext
    intro i
    apply (Equiv.symm_apply_eq (pattern3 ![1, 2, 0])).mpr
    fin_cases i <;> rfl
  have ha0 := firstNotMinimum_count hn
  have ha2 := (count_reverse n (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1])).trans ha0
  rw [hr123, hr132] at ha2
  have ha3 := (count_complement n (pattern3 ![0, 1, 2]) (pattern3 ![0, 2, 1])).trans ha0
  rw [hc123, hc132] at ha3
  have ha1 := (count_reverse n (pattern3 ![2, 1, 0]) (pattern3 ![2, 0, 1])).trans ha3
  rw [hr321, hr312] at ha1
  have hb0 := geometric_count (pattern3 ![1, 2, 0]) (pattern3 ![2, 0, 1]) countGF_231_312 hn
  have hb1 := (count_complement n (pattern3 ![1, 2, 0]) (pattern3 ![2, 0, 1])).trans hb0
  rw [hc231, hc312, count_comm n (pattern3 ![1, 0, 2]) (pattern3 ![0, 2, 1])] at hb1
  have hd0 := geometric_count (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0]) countGF_213_231 hn
  have hd1 := (count_reverse n (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])).trans hd0
  rw [hr213, hr231, count_comm n (pattern3 ![2, 0, 1]) (pattern3 ![0, 2, 1])] at hd1
  have hc0 := (count_inverse n (pattern3 ![1, 0, 2]) (pattern3 ![1, 2, 0])).trans hd0
  rw [hi213, hi231] at hc0
  have hc1 := (count_complement n (pattern3 ![1, 0, 2]) (pattern3 ![2, 0, 1])).trans hc0
  rw [hc213, hc312, count_comm n (pattern3 ![1, 2, 0]) (pattern3 ![0, 2, 1])] at hc1
  have he0 := quadratic_count n
  have he1 := (count_reverse n (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])).trans he0
  rw [hr132, hr321, count_comm n (pattern3 ![1, 2, 0]) (pattern3 ![0, 1, 2])] at he1
  have he2 := (count_complement n (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])).trans he0
  rw [hc132, hc321, count_comm n (pattern3 ![2, 0, 1]) (pattern3 ![0, 1, 2])] at he2
  have he3 := (count_reverse n (pattern3 ![0, 1, 2]) (pattern3 ![2, 0, 1])).trans he2
  rw [hr123, hr312, count_comm n (pattern3 ![2, 1, 0]) (pattern3 ![1, 0, 2])] at he3
  exact ⟨⟨ha0, ha1, ha2, ha3⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩, ⟨hd0, hd1⟩,
    ⟨he0, he1, he2, he3⟩, count_123_321 hn⟩


end

end MetaMathlibExt
