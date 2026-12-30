/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import MathlibExt.NumberTheory.TetranacciSequence
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# The Brocard–Ramanujan equation has no Tetranacci solutions

This module proves that $m! + 1$ is never the square of a Tetranacci number.
The proof bounds the $2$-adic valuation of $Q_n^2 - 1$ by lifting the
$5$-step shift of the two-sided Tetranacci sequence, and combines this with the
growth of the sequence and the $2$-adic valuation of factorials to reduce to a
finite check.
-/

namespace MetaMathlibExt

namespace brocardRamanujan_not_tetranacci

open Matrix

/-- Backward half of the two-sided Tetranacci sequence. -/
private def tetranacciBackward : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => 0
  | m + 4 =>
      tetranacciBackward m - tetranacciBackward (m + 1) - tetranacciBackward (m + 2) -
        tetranacciBackward (m + 3)

/-- The two-sided Tetranacci sequence, extended to negative indices by the
recurrence solved for its lowest term. -/
private def tetranacciInt : ℤ → ℤ
  | .ofNat n => (tetranacci n : ℤ)
  | .negSucc m => tetranacciBackward (m + 1)

private theorem tetranacciInt_nat (n : ℕ) :
    tetranacciInt (n : ℤ) = (tetranacci n : ℤ) := rfl

private theorem tetranacciInt_add_four (n : ℤ) :
    tetranacciInt (n + 4) =
      tetranacciInt (n + 3) + tetranacciInt (n + 2) + tetranacciInt (n + 1) +
        tetranacciInt n := by
  cases n with
  | ofNat n =>
      change (tetranacci (n + 4) : ℤ) =
        (tetranacci (n + 3) : ℤ) + (tetranacci (n + 2) : ℤ) + (tetranacci (n + 1) : ℤ) +
          (tetranacci n : ℤ)
      have h : tetranacci (n + 4) =
          tetranacci (n + 3) + tetranacci (n + 2) + tetranacci (n + 1) + tetranacci n := rfl
      rw [h]; push_cast; ring
  | negSucc n =>
      rcases n with _ | _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · rfl
      · change tetranacciBackward (n + 1) =
          tetranacciBackward (n + 2) + tetranacciBackward (n + 3) +
            tetranacciBackward (n + 4) + tetranacciBackward (n + 5)
        have hrec : tetranacciBackward (n + 5) =
            tetranacciBackward (n + 1) - tetranacciBackward (n + 2) -
              tetranacciBackward (n + 3) - tetranacciBackward (n + 4) := by
          rw [show n + 5 = (n + 1) + 4 by omega, tetranacciBackward]
        rw [hrec]
        ring

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

private def companion : Mat := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 1, 1, 1]

private def state (n : ℤ) : Fin 4 → ℤ :=
  ![tetranacciInt n, tetranacciInt (n + 1), tetranacciInt (n + 2), tetranacciInt (n + 3)]

private theorem state_step (n : ℤ) : state (n + 1) = companion *ᵥ state n := by
  ext i
  fin_cases i
  · simp [companion, state, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [companion, state, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show n + 1 + 1 = n + 2 by omega]
  · simp [companion, state, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show n + 1 + 2 = n + 3 by omega]
  · simp [companion, state, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
      show n + 1 + 3 = n + 4 by omega, tetranacciInt_add_four]; ring

private theorem state_shift (n : ℤ) (d : ℕ) :
    state (n + d) = companion ^ d *ᵥ state n := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Nat.cast_succ, ← add_assoc, state_step, ih, Matrix.mulVec_mulVec, pow_succ']

/-- The first-order part of the $5$-step shift. -/
private def slopeMatrix : Mat :=
  !![0, 1, 1, 1; 1, 1, 2, 2; 2, 3, 3, 4; 4, 6, 7, 7]

/-- The first-order part of the $10$-step shift. -/
private def slopeMatrixOne : Mat :=
  !![7, 11, 13, 14; 14, 21, 25, 27; 27, 41, 48, 52; 52, 79, 93, 100]

/-- The first-order part of the $20$-step shift. -/
private def slopeMatrixTwo : Mat :=
  !![2571, 3905, 4597, 4956; 4956, 7527, 8861, 9553; 9553, 14509, 17080, 18414;
    18414, 27967, 32923, 35494]

private theorem companion_pow_five :
    companion ^ 5 = 1 + (2 : ℤ) • slopeMatrix := by decide

private theorem companion_pow_five_two :
    (companion ^ 5) ^ 2 = 1 + (4 : ℤ) • slopeMatrixOne := by decide

private theorem companion_pow_five_four :
    (companion ^ 5) ^ 4 = 1 + (8 : ℤ) • slopeMatrixTwo := by decide

/-- Squaring a shift of the form $1 + 2d \bullet B$. -/
private theorem shift_sq (d : ℤ) (B : Mat) :
    (1 + (2 * d) • B) ^ 2 = 1 + (4 * d) • (B + d • (B * B)) := by
  calc (1 + (2 * d) • B) ^ 2
      = 1 + (2 * d) • B + ((2 * d) • B + ((2 * d) * (2 * d)) • (B * B)) := by
        simp only [sq, add_mul, mul_add, one_mul, mul_one, smul_mul, Matrix.mul_smul,
          smul_smul]
    _ = 1 + (4 * d) • B + ((4 * d) * d) • (B * B) := by
        have hX : ((2 : ℤ) * d) • B + ((2 : ℤ) * d) • B = (4 * d) • B := by
          rw [← add_smul]; congr 1; ring
        have hc : (2 * d) * (2 * d) = (4 * d) * d := by ring
        have key : (1 : Mat) + ((2 : ℤ) * d) • B + (((2 : ℤ) * d) • B + ((4 * d) * d) • (B * B))
            = 1 + (((2 : ℤ) * d) • B + ((2 : ℤ) * d) • B) + ((4 * d) * d) • (B * B) := by
          abel
        rw [hc, key, hX]
    _ = 1 + (4 * d) • (B + d • (B * B)) := by rw [smul_add, smul_smul, add_assoc]

/-- For $k \ge 2$, every integer multiple of $2^k$ is divisible by $4$. -/
private theorem four_dvd_two_pow_mul {k : ℕ} (hk : 2 ≤ k) (z : ℤ) :
    (4 : ℤ) ∣ 2 ^ k * z :=
  dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) hk) z

/-- The $2^k$-fold $5$-step shift, for $k \ge 2$, is $1$ plus a multiple of
$2^{k+1}$ whose entries agree with `slopeMatrixTwo` modulo $4$. -/
private theorem companion_pow_two_pow (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : Mat, (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B ∧
      ∀ i j, (B i j) % 4 = (slopeMatrixTwo i j) % 4 := by
  induction k, hk using Nat.le_induction with
  | base =>
      refine ⟨slopeMatrixTwo, ?_, ?_⟩
      · rw [show (2 : ℤ) ^ (2 + 1) = (8 : ℤ) by norm_num,
          show (2 : ℕ) ^ 2 = 4 by norm_num, companion_pow_five_four]
      · intro i j; rfl
  | succ k hk ih =>
      obtain ⟨B, hB, hB4⟩ := ih
      refine ⟨B + (2 : ℤ) ^ k • (B * B), ?_, ?_⟩
      · have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
        rw [hpow, pow_mul, hB]
        have hscalar : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
        rw [hscalar, shift_sq]
        have hsc : (4 : ℤ) * (2 : ℤ) ^ k = (2 : ℤ) ^ (k + 1 + 1) := by
          rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_add]
          congr 1; omega
        rw [hsc]
      · intro i j
        refine Eq.trans ?_ (hB4 i j)
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          add_sub_cancel_left]
        exact four_dvd_two_pow_mul hk _

/-- The first component of the slope matrix applied to a state. -/
private def beta (B : Mat) (n : ℤ) : ℤ := (B *ᵥ state n) 0

private theorem state_shift_five_pow (k : ℕ) (B : Mat)
    (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B) (n : ℤ) :
    state (n + 5 * (2 : ℤ) ^ k) = state n + (2 : ℤ) ^ (k + 1) • (B *ᵥ state n) := by
  have h : state (n + (5 * 2 ^ k : ℕ)) = (companion ^ 5) ^ (2 ^ k) *ᵥ state n := by
    rw [state_shift, pow_mul]
  rw [hB, add_mulVec, one_mulVec, smul_mulVec] at h
  have hcast : (n : ℤ) + ((5 * 2 ^ k : ℕ) : ℤ) = n + 5 * (2 : ℤ) ^ k := by
    push_cast; ring
  rw [hcast] at h
  exact h

private theorem lifted_step (k : ℕ) (_hk : 1 ≤ k) (B : Mat)
    (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B) (n : ℤ) :
    tetranacciInt (n + 5 * (2 : ℤ) ^ k) =
      tetranacciInt n + (2 : ℤ) ^ (k + 1) * beta B n := by
  have h := state_shift_five_pow k B hB n
  have h0 := congrFun h 0
  simp only [state, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0
  exact h0

private theorem beta_step (k : ℕ) (hk : 1 ≤ k) (B : Mat)
    (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B) (n : ℤ) :
    ∃ w : ℤ, beta B (n + 5 * (2 : ℤ) ^ k) = beta B n + 4 * w := by
  have h := state_shift_five_pow k B hB n
  have hbeta : beta B (n + 5 * (2 : ℤ) ^ k) =
      beta B n + (2 : ℤ) ^ (k + 1) * (B *ᵥ (B *ᵥ state n)) 0 := by
    change (B *ᵥ state (n + 5 * (2 : ℤ) ^ k)) 0 =
      (B *ᵥ state n) 0 + (2 : ℤ) ^ (k + 1) * (B *ᵥ (B *ᵥ state n)) 0
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [Pi.add_apply]
  rw [hbeta]
  obtain ⟨w, hw⟩ := four_dvd_two_pow_mul (Nat.succ_le_succ hk) ((B *ᵥ (B *ᵥ state n)) 0)
  exact ⟨w, congrArg (beta B n + ·) hw⟩

/-- The index after $s + 1$ shifts of size $d$ is one shift past the index after $s$ shifts. -/
private theorem shift_index_succ (a d : ℤ) (s : ℕ) :
    a + d * ((s + 1 : ℕ) : ℤ) = (a + d * s) + d := by
  rw [Nat.cast_succ, mul_add, mul_one, add_assoc]

private theorem beta_cong (k : ℕ) (hk : 1 ≤ k) (B : Mat)
    (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B) (a : ℤ) (s : ℕ) :
    ∃ w : ℤ, beta B (a + (5 * (2 : ℤ) ^ k) * s) = beta B a + 4 * w := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', hw'⟩ := beta_step k hk B hB (a + (5 * (2 : ℤ) ^ k) * s)
      refine ⟨w + w', ?_⟩
      rw [shift_index_succ, hw', hw]
      ring

private theorem lifted_multiple (k : ℕ) (hk : 1 ≤ k) (B : Mat)
    (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B) (a : ℤ) (s : ℕ) :
    ∃ z : ℤ, tetranacciInt (a + (5 * (2 : ℤ) ^ k) * s) - tetranacciInt a =
      (2 : ℤ) ^ (k + 1) * ((s : ℤ) * beta B a + 4 * z) := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := beta_cong k hk B hB a s
      refine ⟨z + w, ?_⟩
      have hstep := lifted_step k hk B hB (a + (5 * (2 : ℤ) ^ k) * s)
      rw [shift_index_succ, hstep, hw, sub_eq_iff_eq_add.mp hz]
      push_cast; ring

/-- Two slope matrices agreeing modulo $4$ give the same `beta` modulo $4$. -/
private theorem beta_mod_four_of_congr (B B' : Mat) (n : ℤ)
    (h : ∀ i j, (B i j) % 4 = (B' i j) % 4) :
    (beta B n) % 4 = (beta B' n) % 4 := by
  change (∑ j, B 0 j * state n j) ≡ (∑ j, B' 0 j * state n j) [ZMOD 4]
  exact Int.ModEq.sum fun j _ => Int.ModEq.mul_right _ (h 0 j)

/-- At the centres $-1$ and $4$, the $10$-step slope is odd. -/
private theorem beta_one_odd (a : ℤ) (ha : a = -1 ∨ a = 4) :
    (beta slopeMatrixOne a) % 2 = 1 := by
  rcases ha with rfl | rfl <;> decide

/-- At the six centres, the $20$-step slope is not divisible by $4$. -/
private theorem beta_two_mod_four (a : ℤ)
    (ha : a = -12 ∨ a = -7 ∨ a = -2 ∨ a = -1 ∨ a = 3 ∨ a = 4) :
    (beta slopeMatrixTwo a) % 4 = 1 ∨ (beta slopeMatrixTwo a) % 4 = 2 ∨
      (beta slopeMatrixTwo a) % 4 = 3 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- An odd multiple of a number not divisible by $4$, plus a multiple of $4$,
is not divisible by $4$. -/
private theorem four_not_dvd_mul_add (s : ℕ) (hs : ¬ (2 : ℕ) ∣ s) (β : ℤ)
    (hβ : β % 4 ≠ 0) (z : ℤ) : ((s : ℤ) * β + 4 * z) % 4 ≠ 0 := by
  have hs4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
  have hβ4 : β % 4 = 1 ∨ β % 4 = 2 ∨ β % 4 = 3 := by omega
  have e2 : ((s : ℤ) * β) % 4 ≠ 0 := by
    have hs4z : (s : ℤ) % 4 = ((s % 4 : ℕ) : ℤ) := by
      rw [Int.natCast_mod]; norm_num
    rcases hs4 with h1 | h1 <;> rcases hβ4 with h2 | h2 | h2 <;>
      rw [Int.mul_emod, hs4z, h1, h2] <;> norm_num
  intro hcon
  omega

/-- If an integer is nonzero modulo $4$, its absolute value has $2$-adic valuation at most one. -/
private theorem factorization_two_le_one {z : ℤ} (hz : z % 4 ≠ 0) :
    z.natAbs.factorization 2 ≤ 1 := by
  by_contra! h
  have hd : (4 : ℕ) ∣ z.natAbs :=
    (pow_dvd_pow 2 (show 2 ≤ z.natAbs.factorization 2 from h)).trans (Nat.ordProj_dvd _ _)
  exact hz (Int.emod_eq_zero_of_dvd (Int.dvd_natAbs.mp (by exact_mod_cast hd)))

/-- From a lifted $2$-adic expansion of $Q \mp 1$, the $2$-adic valuation of
$Q^2 - 1$ is at most $k + 3$. -/
private theorem factorization_bound_from_lift
    (Q : ℕ) (hQ : 2 ≤ Q) (qc : ℤ) (hqc : qc = 1 ∨ qc = -1)
    (k : ℕ) (hk : 1 ≤ k) (w : ℤ) (hw4 : w % 4 ≠ 0)
    (hw : (Q : ℤ) - qc = (2 : ℤ) ^ (k + 1) * w) :
    (Q ^ 2 - 1).factorization 2 ≤ k + 3 := by
  have hQz : (2 : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
  have hqc2 : qc ^ 2 = 1 := by rcases hqc with rfl | rfl <;> norm_num
  have hu0 : 0 < (Q : ℤ) - qc := by rcases hqc with rfl | rfl <;> omega
  have hv0 : 0 < (Q : ℤ) + qc := by rcases hqc with rfl | rfl <;> omega
  set U : ℕ := ((Q : ℤ) - qc).natAbs with hU_def
  set V : ℕ := ((Q : ℤ) + qc).natAbs with hV_def
  have hU0 : U ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hu0)
  have hV0 : V ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hv0)
  have hcast : ((Q ^ 2 - 1 : ℕ) : ℤ) = (Q : ℤ) ^ 2 - 1 := by
    have h1 : (1 : ℕ) ≤ Q ^ 2 := Nat.one_le_pow 2 Q (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have huv : (Q : ℤ) ^ 2 - 1 = ((Q : ℤ) - qc) * ((Q : ℤ) + qc) := by
    linear_combination hqc2
  have hQUV : Q ^ 2 - 1 = U * V := by
    rw [hU_def, hV_def, ← Int.natAbs_mul, ← huv, ← hcast, Int.natAbs_natCast]
  have hfac : (Q ^ 2 - 1).factorization 2 =
      U.factorization 2 + V.factorization 2 := by
    rw [hQUV, Nat.factorization_mul hU0 hV0, Finsupp.add_apply]
  have hVle : V.factorization 2 ≤ 1 := by
    apply factorization_two_le_one
    have hu4 : ((Q : ℤ) - qc) % 4 = 0 := by
      rw [hw]
      exact Int.emod_eq_zero_of_dvd (four_dvd_two_pow_mul (Nat.succ_le_succ hk) w)
    rcases hqc with rfl | rfl <;> omega
  have hUle : U.factorization 2 ≤ k + 2 := by
    have hw0 : w.natAbs ≠ 0 := by omega
    rw [hU_def, hw, Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl,
      Nat.factorization_mul (by positivity) hw0, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
    exact Nat.add_le_add_left (factorization_two_le_one hw4) _
  rw [hfac]; omega

private theorem tetranacci_rec (k : ℕ) :
    tetranacci (k + 4) =
      tetranacci (k + 3) + tetranacci (k + 2) + tetranacci (k + 1) + tetranacci k := rfl

private theorem tetranacci_le_succ : ∀ n, tetranacci n ≤ tetranacci (n + 1) := by
  have key : ∀ n, tetranacci n ≤ tetranacci (n + 1) ∧ tetranacci (n + 1) ≤ tetranacci (n + 2) ∧
      tetranacci (n + 2) ≤ tetranacci (n + 3) ∧ tetranacci (n + 3) ≤ tetranacci (n + 4) := by
    intro n
    induction n with
    | zero => exact ⟨by decide, by decide, by decide, by decide⟩
    | succ n ih =>
        obtain ⟨h1, h2, h3, h4⟩ := ih
        refine ⟨h2, h3, h4, ?_⟩
        have hrec := tetranacci_rec (n + 1)
        rw [show n + 1 + 4 = n + 5 by omega, show n + 1 + 3 = n + 4 by omega,
          show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at hrec
        rw [show n + 1 + 3 = n + 4 by omega, show n + 1 + 4 = n + 5 by omega, hrec]
        omega
  exact fun n => (key n).1

private theorem tetranacci_mono {a b : ℕ} (h : a ≤ b) : tetranacci a ≤ tetranacci b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (tetranacci_le_succ n)

private theorem tetranacci_four_mul (n : ℕ) :
    4 * tetranacci n ≤ tetranacci (n + 4) := by
  rw [tetranacci_rec n]
  have h1 := tetranacci_mono (show n ≤ n + 1 by omega)
  have h2 := tetranacci_mono (show n ≤ n + 2 by omega)
  have h3 := tetranacci_mono (show n ≤ n + 3 by omega)
  omega

private theorem tetranacci_ge_pow (k : ℕ) :
    2 ^ (2 * k + 3) ≤ tetranacci (8 + 4 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : tetranacci (8 + 4 * (k + 1)) = tetranacci ((8 + 4 * k) + 4) := by
        rw [show 8 + 4 * (k + 1) = (8 + 4 * k) + 4 by omega]
      have h2 := tetranacci_four_mul (8 + 4 * k)
      have h3 : (2 : ℕ) ^ (2 * (k + 1) + 3) = 4 * 2 ^ (2 * k + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add,
          show (2 : ℕ) ^ 2 = 4 by norm_num]; ring
      rw [h1, h3]
      omega

private theorem tetranacci_sq_ge (n : ℕ) (hn : 8 ≤ n) :
    (2 : ℕ) ^ (n - 5) ≤ tetranacci n ^ 2 := by
  obtain ⟨k, r, hr, hnr⟩ : ∃ k r, r < 4 ∧ n = 8 + 4 * k + r :=
    ⟨(n - 8) / 4, (n - 8) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hmono : tetranacci (8 + 4 * k) ≤ tetranacci n := tetranacci_mono (by omega)
  have hge := tetranacci_ge_pow k
  have hexp : (2 : ℕ) ^ (n - 5) ≤ (2 : ℕ) ^ (4 * k + 6) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : (2 : ℕ) ^ (4 * k + 6) ≤ tetranacci n ^ 2 := by
    have h1 : (2 : ℕ) ^ (4 * k + 6) = (2 ^ (2 * k + 3)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    rw [h1]
    exact Nat.pow_le_pow_left (le_trans hge hmono) 2
  exact le_trans hexp hsq

private theorem factorial_le_pow_sq (m : ℕ) : Nat.factorial m ≤ (2 : ℕ) ^ (m * m) := by
  calc Nat.factorial m ≤ m ^ m := Nat.factorial_le_pow m
    _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (by have := Nat.lt_two_pow_self (n := m); omega) m
    _ = (2 : ℕ) ^ (m * m) := by rw [← pow_mul]

private theorem tetranacci_index_le (m n : ℕ) (h : tetranacci n ^ 2 = Nat.factorial m + 1) :
    n ≤ m * m + 6 := by
  by_cases hn : 8 ≤ n
  · have hsq := tetranacci_sq_ge n hn
    have hfact := factorial_le_pow_sq m
    have hle : (2 : ℕ) ^ (n - 5) ≤ (2 : ℕ) ^ (m * m + 1) := by
      calc (2 : ℕ) ^ (n - 5) ≤ tetranacci n ^ 2 := hsq
        _ = Nat.factorial m + 1 := h
        _ ≤ (2 : ℕ) ^ (m * m) + 1 := by omega
        _ ≤ (2 : ℕ) ^ (m * m + 1) := by
            have hpos : (0 : ℕ) < (2 : ℕ) ^ (m * m) := by positivity
            have hpow : (2 : ℕ) ^ (m * m + 1) = 2 * (2 : ℕ) ^ (m * m) := by rw [pow_succ']
            omega
    have hle' : n - 5 ≤ m * m + 1 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
    omega
  · by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.factorial_zero] at h
      have h2 := congrArg Nat.sqrt h
      rw [Nat.sqrt_eq'] at h2
      norm_num at h2
      rw [h2] at h
      norm_num at h
    · have hm1 : 1 ≤ m * m := by
        have h1m : 1 ≤ m := by omega
        calc (1 : ℕ) = 1 * 1 := by norm_num
          _ ≤ m * m := Nat.mul_le_mul h1m h1m
      omega

/-- Write a positive integer difference as $2^k \cdot s$ with $s$ odd, keeping a
divisibility lower bound on $k$. -/
private theorem obtain_pow_data (t : ℕ) (a : ℤ) (ha : 1 ≤ (t : ℤ) - a) (m : ℕ)
    (hdvd : (2 : ℤ) ^ m ∣ (t : ℤ) - a) :
    ∃ k s : ℕ, (t : ℤ) - a = (2 : ℤ) ^ k * (s : ℤ) ∧ ¬ (2 : ℕ) ∣ s ∧ m ≤ k := by
  let D := ((t : ℤ) - a).toNat
  have hD : (D : ℤ) = (t : ℤ) - a := Int.toNat_of_nonneg (by omega)
  have hD0 : D ≠ 0 := by omega
  rw [← hD] at hdvd ⊢
  refine ⟨D.factorization 2, _, ?_, Nat.not_dvd_ordCompl Nat.prime_two hD0,
    (Nat.prime_two.pow_dvd_iff_le_factorization hD0).mp (by exact_mod_cast hdvd)⟩
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self D 2).symm

/-- The slope matrix for a $2^k$-fold $5$-step shift with $k \ge 2$, at one of
the six centres. -/
private theorem obtain_slope_ge_two (k : ℕ) (hk : 2 ≤ k) (center : ℤ)
    (hcenter : center = -12 ∨ center = -7 ∨ center = -2 ∨ center = -1 ∨
      center = 3 ∨ center = 4) :
    ∃ B : Mat, (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B ∧
      (beta B center) % 4 ≠ 0 := by
  obtain ⟨B, hB, hB4⟩ := companion_pow_two_pow k hk
  refine ⟨B, hB, ?_⟩
  rw [beta_mod_four_of_congr B slopeMatrixTwo center hB4]
  rcases beta_two_mod_four center hcenter with h | h | h <;> omega

/-- The slope matrix for the $10$-step shift, at the centres $-1$ and $4$. -/
private theorem obtain_slope_one (center : ℤ) (hcenter : center = -1 ∨ center = 4) :
    ∃ B : Mat, (companion ^ 5) ^ (2 ^ 1) = 1 + (2 : ℤ) ^ (1 + 1) • B ∧
      (beta B center) % 4 ≠ 0 := by
  refine ⟨slopeMatrixOne, ?_, ?_⟩
  · rw [show (2 : ℕ) ^ 1 = 2 by norm_num, show (2 : ℤ) ^ (1 + 1) = 4 by norm_num]
    exact companion_pow_five_two
  · have h := beta_one_odd center hcenter
    omega

/-- From a lifted expansion at a centre, the $2$-adic valuation of
$Q_n^2 - 1$ and the size of $2^k$ relative to $t$. -/
private theorem factorization_bound_case
    (n : ℕ) (r t : ℕ) (a : ℤ) (center : ℤ) (qc : ℤ)
    (hnr : n = 5 * t + r) (hcenter : center = 5 * a + (r : ℤ))
    (hqc : tetranacciInt center = qc) (hqc1 : qc = 1 ∨ qc = -1)
    (_ht : 1 ≤ t) (ha3 : -3 ≤ a) (ha0 : a ≤ 0)
    (k s : ℕ) (hds : (t : ℤ) - a = (2 : ℤ) ^ k * (s : ℤ)) (hk : 1 ≤ k)
    (hs : ¬ (2 : ℕ) ∣ s)
    (B : Mat) (hB : (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B)
    (hβ : (beta B center) % 4 ≠ 0) (hQ : 2 ≤ tetranacci n) :
    (tetranacci n ^ 2 - 1).factorization 2 ≤ k + 3 ∧ (2 : ℕ) ^ k ≤ t + 3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := lifted_multiple k hk B hB center s
    have hnarg : center + (5 * (2 : ℤ) ^ k) * (s : ℤ) = (n : ℤ) := by
      have e : (n : ℤ) = 5 * (t : ℤ) + (r : ℤ) := by exact_mod_cast hnr
      rw [hcenter]
      linear_combination -5 * hds - e
    rw [hnarg, hqc, tetranacciInt_nat] at hz
    have hw4 := four_not_dvd_mul_add s hs (beta B center) hβ z
    exact factorization_bound_from_lift (tetranacci n) hQ qc hqc1 k hk _ hw4 hz
  · have hspos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h0 | hpos
      · exfalso
        rw [h0] at hds
        simp at hds
        omega
      · exact hpos
    have h1 : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ k * (s : ℤ) := by
      have hle := mul_le_mul_of_nonneg_left
        (show (1 : ℤ) ≤ (s : ℤ) by exact_mod_cast hspos)
        (pow_nonneg (show (0 : ℤ) ≤ (2 : ℤ) by norm_num) k)
      simpa using hle
    rw [← hds] at h1
    have h2 : ((2 : ℕ) ^ k : ℤ) ≤ ((t + 3 : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast h2

private theorem tetranacciInt_add_five_mod_two (n : ℤ) :
    tetranacciInt (n + 5) % 2 = tetranacciInt n % 2 := by
  have h := state_shift n 5
  rw [companion_pow_five, add_mulVec, one_mulVec, smul_mulVec] at h
  have h0 := congrFun h 0
  simp only [state, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.cast_ofNat] at h0
  omega

private theorem tetranacciInt_mod_two_periodic (r : ℤ) (t : ℕ) :
    tetranacciInt (r + 5 * (t : ℤ)) % 2 = tetranacciInt r % 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [shift_index_succ, tetranacciInt_add_five_mod_two, ih]

private theorem tetranacci_mod_two_of_residue (n : ℕ) (r : ℕ) (hr : n % 5 = r)
    (hr0 : tetranacci r = 0) : tetranacci n % 2 = 0 := by
  have hdiv : n = r + 5 * (n / 5) := by
    have h := Nat.div_add_mod n 5; omega
  have hper := tetranacciInt_mod_two_periodic ((r : ℤ)) (n / 5)
  have e : ((tetranacci n : ℕ) : ℤ) % 2 = 0 := by
    rw [← tetranacciInt_nat]
    have harg : (n : ℤ) = (r : ℤ) + 5 * ((n / 5 : ℕ) : ℤ) := by exact_mod_cast hdiv
    rw [harg, hper, tetranacciInt_nat, hr0]
    norm_num
  have e2 : ((tetranacci n % 2 : ℕ) : ℤ) = 0 := by
    rw [Int.natCast_mod]; exact e
  exact Nat.cast_eq_zero.mp e2

/-- Let `n ≥ 5` with `n % 5 = r`, and let `center = 5 * a + r`, where `-3 ≤ a ≤ 0`, be one
of the six centres `-12, -7, -2, -1, 3, 4`, at which the two-sided Tetranacci sequence takes a
value `qc = ±1`. Suppose that `2 ^ m` divides `n / 5 - a`, where either `m = 2`, or `m = 1` and
`center` is `-1` or `4`. If `2 ≤ Q_n`, then there are `k` and `t ≤ n` such that the $2$-adic
valuation of $Q_n^2 - 1$ is at most $k + 3$ and $2^k \le t + 3$. -/
private theorem factorization_bound_of_residue (n r : ℕ) (a center qc : ℤ) (m : ℕ)
    (hn : 5 ≤ n) (hr : n % 5 = r) (hcenter : center = 5 * a + (r : ℤ))
    (hcenters : center = -12 ∨ center = -7 ∨ center = -2 ∨ center = -1 ∨
      center = 3 ∨ center = 4)
    (hqc : tetranacciInt center = qc) (hqc1 : qc = 1 ∨ qc = -1)
    (ha3 : -3 ≤ a) (ha0 : a ≤ 0) (hm : m = 2 ∨ m = 1 ∧ (center = -1 ∨ center = 4))
    (hdvd : (2 : ℤ) ^ m ∣ ((n / 5 : ℕ) : ℤ) - a) (hQ : 2 ≤ tetranacci n) :
    ∃ k t : ℕ, (tetranacci n ^ 2 - 1).factorization 2 ≤ k + 3 ∧
      (2 : ℕ) ^ k ≤ t + 3 ∧ t ≤ n := by
  have hnr : n = 5 * (n / 5) + r := by
    have h := Nat.div_add_mod n 5; omega
  have ht : 1 ≤ n / 5 := by omega
  obtain ⟨k, s, hds, hs, hk⟩ := obtain_pow_data (n / 5) a (by omega) m hdvd
  have hk1 : 1 ≤ k := by rcases hm with rfl | ⟨rfl, _⟩ <;> omega
  obtain ⟨B, hB, hβ⟩ : ∃ B : Mat, (companion ^ 5) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 1) • B ∧
      (beta B center) % 4 ≠ 0 := by
    by_cases hk2 : 2 ≤ k
    · exact obtain_slope_ge_two k hk2 center hcenters
    · rcases hm with rfl | ⟨rfl, hc⟩
      · omega
      · obtain rfl : k = 1 := by omega
        exact obtain_slope_one center hc
  obtain ⟨hfact, h2k⟩ := factorization_bound_case n r (n / 5) a center qc hnr hcenter hqc hqc1
    ht ha3 ha0 k s hds hk1 hs B hB hβ hQ
  exact ⟨k, n / 5, hfact, h2k, Nat.div_le_self n 5⟩

private theorem pow_factorization_le (n : ℕ) (hn : 5 ≤ n) :
    (2 : ℕ) ^ (tetranacci n ^ 2 - 1).factorization 2 ≤ 8 * (n + 12) := by
  have hQ : 2 ≤ tetranacci n := by
    have h5 : tetranacci 5 = 2 := rfl
    have hmono := tetranacci_mono hn
    omega
  obtain ⟨k, t, hfact, h2k, htn⟩ :
      ∃ k t : ℕ, (tetranacci n ^ 2 - 1).factorization 2 ≤ k + 3 ∧
        (2 : ℕ) ^ k ≤ t + 3 ∧ t ≤ n := by
    by_cases hr3 : n % 5 = 3
    · have hmod : ((n / 5 : ℕ) : ℤ) % 4 = 0 ∨ ((n / 5 : ℕ) : ℤ) % 4 = 1 ∨
          ((n / 5 : ℕ) : ℤ) % 4 = 2 ∨ ((n / 5 : ℕ) : ℤ) % 4 = 3 := by omega
      rcases hmod with hmod | hmod | hmod | hmod
      · exact factorization_bound_of_residue n 3 0 3 1 2 hn hr3 (by norm_num) (by decide)
          (by decide) (Or.inl rfl) (by norm_num) (by norm_num) (Or.inl rfl) (by omega) hQ
      · exact factorization_bound_of_residue n 3 (-3) (-12) (-1) 2 hn hr3 (by norm_num)
          (by decide) (by decide) (Or.inr rfl) (by norm_num) (by norm_num) (Or.inl rfl)
          (by omega) hQ
      · exact factorization_bound_of_residue n 3 (-2) (-7) 1 2 hn hr3 (by norm_num) (by decide)
          (by decide) (Or.inl rfl) (by norm_num) (by norm_num) (Or.inl rfl) (by omega) hQ
      · exact factorization_bound_of_residue n 3 (-1) (-2) (-1) 2 hn hr3 (by norm_num)
          (by decide) (by decide) (Or.inr rfl) (by norm_num) (by norm_num) (Or.inl rfl)
          (by omega) hQ
    · by_cases hr4 : n % 5 = 4
      · have hmod : ((n / 5 : ℕ) : ℤ) % 2 = 0 ∨ ((n / 5 : ℕ) : ℤ) % 2 = 1 := by omega
        rcases hmod with hmod | hmod
        · exact factorization_bound_of_residue n 4 0 4 1 1 hn hr4 (by norm_num) (by decide)
            (by decide) (Or.inl rfl) (by norm_num) (by norm_num) (Or.inr ⟨rfl, Or.inr rfl⟩)
            (by omega) hQ
        · exact factorization_bound_of_residue n 4 (-1) (-1) 1 1 hn hr4 (by norm_num)
            (by decide) (by decide) (Or.inl rfl) (by norm_num) (by norm_num)
            (Or.inr ⟨rfl, Or.inl rfl⟩) (by omega) hQ
      · have hfact0 : (tetranacci n ^ 2 - 1).factorization 2 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hdvd
          have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 := by omega
          have hmod2 : (tetranacci n ^ 2 - 1) % 2 = 1 := by
            have h1 : tetranacci n % 2 = 0 := by
              rcases hr with hr | hr | hr
              · exact tetranacci_mod_two_of_residue n 0 hr rfl
              · exact tetranacci_mod_two_of_residue n 1 hr rfl
              · exact tetranacci_mod_two_of_residue n 2 hr rfl
            have h2 : (tetranacci n ^ 2) % 2 = 0 := by
              rw [Nat.pow_mod]; simp [h1]
            have h3 : 1 ≤ tetranacci n ^ 2 := Nat.one_le_pow 2 _ (by omega)
            omega
          omega
        exact ⟨0, n / 5, by omega, by omega, Nat.div_le_self n 5⟩
  have hpowle : (2 : ℕ) ^ ((tetranacci n ^ 2 - 1).factorization 2) ≤ (2 : ℕ) ^ (k + 3) :=
    Nat.pow_le_pow_right (by norm_num) hfact
  have h3 : (2 : ℕ) ^ (k + 3) = 8 * (2 : ℕ) ^ k := by rw [pow_add]; ring
  omega

private theorem two_pow_dvd_factorial (m : ℕ) : (2 : ℕ) ^ (m / 2) ∣ Nat.factorial m := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial (Nat.mul_div_le m 2))
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial_mul Nat.prime_two]
  exact Nat.le_add_left _ _

private theorem eight_sq_bound (x : ℕ) (hx : 28 ≤ x) :
    8 * (x + 2) ^ 2 + 144 ≤ 2 * (8 * x ^ 2 + 144) := by
  have hX28 : (28 : ℕ) * x ≤ x ^ 2 := by
    rw [pow_two, mul_comm (28 : ℕ) x]
    exact Nat.mul_le_mul (le_refl _) hx
  have hsq : (x + 2) ^ 2 = x ^ 2 + 4 * x + 4 := by ring
  rw [hsq]; omega

/-- If $x \ge 28$ and $8x^2 + 144 < 2^{\lfloor x/2 \rfloor}$, the same inequality holds
at $x + 2k$ for every natural number $k$. -/
private theorem quadratic_lt_two_pow_add_even (x : ℕ) (hx : 28 ≤ x)
    (h : 8 * x ^ 2 + 144 < 2 ^ (x / 2)) (k : ℕ) :
    8 * (x + 2 * k) ^ 2 + 144 < 2 ^ ((x + 2 * k) / 2) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc, Nat.add_div_right _ (by norm_num : 0 < 2), pow_succ' 2]
      exact (eight_sq_bound _ (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by norm_num))

private theorem lt_twenty_eight_of_pow_le (m : ℕ)
    (h : (2 : ℕ) ^ (m / 2) ≤ 8 * m ^ 2 + 144) : m < 28 := by
  by_contra hcon
  obtain ⟨k, hk⟩ : ∃ k, m = 28 + 2 * k ∨ m = 29 + 2 * k := ⟨(m - 28) / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact h.not_gt (quadratic_lt_two_pow_add_even 28 le_rfl (by norm_num) k)
  · exact h.not_gt (quadratic_lt_two_pow_add_even 29 (by norm_num) (by norm_num) k)

private theorem tetranacci_ne_five_eleven_seventy_one (n : ℕ) :
    tetranacci n ≠ 5 ∧ tetranacci n ≠ 11 ∧ tetranacci n ≠ 71 := by
  have hmono : Monotone tetranacci := fun {_ _} h => tetranacci_mono h
  refine ⟨?_, ?_, ?_⟩
  · exact Monotone.ne_of_lt_of_lt_nat hmono 6 (x := 5) (by decide) (by decide) n
  · exact Monotone.ne_of_lt_of_lt_nat hmono 7 (x := 11) (by decide) (by decide) n
  · exact Monotone.ne_of_lt_of_lt_nat hmono 10 (x := 71) (by decide) (by decide) n

private theorem not_isSquare_of_sqrt (N : ℕ)
    (hne : Nat.sqrt N * Nat.sqrt N ≠ N) : ¬ IsSquare N := by
  rintro ⟨k, hk⟩
  have hsqrt : Nat.sqrt N = k := by
    rw [hk, ← pow_two]; exact Nat.sqrt_eq' k
  rw [hsqrt] at hne
  exact hne hk.symm

private theorem factorial_add_one_not_tetranacci_square_of_lt (m : ℕ) (hm : m < 28) (n : ℕ) :
    Nat.factorial m + 1 ≠ tetranacci n ^ 2 := by
  intro h
  by_cases hm' : m = 4 ∨ m = 5 ∨ m = 7
  · have hsqrt : Nat.sqrt (Nat.factorial m + 1) = tetranacci n := by rw [h, Nat.sqrt_eq']
    rcases hm' with rfl | rfl | rfl <;> norm_num at hsqrt
    · exact (tetranacci_ne_five_eleven_seventy_one n).1 hsqrt.symm
    · exact (tetranacci_ne_five_eleven_seventy_one n).2.1 hsqrt.symm
    · exact (tetranacci_ne_five_eleven_seventy_one n).2.2 hsqrt.symm
  · have hnsq : ¬ IsSquare (Nat.factorial m + 1) := by
      interval_cases m <;>
        first
          | exact (hm' (Or.inl rfl)).elim
          | exact (hm' (Or.inr (Or.inl rfl))).elim
          | exact (hm' (Or.inr (Or.inr rfl))).elim
          | (refine not_isSquare_of_sqrt _ ?_; norm_num)
    exact hnsq ⟨tetranacci n, by rw [h, pow_two]⟩

end brocardRamanujan_not_tetranacci

/--
**The Brocard–Ramanujan equation has no Tetranacci solutions.** Let $(Q_n)_{n \ge 0}$ be the
Tetranacci sequence, given by $Q_0 = Q_1 = Q_2 = 0$, $Q_3 = 1$ and
$Q_{n+4} = Q_{n+3} + Q_{n+2} + Q_{n+1} + Q_n$ for $n \ge 0$. For all natural numbers $m$ and $n$,
$m! + 1 \ne Q_n^2$.

Source: Paul Thomas Young, *On the Brocard-Ramanujan Equation with Tribonacci and Tetranacci
Numbers*, INTEGERS 24 (2024), Article A92, Theorem 2.
-/
public theorem brocardRamanujan_not_tetranacci :
    ∀ m n : ℕ, Nat.factorial m + 1 ≠ tetranacci n ^ 2 := by
  intro m n h
  by_cases hn : n < 5
  · have hQ : tetranacci n ≤ 1 := by interval_cases n <;> decide
    have hpos : 1 ≤ Nat.factorial m := Nat.factorial_pos m
    have hle : tetranacci n ^ 2 ≤ 1 := by
      calc tetranacci n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hQ 2
        _ = 1 := by norm_num
    omega
  · have hge : 5 ≤ n := by omega
    have hdvd : (2 : ℕ) ^ (m / 2) ∣ Nat.factorial m :=
      brocardRamanujan_not_tetranacci.two_pow_dvd_factorial m
    have hfact_eq : Nat.factorial m = tetranacci n ^ 2 - 1 := by rw [← h, Nat.add_sub_cancel]
    have hle_fact : m / 2 ≤ (tetranacci n ^ 2 - 1).factorization 2 := by
      rw [← hfact_eq]
      exact (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 2)
        (Nat.factorial_pos m).ne').mp hdvd
    have hpow : (2 : ℕ) ^ (m / 2) ≤
        (2 : ℕ) ^ ((tetranacci n ^ 2 - 1).factorization 2) :=
      Nat.pow_le_pow_right (by norm_num) hle_fact
    have hup := brocardRamanujan_not_tetranacci.pow_factorization_le n hge
    have hindex := brocardRamanujan_not_tetranacci.tetranacci_index_le m n h.symm
    have hm2 : m * m = m ^ 2 := (pow_two m).symm
    have hbound : (2 : ℕ) ^ (m / 2) ≤ 8 * m ^ 2 + 144 := by omega
    have hm28 : m < 28 :=
      brocardRamanujan_not_tetranacci.lt_twenty_eight_of_pow_le m hbound
    exact brocardRamanujan_not_tetranacci.factorial_add_one_not_tetranacci_square_of_lt
      m hm28 n h

end MetaMathlibExt
