/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Encode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite obstruction estimate for a random matching
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Frame

noncomputable section

open Finset Occupancy
open scoped BigOperators

variable {n : ℕ} {F : Frame n}

/-- Number of oriented clauses as a real quantity. -/
def A (F : Frame n) : ℝ := 2 * Fintype.card F.C

/-- Number of positions as a real quantity. -/
def S (F : Frame n) : ℝ := Fintype.card F.P

-- Count oriented clauses using the two valid arities.
theorem A_eq (hv : F.Valid) : F.A = 2 * (F.num 2 + F.num 3) := by
  have h : F.num 2 + F.num 3 = Fintype.card F.C := by
    rw [num, num, ← sum_add_distrib]
    trans ∑ _ : F.C, (1 : ℝ)
    · refine sum_congr rfl fun c _ => ?_
      rcases hv c with h|h <;> simp [h]
    · simp
  rw [h,A]

-- The number of oriented clauses is nonnegative.
theorem A_nonneg (F : Frame n) : 0 ≤ F.A := by unfold A; positivity

open Classical in
private def tally (s : Selection F) (k : ℕ) (short : Bool) (π : F.P ≃ F.T) : ℝ :=
  ∑ a : Arcs F k, ∑ p : Pattern F k short,
    if Function.Injective (query s a) ∧ ∀ i, π (query s a i) = answer p i then 1 else 0

private theorem tally_nonneg (s : Selection F) (k : ℕ) (short : Bool) (π : F.P ≃ F.T) :
    0 ≤ tally s k short π := by
  classical
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

private theorem tally_ge (s : Selection F) (k : ℕ) (short : Bool) (π : F.P ≃ F.T)
    (h : Encoded s π k short) : 1 ≤ tally s k short π := by
  classical
  obtain ⟨a,p,hx⟩ := h
  unfold tally
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
    (mem_univ a))
  refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> simp) (mem_univ p))
  simp [hx]

private theorem tally_loss (s : Selection F) (K : ℕ) (π : F.P ≃ F.T) :
    F.loss π ≤ tally s K false π + ∑ k ∈ range K, tally s k true π := by
  have hs := sum_nonneg (s := range K) (fun i _ => tally_nonneg s i true π)
  unfold loss
  split
  · exact add_nonneg (tally_nonneg _ _ _ _) hs
  · rcases loss_covered s π K ‹_› with h | ⟨k,hk,h⟩
    · exact le_add_of_le_of_nonneg (tally_ge s K false π h) hs
    · exact le_add_of_nonneg_of_le (tally_nonneg _ _ _ _)
        ((tally_ge s k true π h).trans (single_le_sum (fun i _ => tally_nonneg s i true π) hk))

open Classical in
private theorem tally_bound (s : Selection F) {K k : ℕ} (short : Bool)
    (hd : ∀ v, F.degree v ≤ K) (hk : k ≤ K) {r L : ℝ} (_hr : 0 ≤ r) (hl : 0 < L)
    (hgap : F.A * F.pairs ≤ r * L ^ 2) (hS : L + 2 * (K + 1 : ℝ) ≤ F.S) :
    (𝔼 π, tally s k short π) ≤ F.A / L^2 * r^k *
      (if short then (k : ℝ)*K else F.S)^2 := by
  classical
  let d := (k+1)*2
  have hd' : L ≤ F.S - d := by unfold d; push_cast; linarith [show (k : ℝ) ≤ K by exact_mod_cast hk]
  have hdk : d ≤ Fintype.card F.P := by
    unfold S at hd'
    exact_mod_cast (show (d : ℝ) ≤ Fintype.card F.P by linarith)
  have hcard : Fintype.card (Port k) = d := by simp [Port,d]
  have hlower : L^d ≤ ((Fintype.card F.P).descFactorial d : ℝ) := by
    have hle : L ≤ ((Fintype.card F.P - d : ℕ) : ℝ) := by rw [Nat.cast_sub hdk]; exact hd'
    refine (pow_le_pow_left₀ hl.le hle d).trans ?_
    have h₀ : (Fintype.card F.P - d)^d ≤ (Fintype.card F.P).descFactorial d :=
      (Nat.pow_le_pow_left (by omega : Fintype.card F.P - d ≤ Fintype.card F.P + 1 - d) d).trans
        ((Fintype.card F.P).pow_sub_le_descFactorial d)
    exact_mod_cast h₀
  let e : ℝ := if short then (k : ℝ) * K else F.S
  have he : (Fintype.card (Pattern F k short) : ℝ) ≤ F.pairs^k * e^2 := by
    have he := pattern_card F k short hd
    rw [← F.balanced] at he
    exact he
  have ha : (Fintype.card (Arcs F k) : ℝ) = F.A ^ (k+1) := by
    simp only [Arcs, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, A]
    rw [mul_comm]
  let den : ℝ := ((Fintype.card F.P).descFactorial d : ℝ)
  have hden : 0 < den := (pow_pos hl _).trans_le hlower
  have hcount : (𝔼 π, tally s k short π) ≤
      ∑ _a : Arcs F k, ∑ _p : Pattern F k short, (1 : ℝ) / den := by
    unfold tally
    rw [expect_sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [expect_sum_comm]
    refine sum_le_sum fun p _ => ?_
    have h := hit_prob F.balanced (hcard.trans_le hdk) (query s a) (answer p)
    rw [hcard] at h
    exact h
  simp only [sum_const, card_univ, nsmul_eq_mul, ha] at hcount
  have hA := F.A_nonneg
  have hB := F.pairs_nonneg
  calc
    _ ≤ _ := hcount
    _ ≤ F.A^(k+1) * ((F.pairs^k * e^2) * (1/L^d)) := by
      gcongr
    _ = F.A * (F.A * F.pairs)^k * e^2 / L^d := by rw [mul_pow, pow_succ]; ring
    _ ≤ F.A * (r*L^2)^k * e^2 / L^d := by gcongr
    _ = _ := by
      rw [show d = 2*(k+1) by unfold d; omega, pow_mul, pow_succ (L^2), mul_pow]
      change _ = F.A / L^2 * r^k * e^2
      field_simp

-- For a valid frame of degrees at most `K`, use branching ratio `r ∈ [0,1]` at scale `L > 0`
-- with at least `2*(K+1)` positions to spare.
theorem failure_bound (hv : F.Valid) {K : ℕ} (hd : ∀ v, F.degree v ≤ K)
    {r L : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hl : 0 < L)
    (hgap : F.A * F.pairs ≤ r * L ^ 2) (hS : L + 2 * (K + 1 : ℝ) ≤ F.S) :
    F.failure ≤ F.A / L^2 * (r^K * F.S^2 + (K : ℝ)^5) := by
  classical
  obtain ⟨s⟩ := select_two hv
  have h := expect_le_expect (s := univ) (fun π _ => tally_loss s K π)
  rw [expect_add_distrib, expect_sum_comm] at h
  refine h.trans ?_
  have hA := F.A_nonneg
  have hlong := tally_bound s false hd le_rfl hr hl hgap hS
  simp only [Bool.false_eq_true, ↓reduceIte] at hlong
  rw [mul_add, ← mul_assoc]
  apply add_le_add hlong
  have hshort (k : ℕ) (hk : k ∈ range K) :
      (𝔼 π, tally s k true π) ≤ F.A / L^2 * ((K : ℝ) * K)^2 := by
    have hk' := (mem_range.mp hk).le
    have he := tally_bound s true hd hk' hr hl hgap hS
    simp only [↓reduceIte] at he
    refine he.trans ?_
    have hp : r^k ≤ 1 := pow_le_one₀ hr hr'
    calc
      _ ≤ F.A / L^2 * 1 * ((K : ℝ)*K)^2 := by gcongr
      _ = _ := by rw [mul_one]
  refine (sum_le_sum hshort).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Frame
