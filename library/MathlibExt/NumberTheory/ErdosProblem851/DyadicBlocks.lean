/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.ErdosProblem851.FiniteSieve
import MathlibExt.NumberTheory.PrimeCounting.PrimeReciprocalBounds
import Mathlib.Tactic

/-! # Prime blocks between successive double-exponential cutoffs -/

namespace MathlibExt.NumberTheory.Brun

open Finset

/-- **Logarithmically dyadic cutoff.** The cutoff of index $j\ge0$ is $2^{2^j}$. -/
@[expose] public def cutoff (j : ℕ) : ℕ := 2 ^ (2 ^ j)

private theorem two_le_cutoff (j : ℕ) : 2 ≤ cutoff j := Nat.le_self_pow (by positivity) 2

private theorem cutoff_succ (j : ℕ) : cutoff (j + 1) = cutoff j ^ 2 := by
  rw [cutoff, pow_succ, pow_mul, cutoff]

private theorem cutoff_mono : Monotone cutoff :=
  (pow_right_mono₀ (by decide : 1 ≤ 2)).comp (pow_right_mono₀ (by decide : 1 ≤ 2))

/-- **Dyadic prime block above a lower cutoff.** Block $j$ consists of the primes $p>y$
with $2^{2^j}<p\le 2^{2^{j+1}}$. -/
@[expose] public def primesBlock (y j : ℕ) : Finset ℕ :=
  ((Nat.primesLE (cutoff (j + 1))) \ Nat.primesLE (cutoff j)).filter (y < ·)

private theorem mem_block {p y j : ℕ} : p ∈ primesBlock y j ↔
    p.Prime ∧ y < p ∧ cutoff j < p ∧ p ≤ cutoff (j + 1) := by
  simp only [primesBlock, mem_filter, mem_sdiff, Nat.mem_primesLE]
  grind

private theorem blocks_disjoint (y : ℕ) :
    Pairwise (fun i j ↦ Disjoint (primesBlock y i) (primesBlock y j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have hi' := mem_block.mp hi
  have hj' := mem_block.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi'.2.2.2.trans (cutoff_mono h))) hj'.2.2.1
  · exact (not_lt_of_ge (hj'.2.2.2.trans (cutoff_mono h))) hi'.2.2.1

/-- **Prime coverage by dyadic blocks.** For $y\ge2$, the first $J$ blocks above $y$ cover
exactly the primes $p$ with $y<p\le 2^{2^J}$. -/
public theorem biUnion_primesBlock {y : ℕ} (hy : 2 ≤ y) (J : ℕ) :
    (range J).biUnion (primesBlock y) = (Nat.primesLE (cutoff J)).filter (y < ·) := by
  induction J with
  | zero => ext p; simp [cutoff, Nat.mem_primesLE]; omega
  | succ J ih =>
    rw [range_add_one, biUnion_insert, ih]
    ext p
    simp only [mem_union, mem_block, mem_filter, Nat.mem_primesLE]
    have h := cutoff_mono (Nat.le_succ J)
    grind

/-- **Uniform reciprocal budget in a dyadic prime block.** The sum of $2/p$ over a block
$2^{2^j}<p\le 2^{2^{j+1}}$, further restricted by $p>y$, is at most $32$. -/
public theorem sum_two_div_primesBlock_le (y j : ℕ) :
    ∑ p ∈ primesBlock y j, 2 / (p : ℝ) ≤ 32 := by
  let a := cutoff j
  let b := cutoff (j + 1)
  have ha : (1 : ℝ) < a := by exact_mod_cast (two_le_cutoff j)
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from (two_le_cutoff _).trans' (by decide))
  have h := Nat.sum_primesLE_sdiff_inv_le_log_div ha hb
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  have hlog : Real.log (b : ℝ) = 2 * Real.log (a : ℝ) := by
    dsimp [a, b]; rw [cutoff_succ, Nat.cast_pow, Real.log_pow]; norm_num
  rw [hlog] at h
  have hpos := Real.log_pos ha
  have h' : ∑ p ∈ primesBlock y j, (p : ℝ)⁻¹ ≤ 16 := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ by positivity)).trans
      (h.trans_eq (by field_simp; ring))
  simp only [div_eq_mul_inv, ← mul_sum]
  linarith

private theorem support_exponent (J b : ℕ) :
    ∑ i ∈ range J, (b + (J - i)) * 2 ^ i ≤ (b + 2) * 2 ^ J := by
  induction J generalizing b with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have he (i) (hi : i ∈ range J) : b + (J + 1 - i) = b + 1 + (J - i) := by
      have hi' := mem_range.mp hi
      omega
    rw [sum_congr rfl (fun i hi ↦ congrArg (· * 2 ^ i) (he i hi))]
    have h := ih (b + 1)
    rw [pow_succ]
    simp only [Nat.add_sub_cancel_left] at *
    nlinarith

private theorem transfer_error_le (J b : ℕ) :
    (∏ i : Fin J, (cutoff (i.val + 1) : ℝ) ^ (2 * (b + (J - 1 - i.val)) + 2)) ^ 2 ≤
      (cutoff J : ℝ) ^ (8 * (b + 2)) := by
  have he (i : ℕ) (hi : i < J) : 2 ^ (i + 1) * (2 * (b + (J - 1 - i)) + 2) =
      4 * ((b + (J - i)) * 2 ^ i) := by
    have hx : J - i = J - 1 - i + 1 := by omega
    rw [hx, pow_succ]; ring
  have h : ∑ i ∈ range J, 2 ^ (i + 1) * (2 * (b + (J - 1 - i)) + 2) ≤
      4 * ((b + 2) * 2 ^ J) := by
    rw [sum_congr rfl (fun i hi ↦ he i (mem_range.mp hi)), ← mul_sum]
    exact Nat.mul_le_mul_left _ (support_exponent _ _)
  simp only [cutoff, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ (i + 1) * (2 * (b + (J - 1 - i)) + 2)) J]
  apply pow_right_mono₀ (by norm_num)
  nlinarith

private theorem reverse_error_sum (J b : ℕ) :
    (∑ i ∈ range J, (1 / (2 : ℝ) ^ (b + (J - i)))) ≤ 1 / 2 ^ b := by
  induction J generalizing b with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have he (i) (hi : i ∈ range J) : b + (J + 1 - i) = b + 1 + (J - i) := by
      have hi' := mem_range.mp hi
      omega
    rw [sum_congr rfl (fun i hi ↦ congrArg (fun a : ℕ ↦ 1 / (2 : ℝ) ^ a) (he i hi))]
    calc
      _ ≤ 1 / (2 : ℝ) ^ (b + 1) + 1 / 2 ^ (b + (J + 1 - J)) :=
        add_le_add_left (ih (b + 1)) _
      _ = _ := by simp only [Nat.add_sub_cancel_left, pow_succ]; ring

/-- **Sieve error parameter.** With truncation depth increasing by one toward the smaller prime
blocks and starting at $b$ in the largest block, the sum of the relative error bounds for local
densities at most $2/p$ is at most $\exp(288)/2^b$. -/
public theorem sum_block_error_le (y J b : ℕ) (g : ℕ → ℝ)
    (hg : ∀ i < J, ∀ p ∈ primesBlock y i, g p ≤ 2 / p) :
    (∑ i : Fin J, Real.exp (9 * ∑ p ∈ primesBlock y i, g p) /
      2 ^ (2 * (b + (J - 1 - i.val)) + 1)) ≤ Real.exp 288 / 2 ^ b := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Real.exp (9 * ∑ p ∈ primesBlock y i, g p) /
    2 ^ (2 * (b + (J - 1 - i)) + 1)) J]
  calc
    _ ≤ ∑ i ∈ range J, Real.exp 288 * (1 / 2 ^ (b + (J - i))) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hs := (sum_le_sum (hg i hi')).trans (sum_two_div_primesBlock_le y i)
      rw [← div_eq_mul_one_div]
      apply div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      apply pow_right_mono₀ (by norm_num)
      omega
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (reverse_error_sum J b) (Real.exp_pos _).le

/-- **Two-residue sieve between two cutoffs.** Let $2\le y$, $Z=2^{2^J}$, and forbid at most two
residues $A_p$ at each prime $y<p\le Z$. Write $V=\prod_p(1-|A_p|/p)$, $E=Z^{8(b+2)}$ and
$\delta=e^{288}/2^b$. If $\delta\le1$, the number of integers $0\le n<N$ avoiding every
forbidden residue is between $N(1-\delta-2\delta e^\delta)V-(2J+1)E$ and $Ne^\delta V+E$. -/
public theorem dyadic_sieve_bounds (N J b y : ℕ) (hy : 2 ≤ y) (A : (p : ℕ) → Finset (ZMod p))
    (hA : ∀ p ∈ (Nat.primesLE (cutoff J)).filter (y < ·), (A p).card ≤ 2)
    (hsmall : Real.exp 288 / 2 ^ b ≤ 1) :
    let Q := (Nat.primesLE (cutoff J)).filter (y < ·)
    let V := ∏ p ∈ Q, (1 - ((A p).card : ℝ) / p)
    let E := (cutoff J : ℝ) ^ (8 * (b + 2))
    let δ := Real.exp 288 / 2 ^ b
    let S := ((range N).filter fun n : ℕ ↦ ∀ p ∈ Q, (n : ZMod p) ∉ A p).card
    N * (1 - δ - 2 * δ * Real.exp δ) * V - (2 * (J : ℝ) + 1) * E ≤ S ∧
      (S : ℝ) ≤ N * Real.exp δ * V + E := by
  classical
  let B (i : Fin J) := primesBlock y i.val
  let Q := (Nat.primesLE (cutoff J)).filter (y < ·)
  have hcov : univ.biUnion B = Q := by
    dsimp only [Q]
    rw [← biUnion_primesBlock hy J]
    ext p
    simp only [mem_biUnion, mem_univ, true_and, Fin.exists_iff, mem_range, B]
    aesop
  have hQ {i : Fin J} {p : ℕ} (hp : p ∈ B i) : p ∈ Q :=
    hcov ▸ mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  have hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)) :=
    fun _ _ hij ↦ blocks_disjoint y (Fin.val_injective.ne hij)
  let g (p : ℕ) := ((A p).card : ℝ) / p
  have hg {i : Fin J} {p : ℕ} (hm : p ∈ B i) : g p ≤ 2 / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast hA p (hQ hm)) (by positivity)
  let t (i : Fin J) := b + (J - 1 - i.val)
  let z (i : Fin J) := cutoff (i.val + 1)
  have h := finite_sieve_bounds N B t z A hd (fun i ↦ (two_le_cutoff _).trans' (by decide))
    (fun _ _ hp ↦ ⟨(mem_block.mp hp).1, (mem_block.mp hp).2.2.2⟩) _
    (fun i p hp ↦ (hg hp).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by exact_mod_cast (show 3 ≤ p from lt_of_le_of_lt hy (mem_block.mp hp).2.1))))
    (sum_block_error_le y J b g (fun i hi p hp ↦ hg (i := ⟨i, hi⟩) hp)) hsmall
  have hcond (n : ℕ) : (∀ i, ∀ p ∈ B i, (n : ZMod p) ∉ A p) ↔ ∀ p ∈ Q, (n : ZMod p) ∉ A p := by
    rw [← hcov]; simp [mem_biUnion]; grind
  have hprod := prod_biUnion (f := fun p ↦ 1 - g p)
    (show (↑(univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint B from fun _ _ _ _ hij ↦ hd hij)
  rw [hcov] at hprod
  dsimp only at h ⊢
  simp only [hcond, Fintype.card_fin] at h
  change (∏ p ∈ Q, (1 - ((A p).card : ℝ) / p)) = _ at hprod
  rw [← hprod] at h
  have herr := transfer_error_le J b
  exact ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_left herr
      (by positivity : 0 ≤ 2 * (J : ℝ) + 1)) _).trans h.1,
    h.2.trans (add_le_add_right herr _)⟩

end MathlibExt.NumberTheory.Brun
