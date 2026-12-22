/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.Cube
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Rademacher type for normalized biased signs

Let $\xi_1, \dots, \xi_n$ be independent signs with mean $s \in (-1, 1)$ and let
$\delta_j = (\xi_j - s) / \sqrt{1 - s^2}$. If a normed space satisfies the Rademacher type $p$
inequality with constant $K$ (for $p$-th powers), then for $1 \le p \le 2$
$$
\mathbb{E}\Bigl\|\sum_j \delta_j a_j\Bigr\|^p \le 2^{p-1} K \sum_j \|a_j\|^p .
$$
The proof symmetrizes with an independent copy, writes $\xi_j - \xi_j'$ as a Rademacher sign
times $|\xi_j - \xi_j'|$, and bounds $\mathbb{E}|\xi_j - \xi_j'|^p (1 - s^2)^{-p/2}$ by
$2^{p-1}$.
-/

set_option autoImplicit false

public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function Finset

local notation "𝕊" => ({-1, 1} : Set ℤ)

-- A sum over the two signs.
private theorem sum_signs {M : Type*} [AddCommMonoid M] (h : 𝕊 → M) :
    ∑ a : 𝕊, h a = h ⟨-1, by simp⟩ + h ⟨1, by simp⟩ := by
  apply Fintype.sum_eq_add
  · intro e
    have := congrArg Subtype.val e
    simp at this
  · rintro ⟨x, hx⟩ ⟨h1, h2⟩
    rcases hx with rfl | rfl <;> simp_all

-- The one-coordinate weights sum to one.
private theorem sum_weight (s : ℝ) : ∑ a : 𝕊, (1 + s * signReal a) / 2 = 1 := by
  rw [sum_signs, signReal_neg_one, signReal_one]
  ring

theorem biasedWeight_nonneg {n : ℕ} {s : ℝ} (hs : |s| ≤ 1) (ξ : Fin n → ({-1, 1} : Set ℤ)) :
    0 ≤ biasedWeight s ξ := by
  refine prod_nonneg fun j _ ↦ div_nonneg ?_ zero_le_two
  have h1 : |s * signReal (ξ j)| ≤ 1 := by
    rw [abs_mul, abs_signReal, mul_one]
    exact hs
  linarith [neg_abs_le (s * signReal (ξ j))]

theorem sum_biasedWeight {n : ℕ} (s : ℝ) :
    ∑ ξ : Fin n → ({-1, 1} : Set ℤ), biasedWeight s ξ = 1 := by
  simp only [biasedWeight]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : 𝕊) ↦ (1 + s * signReal a) / 2)]
  simp [sum_weight]

-- The marginal law of one coordinate under the biased weights.
private theorem sum_biasedWeight_mul_apply {n : ℕ} (s : ℝ) (j : Fin n) (g : 𝕊 → ℝ) :
    ∑ ξ : Fin n → 𝕊, biasedWeight s ξ * g (ξ j) = ∑ a : 𝕊, (1 + s * signReal a) / 2 * g a := by
  set F : Fin n → 𝕊 → ℝ := fun i a ↦ (1 + s * signReal a) / 2 * (if j = i then g a else 1) with hF
  calc ∑ ξ : Fin n → 𝕊, biasedWeight s ξ * g (ξ j) = ∑ ξ : Fin n → 𝕊, ∏ i, F i (ξ i) := by
        refine sum_congr rfl fun ξ _ ↦ ?_
        simp only [hF, biasedWeight]
        rw [prod_mul_distrib, prod_ite_eq]
        simp
    _ = ∏ i, ∑ a, F i a := (Fintype.prod_sum F).symm
    _ = ∏ i, if j = i then ∑ a : 𝕊, (1 + s * signReal a) / 2 * g a else 1 := by
        refine prod_congr rfl fun i _ ↦ ?_
        by_cases h : j = i
        · simp [hF, h]
        · simp [hF, h, sum_weight]
    _ = ∑ a : 𝕊, (1 + s * signReal a) / 2 * g a := by simp

-- Convexity of `‖·‖ ^ p` for finite convex combinations.
theorem norm_sum_smul_rpow_le {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (V : ι → X) : ‖∑ i, w i • V i‖ ^ p ≤ ∑ i, w i * ‖V i‖ ^ p := by
  refine (Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_)
    (by linarith)).trans
      (Real.rpow_arith_mean_le_arith_mean_rpow _ w _ (fun i _ ↦ hw i) hw1
        (fun i _ ↦ norm_nonneg (V i)) hp)
  simp only [norm_smul, Real.norm_of_nonneg (hw _)]

-- Symmetrization with an independent copy: Jensen's inequality for `t ↦ ‖t‖ ^ p`.
private theorem norm_sum_biasedSign_rpow_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) {s : ℝ} (hs : |s| ≤ 1) (a : Fin n → X)
    (ξ : Fin n → 𝕊) :
    ‖∑ j, biasedSign s ξ j • a j‖ ^ p ≤ ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ' *
      ‖∑ j, ((signReal (ξ j) - signReal (ξ' j)) / Real.sqrt (1 - s ^ 2)) • a j‖ ^ p := by
  set r := Real.sqrt (1 - s ^ 2)
  set v : (Fin n → 𝕊) → X := fun ξ' ↦ ∑ j, ((signReal (ξ j) - signReal (ξ' j)) / r) • a j with hv
  have hrep : ∑ j, biasedSign s ξ j • a j = ∑ ξ', biasedWeight s ξ' • v ξ' := by
    simp only [hv, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_smul, sum_biasedWeight_mul_apply s j (fun b ↦ (signReal (ξ j) - signReal b) / r),
      sum_signs,
      signReal_neg_one, signReal_one, biasedSign]
    congr 1
    ring
  rw [hrep]
  exact norm_sum_smul_rpow_le hp1 _ (biasedWeight_nonneg hs) (sum_biasedWeight s) v

-- Swapping the coordinates `j` of `ξ` and `ξ'` with `ε j = -1` preserves the product weight.
private theorem sum_biasedWeight_mul_biasedWeight_sign {n : ℕ} (s : ℝ) (ε : Fin n → 𝕊)
    (Φ : (Fin n → ℝ) → ℝ) :
    ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊,
        biasedWeight s ξ * biasedWeight s ξ' * Φ (fun j ↦ signReal (ξ j) - signReal (ξ' j)) =
      ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊,
        biasedWeight s ξ * biasedWeight s ξ' *
          Φ (fun j ↦ signReal (ε j) * (signReal (ξ j) - signReal (ξ' j))) := by
  let T : (Fin n → 𝕊) × (Fin n → 𝕊) → (Fin n → 𝕊) × (Fin n → 𝕊) := fun q ↦
    (fun j ↦ if signReal (ε j) = 1 then q.1 j else q.2 j,
      fun j ↦ if signReal (ε j) = 1 then q.2 j else q.1 j)
  have hT : Involutive T := by
    rintro ⟨x, y⟩
    ext j <;> simp only [T] <;> split_ifs <;> rfl
  let G : (Fin n → 𝕊) × (Fin n → 𝕊) → ℝ := fun q ↦
    biasedWeight s q.1 * biasedWeight s q.2 * Φ (fun j ↦ signReal (q.1 j) - signReal (q.2 j))
  have hG : ∀ q, G (T q) =
      biasedWeight s q.1 * biasedWeight s q.2 *
        Φ (fun j ↦ signReal (ε j) * (signReal (q.1 j) - signReal (q.2 j))) := by
    rintro ⟨x, y⟩
    simp only [G, T, biasedWeight]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · congr 1
      funext j
      split_ifs with h
      · rw [h, one_mul]
      · rcases signReal_eq_one_or_neg_one (ε j) with h' | h'
        · exact absurd h' h
        · rw [h']
          ring
  rw [← Fintype.sum_prod_type' (f := fun ξ ξ' ↦ biasedWeight s ξ * biasedWeight s ξ' * Φ _),
    ← Fintype.sum_prod_type'
      (f := fun ξ ξ' ↦ biasedWeight s ξ * biasedWeight s ξ' *
        Φ (fun j ↦ signReal (ε j) * (signReal (ξ j) - signReal (ξ' j))))]
  rw [← Equiv.sum_comp (hT.toPerm T)]
  exact sum_congr rfl fun q _ ↦ hG q

-- The `p`-th moment of a normalized difference of two independent biased signs.
private theorem sum_biasedWeight_mul_biasedWeight_abs_rpow_le {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) {s : ℝ}
    (hs : |s| < 1) (j : Fin n) :
    ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ * biasedWeight s ξ' *
      |(signReal (ξ j) - signReal (ξ' j)) / Real.sqrt (1 - s ^ 2)| ^ p ≤ 2 ^ (p - 1) := by
  set r := Real.sqrt (1 - s ^ 2) with hr_def
  have hs2 : 0 < 1 - s ^ 2 := by
    have := (sq_lt_one_iff_abs_lt_one s).mpr hs
    linarith
  have hr : 0 < r := Real.sqrt_pos.mpr hs2
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  set G : 𝕊 → 𝕊 → ℝ := fun a b ↦ |(signReal a - signReal b) / r| ^ p with hG
  set f : 𝕊 → ℝ := fun a ↦ (1 + s * signReal a) / 2 with hf
  have hpair : ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊,
      biasedWeight s ξ * biasedWeight s ξ' * G (ξ j) (ξ' j) = ∑ a, f a * ∑ b, f b * G a b := by
    calc ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ * biasedWeight s ξ' * G (ξ j) (ξ' j)
        = ∑ ξ : Fin n → 𝕊, biasedWeight s ξ * ∑ b, f b * G (ξ j) b := by
          refine sum_congr rfl fun ξ _ ↦ ?_
          rw [← sum_biasedWeight_mul_apply s j (fun b ↦ G (ξ j) b), mul_sum]
          simp only [mul_assoc]
      _ = ∑ a, f a * ∑ b, f b * G a b := sum_biasedWeight_mul_apply s j (fun a ↦ ∑ b, f b * G a b)
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith)
  have hdiag : ∀ a, G a a = 0 := fun a ↦ by simp [hG, h0]
  have h2 : |(-1 - 1) / r| = 2 / r ∧ |(1 - -1) / r| = 2 / r := by
    constructor <;> rw [abs_div, abs_of_pos hr] <;> norm_num
  have hval : ∑ a, f a * ∑ b, f b * G a b = (1 - s ^ 2) / 2 * (2 ^ p / r ^ p) := by
    rw [sum_signs, sum_signs, sum_signs, hdiag, hdiag]
    simp only [hG, hf, signReal_neg_one, signReal_one, h2.1, h2.2, Real.div_rpow zero_le_two hr.le]
    ring
  have hrp : r ^ (2 : ℝ) ≤ r ^ p := Real.rpow_le_rpow_of_exponent_ge hr hr1 hp2
  have hr2 : r ^ (2 : ℝ) = 1 - s ^ 2 := by
    rw [Real.rpow_two, hr_def, Real.sq_sqrt hs2.le]
  have hrpos : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  rw [hpair, hval, Real.rpow_sub_one two_ne_zero, ← hr2]
  have hle : r ^ (2 : ℝ) / r ^ p ≤ 1 := (div_le_one hrpos).mpr hrp
  have h2p : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg zero_le_two p
  calc r ^ (2 : ℝ) / 2 * (2 ^ p / r ^ p) = r ^ (2 : ℝ) / r ^ p * (2 ^ p / 2) := by ring
    _ ≤ 1 * (2 ^ p / 2) := by gcongr
    _ = 2 ^ p / 2 := one_mul _

-- Rademacher type transfers to normalized biased signs, with the factor `2 ^ (p - 1)`.
theorem sum_biasedWeight_mul_norm_sum_biasedSign_rpow_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    {n : ℕ} {p K : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hK : 0 ≤ K)
    (hR : ∀ x : Fin n → X,
      (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → ({-1, 1} : Set ℤ), ‖∑ j, signReal (ε j) • x j‖ ^ p
        ≤ K * ∑ j, ‖x j‖ ^ p)
    {s : ℝ} (hs : |s| < 1) (a : Fin n → X) :
    ∑ ξ : Fin n → ({-1, 1} : Set ℤ), biasedWeight s ξ * ‖∑ j, biasedSign s ξ j • a j‖ ^ p
      ≤ 2 ^ (p - 1) * K * ∑ j, ‖a j‖ ^ p := by
  set r := Real.sqrt (1 - s ^ 2)
  set Φ : (Fin n → ℝ) → ℝ := fun d ↦ ‖∑ j, (d j / r) • a j‖ ^ p with hΦ
  have hw : ∀ ξ : Fin n → 𝕊, 0 ≤ biasedWeight s ξ := biasedWeight_nonneg hs.le
  have hcard : ((Fintype.card (Fin n → 𝕊) : ℕ) : ℝ) = 2 ^ n := by simp
  have h2n : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc ∑ ξ : Fin n → 𝕊, biasedWeight s ξ * ‖∑ j, biasedSign s ξ j • a j‖ ^ p
      ≤ ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊,
          biasedWeight s ξ * biasedWeight s ξ' * Φ (fun j ↦ signReal (ξ j) - signReal (ξ' j)) := by
        refine sum_le_sum fun ξ _ ↦ ?_
        simp only [hΦ, mul_assoc, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_biasedSign_rpow_le hp1 hs.le a ξ) (hw ξ)
    _ = (2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → 𝕊, ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊,
          biasedWeight s ξ * biasedWeight s ξ' *
            Φ (fun j ↦ signReal (ε j) * (signReal (ξ j) - signReal (ξ' j))) := by
        rw [sum_congr rfl fun (ε : Fin n → 𝕊) (_ : ε ∈ univ) ↦
          (sum_biasedWeight_mul_biasedWeight_sign s ε Φ).symm, sum_const, card_univ,
          nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ h2n, one_mul]
    _ = ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ * biasedWeight s ξ' *
          ((2 ^ n : ℝ)⁻¹ * ∑ ε : Fin n → 𝕊,
            ‖∑ j, signReal (ε j) • (((signReal (ξ j) - signReal (ξ' j)) / r) • a j)‖ ^ p) := by
        simp only [hΦ, mul_sum, smul_smul, mul_div_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun ξ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun ξ' _ ↦ ?_
        refine sum_congr rfl fun ε _ ↦ ?_
        ring
    _ ≤ ∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ * biasedWeight s ξ' *
          (K * ∑ j, ‖((signReal (ξ j) - signReal (ξ' j)) / r) • a j‖ ^ p) := by
        refine sum_le_sum fun ξ _ ↦ sum_le_sum fun ξ' _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hR _) (mul_nonneg (hw ξ) (hw ξ'))
    _ = K * ∑ j, (∑ ξ : Fin n → 𝕊, ∑ ξ' : Fin n → 𝕊, biasedWeight s ξ * biasedWeight s ξ' *
          |(signReal (ξ j) - signReal (ξ' j)) / r| ^ p) * ‖a j‖ ^ p := by
        simp only [norm_smul, Real.norm_eq_abs,
          Real.mul_rpow (abs_nonneg _) (norm_nonneg _), mul_sum, sum_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun ξ _ ↦ ?_
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun ξ' _ ↦ ?_
        refine sum_congr rfl fun j _ ↦ ?_
        ring
    _ ≤ K * ∑ j, 2 ^ (p - 1) * ‖a j‖ ^ p := by
        gcongr with j
        exact sum_biasedWeight_mul_biasedWeight_abs_rpow_le hp1 hp2 hs j
    _ = 2 ^ (p - 1) * K * ∑ j, ‖a j‖ ^ p := by
        rw [← mul_sum]
        ring

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
