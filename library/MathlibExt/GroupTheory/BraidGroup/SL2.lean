/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Braid relations in the modular group

Elementary facts on pairs of matrices in `SL(2, ℤ)` that satisfy the braid relation `xyx = yxy`.

## Main definitions

* `IsScalar x`: the matrix `x` is in the centre of `SL(2, ℤ)`, that is, `x` is `1` or `-1`.
* `matV`: the elementary matrix that satisfies the braid relation with Mathlib's `ModularGroup.T`.

## Main statements

* `commute_trans`: commuting is transitive on matrices that are not scalar.
* `isScalar_of_pow`: a matrix `x` of trace at least two in absolute value is scalar if a power
  `x ^ n` with `n ≥ 1` is.
* `braid_pow_not_commute`: if two different matrices `x` and `y` of even trace satisfy the braid
  relation, then `x ^ n` and `y ^ n` do not commute for `n ≥ 1`.
* `braid_unipotent`: if two different matrices satisfy the braid relation and a power `x ^ K` is, up
  to sign, conjugate to `ModularGroup.T ^ M` with `M ≠ 0`, then `|M| = K`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open Matrix MatrixGroups

/- Being in the centre of `SL(2, ℤ)`, that is, plus or minus the identity (see `isScalar_iff`). -/
abbrev IsScalar (x : SL(2, ℤ)) : Prop := x ∈ Subgroup.center SL(2, ℤ)

/-- Matrices in `SL(2, ℤ)` with the same four entries are equal, by
`Matrix.SpecialLinearGroup.ext`. -/
theorem sl_ext {x y : SL(2, ℤ)} (h1 : x 0 0 = y 0 0) (h2 : x 0 1 = y 0 1) (h3 : x 1 0 = y 1 0)
    (h4 : x 1 1 = y 1 1) : x = y := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- The entry `0, 0` of a product, by `Matrix.two_mul_expl`. -/
theorem mul00 (x y : SL(2, ℤ)) : (x * y) 0 0 = x 0 0 * y 0 0 + x 0 1 * y 1 0 :=
  (Matrix.two_mul_expl x.1 y.1).1

/-- The entry `0, 1` of a product, by `Matrix.two_mul_expl`. -/
theorem mul01 (x y : SL(2, ℤ)) : (x * y) 0 1 = x 0 0 * y 0 1 + x 0 1 * y 1 1 :=
  (Matrix.two_mul_expl x.1 y.1).2.1

/-- The entry `1, 0` of a product, by `Matrix.two_mul_expl`. -/
theorem mul10 (x y : SL(2, ℤ)) : (x * y) 1 0 = x 1 0 * y 0 0 + x 1 1 * y 1 0 :=
  (Matrix.two_mul_expl x.1 y.1).2.2.1

/-- The entry `1, 1` of a product, by `Matrix.two_mul_expl`. -/
theorem mul11 (x y : SL(2, ℤ)) : (x * y) 1 1 = x 1 0 * y 0 1 + x 1 1 * y 1 1 :=
  (Matrix.two_mul_expl x.1 y.1).2.2.2

theorem commute_iff (x y : SL(2, ℤ)) : Commute x y ↔
    x 0 1 * y 1 0 = y 0 1 * x 1 0 ∧ (x 0 0 - x 1 1) * y 0 1 = (y 0 0 - y 1 1) * x 0 1 ∧
      (x 0 0 - x 1 1) * y 1 0 = (y 0 0 - y 1 1) * x 1 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun z : SL(2, ℤ) => z 0 0) h.eq
    have h2 := congrArg (fun z : SL(2, ℤ) => z 0 1) h.eq
    have h3 := congrArg (fun z : SL(2, ℤ) => z 1 0) h.eq
    simp only [mul00, mul01, mul10] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine sl_ext ?_ ?_ ?_ ?_ <;> simp only [mul00, mul01, mul10, mul11] <;> linarith

/-- A scalar matrix commutes with every matrix, by `Subgroup.mem_center_iff`. -/
theorem IsScalar.commute {x : SL(2, ℤ)} (h : IsScalar x) (y : SL(2, ℤ)) : Commute x y :=
  (Subgroup.mem_center_iff.1 h y).symm

/-- The entries of the scalar matrices in `SL(2, ℤ)`. This is a corollary of
`Matrix.SpecialLinearGroup.mem_center_iff`. -/
theorem isScalar_iff_entries {x : SL(2, ℤ)} :
    IsScalar x ↔ x 0 1 = 0 ∧ x 1 0 = 0 ∧ x 0 0 = x 1 1 := by
  rw [IsScalar, SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, _, hr⟩
    rw [Matrix.scalar_apply] at hr
    simp [← hr]
  · rintro ⟨h1, h2, h3⟩
    have hd := (Matrix.det_fin_two x.1).symm.trans x.2
    rw [h1, zero_mul, sub_zero, ← h3] at hd
    refine ⟨x 0 0, by rw [Fintype.card_fin, sq, hd], ?_⟩
    rw [Matrix.scalar_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/- Commuting is transitive through elements that are not scalar. -/
theorem commute_trans {x y z : SL(2, ℤ)} (hx : ¬ IsScalar x) (h1 : Commute x y) (h2 : Commute x z) :
    Commute y z := by
  rw [commute_iff] at h1 h2 ⊢
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  by_cases e1 : x 0 1 = 0
  · by_cases e2 : x 1 0 = 0
    · have e3 : x 0 0 - x 1 1 ≠ 0 := fun h => hx (isScalar_iff_entries.2 ⟨e1, e2, by linarith⟩)
      rw [e1, mul_zero, mul_eq_zero, or_iff_right e3] at a2 b2
      rw [e2, mul_zero, mul_eq_zero, or_iff_right e3] at a3 b3
      simp [a2, a3, b2, b3]
    · rw [e1, zero_mul, eq_comm, mul_eq_zero, or_iff_left e2] at a1 b1
      rw [a1, b1]
      refine ⟨by ring, by ring, mul_left_cancel₀ e2 ?_⟩
      linear_combination (z 1 0) * (-a3) + (y 1 0) * b3
  · have h1 : y 0 1 * z 1 0 = z 0 1 * y 1 0 := by
      refine mul_left_cancel₀ e1 ?_
      linear_combination (y 0 1) * b1 - (z 0 1) * a1
    refine ⟨h1, mul_left_cancel₀ e1 ?_, mul_left_cancel₀ e1 ?_⟩
    · linear_combination (y 0 1) * b2 - (z 0 1) * a2
    · linear_combination (-z 1 0) * a2 + (y 1 0) * b2 + (x 0 0 - x 1 1) * h1

theorem isScalar_iff {x : SL(2, ℤ)} : IsScalar x ↔ x = 1 ∨ x = -1 := by
  rw [isScalar_iff_entries]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h := (Matrix.det_fin_two x.1).symm.trans x.2
    rw [h1, h2, h3, mul_zero, sub_zero] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h4 | h4
    · left; exact sl_ext (by rw [h3, h4]; rfl) (by rw [h1]; rfl) (by rw [h2]; rfl) (by rw [h4]; rfl)
    · right
      exact sl_ext (by rw [h3, h4]; simp) (by rw [h1]; simp) (by rw [h2]; simp) (by rw [h4]; simp)
  · rintro (rfl | rfl) <;> simp

/-- A conjugate of a matrix is scalar if and only if the matrix is. This is a corollary of
`Subgroup.Normal.mem_comm_iff`. -/
theorem isScalar_conj_iff {x : SL(2, ℤ)} (g : SL(2, ℤ)) : IsScalar (g * x * g⁻¹) ↔ IsScalar x := by
  rw [IsScalar, Subgroup.instNormalCenter.mem_comm_iff, inv_mul_cancel_left]

/- Powers of a matrix of determinant one as combinations of the matrix and the identity. -/
theorem pow_formula (x : SL(2, ℤ)) (n : ℕ) : ∃ u v : ℤ, (2 ≤ |x.1.trace| → |v| < |u|) ∧
    (x ^ (n + 1)) 0 0 = u * x 0 0 - v ∧ (x ^ (n + 1)) 0 1 = u * x 0 1 ∧
      (x ^ (n + 1)) 1 0 = u * x 1 0 ∧ (x ^ (n + 1)) 1 1 = u * x 1 1 - v := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨u, v, h, h1, h2, h3, h4⟩ := ih
    refine ⟨x.1.trace * u - v, u, fun ht => ?_, ?_, ?_, ?_, ?_⟩
    · have h5 := h ht
      have h6 : |x.1.trace * u| = |x.1.trace| * |u| := abs_mul _ _
      have h7 := abs_sub_abs_le_abs_sub (x.1.trace * u) v
      nlinarith [abs_nonneg u, abs_nonneg v]
    all_goals
      have hd := (Matrix.det_fin_two x.1).symm.trans x.2
      rw [pow_succ]
      simp only [mul00, mul01, mul10, mul11, h1, h2, h3, h4, Matrix.trace_fin_two]
    · linear_combination (-u) * hd
    · ring
    · ring
    · linear_combination (-u) * hd

/- A matrix `x` of absolute trace at least two with a scalar power `x ^ n`, `n ≥ 1`, is scalar. -/
theorem isScalar_of_pow {x : SL(2, ℤ)} (ht : 2 ≤ |x.1.trace|) {n : ℕ} (hn : n ≠ 0)
    (h : IsScalar (x ^ n)) : IsScalar x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨u, v, h0, h1, h2, h3, h4⟩ := pow_formula x n
  have hu : u ≠ 0 := by
    rintro rfl
    have := h0 ht
    simp only [abs_zero] at this
    exact absurd this (not_lt.2 (abs_nonneg v))
  obtain ⟨a, b, c⟩ := isScalar_iff_entries.1 h
  simp only [Nat.succ_eq_add_one] at a b c
  rw [h2, mul_eq_zero, or_iff_right hu] at a
  rw [h3, mul_eq_zero, or_iff_right hu] at b
  rw [h1, h4] at c
  exact isScalar_iff_entries.2 ⟨a, b, mul_left_cancel₀ hu (by linarith)⟩

/-- Conjugate matrices in `SL(2, ℤ)` have the same trace. This is a corollary of
`Matrix.trace_mul_cycle`. -/
theorem trace_conj (g x : SL(2, ℤ)) : (g * x * g⁻¹).1.trace = x.1.trace := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]

theorem braid_conj {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    (a * b) * a * (a * b)⁻¹ = b := by
  rw [mul_inv_eq_iff_eq_mul, h, mul_assoc]

theorem braid_eq_of_commute {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b)
    (hc : Commute a b) : a = b := by
  rw [hc.eq] at h
  exact mul_left_cancel h

/- If two different integral matrices of determinant one and even trace satisfy the braid relation,
then their `n`-th powers do not commute for `n ≥ 1`. -/
theorem braid_pow_not_commute {x y : SL(2, ℤ)} (h : x * y * x = y * x * y) (hne : x ≠ y)
    (he : Even x.1.trace) {n : ℕ} (hn : n ≠ 0) : ¬ Commute (x ^ n) (y ^ n) := by
  intro hc
  have hy := braid_conj h
  have hyn : y ^ n = (x * y) * x ^ n * (x * y)⁻¹ := by
    conv_lhs => rw [← hy]
    rw [conj_pow]
  by_cases hs : IsScalar (x ^ n)
  · have h1 : |x.1.trace| < 2 := by
      by_contra h1
      exact hne (braid_eq_of_commute h ((isScalar_of_pow (not_lt.1 h1) hn hs).commute y))
    have h2 : x.1.trace = 0 := by
      obtain ⟨r, hr⟩ := he
      rw [abs_lt] at h1
      omega
    have h3 : y.1.trace = 0 := by rw [← hy, trace_conj, h2]
    have hx11 : x 1 1 = - x 0 0 := by rw [Matrix.trace_fin_two] at h2; linarith
    have hy11 : y 1 1 = - y 0 0 := by rw [Matrix.trace_fin_two] at h3; linarith
    have dx := (Matrix.det_fin_two x.1).symm.trans x.2
    have dy := (Matrix.det_fin_two y.1).symm.trans y.2
    have e00 := congrArg (fun z : SL(2, ℤ) => z 0 0) h
    have e01 := congrArg (fun z : SL(2, ℤ) => z 0 1) h
    have e10 := congrArg (fun z : SL(2, ℤ) => z 1 0) h
    simp only [mul00, mul01, mul10, mul11] at e00 e01 e10
    rw [hx11] at dx
    rw [hy11] at dy
    rw [hx11, hy11] at e01 e10
    rw [hx11, hy11] at e00
    set T := 2 * (x 0 0 * y 0 0) + x 0 1 * y 1 0 + x 1 0 * y 0 1 with hT
    have f00 : (T - 1) * (x 0 0 - y 0 0) = 0 := by
      rw [hT]; linear_combination e00 + (x 0 0) * dy - (y 0 0) * dx
    have f01 : (T - 1) * (x 0 1 - y 0 1) = 0 := by
      rw [hT]; linear_combination e01 + (x 0 1) * dy - (y 0 1) * dx
    have f10 : (T - 1) * (x 1 0 - y 1 0) = 0 := by
      rw [hT]; linear_combination e10 + (x 1 0) * dy - (y 1 0) * dx
    have hT1 : T = 1 := by
      by_contra hT1
      have hT2 : T - 1 ≠ 0 := sub_ne_zero.2 hT1
      rw [mul_eq_zero, or_iff_right hT2, sub_eq_zero] at f00 f01 f10
      exact hne (sl_ext f00 f01 f10 (by rw [hx11, hy11, f00]))
    have key : (x 0 1 * y 1 0 - x 1 0 * y 0 1) ^ 2 =
        -3 - 2 * (x 0 0 + y 0 0) ^ 2 - 2 * (x 0 0) ^ 2 - 2 * (y 0 0) ^ 2 := by
      have g1 : x 0 1 * x 1 0 = -1 - x 0 0 ^ 2 := by linarith
      have g2 : y 0 1 * y 1 0 = -1 - y 0 0 ^ 2 := by linarith
      have g3 : x 0 1 * y 1 0 + x 1 0 * y 0 1 = 1 - 2 * (x 0 0 * y 0 0) := by linarith
      calc (x 0 1 * y 1 0 - x 1 0 * y 0 1) ^ 2 = (x 0 1 * y 1 0 + x 1 0 * y 0 1) ^ 2 -
            4 * (x 0 1 * x 1 0) * (y 0 1 * y 1 0) := by ring
        _ = _ := by rw [g1, g2, g3]; ring
    nlinarith [sq_nonneg (x 0 1 * y 1 0 - x 1 0 * y 0 1), sq_nonneg (x 0 0 + y 0 0),
      sq_nonneg (x 0 0), sq_nonneg (y 0 0)]
  · have hs' : ¬ IsScalar (y ^ n) := by rw [hyn, isScalar_conj_iff]; exact hs
    have h1 : Commute x (y ^ n) := commute_trans hs (Commute.pow_self x n) hc
    exact hne (braid_eq_of_commute h (commute_trans hs' h1.symm (Commute.pow_self y n)))

/- The image of the second generator of the three-strand braid group; the first generator is sent to
Mathlib's `ModularGroup.T`. -/
def matV : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp⟩

/-- The entries of `ModularGroup.T`, by `ModularGroup.coe_T`. -/
theorem T_entries : ModularGroup.T 0 0 = 1 ∧ ModularGroup.T 0 1 = 1 ∧ ModularGroup.T 1 0 = 0 ∧
    ModularGroup.T 1 1 = 1 := by
  simp [ModularGroup.coe_T]

theorem matV_entries : matV 0 0 = 1 ∧ matV 0 1 = 0 ∧ matV 1 0 = -1 ∧ matV 1 1 = 1 := by
  simp [matV]

theorem mat_braid : ModularGroup.T * matV * ModularGroup.T = matV * ModularGroup.T * matV := by
  obtain ⟨a1, a2, a3, a4⟩ := T_entries
  obtain ⟨b1, b2, b3, b4⟩ := matV_entries
  refine sl_ext ?_ ?_ ?_ ?_ <;>
    simp only [mul00, mul01, mul10, mul11, a1, a2, a3, a4, b1, b2, b3, b4] <;> norm_num

theorem matV_zpow (n : ℤ) : (matV ^ n) 0 0 = 1 ∧ (matV ^ n) 0 1 = 0 ∧ (matV ^ n) 1 0 = -n ∧
    (matV ^ n) 1 1 = 1 := by
  have h : matV = ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹ := by decide
  rw [h, conj_zpow]
  simp [ModularGroup.coe_T_zpow, ModularGroup.S_inv]

/- If two different matrices satisfy the braid relation and a power of the first is, up to sign,
conjugate to a nonzero power of `ModularGroup.T`, then the exponents agree up to sign. -/
theorem braid_unipotent {x y g : SL(2, ℤ)} (h : x * y * x = y * x * y) (hne : x ≠ y) {K : ℕ}
    {M : ℤ} (hM : M ≠ 0) (e : IsScalar (x ^ K * (g * ModularGroup.T ^ M * g⁻¹)⁻¹)) :
    |M| = K := by
  obtain ⟨c, hc⟩ : ∃ c, c = x ^ K * (g * ModularGroup.T ^ M * g⁻¹)⁻¹ := ⟨_, rfl⟩
  rw [← hc] at e
  set x' := g⁻¹ * x * g with hx'
  set y' := g⁻¹ * y * g with hy'
  have h' : x' * y' * x' = y' * x' * y' := by
    calc x' * y' * x' = g⁻¹ * (x * y * x) * g := by rw [hx', hy']; group
      _ = _ := by rw [h, hx', hy']; group
  have hne' : x' ≠ y' := fun h => hne (by simpa [hx', hy'] using h)
  have hpow : x' ^ K = c * ModularGroup.T ^ M := by
    have h1 : x ^ K = c * (g * ModularGroup.T ^ M * g⁻¹) := by rw [hc]; group
    have h2 : x' ^ K = g⁻¹ * x ^ K * g := by
      rw [hx']; simpa using conj_pow (a := g⁻¹) (b := x) (i := K)
    rw [h2, h1, ← mul_assoc, ← (e.commute g⁻¹).eq]
    group
  obtain ⟨u1, u2, u3, u4⟩ : (ModularGroup.T ^ M) 0 0 = 1 ∧ (ModularGroup.T ^ M) 0 1 = M ∧
      (ModularGroup.T ^ M) 1 0 = 0 ∧ (ModularGroup.T ^ M) 1 1 = 1 := by
    simp [ModularGroup.coe_T_zpow]
  have hcomm : Commute x' (ModularGroup.T ^ M) := by
    have h1 : Commute x' (c * ModularGroup.T ^ M) := hpow ▸ Commute.self_pow x' K
    have h2 : ModularGroup.T ^ M = c⁻¹ * (c * ModularGroup.T ^ M) := by group
    rw [h2]
    exact ((e.commute x').symm.inv_right).mul_right h1
  rw [commute_iff, u1, u2, u3, u4] at hcomm
  obtain ⟨c1, c2, _⟩ := hcomm
  have hx10 : x' 1 0 = 0 := by
    have : M * x' 1 0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hM
  have hx11 : x' 1 1 = x' 0 0 := by
    have : (x' 0 0 - x' 1 1) * M = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hM]
  have hdet : x' 0 0 * x' 0 0 = 1 := by
    have := (Matrix.det_fin_two x'.1).symm.trans x'.2
    rw [hx10, hx11] at this
    linarith
  have hty : y' 0 0 + y' 1 1 = 2 * x' 0 0 := by
    have h1 := trace_conj (x' * y') x'
    rw [braid_conj h', Matrix.trace_fin_two, Matrix.trace_fin_two, hx11] at h1
    linarith
  -- the off-diagonal entry of `x'` is a unit
  have hb : |x' 0 1| = 1 := by
    have e10 := congrArg (fun z : SL(2, ℤ) => z 1 0) h'
    simp only [mul10, mul11, hx10, hx11] at e10
    have h1 : y' 1 0 * (1 + y' 1 0 * x' 0 1) = 0 := by
      linear_combination -e10 - (y' 1 0 * x' 0 0) * hty - (y' 1 0) * hdet
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exfalso
      have dy := (Matrix.det_fin_two y'.1).symm.trans y'.2
      rw [h2, mul_zero, sub_zero] at dy
      have h3 : y' 0 0 = y' 1 1 := by
        have : (y' 0 0 - y' 1 1) ^ 2 = 0 := by
          calc (y' 0 0 - y' 1 1) ^ 2 = (y' 0 0 + y' 1 1) ^ 2 - 4 * (y' 0 0 * y' 1 1) := by ring
            _ = 0 := by rw [hty, dy]; linear_combination 4 * hdet
        linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
      refine hne' (braid_eq_of_commute h' ?_)
      rw [commute_iff, hx10, h2, hx11, h3]
      simp
    · have h3 : (-(y' 1 0)) * x' 0 1 = 1 := by linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3 with ⟨_, h4⟩ | ⟨_, h4⟩ <;> rw [h4] <;> rfl
  have hentries : ∀ n : ℕ, |(x' ^ n) 0 0| = 1 ∧ (x' ^ n) 1 0 = 0 ∧ (x' ^ n) 1 1 = (x' ^ n) 0 0 ∧
      |(x' ^ n) 0 1| = n := by
    have ha : x' 0 0 = 1 ∨ x' 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
    have hform : ∀ n : ℕ, (x' ^ n) 1 0 = 0 ∧ (x' ^ n) 1 1 = (x' ^ n) 0 0 ∧
        |(x' ^ n) 0 0| = 1 ∧ (x' ^ n) 0 1 * x' 0 0 = n * x' 0 1 * (x' ^ n) 0 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨i1, i2, i3, i4⟩ := ih
        rw [pow_succ]
        simp only [mul00, mul01, mul10, mul11, i1, i2, hx10, hx11]
        refine ⟨by ring, by ring, ?_, ?_⟩
        · rw [mul_zero, add_zero, abs_mul, i3]
          rcases ha with h | h <;> rw [h] <;> rfl
        · push_cast
          linear_combination (x' 0 0) * i4
    intro n
    obtain ⟨i1, i2, i3, i4⟩ := hform n
    refine ⟨i3, i1, i2, ?_⟩
    have h5 := congrArg abs i4
    rw [abs_mul, abs_mul, abs_mul, i3, hb] at h5
    have h6 : |x' 0 0| = 1 := by rcases ha with h | h <;> rw [h] <;> rfl
    rw [h6] at h5
    simpa using h5
  obtain ⟨_, _, _, k4⟩ := hentries K
  rw [hpow, mul01, u2, u4] at k4
  rcases isScalar_iff.1 e with rfl | rfl
  · simpa using k4
  · simpa using k4

end MathlibExt.GroupTheory.BraidGroup
