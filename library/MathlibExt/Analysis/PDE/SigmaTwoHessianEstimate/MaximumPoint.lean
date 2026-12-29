/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.SigmaTwoHessianEstimate.Jacobi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inequalities at the maximum points of two test functions

The first- and second-order conditions at an interior maximum of two test functions built from a
solution of the sigma-2 equation in dimension four, written in an orthonormal basis of
eigenvectors of its Hessian, bound the trace of the Hessian at that point:
`HessianJet.barrier_point` for the interior estimate with a barrier and
`HessianJet.doubling_point` for the doubling estimate.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.SigmaTwo.Internal

namespace HessianJet

variable {l : Fin 4 → ℝ} {T : ℝ} {t : Fin 4 → Fin 4 → Fin 4 → ℝ} {S : Fin 4 → ℝ}

-- Contracting a vector with the third derivatives, weighted by `T - l i`, gives zero.
private lemma sum_contract (h : HessianJet l T t S) (g : Fin 4 → ℝ) :
    ∑ i, (T - l i) * ∑ k, g k * t k i i = 0 := by
  calc ∑ i, (T - l i) * ∑ k, g k * t k i i
      = ∑ i, ∑ k, g k * ((T - l i) * t i i k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h.s12 k i i, h.s23 i k i]
        ring
    _ = ∑ k, g k * ∑ i, (T - l i) * t i i k := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = 0 := by simp [h.lin]

-- The inequality at a maximum point for the interior estimate with a barrier: `v` is the
-- difference of the barrier and the solution, `dv` its gradient, `W` the diagonal of the Hessian
-- of the barrier and `g` the gradient of the solution.
/-- If `HessianJet l T t S`, `0 < v ≤ V`, `Λ > 0`, `α = 1 / Λ ^ 2`, `|g i| ≤ Λ` and `|dv i| ≤ L`,
then `v * T` is bounded in terms of `Λ`, `V` and `L` whenever `hW`, `h1` and `h2` hold. -/
lemma barrier_point (h : HessianJet l T t S) {α Λ L V v : ℝ} (hv : 0 < v) (hvV : v ≤ V)
    (hΛ : 0 < Λ) (hα : α = 1 / Λ ^ 2) (g dv W : Fin 4 → ℝ) (hg : ∀ i, |g i| ≤ Λ)
    (hdv : ∀ i, |dv i| ≤ L) (hW : 0 ≤ ∑ i, (T - l i) * W i)
    (h1 : ∀ i, 6 * (dv i / v) + α * (g i * l i) + (∑ j, t j j i) / T = 0)
    (h2 : ∀ i, 6 * ((W i - l i) / v - (dv i / v) ^ 2) + α * (l i ^ 2 + ∑ k, g k * t k i i)
      + (S i / T - ((∑ j, t j j i) / T) ^ 2) ≤ 0) :
    v * T ≤ 144 * Λ ^ 2 + 1 + 13 * Λ ^ 2 * (12 * V + 18 * L ^ 2) := by
  have hT := h.pos
  have hT1 := h.one_le
  have hL : 0 ≤ L := (abs_nonneg _).trans (hdv 0)
  have hV : 0 < V := hv.trans_le hvV
  have hαpos : 0 < α := by rw [hα]; positivity
  have hαΛ : α * Λ ^ 2 = 1 := by rw [hα]; field_simp
  have hf : ∀ i, 0 ≤ T - l i := fun i => (h.f_pos i).le
  set E := ∑ i, (T - l i) * l i ^ 2 with hE
  set J := ∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2) with hJ
  set G := ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2 with hG
  set D := ∑ i, (T - l i) * (dv i / v) ^ 2 with hD
  -- the weighted sum of the second-order conditions
  have h3 : -(12 / v) - 6 * D + α * E + J ≤ 0 := by
    have h4 : ∑ i, (T - l i) * (6 * ((W i - l i) / v - (dv i / v) ^ 2)
        + α * (l i ^ 2 + ∑ k, g k * t k i i) + (S i / T - ((∑ j, t j j i) / T) ^ 2)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hf i) (h2 i)
    have h5 : ∑ i, (T - l i) * (6 * ((W i - l i) / v - (dv i / v) ^ 2)
        + α * (l i ^ 2 + ∑ k, g k * t k i i) + (S i / T - ((∑ j, t j j i) / T) ^ 2))
        = 6 / v * ∑ i, (T - l i) * W i - 6 / v * ∑ i, (T - l i) * l i - 6 * D + α * E
          + α * ∑ i, (T - l i) * ∑ k, g k * t k i i + J := by
      rw [hD, hE, hJ]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← Finset.mul_sum]
      ring
    rw [h5, h.sum_contract, h.sum_f_l] at h4
    have h6 : 0 ≤ 6 / v * ∑ i, (T - l i) * W i := by positivity
    have h7 : 6 / v * 2 = 12 / v := by ring
    linarith
  by_cases hneg : ∀ k, -T ≤ 4 * l k
  · -- the uniform Jacobi inequality
    have h4 := h.jac_third hneg
    have h5 : 6 * D ≤ 1 / 3 * (α * E) + 1 / 3 * G := by
      rw [hD, hE, hG]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h6 : dv i / v = -(α * (g i * l i) + (∑ j, t j j i) / T) / 6 := by linarith [h1 i]
      rw [h6]
      set B := (∑ j, t j j i) / T
      have h7 : g i ^ 2 ≤ Λ ^ 2 := sq_le_sq' (abs_le.mp (hg i)).1 (abs_le.mp (hg i)).2
      have h8 : α ^ 2 * g i ^ 2 ≤ α := by
        calc α ^ 2 * g i ^ 2 ≤ α ^ 2 * Λ ^ 2 := by gcongr
          _ = α * (α * Λ ^ 2) := by ring
          _ = α := by rw [hαΛ, mul_one]
      have h9 : (α * (g i * l i) + B) ^ 2 ≤ 2 * (α * l i ^ 2) + 2 * B ^ 2 := by
        have h10 : (α * (g i * l i)) ^ 2 ≤ α * l i ^ 2 := by
          calc (α * (g i * l i)) ^ 2 = α ^ 2 * g i ^ 2 * l i ^ 2 := by ring
            _ ≤ α * l i ^ 2 := by gcongr
        nlinarith [sq_nonneg (α * (g i * l i) - B)]
      have h11 := mul_le_mul_of_nonneg_left h9 (hf i)
      nlinarith
    have h6 : 2 / 3 * (α * E) ≤ 12 / v := by linarith
    have h7 := h.sum_f_l_sq
    have h8 : 2 / 3 * (α * (T / 8)) ≤ 12 / v := by
      refine le_trans ?_ h6
      gcongr
    have h9 : v * T ≤ 144 * Λ ^ 2 := by
      rw [le_div_iff₀ hv] at h8
      have h10 : α * (v * T) ≤ 144 := by linarith
      calc v * T = (α * Λ ^ 2) * (v * T) := by rw [hαΛ, one_mul]
        _ = Λ ^ 2 * (α * (v * T)) := by ring
        _ ≤ Λ ^ 2 * 144 := by gcongr
        _ = 144 * Λ ^ 2 := by ring
    have h10 : 0 ≤ 13 * Λ ^ 2 * (12 * V + 18 * L ^ 2) := by positivity
    linarith
  · -- one very negative eigenvalue
    push Not at hneg
    obtain ⟨k, hk⟩ := hneg
    have h4 := h.jac_zero
    have h5 := h.sum_f_l_sq_of_neg hk.le
    have h6 : D ≤ 3 * T * (L / v) ^ 2 := by
      rw [← h.sum_f, Finset.sum_mul, hD]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf i)
      rw [← sq_abs, abs_div, abs_of_pos hv]
      have := hdv i
      gcongr
    have h7 : α * (5 * T ^ 3 / 64) ≤ 12 / v + 18 * T * (L / v) ^ 2 := by
      have : α * (5 * T ^ 3 / 64) ≤ α * E := by gcongr
      linarith
    have h8 : α * (v * T) ^ 2 * 5 ≤ 64 * (12 * V + 18 * L ^ 2) := by
      have h9 : α * (5 * T ^ 3 / 64) * v ^ 2 ≤ (12 / v + 18 * T * (L / v) ^ 2) * v ^ 2 := by
        gcongr
      have h10 : (12 / v + 18 * T * (L / v) ^ 2) * v ^ 2 = 12 * v + 18 * T * L ^ 2 := by
        field_simp
      rw [h10] at h9
      have h11 : 12 * v + 18 * T * L ^ 2 ≤ T * (12 * V + 18 * L ^ 2) := by
        nlinarith
      have h12 : T * (α * (v * T) ^ 2 * 5) ≤ T * (64 * (12 * V + 18 * L ^ 2)) := by nlinarith
      exact le_of_mul_le_mul_left h12 hT
    have h9 : (v * T) ^ 2 ≤ 13 * Λ ^ 2 * (12 * V + 18 * L ^ 2) := by
      have h10 : (v * T) ^ 2 * 5 ≤ Λ ^ 2 * (64 * (12 * V + 18 * L ^ 2)) := by
        calc (v * T) ^ 2 * 5 = (α * Λ ^ 2) * ((v * T) ^ 2 * 5) := by rw [hαΛ, one_mul]
          _ = Λ ^ 2 * (α * (v * T) ^ 2 * 5) := by ring
          _ ≤ _ := by gcongr
      have h11 : 0 ≤ Λ ^ 2 * (12 * V + 18 * L ^ 2) := by positivity
      linarith
    have h10 : 0 ≤ 144 * Λ ^ 2 := by positivity
    nlinarith [sq_nonneg (v * T - 1)]

-- The parameters and the data of the doubling argument at a point: `b` is the logarithm of the
-- trace `T`, `φ` the value of the cut-off function, `g` the gradient and `x` the position.
/-- The inequalities assumed for the parameters and the data at a point in the doubling argument. -/
structure DoublingData (α β Λ ρ φ b T : ℝ) (g x : Fin 4 → ℝ) : Prop where
  hφ : 0 < φ
  hφ4 : φ ≤ 1 / 4
  hΛ : 0 < Λ
  hρ : 0 < ρ
  hρ1 : ρ ≤ 1
  hα : 0 < α
  hβ : 0 < β
  hp1 : α * Λ ≤ β * ρ / 4
  hp2 : 36 * (α * Λ + β) ^ 2 < α * ρ ^ 2
  hb : 6 ≤ b
  hbT : b ≤ T
  hg : ∀ i, |g i| ≤ Λ
  hx : ∑ i, x i ^ 2 ≤ 1 / 4
  hxρ : ρ ^ 2 ≤ ∑ i, x i ^ 2

namespace DoublingData

variable {α β Λ ρ φ b : ℝ} {g x : Fin 4 → ℝ}

private lemma hx1 (p : DoublingData α β Λ ρ φ b T g x) (i : Fin 4) : x i ^ 2 ≤ 1 / 4 :=
  (Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i)).trans p.hx

private lemma hx2 (p : DoublingData α β Λ ρ φ b T g x) (i : Fin 4) : |x i| ≤ 1 / 2 :=
  abs_le_of_sq_le_sq (by linarith [p.hx1 i]) (by norm_num)

private lemma hw (p : DoublingData α β Λ ρ φ b T g x) (i : Fin 4) :
    |α * g i + β * x i| ≤ α * Λ + β := by
  have hα := p.hα
  have hβ := p.hβ
  calc |α * g i + β * x i| ≤ |α * g i| + |β * x i| := abs_add_le _ _
    _ = α * |g i| + β * |x i| := by rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ]
    _ ≤ α * Λ + β * 1 := by
        have := p.hg i
        have := p.hx2 i
        gcongr
        linarith
    _ = α * Λ + β := by ring

private lemma hw2 (p : DoublingData α β Λ ρ φ b T g x) (i : Fin 4) :
    (α * g i + β * x i) ^ 2 ≤ (α * Λ + β) ^ 2 :=
  sq_le_sq' (abs_le.mp (p.hw i)).1 (abs_le.mp (p.hw i)).2

private lemma hφb (p : DoublingData α β Λ ρ φ b T g x) (hT : 0 < T) : φ ^ 2 * b ≤ φ * T := by
  have h1 := p.hφ
  have h2 := p.hφ4
  have h3 := p.hbT
  have : φ ^ 2 ≤ φ := by nlinarith
  calc φ ^ 2 * b ≤ φ ^ 2 * T := by gcongr
    _ ≤ φ * T := by gcongr

-- The case where the position vector has a component along the largest eigenvalue.
private lemma top_dir (p : DoublingData α β Λ ρ φ b T g x) (h : HessianEigenvalues l T)
    {m : Fin 4} (hm1 : T ≤ 4 * l m) (hm2 : (1 : ℝ) / 2 ≤ (T - l m) * l m)
    (hxm : ρ ^ 2 / 4 ≤ x m ^ 2) {c : ℝ} (hc : c = 4 * x m / φ - (α * g m + β * x m) * l m)
    (h6 : b / 6 * ((T - l m) * c ^ 2) ≤ 9 * T / φ ^ 2) :
    φ ^ 2 * b ≤ 200000 / (β * ρ) ^ 2 + 64 / (β * ρ) := by
  have hT := h.pos
  have hφ := p.hφ
  have hα := p.hα
  have hβ := p.hβ
  have hρ := p.hρ
  have hb0 : 0 < b := by linarith [p.hb]
  have hf := (h.f_pos m).le
  have hc2 : 0 < 200000 / (β * ρ) ^ 2 := by positivity
  have hc3 : 0 < 64 / (β * ρ) := by positivity
  by_cases hsm : φ * T ≤ 64 / (β * ρ)
  · linarith [p.hφb hT]
  push Not at hsm
  have h7 : β * ρ * T / 32 ≤ |c| := by
    have h9 : ρ / 2 ≤ |x m| := by
      by_contra hcon
      push Not at hcon
      nlinarith [abs_nonneg (x m), sq_abs (x m)]
    have h10 : β * ρ / 4 ≤ |α * g m + β * x m| := by
      have h11 : |β * x m| - |α * g m| ≤ |α * g m + β * x m| := by
        have := abs_sub_abs_le_abs_sub (β * x m) (-(α * g m))
        rw [abs_neg, sub_neg_eq_add, add_comm (β * x m)] at this
        exact this
      rw [abs_mul, abs_mul, abs_of_pos hα, abs_of_pos hβ] at h11
      have h12 : β * (ρ / 2) ≤ β * |x m| := by gcongr
      have h13 : α * |g m| ≤ α * Λ := by
        have := p.hg m
        gcongr
      linarith [p.hp1]
    have h14 : β * ρ / 4 * (T / 4) ≤ |(α * g m + β * x m) * l m| := by
      rw [abs_mul]
      have : T / 4 ≤ |l m| := le_trans (by linarith) (le_abs_self _)
      gcongr
    have h15 : |4 * x m / φ| ≤ β * ρ * T / 32 := by
      rw [abs_div, abs_of_pos hφ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_le_iff₀ hφ]
      have h16 : 64 < φ * T * (β * ρ) := by rwa [div_lt_iff₀ (by positivity)] at hsm
      have := p.hx2 m
      linarith
    rw [hc]
    have h17 := abs_sub_abs_le_abs_sub ((α * g m + β * x m) * l m) (4 * x m / φ)
    rw [abs_sub_comm] at h17
    linarith
  have h8 : (β * ρ) ^ 2 * T / 2048 ≤ (T - l m) * c ^ 2 := by
    have h9 : (β * ρ * T / 32) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs c]
      gcongr
    have h10 : 1 / 2 ≤ (T - l m) * T := by
      have h11 := (_root_.abs_le.mp (h.abs_le m)).2
      nlinarith
    calc (β * ρ) ^ 2 * T / 2048 = 1 / 2 * ((β * ρ) ^ 2 * T / 1024) := by ring
      _ ≤ (T - l m) * T * ((β * ρ) ^ 2 * T / 1024) := by gcongr
      _ = (T - l m) * (β * ρ * T / 32) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 hf
  have h9 : b / 6 * ((β * ρ) ^ 2 * T / 2048) ≤ 9 * T / φ ^ 2 := le_trans (by gcongr) h6
  have h10 : φ ^ 2 * b ≤ 200000 / (β * ρ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at h9 ⊢
    have h12 : b / 6 * ((β * ρ) ^ 2 * T / 2048) * φ ^ 2
        = T * (φ ^ 2 * b * (β * ρ) ^ 2) / 12288 := by ring
    rw [h12] at h9
    have h11 : T * (φ ^ 2 * b * (β * ρ) ^ 2) ≤ T * 200000 := by linarith
    exact le_of_mul_le_mul_left h11 hT
  linarith

-- The case where the position vector has a component along another direction.
private lemma other_dir (p : DoublingData α β Λ ρ φ b T g x) (h : HessianEigenvalues l T)
    {i : Fin 4} (hfi : T ≤ 4 * (T - l i)) (hxi : ρ ^ 2 / 4 ≤ x i ^ 2) {c : ℝ}
    (hc : c = 4 * x i / φ - (α * g i + β * x i) * l i)
    (h6 : b / 6 * ((T - l i) * c ^ 2) ≤ 9 * T / φ ^ 2)
    (h7 : α * ((T - l i) * l i ^ 2) ≤ 9 * T / φ ^ 2) :
    φ ^ 2 * b ≤ 216 / ρ ^ 2 := by
  have hT := h.pos
  have hφ := p.hφ
  have hα := p.hα
  have hβ := p.hβ
  have hρ := p.hρ
  have hb0 : 0 < b := by linarith [p.hb]
  have hf := (h.f_pos i).le
  have h11 : T / 4 ≤ T - l i := by linarith
  have h9 : ρ / 2 ≤ |x i| := by
    by_contra hcon
    push Not at hcon
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  by_cases hbi : ρ / φ ≤ |c|
  · have h10 : T / 4 * (ρ / φ) ^ 2 ≤ (T - l i) * c ^ 2 := by
      rw [← sq_abs c]
      gcongr
    have h11 : b / 6 * (T / 4 * (ρ / φ) ^ 2) ≤ 9 * T / φ ^ 2 := le_trans (by gcongr) h6
    have h12 : b ≤ 216 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at h11 ⊢
      have h13 : b / 6 * (T / 4 * (ρ / φ) ^ 2) * φ ^ 2 = T * (b * ρ ^ 2) / 24 := by
        field_simp
        ring
      rw [h13] at h11
      have h14 : T * (b * ρ ^ 2) ≤ T * 216 := by linarith
      exact le_of_mul_le_mul_left h14 hT
    have h13 : φ ^ 2 ≤ 1 := by nlinarith [p.hφ4]
    have h14 : φ ^ 2 * b ≤ 1 * b := by gcongr
    linarith
  · push Not at hbi
    exfalso
    have h10 : ρ / φ ≤ |(α * g i + β * x i) * l i| := by
      have h11 := abs_sub_abs_le_abs_sub (4 * x i / φ) ((α * g i + β * x i) * l i)
      rw [← hc] at h11
      have h12 : 2 * (ρ / φ) ≤ |4 * x i / φ| := by
        rw [abs_div, abs_of_pos hφ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hφ.le
      linarith
    have h12 : (ρ / φ) ^ 2 ≤ (α * Λ + β) ^ 2 * l i ^ 2 := by
      calc (ρ / φ) ^ 2 ≤ |(α * g i + β * x i) * l i| ^ 2 := by gcongr
        _ = (α * g i + β * x i) ^ 2 * l i ^ 2 := by rw [sq_abs]; ring
        _ ≤ _ := by
          have := p.hw2 i
          gcongr
    have h13 : α * (T / 4 * l i ^ 2) ≤ 9 * T / φ ^ 2 := le_trans (by gcongr) h7
    have h14 : α * l i ^ 2 * φ ^ 2 ≤ 36 := by
      rw [le_div_iff₀ (by positivity)] at h13
      have h14 : T * (α * l i ^ 2 * φ ^ 2) ≤ T * 36 := by linarith
      exact le_of_mul_le_mul_left h14 hT
    have h15 : ρ ^ 2 ≤ (α * Λ + β) ^ 2 * (l i ^ 2 * φ ^ 2) := by
      rw [div_pow, div_le_iff₀ (by positivity)] at h12
      linarith
    have h16 : α * ρ ^ 2 ≤ (α * Λ + β) ^ 2 * 36 := by
      calc α * ρ ^ 2 ≤ α * ((α * Λ + β) ^ 2 * (l i ^ 2 * φ ^ 2)) := by gcongr
        _ = (α * Λ + β) ^ 2 * (α * l i ^ 2 * φ ^ 2) := by ring
        _ ≤ _ := by gcongr
    linarith [p.hp2]

-- The bound when no eigenvalue is very negative.
private lemma case_pos (p : DoublingData α β Λ ρ φ b T g x) (h : HessianEigenvalues l T)
    {c : Fin 4 → ℝ} (hc : ∀ i, c i = 4 * x i / φ - (α * g i + β * x i) * l i)
    (h6 : α * ∑ i, (T - l i) * l i ^ 2 + b / 6 * ∑ i, (T - l i) * c i ^ 2 ≤ 9 * T / φ ^ 2) :
    φ ^ 2 * b ≤ 200000 / (β * ρ) ^ 2 + 64 / (β * ρ) + 216 / ρ ^ 2 := by
  have hα := p.hα
  have hβ := p.hβ
  have hρ := p.hρ
  have hb0 : 0 < b := by linarith [p.hb]
  have hc2 : 0 < 200000 / (β * ρ) ^ 2 := by positivity
  have hc3 : 0 < 64 / (β * ρ) := by positivity
  have hc4 : 0 < 216 / ρ ^ 2 := by positivity
  have hE0 : 0 ≤ α * ∑ i, (T - l i) * l i ^ 2 :=
    mul_nonneg hα.le (Finset.sum_nonneg fun i _ => mul_nonneg (h.f_pos i).le (sq_nonneg _))
  have hG0 : 0 ≤ b / 6 * ∑ i, (T - l i) * c i ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (h.f_pos i).le (sq_nonneg _))
  have hGi : ∀ i, b / 6 * ((T - l i) * c i ^ 2) ≤ 9 * T / φ ^ 2 := fun i => by
    have h1 : (T - l i) * c i ^ 2 ≤ ∑ i, (T - l i) * c i ^ 2 :=
      Finset.single_le_sum (f := fun i => (T - l i) * c i ^ 2)
        (fun j _ => mul_nonneg (h.f_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
    have h2 : b / 6 * ((T - l i) * c i ^ 2) ≤ b / 6 * ∑ i, (T - l i) * c i ^ 2 := by gcongr
    linarith
  have hEi : ∀ i, α * ((T - l i) * l i ^ 2) ≤ 9 * T / φ ^ 2 := fun i => by
    have h1 : (T - l i) * l i ^ 2 ≤ ∑ i, (T - l i) * l i ^ 2 :=
      Finset.single_le_sum (f := fun i => (T - l i) * l i ^ 2)
        (fun j _ => mul_nonneg (h.f_pos j).le (sq_nonneg _)) (Finset.mem_univ i)
    have h2 : α * ((T - l i) * l i ^ 2) ≤ α * ∑ i, (T - l i) * l i ^ 2 := by gcongr
    linarith
  obtain ⟨m, hm1, hm2, hm3⟩ := h.exists_top
  by_cases hxm : ρ ^ 2 / 4 ≤ x m ^ 2
  · have := p.top_dir h hm1 hm2 hxm (hc m) (hGi m)
    linarith
  · push Not at hxm
    obtain ⟨i, him, hxi⟩ : ∃ i, i ≠ m ∧ ρ ^ 2 / 4 ≤ x i ^ 2 := by
      by_contra hcon
      push Not at hcon
      have h7 : ∑ i, x i ^ 2 < ∑ _i : Fin 4, ρ ^ 2 / 4 := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        by_cases him : i = m
        · rw [him]; exact hxm
        · exact hcon i him
      rw [Fin.sum_const, nsmul_eq_mul] at h7
      push_cast at h7
      linarith [p.hxρ]
    have := p.other_dir h (hm3 i him) hxi (hc i) (hGi i) (hEi i)
    linarith

-- The bound when one eigenvalue is very negative.
private lemma case_neg (p : DoublingData α β Λ ρ φ b T g x) (h : HessianEigenvalues l T)
    (hT1 : 1 ≤ T) {c : Fin 4 → ℝ} {k : Fin 4} (hk : 4 * l k ≤ -T)
    (hc : ∀ i, c i = 4 * x i / φ - (α * g i + β * x i) * l i)
    (h3 : α * ∑ i, (T - l i) * l i ^ 2 ≤ 9 * T / φ ^ 2 + ∑ i, (T - l i) * c i ^ 2) :
    φ ^ 2 * b ≤ 1000 / α := by
  have hT := h.pos
  have hφ := p.hφ
  have hα := p.hα
  have h5 := h.sum_f_l_sq_of_neg hk
  have hf : ∀ i, 0 ≤ T - l i := fun i => (h.f_pos i).le
  have hE0 : 0 ≤ ∑ i, (T - l i) * l i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _)
  have hX1 : ∑ i, (T - l i) * x i ^ 2 ≤ 3 * T / 4 := by
    calc ∑ i, (T - l i) * x i ^ 2 ≤ ∑ i, (T - l i) * (1 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (p.hx1 i) (hf i)
      _ = 3 * T / 4 := by rw [← Finset.sum_mul, h.sum_f]; ring
  have h6 : ∑ i, (T - l i) * c i ^ 2 ≤ 32 / φ ^ 2 * ∑ i, (T - l i) * x i ^ 2
      + 2 * (α * Λ + β) ^ 2 * ∑ i, (T - l i) * l i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h9 : c i ^ 2 ≤ 32 / φ ^ 2 * x i ^ 2 + 2 * (α * Λ + β) ^ 2 * l i ^ 2 := by
      rw [hc i]
      have h10 : (4 * x i / φ - (α * g i + β * x i) * l i) ^ 2 ≤
          2 * (4 * x i / φ) ^ 2 + 2 * ((α * g i + β * x i) * l i) ^ 2 := by
        nlinarith [sq_nonneg (4 * x i / φ + (α * g i + β * x i) * l i)]
      have h11 : 2 * (4 * x i / φ) ^ 2 = 32 / φ ^ 2 * x i ^ 2 := by ring
      have h12 : ((α * g i + β * x i) * l i) ^ 2 ≤ (α * Λ + β) ^ 2 * l i ^ 2 := by
        rw [mul_pow]
        have := p.hw2 i
        gcongr
      linarith
    have h13 := mul_le_mul_of_nonneg_left h9 (hf i)
    linarith
  have h7 : 32 / φ ^ 2 * ∑ i, (T - l i) * x i ^ 2 ≤ 24 * T / φ ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h8 : 2 * (α * Λ + β) ^ 2 * ∑ i, (T - l i) * l i ^ 2
      ≤ α / 2 * ∑ i, (T - l i) * l i ^ 2 := by
    have h9 : ρ ^ 2 ≤ 1 := by nlinarith [p.hρ1, p.hρ]
    have h10 : α * ρ ^ 2 ≤ α * 1 := by gcongr
    have h11 := p.hp2
    gcongr
    linarith
  have h10 : α / 2 * (5 * T ^ 3 / 64) ≤ 33 * T / φ ^ 2 := by
    have h11 : α / 2 * (5 * T ^ 3 / 64) ≤ α / 2 * ∑ i, (T - l i) * l i ^ 2 := by gcongr
    have h12 : 9 * T / φ ^ 2 + 24 * T / φ ^ 2 = 33 * T / φ ^ 2 := by ring
    linarith
  have h11 : φ ^ 2 * T ^ 2 ≤ 1000 / α := by
    rw [le_div_iff₀ (by positivity)] at h10 ⊢
    have h12 : T * (φ ^ 2 * T ^ 2 * α) ≤ T * 1000 := by linarith
    exact le_of_mul_le_mul_left h12 hT
  have h12 : φ ^ 2 * b ≤ φ ^ 2 * T ^ 2 := by
    have := p.hbT
    have : b ≤ T ^ 2 := by nlinarith
    gcongr
  linarith

end DoublingData

private lemma sum_expand (f l x A C D c : Fin 4 → ℝ) (φ α β b : ℝ) :
    ∑ i, f i * (2 * (-(2 / φ) - 4 * x i ^ 2 / φ ^ 2) + α * (l i ^ 2 + A i) + β * (l i + C i)
      + (D i / b - c i ^ 2))
    = -(4 / φ) * ∑ i, f i - 8 / φ ^ 2 * ∑ i, f i * x i ^ 2 + α * ∑ i, f i * l i ^ 2
      + α * ∑ i, f i * A i + β * ∑ i, f i * l i + β * ∑ i, f i * C i
      + 1 / b * ∑ i, f i * D i - ∑ i, f i * c i ^ 2 := by
  simp only [Fin.sum_univ_four]
  ring

-- The weighted sum of the second-order conditions in the doubling argument.
private lemma doubling_sum (h : HessianJet l T t S) {α β φ b : ℝ} (hφ : 0 < φ) (hφ4 : φ ≤ 1 / 4)
    (hβ : 0 < β) (g x : Fin 4 → ℝ) (hx : ∀ i, x i ^ 2 ≤ 1 / 4)
    (h2 : ∀ i, 2 * (-(2 / φ) - 4 * x i ^ 2 / φ ^ 2) + α * (l i ^ 2 + ∑ k, g k * t k i i)
      + β * (l i + ∑ k, x k * t k i i) + ((S i / T - ((∑ j, t j j i) / T) ^ 2) / b
        - ((∑ j, t j j i) / T / b) ^ 2) ≤ 0) :
    α * ∑ i, (T - l i) * l i ^ 2 + (∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2)) / b
      ≤ 9 * T / φ ^ 2 + ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2 := by
  have hT := h.pos
  have hf : ∀ i, 0 ≤ T - l i := fun i => (h.f_pos i).le
  have hX1 : ∑ i, (T - l i) * x i ^ 2 ≤ 3 * T / 4 := by
    calc ∑ i, (T - l i) * x i ^ 2 ≤ ∑ i, (T - l i) * (1 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hf i)
      _ = 3 * T / 4 := by rw [← Finset.sum_mul, h.sum_f]; ring
  have h4 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) =>
    mul_nonpos_of_nonneg_of_nonpos (hf i) (h2 i)
  rw [sum_expand (fun i => T - l i) l x (fun i => ∑ k, g k * t k i i)
    (fun i => ∑ k, x k * t k i i) (fun i => S i / T - ((∑ j, t j j i) / T) ^ 2)
    (fun i => (∑ j, t j j i) / T / b)] at h4
  rw [h.sum_contract, h.sum_contract, h.sum_f_l, h.sum_f] at h4
  have h6 : 4 / φ * (3 * T) ≤ 3 * T / φ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hφ (by positivity)]
    have h7 : 0 < T * φ := mul_pos hT hφ
    calc 4 * (3 * T) * φ ^ 2 = 12 * (T * φ) * φ := by ring
      _ ≤ 12 * (T * φ) * (1 / 4) := by gcongr
      _ = 3 * T * φ := by ring
  have h7 : 8 / φ ^ 2 * ∑ i, (T - l i) * x i ^ 2 ≤ 6 * T / φ ^ 2 := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h8 : 3 * T / φ ^ 2 + 6 * T / φ ^ 2 = 9 * T / φ ^ 2 := by ring
  rw [one_div_mul_eq_div] at h4
  linarith

/-- If `HessianJet l T t S`, `DoublingData α β Λ ρ φ b T g x`, `h1` and `h2` hold, then `φ ^ 2 * b`
is bounded in terms of `α`, `β` and `ρ`. -/
lemma doubling_point (h : HessianJet l T t S) {α β Λ ρ φ b : ℝ} {g x : Fin 4 → ℝ}
    (p : DoublingData α β Λ ρ φ b T g x)
    (h1 : ∀ i, -(4 * x i / φ) + α * (g i * l i) + β * (x i * l i)
      + (∑ j, t j j i) / T / b = 0)
    (h2 : ∀ i, 2 * (-(2 / φ) - 4 * x i ^ 2 / φ ^ 2) + α * (l i ^ 2 + ∑ k, g k * t k i i)
      + β * (l i + ∑ k, x k * t k i i) + ((S i / T - ((∑ j, t j j i) / T) ^ 2) / b
        - ((∑ j, t j j i) / T / b) ^ 2) ≤ 0) :
    φ ^ 2 * b ≤ 1000 / α + 200000 / (β * ρ) ^ 2 + 64 / (β * ρ) + 216 / ρ ^ 2 := by
  have hα := p.hα
  have hβ := p.hβ
  have hρ := p.hρ
  have hb0 : 0 < b := by linarith [p.hb]
  have hc1 : 0 < 1000 / α := by positivity
  have hc2 : 0 < 200000 / (β * ρ) ^ 2 := by positivity
  have hc3 : 0 < 64 / (β * ρ) := by positivity
  have hc4 : 0 < 216 / ρ ^ 2 := by positivity
  have h3 := h.doubling_sum p.hφ p.hφ4 p.hβ g x p.hx1 h2
  have hc : ∀ i, (∑ j, t j j i) / T / b = 4 * x i / φ - (α * g i + β * x i) * l i :=
    fun i => by linarith [h1 i]
  by_cases hneg : ∀ k, -T ≤ 4 * l k
  · have h4 := h.jac_third hneg
    have h5 : ∑ i, (T - l i) * ((∑ j, t j j i) / T) ^ 2
        = b ^ 2 * ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [h5] at h4
    have hG0 : 0 ≤ ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h.f_pos i).le (sq_nonneg _)
    have h7 : b / 3 * ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2
        ≤ (∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2)) / b := by
      rw [le_div_iff₀ hb0]
      linarith
    have h8 : 6 / 6 * ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2
        ≤ b / 6 * ∑ i, (T - l i) * ((∑ j, t j j i) / T / b) ^ 2 := by
      have := p.hb
      gcongr
    have := p.case_pos h.toHessianEigenvalues hc (by linarith)
    linarith
  · push Not at hneg
    obtain ⟨k, hk⟩ := hneg
    have h4 : 0 ≤ (∑ i, (T - l i) * (S i / T - ((∑ j, t j j i) / T) ^ 2)) / b :=
      div_nonneg h.jac_zero hb0.le
    have := p.case_neg h.toHessianEigenvalues h.one_le hk.le hc (by linarith)
    linarith

end HessianJet

end MathlibExt.Analysis.PDE.SigmaTwo.Internal
