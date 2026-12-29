/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Filter.Ultrafilter.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Operators whose range has finite codimension

Let `s` be a continuous linear map between Banach spaces. The range of `s` has finite codimension
if every bounded sequence of the target is, along an ultrafilter, the sum of a constant, of the
image of a bounded sequence and of a sequence that tends to zero.
-/

public section

open Filter Topology

namespace MathlibExt.Analysis.FunctionalAnalysis

variable {𝕜 S B : Type*} [RCLike 𝕜]
  [NormedAddCommGroup S] [NormedSpace 𝕜 S] [CompleteSpace S]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]

omit [CompleteSpace B] in
/-- If every element is, up to half of its norm, the sum of a vector in a fixed finite-dimensional
space and of a value of `s` at a vector of controlled norm, then the range of `s` has finite
codimension. -/
theorem finiteDimensional_quotient_range_of_approx (s : S →L[𝕜] B) (U : Submodule 𝕜 B)
    [FiniteDimensional 𝕜 U] (C : ℝ) (h : ∀ b : B, ∃ (u : B) (x : S), u ∈ U ∧ ‖x‖ ≤ C * ‖b‖ ∧
      ‖b - (u + s x)‖ ≤ 1 / 2 * ‖b‖) :
    FiniteDimensional 𝕜 (B ⧸ LinearMap.range (s : S →ₗ[𝕜] B)) := by
  choose u x hu hx hux using h
  have hmem (b : B) : ∃ X : S, b - s X ∈ U := by
    -- Iterate the approximation; the remainders tend to zero geometrically.
    let g : B → B := fun c ↦ c - (u c + s (x c))
    have hg (n : ℕ) : ‖g^[n] b‖ ≤ (1 / 2) ^ n * ‖b‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        calc ‖g (g^[n] b)‖ ≤ 1 / 2 * ‖g^[n] b‖ := hux _
          _ ≤ 1 / 2 * ((1 / 2) ^ n * ‖b‖) := by gcongr
          _ = 1 / 2 * (1 / 2) ^ n * ‖b‖ := by ring
    have hC₀ (c : B) : 0 ≤ C * ‖c‖ := (norm_nonneg _).trans (hx c)
    have hxs : Summable fun n ↦ x (g^[n] b) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (C * ‖b‖))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _) fun n ↦ ?_
      by_cases hb : g^[n] b = 0
      · have h₁ := hx (g^[n] b)
        rw [hb, norm_zero, mul_zero] at h₁
        rw [hb]
        exact h₁.trans (mul_nonneg (by positivity) (hC₀ b))
      · have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hC₀ (g^[n] b)) (norm_pos_iff.2 hb)
        calc ‖x (g^[n] b)‖ ≤ C * ‖g^[n] b‖ := hx _
          _ ≤ C * ((1 / 2) ^ n * ‖b‖) := by gcongr; exact hg n
          _ = (1 / 2) ^ n * (C * ‖b‖) := by ring
    have hsum (n : ℕ) : ∑ k ∈ Finset.range n, u (g^[k] b) =
        b - g^[n] b - s (∑ k ∈ Finset.range n, x (g^[k] b)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Function.iterate_succ_apply',
          map_add]
        simp only [g]
        abel
    have h₀ : Tendsto (fun n ↦ g^[n] b) atTop (𝓝 0) := by
      refine squeeze_zero_norm hg ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖b‖
    have hlim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, u (g^[k] b)) atTop
        (𝓝 (b - 0 - s (∑' n, x (g^[n] b)))) := by
      simp only [hsum]
      exact (tendsto_const_nhds.sub h₀).sub ((s.continuous.tendsto _).comp hxs.tendsto_sum_tsum_nat)
    refine ⟨∑' n, x (g^[n] b), ?_⟩
    rw [sub_zero] at hlim
    exact U.isClosed_of_finiteDimensional.mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ Submodule.sum_mem _ fun k _ ↦ hu _)
  refine Module.Finite.of_surjective
    ((LinearMap.range (s : S →ₗ[𝕜] B)).mkQ ∘ₗ U.subtype) fun q ↦ ?_
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨X, hX⟩ := hmem b
  refine ⟨⟨b - s X, hX⟩, ?_⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ← sub_eq_zero, ← map_sub,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨-X, by simp⟩

omit [CompleteSpace B] in
/-- Let `s` be a continuous linear map such that every sequence in the unit ball of the target is
the sum of a constant, of the image of a bounded sequence and of the product of a bounded sequence
and of scalars that tend to zero along an ultrafilter. Then the range of `s` has finite
codimension. -/
theorem finiteDimensional_quotient_range_of_sequences (s : S →L[𝕜] B) (φ : Ultrafilter ℕ)
    (hφ : (φ : Filter ℕ) ≤ atTop)
    (h : ∀ b : ℕ → B, (∀ n, ‖b n‖ ≤ 1) → ∃ (b₀ : B) (x : ℕ → S) (a : ℕ → 𝕜) (b' : ℕ → B) (C : ℝ),
      (∀ n, ‖x n‖ ≤ C) ∧ (∀ n, ‖b' n‖ ≤ C) ∧ Tendsto a φ (𝓝 0) ∧
        ∀ n, b n = b₀ + s (x n) + a n • b' n) :
    FiniteDimensional 𝕜 (B ⧸ LinearMap.range (s : S →ₗ[𝕜] B)) := by
  by_contra hcon
  -- Otherwise unit vectors stay away from finite-dimensional spaces, modulo bounded images.
  have hfar (U : Submodule 𝕜 B) [FiniteDimensional 𝕜 U] (C : ℝ) :
      ∃ b : B, ‖b‖ ≤ 1 ∧ ∀ u ∈ U, ∀ x : S, ‖x‖ ≤ C → 1 / 2 < ‖b - (u + s x)‖ := by
    by_contra! h'
    refine hcon (finiteDimensional_quotient_range_of_approx s U C fun b ↦ ?_)
    by_cases hb : b = 0
    · exact ⟨0, 0, U.zero_mem, by simp [hb], by simp [hb]⟩
    have hb' : (‖b‖ : 𝕜) ≠ 0 := by simpa using hb
    have hnorm : ‖(‖b‖ : 𝕜)‖ = ‖b‖ := by rw [RCLike.norm_ofReal, abs_norm]
    obtain ⟨u, hu, x, hx, hux⟩ := h' ((‖b‖ : 𝕜)⁻¹ • b) (by
      rw [norm_smul, norm_inv, hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)])
    refine ⟨(‖b‖ : 𝕜) • u, (‖b‖ : 𝕜) • x, U.smul_mem _ hu, ?_, ?_⟩
    · rw [norm_smul, hnorm, mul_comm]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg b)
    · have h₁ : b - ((‖b‖ : 𝕜) • u + s ((‖b‖ : 𝕜) • x)) =
          (‖b‖ : 𝕜) • ((‖b‖ : 𝕜)⁻¹ • b - (u + s x)) := by
        rw [smul_sub, smul_inv_smul₀ hb', smul_add, map_smul]
      rw [h₁, norm_smul, hnorm, mul_comm]
      exact mul_le_mul_of_nonneg_right hux (norm_nonneg b)
  -- Build a separated sequence.
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists (α := B × ℕ) (fun p ↦ ‖p.1‖ ≤ 1)
    (fun p p' ↦ p.2 < p'.2 ∧ ∀ x : S, ‖x‖ ≤ p'.2 → 1 / 2 < ‖p'.1 - (p.1 + s x)‖) fun t _ ↦ by
      classical
      let k : ℕ := t.sup Prod.snd + 1
      have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ((t.image Prod.fst : Finset B) : Set B)) :=
        FiniteDimensional.span_finset 𝕜 _
      obtain ⟨b, hb, hb'⟩ := hfar (Submodule.span 𝕜 ((t.image Prod.fst : Finset B) : Set B)) k
      refine ⟨(b, k), hb, fun p hp ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp),
        fun x hx ↦ hb' p.1 (Submodule.subset_span ?_) x hx⟩⟩
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)
  have hk (n : ℕ) : n ≤ (f n).2 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf' n (n + 1) n.lt_succ_self).1)
  obtain ⟨b₀, x, a, b', C, hx, hb', ha, hdec⟩ := h (fun n ↦ (f n).1) hf
  have hC : 0 ≤ C := (norm_nonneg _).trans (hx 0)
  have hsmall : ∀ᶠ n in (φ : Filter ℕ), ‖a n‖ * C < 1 / 4 := by
    have h₁ : Tendsto (fun n ↦ ‖a n‖ * C) φ (𝓝 0) := by
      have h₂ := ha.norm.mul_const C
      rwa [norm_zero, zero_mul] at h₂
    exact h₁.eventually_lt_const (by norm_num)
  obtain ⟨m, hm⟩ := hsmall.exists
  have hgt : ∀ᶠ n in (φ : Filter ℕ), m < n := hφ (eventually_gt_atTop m)
  have hge : ∀ᶠ n in (φ : Filter ℕ), ⌈2 * C⌉₊ ≤ n := hφ (eventually_ge_atTop ⌈2 * C⌉₊)
  obtain ⟨n, hn, hmn, hCn⟩ := (hsmall.and (hgt.and hge)).exists
  have h₁ := (hf' m n hmn).2 (x n - x m) (by
    refine (norm_sub_le _ _).trans ((add_le_add (hx n) (hx m)).trans ?_)
    rw [← two_mul]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (hCn.trans (hk n))))
  have h₂ : (f n).1 - ((f m).1 + s (x n - x m)) = a n • b' n - a m • b' m := by
    have h₃ := hdec n
    have h₄ := hdec m
    rw [h₃, h₄, map_sub]
    abel
  have h₅ (k : ℕ) (hk : ‖a k‖ * C < 1 / 4) : ‖a k • b' k‖ < 1 / 4 := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hb' k) (norm_nonneg _)).trans_lt hk
  rw [h₂] at h₁
  have h₆ := norm_sub_le (a n • b' n) (a m • b' m)
  linarith [h₅ n hn, h₅ m hm]

end MathlibExt.Analysis.FunctionalAnalysis
