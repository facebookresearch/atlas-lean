/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagier

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import MathlibExt.NumberTheory.Height.LogHeightAlgebraMap

/-!
# Positivity of the Zhang--Zagier essential minimum

This file proves `MathlibExt.NumberTheory.Height.zhangZagierEssentialMinimum_pos`: the essential
minimum of the Zhang--Zagier height `h(α) + h(1 - α)` on the algebraic numbers is positive.

The proof is elementary, in the spirit of Zagier's argument. Put
`P(x) = x (1 - x) (1 - x (1 - x))`, whose roots are `0`, `1` and the two primitive sixth roots of
unity. For every complex number `z`,
`2 ‖P(z)‖ ≤ (max ‖z‖ 1 * max ‖1 - z‖ 1) ^ 4`, and for every finite place `v` of a number field,
`v (P(x)) ≤ (max (v x) 1 * max (v (1 - x)) 1) ^ 4`. Multiplying over all places and applying the
product formula to `P(x)` gives `h(α) + h(1 - α) ≥ (log 2) / 4` whenever `P(α) ≠ 0`, so
`(log 2) / 8` is a threshold with finite sublevel set. Roots of unity have Zhang--Zagier height at
most `log 2`, so the set of such thresholds is bounded above, and its supremum is at least
`(log 2) / 8`.

Source: Shouwu Zhang, “Positive line bundles on arithmetic surfaces,” Ann. of Math. (2)
136 (1992), no. 3, 569–587, as credited on p. 486 of Don Zagier,
“Algebraic numbers close to both 0 and 1,” Math. Comp. 61 (1993), no. 203, 485–491, which
cites Theorems 6.3 and 6.5 of the 1992 preprint (their numbers in the published paper are
not checked here); also recorded in teorth/optimizationproblems, `constants/82a.md`, which
cites Zhang's later paper in J. Amer. Math. Soc. 8 (1995).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.Height

open NumberField _root_.Height

private lemma real_ineq {s t g : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : g = (1 - s) * (1 - t) + (s - t) ^ 2) :
    4 * (s * t * g) ≤ (max s 1 * max t 1) ^ 4 := by
  subst hg
  rcases le_total s 1 with hs1 | hs1 <;> rcases le_total t 1 with ht1 | ht1
  · rw [max_eq_right hs1, max_eq_right ht1]
    have h1 : s * (1 - s) * (t * (1 - t)) ≤ 1 / 16 := by
      have a : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have b : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
      have a0 : 0 ≤ s * (1 - s) := mul_nonneg hs (by linarith)
      have b0 : 0 ≤ t * (1 - t) := mul_nonneg ht (by linarith)
      nlinarith [mul_le_mul a b b0 (by norm_num)]
    have h2 : s * t * (s - t) ^ 2 ≤ 4 / 27 := by
      rcases le_total t s with hts | hts
      · have e : 27 * (t * (s - t) ^ 2) ≤ 4 * s ^ 3 := by
          nlinarith [mul_nonneg (sq_nonneg (s - 3 * t)) (by linarith : (0 : ℝ) ≤ 4 * s - 3 * t)]
        have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs hs1
        nlinarith [mul_le_mul_of_nonneg_left e hs]
      · have e : 27 * (s * (t - s) ^ 2) ≤ 4 * t ^ 3 := by
          nlinarith [mul_nonneg (sq_nonneg (t - 3 * s)) (by linarith : (0 : ℝ) ≤ 4 * t - 3 * s)]
        have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
        nlinarith [mul_le_mul_of_nonneg_left e ht]
    nlinarith
  · rw [max_eq_right hs1, max_eq_left ht1]
    have hg : (1 - s) * (1 - t) + (s - t) ^ 2 ≤ (t - s) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : (0 : ℝ) ≤ t - 1)]
    have e : 27 * (s * (t - s) ^ 2) ≤ 4 * t ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (t - 3 * s)) (by linarith : (0 : ℝ) ≤ 4 * t - 3 * s)]
    have hst : 0 ≤ s * t := mul_nonneg hs ht
    have h3 : s * t * ((1 - s) * (1 - t) + (s - t) ^ 2) ≤ t * (s * (t - s) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hg hst]
    nlinarith [mul_le_mul_of_nonneg_left e ht, pow_le_pow_left₀ zero_le_one ht1 4]
  · rw [max_eq_left hs1, max_eq_right ht1]
    have hg : (1 - s) * (1 - t) + (s - t) ^ 2 ≤ (s - t) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ 1 - t)]
    have e : 27 * (t * (s - t) ^ 2) ≤ 4 * s ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (s - 3 * t)) (by linarith : (0 : ℝ) ≤ 4 * s - 3 * t)]
    have hst : 0 ≤ s * t := mul_nonneg hs ht
    have h3 : s * t * ((1 - s) * (1 - t) + (s - t) ^ 2) ≤ s * (t * (s - t) ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hg hst]
    nlinarith [mul_le_mul_of_nonneg_left e hs, pow_le_pow_left₀ zero_le_one hs1 4]
  · rw [max_eq_left hs1, max_eq_left ht1]
    set u := s * t with hu
    have hu1 : 1 ≤ u := by nlinarith
    have hp : s + t ≤ 1 + u := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ t - 1)]
    have hg : (1 - s) * (1 - t) + (s - t) ^ 2 ≤ (u - 1) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u - (s + t))
        (by linarith : (0 : ℝ) ≤ u + (s + t))]
    have hq : 4 * (u - 1) ^ 2 ≤ u ^ 3 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (sq_nonneg (u - 2))]
    have hu0 : 0 ≤ u := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hg hu0, mul_le_mul_of_nonneg_left hq hu0]

private lemma arch_ineq (z : ℂ) :
    2 * ‖z * (1 - z) * (1 - z * (1 - z))‖ ≤ (max ‖z‖ 1 * max ‖1 - z‖ 1) ^ 4 := by
  have hrel : ‖1 - z * (1 - z)‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖1 - z‖ ^ 2) + (‖z‖ ^ 2 - ‖1 - z‖ ^ 2) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  have key := real_ineq (sq_nonneg ‖z‖) (sq_nonneg ‖1 - z‖) hrel
  have hmax : ∀ r : ℝ, 0 ≤ r → max (r ^ 2) 1 = max r 1 ^ 2 := by
    intro r hr
    rcases le_total r 1 with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_one₀ hr h), one_pow]
    · rw [max_eq_left h, max_eq_left (one_le_pow₀ h)]
  rw [hmax _ (norm_nonneg _), hmax _ (norm_nonneg _)] at key
  rw [norm_mul, norm_mul]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  calc (2 * (‖z‖ * ‖1 - z‖ * ‖1 - z * (1 - z)‖)) ^ 2
      = 4 * (‖z‖ ^ 2 * ‖1 - z‖ ^ 2 * ‖1 - z * (1 - z)‖ ^ 2) := by ring
    _ ≤ (max ‖z‖ 1 ^ 2 * max ‖1 - z‖ 1 ^ 2) ^ 4 := key
    _ = ((max ‖z‖ 1 * max ‖1 - z‖ 1) ^ 4) ^ 2 := by ring

private lemma finite_ineq {K : Type*} [Field K] [NumberField K] (v : FinitePlace K) (x : K) :
    v (x * (1 - x) * (1 - x * (1 - x))) ≤ (max (v x) 1 * max (v (1 - x)) 1) ^ 4 := by
  set M := max (v x) 1 * max (v (1 - x)) 1
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  have hy : v (x * (1 - x)) ≤ M := by
    rw [map_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (by positivity) (by positivity)
  have h1y : v (1 - x * (1 - x)) ≤ M := by
    rw [sub_eq_add_neg]
    refine (FinitePlace.add_le v _ _).trans (max_le ?_ ?_)
    · rw [map_one]
      exact hM
    · rw [map_neg_eq_map]
      exact hy
  rw [map_mul]
  calc v (x * (1 - x)) * v (1 - x * (1 - x)) ≤ M * M :=
        mul_le_mul hy h1y (by positivity) (by linarith)
    _ ≤ M * M * (M * M) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hM hM)
    _ = M ^ 4 := by ring

private lemma two_pow_finrank_le {K : Type*} [Field K] [NumberField K] (x : K)
    (hP : x * (1 - x) * (1 - x * (1 - x)) ≠ 0) :
    (2 : ℝ) ^ Module.finrank ℚ K ≤ (mulHeight₁ x * mulHeight₁ (1 - x)) ^ 4 := by
  have hx0 : x ≠ 0 := fun h => hP (by rw [h]; ring)
  have hx1 : 1 - x ≠ 0 := fun h => hP (by rw [h]; ring)
  have hfin : ∀ y : K, y ≠ 0 →
      Function.HasFiniteMulSupport fun v : FinitePlace K => max (v y) 1 := fun y hy =>
    Function.HasFiniteMulSupport.max (FinitePlace.hasFiniteMulSupport hy)
      Function.hasFiniteMulSupport_fun_one
  have hfM : Function.HasFiniteMulSupport
      fun v : FinitePlace K => max (v x) 1 * max (v (1 - x)) 1 :=
    Function.HasFiniteMulSupport.mul (hfin x hx0) (hfin (1 - x) hx1)
  have hpf := prod_abs_eq_one hP
  have hF : (∏ᶠ v : FinitePlace K, max (v x) 1) * (∏ᶠ v : FinitePlace K, max (v (1 - x)) 1) =
      ∏ᶠ v : FinitePlace K, max (v x) 1 * max (v (1 - x)) 1 :=
    (finprod_mul_distrib (hfin x hx0) (hfin (1 - x) hx1)).symm
  have hA : (∏ w : InfinitePlace K, max (w x) 1 ^ w.mult) *
      (∏ w : InfinitePlace K, max (w (1 - x)) 1 ^ w.mult) =
      ∏ w : InfinitePlace K, (max (w x) 1 * max (w (1 - x)) 1) ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    simp only [mul_pow]
  have hA4 : (∏ w : InfinitePlace K, (max (w x) 1 * max (w (1 - x)) 1) ^ w.mult) ^ 4 =
      ∏ w : InfinitePlace K, ((max (w x) 1 * max (w (1 - x)) 1) ^ 4) ^ w.mult := by
    rw [← Finset.prod_pow]
    simp only [← pow_mul, mul_comm]
  have hlhs : (mulHeight₁ x * mulHeight₁ (1 - x)) ^ 4 =
      (∏ w : InfinitePlace K, ((max (w x) 1 * max (w (1 - x)) 1) ^ 4) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, (max (v x) 1 * max (v (1 - x)) 1) ^ 4 := by
    rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq, ← hA4, ← finprod_pow hfM, ← hA,
      ← hF]
    ring
  have hrhs : (2 : ℝ) ^ Module.finrank ℚ K =
      (∏ w : InfinitePlace K, (2 * w (x * (1 - x) * (1 - x * (1 - x)))) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, v (x * (1 - x) * (1 - x * (1 - x))) := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [mul_assoc, hpf, mul_one]
  rw [hlhs, hrhs]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ => by positivity)
    (Finset.prod_nonneg fun _ _ => by positivity)
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simpa only [← InfinitePlace.norm_embedding_eq w, map_mul, map_sub, map_one] using
      arch_ineq (w.embedding x)
  · exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hP) (fun _ => by positivity)
      (Function.HasFiniteMulSupport.pow hfM 4) fun v => finite_ineq v x

private lemma absLogHeight₁_eq_of_mem (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [NumberField L] {z : AlgebraicClosure ℚ} (hz : z ∈ L) :
    absLogHeight₁ z = (Module.finrank ℚ L : ℝ)⁻¹ * logHeight₁ (⟨z, hz⟩ : L) := by
  have hzi : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z}) :=
    IntermediateField.adjoin.finiteDimensional hzi
  have : NumberField (IntermediateField.adjoin ℚ {z}) := {}
  have hle : IntermediateField.adjoin ℚ {z} ≤ L := IntermediateField.adjoin_simple_le_iff.mpr hz
  let _ : Algebra (IntermediateField.adjoin ℚ {z}) L := (IntermediateField.inclusion hle).toAlgebra
  have hlog : logHeight₁ (⟨z, hz⟩ : L) = Module.finrank (IntermediateField.adjoin ℚ {z}) L *
      logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ z) := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← Height.logHeight_algebraMap]
    congr 1
    funext i
    fin_cases i
    · rfl
    · exact (map_one _).symm
  have hd : (0 : ℝ) < Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) := by
    exact_mod_cast Module.finrank_pos
  have hd' : (0 : ℝ) < Module.finrank (IntermediateField.adjoin ℚ {z}) L := by
    exact_mod_cast Module.finrank_pos
  rw [absLogHeight₁, absMulHeight₁, dite_eq_left hzi, Real.log_rpow (mulHeight₁_pos _),
    ← logHeight₁_eq_log_mulHeight₁, hlog,
    ← Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {z}) L, Nat.cast_mul]
  field_simp

private lemma log_two_div_four_le (α : AlgebraicClosure ℚ)
    (hα : α * (1 - α) * (1 - α * (1 - α)) ≠ 0) :
    Real.log 2 / 4 ≤ zhangZagierHeight α := by
  have hαi : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α}) :=
    IntermediateField.adjoin.finiteDimensional hαi
  have : NumberField (IntermediateField.adjoin ℚ {α}) := {}
  have h0 : α ∈ IntermediateField.adjoin ℚ {α} := IntermediateField.mem_adjoin_simple_self ℚ α
  have h1 : 1 - α ∈ IntermediateField.adjoin ℚ {α} := sub_mem (one_mem _) h0
  set x : IntermediateField.adjoin ℚ {α} := ⟨α, h0⟩ with hx
  have hP : x * (1 - x) * (1 - x * (1 - x)) ≠ 0 := by
    intro h
    exact hα (congrArg Subtype.val h)
  have key := Real.log_le_log (by positivity) (two_pow_finrank_le x hP)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (mulHeight₁_ne_zero _) (mulHeight₁_ne_zero _),
    ← logHeight₁_eq_log_mulHeight₁, ← logHeight₁_eq_log_mulHeight₁] at key
  have hd : (0 : ℝ) < Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) := by
    exact_mod_cast Module.finrank_pos
  rw [zhangZagierHeight, absLogHeight₁_eq_of_mem _ h0, absLogHeight₁_eq_of_mem _ h1, ← mul_add,
    le_inv_mul_iff₀ hd]
  have e : (⟨1 - α, h1⟩ : IntermediateField.adjoin ℚ {α}) = 1 - x := rfl
  rw [e]
  push_cast at key
  linarith

private lemma finite_exceptional :
    {α : AlgebraicClosure ℚ | α * (1 - α) * (1 - α * (1 - α)) = 0}.Finite := by
  open Polynomial in
  have hp : (X * (1 - X) * (1 - X * (1 - X)) : (AlgebraicClosure ℚ)[X]) ≠ 0 := by
    intro h
    have h2 := congrArg (eval 2) h
    norm_num at h2
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun α hα => ?_
  simpa using hα

private lemma zhangZagierHeight_le_of_pow_eq_one {ζ : AlgebraicClosure ℚ} {n : ℕ} (hn : n ≠ 0)
    (hζ : ζ ^ n = 1) : zhangZagierHeight ζ ≤ Real.log 2 := by
  have hζi : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  have : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  have h0 : ζ ∈ IntermediateField.adjoin ℚ {ζ} := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have h1 : 1 - ζ ∈ IntermediateField.adjoin ℚ {ζ} := sub_mem (one_mem _) h0
  set x : IntermediateField.adjoin ℚ {ζ} := ⟨ζ, h0⟩ with hx
  have hxn : x ^ n = 1 := Subtype.ext hζ
  have hx0 : logHeight₁ x = 0 := by
    have h := logHeight₁_pow x n
    rw [hxn, logHeight₁_one] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hsub := logHeight₁_sub_le (1 : IntermediateField.adjoin ℚ {ζ}) x
  rw [logHeight₁_one, hx0, totalWeight_eq_finrank] at hsub
  have hd : (0 : ℝ) < Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) := by
    exact_mod_cast Module.finrank_pos
  rw [zhangZagierHeight, absLogHeight₁_eq_of_mem _ h0, absLogHeight₁_eq_of_mem _ h1, ← mul_add,
    inv_mul_le_iff₀ hd]
  have e : (⟨1 - ζ, h1⟩ : IntermediateField.adjoin ℚ {ζ}) = 1 - x := rfl
  rw [e, hx0]
  linarith

private lemma infinite_rootsOfUnity :
    {ζ : AlgebraicClosure ℚ | ∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1}.Infinite := by
  have hprim : ∀ n : ℕ, ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ (n + 1) := fun n => by
    have : NeZero ((n + 1 : ℕ) : AlgebraicClosure ℚ) := ⟨Nat.cast_ne_zero.mpr n.succ_ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _
  choose f hf using hprim
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b hab => ?_)
    fun n => ⟨n + 1, n.succ_ne_zero, (hf n).pow_eq_one⟩
  have h := (hf a).unique (hab ▸ hf b)
  omega

/-- Zhang's 1992 strict positivity result, as credited by Zagier (1993).

Source: Shouwu Zhang, “Positive line bundles on arithmetic surfaces,” Ann. of Math. (2)
136 (1992), no. 3, 569–587, as credited on p. 486 of Don Zagier,
“Algebraic numbers close to both 0 and 1,” Math. Comp. 61 (1993), no. 203, 485–491, which
cites Theorems 6.3 and 6.5 of the 1992 preprint (their numbers in the published paper are
not checked here); also recorded in teorth/optimizationproblems, `constants/82a.md`, which
cites Zhang's later paper in J. Amer. Math. Soc. 8 (1995).
-/
public theorem zhangZagierEssentialMinimum_pos :
    0 < zhangZagierEssentialMinimum := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmem : Real.log 2 / 8 ∈ {H : ℝ | IsZhangZagierFiniteThreshold H} := by
    refine finite_exceptional.subset fun α hα => ?_
    by_contra h
    have h1 := log_two_div_four_le α h
    have h2 : zhangZagierHeight α ≤ Real.log 2 / 8 := hα
    linarith
  have hbdd : BddAbove {H : ℝ | IsZhangZagierFiniteThreshold H} := by
    refine ⟨Real.log 2, fun H hH => ?_⟩
    by_contra h
    refine infinite_rootsOfUnity (Set.Finite.subset hH fun ζ hζ => ?_)
    obtain ⟨n, hn, hζn⟩ := hζ
    have h1 := zhangZagierHeight_le_of_pow_eq_one hn hζn
    change zhangZagierHeight ζ ≤ H
    linarith
  exact (by positivity : (0 : ℝ) < Real.log 2 / 8).trans_le (le_csSup hbdd hmem)

end MathlibExt.NumberTheory.Height
