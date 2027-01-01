/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.Elementary

import Mathlib.Tactic.Module

/-!
# Paper Moebius bands: Lemma G

Lemma G of R. E. Schwartz, *The optimal paper Moebius band*, Ann. of Math. 201 (2025): if the
images of two rulings $T$ and $B$, with $B$ weakly between $T$ and its glide image, lie on
perpendicular intersecting lines, then the aspect ratio exceeds $\sqrt{3}$.

Let $P$ be the common point of the two lines. If $P$ is not inside the image of $B$, cut the band
along $T$: the endpoint of $B$ farther from $P$ is at distance at least $1$ from the line of $T$,
and Lemma 2.3 applied to the two boundary arcs of the cut band (of lengths $a + s$ and $a - s$)
gives the bound. If $P$ is not inside the image of $T$, the same argument applies with the roles
of $T$ and $B$ exchanged, cutting along $B$ (the glide image of $T$ lies between $B$ and the glide
image of $B$). The bound is strict because the image of the midpoint of a ruling is never the
image of a boundary point. Finally, $P$ cannot be inside both images: injectivity on the
fundamental domain would force $B = T$ or $B = gT$, contradicting perpendicularity.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff
open MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Perpendicular segments meeting outside one of them.** Let `[w, x]` and `[u, v]` be
perpendicular segments with `‖x - w‖² = 1 + s²` and `‖v - u‖ ≥ 1`, and assume
`‖w - u‖ + ‖u - x‖ ≤ a + s` and `‖x - v‖ + ‖v - w‖ ≤ a - s`. If their lines meet at the point
`lineMap w x ρ = lineMap u v τ` with `τ ≤ 0` or `1 ≤ τ`, and `ρ ≠ 1 / 2` when `τ = 0` or
`τ = 1`, then `a > √3`. -/
theorem sqrt_three_lt_of_perp {w x u v : E} {a s ρ τ : ℝ}
    (hL : ‖x - w‖ ^ 2 = 1 + s ^ 2) (hB : 1 ≤ ‖v - u‖)
    (h₁ : ‖w - u‖ + ‖u - x‖ ≤ a + s) (h₂ : ‖x - v‖ + ‖v - w‖ ≤ a - s)
    (hperp : inner ℝ (x - w) (v - u) = 0)
    (hP : AffineMap.lineMap w x ρ = AffineMap.lineMap u v τ)
    (hτ : τ ≤ 0 ∨ 1 ≤ τ) (hstrict : τ = 0 ∨ τ = 1 → ρ ≠ 1 / 2) : √3 < a := by
  have hPu : u - AffineMap.lineMap u v τ = (-τ) • (v - u) := by
    rw [AffineMap.lineMap_apply_module']
    module
  have hPv : v - AffineMap.lineMap u v τ = (1 - τ) • (v - u) := by
    rw [AffineMap.lineMap_apply_module']
    module
  rcases hτ with hτ | hτ
  · -- `τ ≤ 0`: the far endpoint is `v`; run the argument on the reversed segment `[x, w]`.
    have hP' : AffineMap.lineMap x w (1 - ρ) = AffineMap.lineMap u v τ := by
      rw [AffineMap.lineMap_apply_one_sub, hP]
    refine sqrt_three_lt_of_far (w := x) (x := w) (u := v) (s := -s) (ρ := 1 - ρ)
      (by rw [norm_sub_rev, hL]; ring) (by linarith) ?_ ?_ ?_ ?_
    · calc ‖w - x‖ ≤ ‖w - u‖ + ‖u - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ a - -s := by linarith
    · rw [hP', hPv, real_inner_smul_left, ← neg_sub x w, inner_neg_right, real_inner_comm, hperp,
        neg_zero, mul_zero]
    · rw [hP', hPv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      nlinarith
    · by_cases hρ : ρ = 1 / 2
      · left
        have hτ0 : τ ≠ 0 := fun h => hstrict (Or.inl h) hρ
        rw [hP', hPv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        have : 1 < 1 - τ := by
          rcases hτ.lt_or_eq with h | h
          · linarith
          · exact absurd h hτ0
        nlinarith
      · right
        intro h
        exact hρ (by linarith)
  · -- `1 ≤ τ`: the far endpoint is `u`.
    refine sqrt_three_lt_of_far (s := s) (ρ := ρ) hL h₁ ?_ ?_ ?_ ?_
    · calc ‖x - w‖ ≤ ‖x - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ a - s := h₂
    · rw [hP, hPu, real_inner_smul_left, real_inner_comm, hperp, mul_zero]
    · rw [hP, hPu, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      nlinarith
    · by_cases hρ : ρ = 1 / 2
      · left
        have hτ1 : τ ≠ 1 := fun h => hstrict (Or.inr h) hρ
        rw [hP, hPu, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
        have : 1 < τ := lt_of_le_of_ne hτ (Ne.symm hτ1)
        nlinarith
      · exact Or.inr hρ

end Euclidean

private lemma aux_pos {a s ρ : ℝ} (ha : 0 < a) (h₁ : -a ≤ s) (h₂ : s ≤ a) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) :
    0 < (1 - ρ) * (a - s) + ρ * (a + s) := by
  rcases le_total 0 s with hs | hs
  · nlinarith [mul_nonneg (sub_nonneg.2 hρ₁.le) (sub_nonneg.2 h₂), mul_pos hρ₀ ha,
      mul_nonneg hρ₀.le hs]
  · nlinarith [mul_nonneg hρ₀.le (by linarith : 0 ≤ a + s), mul_pos (sub_pos.2 hρ₁) ha,
      mul_nonneg (sub_pos.2 hρ₁).le (neg_nonneg.2 hs)]

/-- Arithmetic of the case where the common point of the two bends is interior to both: a point
of `B` that is a glide translate of a point of `T` forces `B = T` or `B = gT`. -/
private lemma interior_eq {a y₀ y₁ z₀ z₁ ρ τ : ℝ} {m : ℤ} (ha : 0 < a) (hz₀ : y₀ ≤ z₀)
    (hz₀' : z₀ ≤ y₁ + a) (hz₁ : y₁ ≤ z₁) (hz₁' : z₁ ≤ y₀ + a) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (h : (τ = ρ ∧ z₀ + τ * (z₁ - z₀) = y₀ + ρ * (y₁ - y₀) + m * (2 * a)) ∨
      (τ = 1 - ρ ∧ z₀ + τ * (z₁ - z₀) = y₀ + ρ * (y₁ - y₀) + m * (2 * a) + a)) :
    (z₀ = y₀ ∧ z₁ = y₁) ∨ (z₀ = y₁ + a ∧ z₁ = y₀ + a) := by
  have hpos := aux_pos ha (s := y₁ - y₀) (by linarith) (by linarith) hτ₀ hτ₁
  rcases h with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩
  · have e₁ : 0 ≤ (1 - τ) * (z₀ - y₀) := mul_nonneg (by linarith) (by linarith)
    have e₂ : 0 ≤ τ * (z₁ - y₁) := mul_nonneg hτ₀.le (by linarith)
    have e₃ : 0 ≤ (1 - τ) * (y₁ + a - z₀) := mul_nonneg (by linarith) (by linarith)
    have e₄ : 0 ≤ τ * (y₀ + a - z₁) := mul_nonneg hτ₀.le (by linarith)
    have hD : (m : ℝ) * (2 * a) = (1 - τ) * (z₀ - y₀) + τ * (z₁ - y₁) := by linarith
    have hm : m = 0 := by
      have h₀ : (0 : ℝ) ≤ m := by
        by_contra hneg
        rw [not_le] at hneg
        nlinarith
      have h₁ : (m : ℝ) < 1 := by
        by_contra hge
        rw [not_lt] at hge
        nlinarith
      have : (0 : ℤ) ≤ m := by exact_mod_cast h₀
      have : m < (1 : ℤ) := by exact_mod_cast h₁
      omega
    subst hm
    push_cast at hD
    left
    constructor
    · rcases mul_eq_zero.1 (show (1 - τ) * (z₀ - y₀) = 0 by linarith) with h | h <;> linarith
    · rcases mul_eq_zero.1 (show τ * (z₁ - y₁) = 0 by linarith) with h | h <;> linarith
  · have e₁ : (1 - (1 - ρ)) * (z₀ - y₁ - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have e₂ : (1 - ρ) * (z₁ - y₀ - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have e₃ : 0 ≤ (1 - (1 - ρ)) * (z₀ - y₀) := mul_nonneg (by linarith) (by linarith)
    have e₄ : 0 ≤ (1 - ρ) * (z₁ - y₁) := mul_nonneg (by linarith) (by linarith)
    have hD : (m : ℝ) * (2 * a) = (1 - (1 - ρ)) * (z₀ - y₁ - a) + (1 - ρ) * (z₁ - y₀ - a) := by
      linarith
    have hm : m = 0 := by
      have h₀ : (m : ℝ) ≤ 0 := by
        by_contra hpos'
        rw [not_le] at hpos'
        nlinarith
      have h₁ : (-1 : ℝ) < m := by
        by_contra hle
        rw [not_lt] at hle
        nlinarith
      have : m ≤ (0 : ℤ) := by exact_mod_cast h₀
      have : (-1 : ℤ) < m := by exact_mod_cast h₁
      omega
    subst hm
    push_cast at hD
    right
    constructor
    · rcases mul_eq_zero.1 (show (1 - (1 - ρ)) * (z₀ - y₁ - a) = 0 by linarith) with h | h <;>
        linarith
    · rcases mul_eq_zero.1 (show (1 - ρ) * (z₁ - y₀ - a) = 0 by linarith) with h | h <;> linarith

/-- **Lemma G** (Schwartz). Let $f$ be a Moebius embedding of aspect ratio $a > 0$. Let `T` be
the ruling from `(0, y₀)` to `(1, y₁)` and `B` the ruling from `(0, z₀)` to `(1, z₁)`, with
$y_0 \le z_0 \le y_1 + a$ and $y_1 \le z_1 \le y_0 + a$ (so `B` lies weakly between `T` and its
glide image). If the image segments of `T` and `B` are perpendicular and their lines meet, then
the aspect ratio satisfies `a > √3`. -/
theorem lemmaG {a : ℝ} {f : ℝ² → ℝ³} (ha : 0 < a) (hf : IsMoebiusEmbedding a f) {y₀ y₁ z₀ z₁ : ℝ}
    (hT : IsRuling f y₀ y₁) (hB : IsRuling f z₀ z₁)
    (hz₀ : y₀ ≤ z₀) (hz₀' : z₀ ≤ y₁ + a) (hz₁ : y₁ ≤ z₁) (hz₁' : z₁ ≤ y₀ + a)
    (hperp : inner ℝ (f !₂[1, y₁] - f !₂[0, y₀]) (f !₂[1, z₁] - f !₂[0, z₀]) = 0)
    (hmeet : ∃ P, P ∈ line[ℝ, f !₂[0, y₀], f !₂[1, y₁]] ∧
      P ∈ line[ℝ, f !₂[0, z₀], f !₂[1, z₁]]) :
    √3 < a := by
  have hI₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hI : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- The glide identifies the two ends of the quadrilateral between `T` and its glide image.
  have hx' : f !₂[0, y₁ + a] = f !₂[1, y₁] := by
    have := hf.periodic _ (vec_mem_unitStrip y₁ hI₁)
    rwa [period_vec, sub_self] at this
  have hw' : f !₂[1, y₀ + a] = f !₂[0, y₀] := by
    have := hf.periodic _ (vec_mem_unitStrip y₀ hI₀)
    rwa [period_vec, sub_zero] at this
  -- Lengths of the four boundary arcs (the map is `1`-Lipschitz).
  have b₁ : ‖f !₂[0, y₀] - f !₂[0, z₀]‖ ≤ z₀ - y₀ :=
    (hf.norm_sub_vert hI₀ _ _).trans (le_of_eq (by rw [abs_of_nonpos (by linarith)]; ring))
  have b₂ : ‖f !₂[0, z₀] - f !₂[1, y₁]‖ ≤ y₁ + a - z₀ := by
    rw [← hx']
    exact (hf.norm_sub_vert hI₀ _ _).trans (le_of_eq (by rw [abs_of_nonpos (by linarith)]; ring))
  have b₃ : ‖f !₂[1, y₁] - f !₂[1, z₁]‖ ≤ z₁ - y₁ :=
    (hf.norm_sub_vert hI₁ _ _).trans (le_of_eq (by rw [abs_of_nonpos (by linarith)]; ring))
  have b₄ : ‖f !₂[1, z₁] - f !₂[0, y₀]‖ ≤ y₀ + a - z₁ := by
    rw [← hw']
    exact (hf.norm_sub_vert hI₁ _ _).trans (le_of_eq (by rw [abs_of_nonpos (by linarith)]; ring))
  -- Lengths of the two bends.
  have hLT := hf.norm_ruling_sq hT
  have hLB := hf.norm_ruling_sq hB
  have hB₁ : 1 ≤ ‖f !₂[1, z₁] - f !₂[0, z₀]‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by rw [hLB, one_pow]; nlinarith [sq_nonneg (z₁ - z₀)])
  have hT₁ : 1 ≤ ‖f !₂[0, y₀] - f !₂[1, y₁]‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by rw [norm_sub_rev, hLT, one_pow]; nlinarith [sq_nonneg (y₁ - y₀)])
  obtain ⟨P, hPT, hPB⟩ := hmeet
  obtain ⟨ρ, hρ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hPT
  obtain ⟨τ, hτ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hPB
  have hPP := hρ.trans hτ.symm
  have hmidT : f !₂[1 / 2, y₀ + 1 / 2 * (y₁ - y₀)] =
      AffineMap.lineMap (f !₂[0, y₀]) (f !₂[1, y₁]) (1 / 2 : ℝ) := by
    rw [← lineMap_vec]
    exact hT _ hI
  have hmidB : f !₂[1 / 2, z₀ + 1 / 2 * (z₁ - z₀)] =
      AffineMap.lineMap (f !₂[0, z₀]) (f !₂[1, z₁]) (1 / 2 : ℝ) := by
    rw [← lineMap_vec]
    exact hB _ hI
  by_cases hτ₀₁ : τ ≤ 0 ∨ 1 ≤ τ
  · -- Cut along `T`: the point `P` is not inside the image of `B`.
    refine sqrt_three_lt_of_perp hLT hB₁ (by linarith) (by linarith) hperp hPP hτ₀₁ ?_
    rintro (rfl | rfl) rfl
    · rw [AffineMap.lineMap_apply_zero, ← hmidT] at hPP
      rcases hf.coord_zero_of_apply_eq ha (vec_mem_unitStrip _ hI)
        (vec_mem_unitStrip _ hI₀) hPP with h | h <;> norm_num at h
    · rw [AffineMap.lineMap_apply_one, ← hmidT] at hPP
      rcases hf.coord_zero_of_apply_eq ha (vec_mem_unitStrip _ hI)
        (vec_mem_unitStrip _ hI₁) hPP with h | h <;> norm_num at h
  by_cases hρ₀₁ : ρ ≤ 0 ∨ 1 ≤ ρ
  · -- Cut along `B`: the point `P` is not inside the image of `T`, and the glide image of `T`
    -- lies weakly between `B` and the glide image of `B`.
    refine sqrt_three_lt_of_perp (w := f !₂[0, z₀]) (x := f !₂[1, z₁]) (u := f !₂[1, y₁])
      (v := f !₂[0, y₀]) (s := z₁ - z₀) (ρ := τ) (τ := 1 - ρ) hLB hT₁ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_
    · rw [← neg_sub (f !₂[1, y₁]), inner_neg_right, real_inner_comm, hperp, neg_zero]
    · rw [AffineMap.lineMap_apply_one_sub, hPP]
    · rcases hρ₀₁ with h | h
      · right
        linarith
      · left
        linarith
    · rintro (h | h) rfl
      · rw [show ρ = 1 by linarith, AffineMap.lineMap_apply_one, ← hmidB] at hPP
        rcases hf.coord_zero_of_apply_eq ha (vec_mem_unitStrip _ hI₁)
          (vec_mem_unitStrip _ hI) hPP with h | h <;> norm_num at h
      · rw [show ρ = 0 by linarith, AffineMap.lineMap_apply_zero, ← hmidB] at hPP
        rcases hf.coord_zero_of_apply_eq ha (vec_mem_unitStrip _ hI₀)
          (vec_mem_unitStrip _ hI) hPP with h | h <;> norm_num at h
  -- Both parameters are interior: `P` is inside both bends, so injectivity on the fundamental
  -- domain forces `B = T` or `B = gT`, contradicting perpendicularity.
  push Not at hτ₀₁ hρ₀₁
  obtain ⟨hτ₀, hτ₁⟩ := hτ₀₁
  obtain ⟨hρ₀, hρ₁⟩ := hρ₀₁
  have hp := hT ρ ⟨hρ₀.le, hρ₁.le⟩
  have hq := hB τ ⟨hτ₀.le, hτ₁.le⟩
  rw [lineMap_vec] at hp hq
  have hfeq : f !₂[ρ, y₀ + ρ * (y₁ - y₀)] = f !₂[τ, z₀ + τ * (z₁ - z₀)] := by
    rw [hp, hq, hPP]
  obtain ⟨m, hm⟩ := hf.exists_int_of_apply_eq ha (vec_mem_unitStrip _ ⟨hρ₀.le, hρ₁.le⟩)
    (vec_mem_unitStrip _ ⟨hτ₀.le, hτ₁.le⟩) hfeq
  have hm' : (τ = ρ ∧ z₀ + τ * (z₁ - z₀) = y₀ + ρ * (y₁ - y₀) + m * (2 * a)) ∨
      (τ = 1 - ρ ∧ z₀ + τ * (z₁ - z₀) = y₀ + ρ * (y₁ - y₀) + m * (2 * a) + a) := by
    simpa using hm
  have hxw : 0 < ‖f !₂[1, y₁] - f !₂[0, y₀]‖ ^ 2 := by
    rw [hLT]
    positivity
  rcases interior_eq ha hz₀ hz₀' hz₁ hz₁' hρ₀ hρ₁ hτ₀ hτ₁ hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [real_inner_self_eq_norm_sq] at hperp
    linarith
  · rw [hx', hw', ← neg_sub (f !₂[1, y₁]), inner_neg_right, real_inner_self_eq_norm_sq] at hperp
    linarith

end MathlibExt.Geometry.OptimalMoebius
