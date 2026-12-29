/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.EsseenBernoulliAsymptoticLowerBound
import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.ErrorLeft
import MathlibExt.Probability.SchulzBernoulliOptimum.Internal.ErrorRight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The optimal Berry–Esseen constant for two-point laws

For a standardized law concentrated on two points and any positive integer `n`, the Kolmogorov
distance between the law of the normalized sum of `n` independent copies and the standard normal law
is at most `(√10 + 3) / (6 √(2π)) * β₃ / √n`, where `β₃` is the third absolute moment. No smaller
constant works for all two-point laws and all positive `n`.

## Main results

* `BerryEsseenWanted.schulz2016BernoulliOptimum_holds`: the infimum of the admissible Berry–Esseen
  coefficients for two-point laws is Esseen's constant `(√10 + 3) / (6 √(2π))`.
-/

open Real Set ProbabilityTheory MeasureTheory
open BerryEsseenModel BerryEsseenConstant BerryEsseenWanted.SchulzBernoulliOptimum.Internal

@[expose] public section

namespace BerryEsseenWanted

/-! ### The error right of `k / n`, for `1/3 ≤ k / n ≤ 1/2`

As in the internal modules, `err n k p ≤ cE * (1 - 2 * (p * (1 - p)))` is called the target. The
window consists of the points `p = k / n + θ / n` with `0 ≤ θ ≤ 3/4`. -/

/-! The lemmas `cert_*` establish polynomial nonnegativity under their stated parameter bounds. -/

private lemma cert_mid_zero_a {d t : ℝ} (h₀ : 0 ≤ 1 + 1 / 3 * d - 2 * t)
    (h₁ : 0 ≤ -(10 / 3 * d) + 2 * t) (h₂ : 0 ≤ 3 * d) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + 1 / 3 * d - 2 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(10 / 3 * d) + 2 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 3 * d := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 1 / 8 * x ^ 5 + y * (1 / 3 * x ^ 4 + y * (1 / 3 * x ^ 3 + y * (1 / 4 * x ^ 2 + y *
        (5 / 24 * x + y * (1 / 12))))) + z * (77 / 216 * x ^ 4 + y * (35 / 54 * x ^ 3 + y *
        (23 / 36 * x ^ 2 + y * (41 / 54 * x + y * (89 / 216)))) + z * (47 / 162 * x ^ 3 + y *
        (1 / 2 * x ^ 2 + y * (55 / 54 * x + y * (259 / 324))) + z * (17 / 162 * x ^ 2 + y *
        (16 / 27 * x + y * (61 / 81)) + z * (92 / 729 * x + y * (247 / 729) + z *
        (1118 / 19683))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_zero_b_1 {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d - 9 / 5 * t)
    (h₁ : 0 ≤ 3 * d - 9 / 5 * t) (h₂ : 0 ≤ 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 1 / 8 * x ^ 5 + y * (49 / 72 * x ^ 4 + y * (79 / 54 * x ^ 3 + y * (751 / 486 * x ^ 2 +
        y * (194 / 243 * x + y * (352 / 2187))))) + z * (53 / 108 * x ^ 4 + y * (25 / 12 * x ^ 3 +
        y * (59 / 18 * x ^ 2 + y * (1097 / 486 * x + y * (1253 / 2187)))) + z * (961 / 1296 *
        x ^ 3 + y * (8887 / 3888 * x ^ 2 + y * (13561 / 5832 * x + y * (13627 / 17496))) + z *
        (707 / 1296 * x ^ 2 + y * (12521 / 11664 * x + y * (40933 / 78732)) + z * (18997 / 93312 *
        x + y * (469031 / 2519424) + z * (20855 / 629856))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_zero_b_2 {d t : ℝ} (h₀ : 0 ≤ 2 - 6 * d) (h₁ : 0 ≤ 1 - 18 / 5 * t)
    (h₂ : 0 ≤ -2 + 6 * d + 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 6 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 6 * d + 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 20855 / 629856 * x ^ 5 + y * (469031 / 2519424 * x ^ 4 + y * (40933 / 78732 * x ^ 3 + y *
        (13627 / 17496 * x ^ 2 + y * (1253 / 2187 * x + y * (352 / 2187))))) + z * (98789 / 629856 *
        x ^ 4 + y * (114607 / 157464 * x ^ 3 + y * (82163 / 52488 * x ^ 2 + y * (6889 / 4374 * x +
        y * (140 / 243)))) + z * (185339 / 629856 * x ^ 3 + y * (2317 / 2187 * x ^ 2 + y *
        (40861 / 26244 * x + y * (1720 / 2187))) + z * (85831 / 314928 * x ^ 2 + y *
        (53467 / 78732 * x + y * (40195 / 78732)) + z * (4889 / 39366 * x + y * (6355 / 39366) + z *
        (1747 / 78732))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_zero_b_3 {d t : ℝ} (h₀ : 0 ≤ 2 - 6 * d) (h₁ : 0 ≤ 6 * d - 18 / 5 * t)
    (h₂ : 0 ≤ -1 + 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 6 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 6 * d - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -1 + 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 20855 / 629856 * x ^ 5 + y * (98789 / 629856 * x ^ 4 + y * (185339 / 629856 * x ^ 3 + y *
        (85831 / 314928 * x ^ 2 + y * (4889 / 39366 * x + y * (1747 / 78732))))) + z *
        (321281 / 2519424 * x ^ 4 + y * (17683 / 39366 * x ^ 3 + y * (30223 / 52488 * x ^ 2 + y *
        (24757 / 78732 * x + y * (1190 / 19683)))) + z * (37991 / 157464 * x ^ 3 + y *
        (31393 / 52488 * x ^ 2 + y * (12151 / 26244 * x + y * (8395 / 78732))) + z *
        (46363 / 157464 * x ^ 2 + y * (18811 / 39366 * x + y * (6985 / 39366)) + z * (4037 / 19683 *
        x + y * (3265 / 19683) + z * (1118 / 19683))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_zero_b {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d) (h₁ : 0 ≤ 3 * d - 9 / 5 * t)
    (h₂ : 0 ≤ 9 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 := by
  rcases le_total (9 / 5 * t) (1 - 3 * d) with h | h
  · exact cert_mid_zero_b_1 (by linarith) (by linarith) (by linarith)
  · rcases le_total (-1 + 3 * d + 9 / 5 * t) (3 * d - 9 / 5 * t) with h | h
    · exact cert_mid_zero_b_2 (by linarith) (by linarith) (by linarith)
    · exact cert_mid_zero_b_3 (by linarith) (by linarith) (by linarith)

private lemma cert_mid_one_a {d t : ℝ} (h₀ : 0 ≤ 1 + 1 / 3 * d - 2 * t)
    (h₁ : 0 ≤ -(10 / 3 * d) + 2 * t) (h₂ : 0 ≤ 3 * d) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 8 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + 1 / 3 * d - 2 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(10 / 3 * d) + 2 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 3 * d := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 1879 / 16000 * x ^ 5 + y * (3637 / 12000 * x ^ 4 + y * (29669 / 96000 * x ^ 3 + y *
        (12323 / 48000 * x ^ 2 + y * (60397 / 288000 * x + y * (11 / 144))))) + z *
        (271739 / 864000 * x ^ 4 + y * (60199 / 108000 * x ^ 3 + y * (4799 / 8000 * x ^ 2 + y *
        (953471 / 1296000 * x + y * (7745 / 20736)))) + z * (73093 / 324000 * x ^ 3 + y *
        (22031 / 54000 * x ^ 2 + y * (57469 / 60750 * x + y * (5561 / 7776))) + z *
        (134069 / 2187000 * x ^ 2 + y * (6936289 / 13122000 * x + y * (69683 / 104976)) + z *
        (25905281 / 236196000 * x + y * (554089 / 1889568) + z *
        (22537 / 472392))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_one_b_1 {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d - 9 / 5 * t)
    (h₁ : 0 ≤ 3 * d - 9 / 5 * t) (h₂ : 0 ≤ 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 8 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 1879 / 16000 * x ^ 5 + y * (181493 / 288000 * x ^ 4 + y * (289177 / 216000 * x ^ 3 + y *
        (681337 / 486000 * x ^ 2 + y * (700277 / 972000 * x + y * (63371 / 437400))))) + z *
        (779069 / 1728000 * x ^ 4 + y * (270031 / 144000 * x ^ 3 + y * (3760651 / 1296000 * x ^ 2 +
        y * (1919623 / 972000 * x + y * (8712673 / 17496000)))) + z * (861199 / 1296000 * x ^ 3 +
        y * (92761091 / 46656000 * x ^ 2 + y * (138068219 / 69984000 * x + y * (630713 / 972000))) +
        z * (132953543 / 279936000 * x ^ 2 + y * (125316577 / 139968000 * x + y *
        (1573342153 / 3779136000)) + z * (520445209 / 3023308800 * x + y *
        (893633257 / 6046617600) + z * (66228143 / 2418647040))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_one_b_2 {d t : ℝ} (h₀ : 0 ≤ 2 - 6 * d) (h₁ : 0 ≤ 1 - 18 / 5 * t)
    (h₂ : 0 ≤ -2 + 6 * d + 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 8 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 6 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 6 * d + 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 66228143 / 2418647040 * x ^ 5 + y * (893633257 / 6046617600 * x ^ 4 + y *
        (1573342153 / 3779136000 * x ^ 3 + y * (630713 / 972000 * x ^ 2 + y * (8712673 / 17496000 *
        x + y * (63371 / 437400))))) + z * (754223207 / 6046617600 * x ^ 4 + y *
        (1057825753 / 1889568000 * x ^ 3 + y * (778417127 / 629856000 * x ^ 2 + y *
        (22854407 / 17496000 * x + y * (12149 / 24300)))) + z * (3387640537 / 15116544000 * x ^ 3 +
        y * (82932197 / 104976000 * x ^ 2 + y * (382314919 / 314928000 * x + y *
        (284143 / 437400))) + z * (1494146323 / 7558272000 * x ^ 2 + y * (928041521 / 1889568000 *
        x + y * (4648019 / 11809800)) + z * (160834279 / 1889568000 * x + y *
        (10697333 / 94478400) + z * (1340893 / 94478400))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_one_b_3 {d t : ℝ} (h₀ : 0 ≤ 2 - 6 * d) (h₁ : 0 ≤ 6 * d - 18 / 5 * t)
    (h₂ : 0 ≤ -1 + 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 8 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 6 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 6 * d - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -1 + 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 66228143 / 2418647040 * x ^ 5 + y * (754223207 / 6046617600 * x ^ 4 + y *
        (3387640537 / 15116544000 * x ^ 3 + y * (1494146323 / 7558272000 * x ^ 2 + y *
        (160834279 / 1889568000 * x + y * (1340893 / 94478400))))) + z * (68312573 / 671846400 *
        x ^ 4 + y * (1271989031 / 3779136000 * x ^ 3 + y * (498959959 / 1259712000 * x ^ 2 + y *
        (13282693 / 69984000 * x + y * (2711597 / 94478400)))) + z * (364839839 / 1889568000 *
        x ^ 3 + y * (47031787 / 104976000 * x ^ 2 + y * (16268419 / 52488000 * x + y *
        (655151 / 11809800))) + z * (28848197 / 118098000 * x ^ 2 + y * (89685097 / 236196000 * x +
        y * (191648 / 1476225)) + z * (27415927 / 157464000 * x + y * (403199 / 2952450) + z *
        (22537 / 472392))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_one_b {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d) (h₁ : 0 ≤ 3 * d - 9 / 5 * t)
    (h₂ : 0 ≤ 9 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 8 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) := by
  rcases le_total (9 / 5 * t) (1 - 3 * d) with h | h
  · exact cert_mid_one_b_1 (by linarith) (by linarith) (by linarith)
  · rcases le_total (-1 + 3 * d + 9 / 5 * t) (3 * d - 9 / 5 * t) with h | h
    · exact cert_mid_one_b_2 (by linarith) (by linarith) (by linarith)
    · exact cert_mid_one_b_3 (by linarith) (by linarith) (by linarith)

private lemma cert_mid_two_a {d t : ℝ} (h₀ : 0 ≤ 1 + 1 / 3 * d - 2 * t)
    (h₁ : 0 ≤ -(10 / 3 * d) + 2 * t) (h₂ : 0 ≤ 3 * d) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + 1 / 3 * d - 2 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(10 / 3 * d) + 2 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 3 * d := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 34231 / 312000 * x ^ 5 + y * (42437 / 156000 * x ^ 4 + y * (237169 / 832000 * x ^ 3 + y *
        (10409 / 39000 * x ^ 2 + y * (3107129 / 14976000 * x + y * (492163 / 7488000))))) + z *
        (12281513 / 44928000 * x ^ 4 + y * (5325239 / 11232000 * x ^ 3 + y * (5791691 / 9984000 *
        x ^ 2 + y * (3763757 / 5391360 * x + y * (85429651 / 269568000)))) + z *
        (1133993 / 6739200 * x ^ 3 + y * (23049467 / 67392000 * x ^ 2 + y * (342907039 / 404352000 *
        x + y * (48069421 / 80870400))) + z * (16706843 / 606528000 * x ^ 2 + y *
        (75152393 / 170586000 * x + y * (2926547623 / 5458752000)) + z * (2065863281 / 24564384000 *
        x + y * (5576429873 / 24564384000) + z * (630445393 / 18423288000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b_1 {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d - 9 / 5 * t)
    (h₁ : 0 ≤ 3 * d - 9 / 5 * t) (h₂ : 0 ≤ 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 3 * d - 9 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 34231 / 312000 * x ^ 5 + y * (2898497 / 4992000 * x ^ 4 + y * (2739413 / 2246400 *
        x ^ 3 + y * (128030233 / 101088000 * x ^ 2 + y * (8186609 / 12636000 * x + y *
        (14795509 / 113724000))))) + z * (36927833 / 89856000 * x ^ 4 + y * (12531881 / 7488000 *
        x ^ 3 + y * (3174827 / 1248000 * x ^ 2 + y * (172791137 / 101088000 * x + y *
        (48681053 / 113724000)))) + z * (4967749 / 8424000 * x ^ 3 + y * (1034328403 / 606528000 *
        x ^ 2 + y * (18658487 / 11372400 * x + y * (213003061 / 404352000))) + z *
        (991569073 / 2426112000 * x ^ 2 + y * (2652799841 / 3639168000 * x + y *
        (62721504173 / 196515072000)) + z * (5615437541 / 39303014400 * x + y *
        (35160977597 / 314424115200) + z * (8220710923 / 377308938240))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b_2 {d t : ℝ} (h₀ : 0 ≤ 2 - 6 * d) (h₁ : 0 ≤ 1 - 18 / 5 * t)
    (h₂ : 0 ≤ -2 + 6 * d + 18 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - 6 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 6 * d + 18 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 8220710923 / 377308938240 * x ^ 5 + y * (35160977597 / 314424115200 * x ^ 4 + y *
        (62721504173 / 196515072000 * x ^ 3 + y * (213003061 / 404352000 * x ^ 2 + y *
        (48681053 / 113724000 * x + y * (14795509 / 113724000))))) + z *
        (88115102441 / 943272345600 * x ^ 4 + y * (157996704917 / 393030144000 * x ^ 3 + y *
        (15186201359 / 16376256000 * x ^ 2 + y * (479925253 / 454896000 * x + y *
        (1085113 / 2527200)))) + z * (733437629477 / 4716361728000 * x ^ 3 + y *
        (46823235593 / 87340032000 * x ^ 2 + y * (58512123803 / 65505024000 * x + y *
        (19005439 / 36391680))) + z * (292727719567 / 2358180864000 * x ^ 2 + y *
        (30788520883 / 98257536000 * x + y * (1396792751 / 4912876800)) + z *
        (6847534583 / 147386304000 * x + y * (662523527 / 9825753600) + z *
        (1832153783 / 294772608000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b_3 {d t : ℝ} (h₀ : 0 ≤ 3 - 6 * d - 18 / 5 * t)
    (h₁ : 0 ≤ 6 * d - 18 / 5 * t) (h₂ : 0 ≤ -2 + 36 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 3 - 6 * d - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 6 * d - 18 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -2 + 36 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 8220710923 / 377308938240 * x ^ 5 + y * (88115102441 / 943272345600 * x ^ 4 + y *
        (733437629477 / 4716361728000 * x ^ 3 + y * (292727719567 / 2358180864000 * x ^ 2 + y *
        (6847534583 / 147386304000 * x + y * (1832153783 / 294772608000))))) + z *
        (115670772419 / 1257696460800 * x ^ 4 + y * (233341008977 / 786060288000 * x ^ 3 + y *
        (353843422357 / 1048080384000 * x ^ 2 + y * (120502560761 / 786060288000 * x + y *
        (2023483531 / 98257536000)))) + z * (114432592861 / 698720256000 * x ^ 3 + y *
        (4829969563 / 12939264000 * x ^ 2 + y * (19644255857 / 77635584000 * x + y *
        (15370081637 / 349360128000))) + z * (8776374863 / 55897620480 * x ^ 2 + y *
        (3185011477 / 13974405120 * x + y * (3878086169 / 55897620480)) + z *
        (1212286955 / 14906032128 * x + y * (429576457 / 7453016064) + z *
        (98745379 / 5520752640))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b_4 {d t : ℝ} (h₀ : 0 ≤ 4 - 12 * d) (h₁ : 0 ≤ 3 - 36 / 5 * t)
    (h₂ : 0 ≤ -6 + 12 * d + 36 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 4 - 12 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 3 - 36 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -6 + 12 * d + 36 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 98745379 / 5520752640 * x ^ 5 + y * (429576457 / 7453016064 * x ^ 4 + y *
        (3878086169 / 55897620480 * x ^ 3 + y * (15370081637 / 349360128000 * x ^ 2 + y *
        (2023483531 / 98257536000 * x + y * (1832153783 / 294772608000))))) + z *
        (96374633 / 1242169344 * x ^ 4 + y * (693023795 / 3726508032 * x ^ 3 + y *
        (954993749 / 6469632000 * x ^ 2 + y * (6881637247 / 131010048000 * x + y *
        (507106729 / 39303014400)))) + z * (9770757463 / 74530160640 * x ^ 3 + y *
        (98699791883 / 465813504000 * x ^ 2 + y * (15268276499 / 174680064000 * x + y *
        (339764527 / 39303014400))) + z * (16567497907 / 155271168000 * x ^ 2 + y *
        (2809953131 / 29113344000 * x + y * (8937217 / 970444800)) + z * (1061544953 / 25878528000 *
        x + y * (10066429 / 776355840) + z * (665947331 / 116453376000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b_5 {d t : ℝ} (h₀ : 0 ≤ 4 - 12 * d) (h₁ : 0 ≤ 12 * d - 36 / 5 * t)
    (h₂ : 0 ≤ -3 + 36 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 4 - 12 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 12 * d - 36 / 5 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -3 + 36 / 5 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 98745379 / 5520752640 * x ^ 5 + y * (96374633 / 1242169344 * x ^ 4 + y *
        (9770757463 / 74530160640 * x ^ 3 + y * (16567497907 / 155271168000 * x ^ 2 + y *
        (1061544953 / 25878528000 * x + y * (665947331 / 116453376000))))) + z *
        (726919139 / 7453016064 * x ^ 4 + y * (262734937 / 776355840 * x ^ 3 + y *
        (199515170443 / 465813504000 * x ^ 2 + y * (3371975723 / 14556672000 * x + y *
        (32184431 / 727833600)))) + z * (3099911177 / 13974405120 * x ^ 3 + y *
        (33798788381 / 58226688000 * x ^ 2 + y * (86080246169 / 174680064000 * x + y *
        (12211441 / 90979200))) + z * (22471207483 / 87340032000 * x ^ 2 + y *
        (29578002781 / 65505024000 * x + y * (3790922953 / 19651507200)) + z *
        (14674771141 / 98257536000 * x + y * (10759373 / 81881280) + z *
        (630445393 / 18423288000))))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_two_b {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d) (h₁ : 0 ≤ 3 * d - 9 / 5 * t)
    (h₂ : 0 ≤ 9 / 5 * t) :
    0 ≤ ((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) + (1 - d ^ 2) ^ 2 * d / 8 +
      (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 - 2 / 3 * d ^ 2 * t ^ 3 + 1 / 4 *
      ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) - ((3 +
      d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - (1 -
      d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) + 1 / 16 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) *
      d / 4 - (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * ((1 - d ^ 2) * d / 8 + (1 - d) *
      t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  rcases le_total (9 / 5 * t) (1 - 3 * d) with h | h
  · exact cert_mid_two_b_1 (by linarith) (by linarith) (by linarith)
  · rcases le_total (-1 + 3 * d + 9 / 5 * t) (3 * d - 9 / 5 * t) with h | h
    · exact cert_mid_two_b_2 (by linarith) (by linarith) (by linarith)
    · rcases le_total (-1 + 18 / 5 * t) (2 - 6 * d) with h | h
      · exact cert_mid_two_b_3 (by linarith) (by linarith) (by linarith)
      · rcases le_total (-3 + 6 * d + 18 / 5 * t) (6 * d - 18 / 5 * t) with h | h
        · exact cert_mid_two_b_4 (by linarith) (by linarith) (by linarith)
        · exact cert_mid_two_b_5 (by linarith) (by linarith) (by linarith)

private lemma cert_mid_end_a {d t : ℝ} (h₀ : 0 ≤ 16 + 16 / 3 * d - 32 * t)
    (h₁ : 0 ≤ -15 - 25 / 3 * d + 32 * t) (h₂ : 0 ≤ 3 * d) :
    0 ≤ (1 - d) * t ^ 2 - 2 / 3 * t ^ 3 + (1 - d ^ 2) * (1 / 16 - t / 3 + 3 / 40 * d) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 16 + 16 / 3 * d - 32 * t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -15 - 25 / 3 * d + 32 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 3 * d := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 939 / 16384 * x ^ 3 + y * (17 / 96 * x ^ 2 + y * (35 / 192 * x + y * (1 / 16))) + z *
        (4769 / 34560 * x ^ 2 + y * (299 / 1080 * x + y * (299 / 2160)) + z * (569 / 6480 * x + y *
        (89 / 1080) + z * (101 / 21870))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

private lemma cert_mid_end_b {d t : ℝ} (h₀ : 0 ≤ 1 - 3 * d)
    (h₁ : 0 ≤ 675 / 53 + 375 / 53 * d - 1440 / 53 * t)
    (h₂ : 0 ≤ -675 / 53 - 216 / 53 * d + 1440 / 53 * t) :
    0 ≤ (1 - d) * t ^ 2 - 2 / 3 * t ^ 3 + (1 - d ^ 2) * (1 / 16 - t / 3 + 3 / 40 * d) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - 3 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 675 / 53 + 375 / 53 * d - 1440 / 53 * t := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = -675 / 53 - 216 / 53 * d + 1440 / 53 * t := ⟨_, rfl⟩
  rw [← hx] at h₀
  rw [← hy] at h₁
  rw [← hz] at h₂
  calc 0 ≤ 939 / 16384 * x ^ 3 + y * (32423 / 245760 * x ^ 2 + y * (106747 / 1228800 * x + y *
        (575677 / 55296000))) + z * (4769 / 34560 * x ^ 2 + y * (3017 / 17280 * x + y *
        (40397 / 1555200)) + z * (569 / 6480 * x + y * (131 / 6480) + z *
        (101 / 21870))) := by positivity
    _ = _ := by rw [hx, hy, hz]; ring

/-- The critical-window polynomial inequality for `0 ≤ d ≤ 1/3`, `0 ≤ t ≤ (3 + d)/6` and
`0 ≤ h ≤ 1/4`. In the application, `d = 1 - 2 κ`. -/
private lemma cert_mid {d t h : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 3) (ht : 0 ≤ t)
    (ht1 : t ≤ (3 + d) / 6)
    (hh : 0 ≤ h) (hh1 : h ≤ 1 / 4) :
    0 ≤ (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * ((3 + d) / 6 - t) +
        (1 - d ^ 2) ^ 2 * d / 8 + (1 - d ^ 2) * (1 - d) * t ^ 2 - (1 - d ^ 2) ^ 2 * t / 3 -
          2 / 3 * d ^ 2 * t ^ 3) +
      h * ((37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) * (1 - d ^ 2) * ((3 + d) / 6 - t) -
        ((3 + d ^ 2) / 12 - 2 * d * t) * ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) -
          (1 - d ^ 2) ^ 2 * d / 4 - 2 / 9 * t ^ 4) +
      h ^ 2 * (((3 + d ^ 2) / 12 - 2 * d * t) * (1 - d ^ 2) * d / 4 -
        (37 / 20 * t ^ 2 - 121 / 1000 * (1 - d ^ 2)) *
          ((1 - d ^ 2) * d / 8 + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3) - 1 / 390) := by
  have b : ∀ {A₀ A₁ A₂ : ℝ}, 0 ≤ A₀ → 0 ≤ A₀ + 1 / 8 * A₁ → 0 ≤ A₀ + 1 / 4 * A₁ + 1 / 16 * A₂ →
      0 ≤ A₀ + h * A₁ + h ^ 2 * A₂ := by
    intro A₀ A₁ A₂ h₀ h₁ h₂
    have hz : 0 ≤ 1 - 4 * h := by linarith
    have p₀ := mul_nonneg (sq_nonneg (1 - 4 * h)) h₀
    have p₁ := mul_nonneg (mul_nonneg hh hz) h₁
    have p₂ := mul_nonneg (sq_nonneg h) h₂
    linarith
  rcases le_total t (5 / 3 * d) with h' | h'
  · exact b (cert_mid_zero_b (by linarith) (by linarith) (by linarith))
      (cert_mid_one_b (by linarith) (by linarith) (by linarith))
      (cert_mid_two_b (by linarith) (by linarith) (by linarith))
  · exact b (cert_mid_zero_a (by linarith) (by linarith) (by linarith))
      (cert_mid_one_a (by linarith) (by linarith) (by linarith))
      (cert_mid_two_a (by linarith) (by linarith) (by linarith))

/-- The critical-window inequality for `0 ≤ d ≤ 1/3`, `0 ≤ t ≤ 3/4` and `0 < h ≤ 1/4`, assuming the
stated formula for `Y`, `Y ≥ 0` and the stated upper bound for `(1 - d²) * U`. -/
private lemma window_ineq_mid {d t h U Y : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 3) (ht : 0 ≤ t)
    (hh : 0 < h) (hh1 : h ≤ 1 / 4)
    (hY : Y = (1 - d ^ 2) * ((3 + d) / 6 - t) - h * ((1 - d ^ 2) * (d / 8 * (1 - 2 * h)) +
      (1 - d) * t ^ 2 - 2 / 3 * t ^ 3)) (hY0 : 0 ≤ Y)
    (hU : (1 - d ^ 2) * U ≤ (1 - d ^ 2) - h * ((3 + d ^ 2) / 12 - 121 / 1000 * h * (1 - d ^ 2) -
      2 * d * t + 2 * t ^ 2 * h - 3 / 20 * t ^ 2 * h)) (ht2 : t ≤ 3 / 4) :
    U * (Y / (1 - d ^ 2)) + (t - 2 / 3 * t ^ 3 * h + 2 / 5 * t ^ 5 * h ^ 2) ≤
      (3 + d) / 6 - t * h / 3 := by
  have hs : 0 < 1 - d ^ 2 := by nlinarith only [hd, hd1]
  have hs1 : 1 - d ^ 2 ≤ 1 := by linarith only [sq_nonneg d]
  have hc : 0 ≤ (1 - d ^ 2) * (d / 8 * (1 - 2 * h)) + (1 - d) * t ^ 2 - 2 / 3 * t ^ 3 := by
    have h₁ : 0 ≤ (1 - d ^ 2) * (d / 8 * (1 - 2 * h)) :=
      mul_nonneg hs.le (mul_nonneg (by linarith only [hd]) (by linarith only [hh1]))
    have h₂ := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - d - 2 / 3 * t by linarith only [hd1, ht2])
    linarith only [h₁, h₂]
  have ht1 : t ≤ (3 + d) / 6 := by
    by_contra hcon
    have h₁ : (1 - d ^ 2) * ((3 + d) / 6 - t) < 0 :=
      mul_neg_of_pos_of_neg hs (by linarith only [not_le.mp hcon])
    have h₂ := mul_nonneg hh.le hc
    linarith only [h₁, h₂, hY, hY0]
  have hP := cert_mid hd hd1 ht ht1 hh.le hh1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (3 + d ^ 2) / 12 - 121 / 1000 * h * (1 - d ^ 2) - 2 * d * t +
    2 * t ^ 2 * h - 3 / 20 * t ^ 2 * h := ⟨_, rfl⟩
  rw [← hℓ] at hU
  obtain ⟨s, hsd⟩ : ∃ s, s = 1 - d ^ 2 := ⟨_, rfl⟩
  rw [← hsd] at hs hs1 hP hU hY hℓ ⊢
  have ht5 : t ≤ 5 / 9 := by linarith only [ht1, hd1]
  -- the certificate bounds the combination that occurs below
  have hP' : 0 ≤ ℓ * Y + s ^ 2 * (d / 8 * (1 - 2 * h)) + s * (1 - d) * t ^ 2 - s ^ 2 * t / 3 -
      2 / 3 * d ^ 2 * t ^ 3 - 2 / 9 * t ^ 4 * h := by
    have h₁ : 0 ≤ h ^ 2 * (1 / 390 + h * (37 / 20 * t ^ 2 - 121 / 1000 * s) * (s * d / 4)) := by
      apply mul_nonneg (sq_nonneg h)
      have h₂ : h * (s * (s * d)) ≤ 1 / 4 * (1 * (1 * (1 / 3))) :=
        mul_le_mul hh1 (mul_le_mul hs1 (mul_le_mul hs1 hd1 hd zero_le_one)
          (mul_nonneg hs.le hd) zero_le_one) (mul_nonneg hs.le (mul_nonneg hs.le hd)) (by norm_num)
      have h₃ : 0 ≤ h * t ^ 2 * (s * d) :=
        mul_nonneg (mul_nonneg hh.le (sq_nonneg t)) (mul_nonneg hs.le hd)
      linarith only [h₂, h₃]
    rw [hY, hℓ]
    linarith only [hP, h₁]
  -- multiply by `(1 - d²)²`
  have h₁ : s ^ 2 * (U * (Y / s)) ≤ s * Y - h * ℓ * Y := by
    have := mul_le_mul_of_nonneg_right hU hY0
    calc _ = s * U * Y := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have h₂ : 2 / 5 * s ^ 2 * t ^ 5 * h ≤ 2 / 9 * t ^ 4 * h := by
    have h₃ : t * s ^ 2 ≤ 5 / 9 * 1 := mul_le_mul ht5 (pow_le_one₀ hs.le hs1) (sq_nonneg s)
      (by norm_num)
    have := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2 / 5 * (t ^ 4 * h) by positivity)
    linarith only [this]
  have h₄ : 2 / 3 * (s * d ^ 2 * t ^ 3) ≤ 2 / 3 * d ^ 2 * t ^ 3 := by
    have := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ 2 / 3 * d ^ 2 * t ^ 3 by positivity)
    linarith only [this]
  have h₅ : 0 ≤ h * (ℓ * Y + s ^ 2 * (d / 8 * (1 - 2 * h)) + s * (1 - d) * t ^ 2 - s ^ 2 * t / 3 -
      2 / 3 * (s * d ^ 2 * t ^ 3) - 2 / 5 * s ^ 2 * t ^ 5 * h) :=
    mul_nonneg hh.le (by linarith only [hP', h₂, h₄])
  have e : d ^ 2 = 1 - s := by rw [hsd]; ring
  rw [e] at h₅
  have h₆ : s ^ 2 * ((3 + d) / 6 - t * h / 3) -
      s ^ 2 * (t - 2 / 3 * t ^ 3 * h + 2 / 5 * t ^ 5 * h ^ 2) - (s * Y - h * ℓ * Y) =
      h * (ℓ * Y + s ^ 2 * (d / 8 * (1 - 2 * h)) + s * (1 - d) * t ^ 2 - s ^ 2 * t / 3 -
      2 / 3 * (s * (1 - s) * t ^ 3) - 2 / 5 * s ^ 2 * t ^ 5 * h) := by
    have : s * Y = s ^ 2 * ((3 + d) / 6 - t) - h * (s ^ 2 * (d / 8 * (1 - 2 * h)) +
        s * (1 - d) * t ^ 2 - 2 / 3 * s * t ^ 3) := by rw [hY]; ring
    rw [this]
    ring
  have h₇ : s ^ 2 * (U * (Y / s) + (t - 2 / 3 * t ^ 3 * h + 2 / 5 * t ^ 5 * h ^ 2)) ≤
      s ^ 2 * ((3 + d) / 6 - t * h / 3) := by
    rw [mul_add]
    linarith only [h₁, h₅, h₆]
  exact le_of_mul_le_mul_left h₇ (pow_pos hs 2)

/-- An explicit bound for the Stirling factor when `1/3 ≤ κ ≤ 1/2` and `0 < h ≤ 1`. -/
private lemma mass_factor {κ h : ℝ} (hκ : 1 / 3 ≤ κ) (hκ2 : κ ≤ 1 / 2) (hh : 0 < h)
    (hh1 : h ≤ 1) :
    exp (h / 12 - h / (12 * κ + h) - h / (12 * (1 - κ) + h)) ≤
      1 - h * ((1 / (κ * (1 - κ)) - 1) / 12) + 121 / 1000 * h ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have hq : 0 < 1 - κ := by linarith
  have hv : 2 / 9 ≤ κ * (1 - κ) := by nlinarith
  have hv0 : 0 < κ * (1 - κ) := by linarith
  have hk (c : ℝ) (hc : 0 < c) : h / (12 * c) - h ^ 2 / (144 * c ^ 2) ≤ h / (12 * c + h) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    have : 0 ≤ 12 * c * h ^ 3 := by positivity
    nlinarith
  have hk' (c : ℝ) (hc : 0 < c) : h / (12 * c + h) ≤ h / (12 * c) :=
    div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)
  have h₁ := hk κ hκ0
  have h₂ := hk (1 - κ) hq
  have h₁' := hk' κ hκ0
  have h₂' := hk' (1 - κ) hq
  set x := h / (12 * κ + h) + h / (12 * (1 - κ) + h) - h / 12 with hx
  set y := h * ((1 / (κ * (1 - κ)) - 1) / 12) with hy
  have ey : y = h / (12 * κ) + h / (12 * (1 - κ)) - h / 12 := by
    rw [hy]; field_simp; ring
  have hi : 1 / (κ * (1 - κ)) ≤ 9 / 2 := by
    rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
  have hy1 : y ≤ 7 / 24 * h := by
    rw [hy]
    have := mul_le_mul_of_nonneg_left hi hh.le
    linarith
  have hsum : h ^ 2 / (144 * κ ^ 2) + h ^ 2 / (144 * (1 - κ) ^ 2) ≤ 5 / 64 * h ^ 2 := by
    have e : h ^ 2 / (144 * κ ^ 2) + h ^ 2 / (144 * (1 - κ) ^ 2) =
        h ^ 2 / 144 * ((1 / (κ * (1 - κ))) ^ 2 - 2 * (1 / (κ * (1 - κ)))) := by
      field_simp; ring
    rw [e]
    have h0 : 4 ≤ 1 / (κ * (1 - κ)) := by
      rw [le_div_iff₀ hv0]; linarith only [sq_nonneg (κ - 1 / 2)]
    have : (1 / (κ * (1 - κ))) ^ 2 - 2 * (1 / (κ * (1 - κ))) ≤ 45 / 4 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hi)
        (show 0 ≤ 1 / (κ * (1 - κ)) + 5 / 2 by linarith)]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ h ^ 2 / 144 by positivity)
    linarith only [this]
  have hxy : y - 5 / 64 * h ^ 2 ≤ x := by rw [ey, hx]; linarith only [h₁, h₂, hsum]
  have hx1 : x ≤ y := by rw [ey, hx]; linarith
  have hx0 : 0 ≤ x := by
    have h₃ : h / 12 ≤ h / (12 * κ + h) :=
      div_le_div_of_nonneg_left hh.le (by positivity) (by linarith)
    have h₄ : 0 ≤ h / (12 * (1 - κ) + h) := by positivity
    rw [hx]; linarith
  have h₃ := MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic hx0
  have e : h / 12 - h / (12 * κ + h) - h / (12 * (1 - κ) + h) = -x := by rw [hx]; ring
  rw [e]
  have hx2 : x ^ 2 ≤ (7 / 24 * h) ^ 2 := pow_le_pow_left₀ hx0 (hx1.trans hy1) 2
  linarith only [h₁, h₂, h₁', h₂', hx, ey, hsum, h₃, hx2]

private lemma stirling_exponent {n k : ℕ} (hk : 0 < k) (hkn : k < n) {κ h : ℝ}
    (hκ : κ = (k : ℝ) / n)
    (hh : h = 1 / (n : ℝ)) :
    1 / (12 * n : ℝ) - 1 / (12 * k + 1) - 1 / (12 * (n - k) + 1) =
      h / 12 - h / (12 * κ + h) - h / (12 * (1 - κ) + h) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  have hl : (0 : ℝ) < n - k := sub_pos.mpr hkn'
  have a₁ : 1 / (12 * k + 1 : ℝ) = h / (12 * κ + h) := by rw [hκ, hh]; field_simp
  have a₂ : 1 / (12 * (n - k) + 1 : ℝ) = h / (12 * (1 - κ) + h) := by
    have : 1 - κ = (n - k) / n := by rw [hκ]; field_simp
    rw [this, hh]
    field_simp
  have a₃ : 1 / (12 * n : ℝ) = h / 12 := by rw [hh]; field_simp
  rw [a₁, a₂, a₃]

/-- An upper bound for the sharp-anchor bracket for `n > 0`, `h = 1/n` and
`0 ≤ d = 1 - 2 κ ≤ 1/3`. -/
private lemma window_bracket_mid {n κ d h θ : ℝ} (hn : 0 < n) (hh : h = 1 / n) (hd : d = 1 - 2 * κ)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 3) :
    ((2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2)) -
      (θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ))))) ≤
      ((1 - d ^ 2) * ((3 + d) / 6 - θ) - h * ((1 - d ^ 2) * (d / 8 * (1 - 2 * h)) +
        (1 - d) * θ ^ 2 - 2 / 3 * θ ^ 3)) / (1 - d ^ 2) := by
  have hh0 : 0 < h := by rw [hh]; positivity
  have hs : 0 < 1 - d ^ 2 := by nlinarith
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  have hκd : κ = (1 - d) / 2 := by linarith
  have h1d : 0 < 1 + d := by linarith
  rw [le_div_iff₀ hs]
  have b₁ : (1 - 2 * κ) / (8 * (n + 2)) = d * h / (8 * (1 + 2 * h)) := by
    rw [← hd, hh]
    field_simp
  have b₂ : d * h / 8 * (1 - 2 * h) ≤ d * h / (8 * (1 + 2 * h)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ d * h * (4 * h ^ 2) := by positivity
    linarith
  have b₃ : θ ^ 2 / n / (2 * (1 - κ)) * (1 - d ^ 2) = θ ^ 2 * h * (1 - d) := by
    have h₁ : 2 * (1 - κ) = 1 + d := by rw [hd]; ring
    rw [hdiv, h₁]
    field_simp
    ring
  have b₄ : θ ^ 3 / n / (6 * (κ * (1 - κ))) * (1 - d ^ 2) = 2 / 3 * θ ^ 3 * h := by
    have h₁ : κ * (1 - κ) = (1 - d ^ 2) / 4 := by rw [hκd]; ring
    rw [hdiv, h₁]
    field_simp
    ring
  have b₅ : (2 - κ) / 3 = (3 + d) / 6 := by rw [hd]; ring
  rw [b₁, b₅]
  have b₆ := mul_le_mul_of_nonneg_right b₂ hs.le
  linarith

/-- An upper bound for the scaled factor multiplying the bracket when `0 ≤ d = 1 - 2 κ ≤ 1/3`,
`0 < h ≤ 1/4`, `θ ≥ 0` and `p = κ + θ * h`. -/
private lemma window_factor_mid {κ p d h θ : ℝ} (hd : d = 1 - 2 * κ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 3)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 4) (hθ : 0 ≤ θ) (hp : p = κ + θ * h) :
    (1 - d ^ 2) * ((1 - h * ((1 / (κ * (1 - κ)) - 1) / 12) + 121 / 1000 * h ^ 2) *
      ((1 + p * (1 - p) / (κ * (1 - κ))) / 2)) ≤ (1 - d ^ 2) - h * ((3 + d ^ 2) / 12 -
        121 / 1000 * h * (1 - d ^ 2) - 2 * d * θ + 2 * θ ^ 2 * h - 3 / 20 * θ ^ 2 * h) := by
  have hs : 0 < 1 - d ^ 2 := by nlinarith
  have hκd : κ = (1 - d) / 2 := by linarith
  have hvs : κ * (1 - κ) = (1 - d ^ 2) / 4 := by rw [hκd]; ring
  have c₁ : p * (1 - p) = (1 - d ^ 2) / 4 + (d * (θ * h) - (θ * h) ^ 2) := by
    rw [hp, hκd]; ring
  obtain ⟨X, hX⟩ : ∃ X, X = h * ((3 + d ^ 2) / (12 * (1 - d ^ 2))) - 121 / 1000 * h ^ 2 :=
    ⟨_, rfl⟩
  have c₃ : (1 - d ^ 2) * X = h * (3 + d ^ 2) / 12 - 121 / 1000 * h ^ 2 * (1 - d ^ 2) := by
    rw [hX]; field_simp
  have hX1 : X ≤ 3 / 40 := by
    have h₁ : (3 + d ^ 2) / (12 * (1 - d ^ 2)) ≤ 3 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hd0, hd1]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hh0.le
    rw [hX]
    linarith only [sq_nonneg h, hh1, h₂]
  have hX0 : 0 ≤ X := by
    have h₁ : 1 / 4 ≤ (3 + d ^ 2) / (12 * (1 - d ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [sq_nonneg d]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hh0.le
    have h₃ : h ^ 2 ≤ h * (1 / 4) := by rw [sq]; exact mul_le_mul_of_nonneg_left hh1 hh0.le
    rw [hX]
    linarith
  have c₂ : (1 - d ^ 2) * ((1 - h * ((1 / (κ * (1 - κ)) - 1) / 12) + 121 / 1000 * h ^ 2) *
      ((1 + p * (1 - p) / (κ * (1 - κ))) / 2)) = (1 - d ^ 2) - (1 - d ^ 2) * X +
        2 * (d * (θ * h) - (θ * h) ^ 2) - 2 * X * (d * (θ * h) - (θ * h) ^ 2) := by
    rw [c₁, hvs, hX]
    field_simp
    ring
  have c₆ : -(2 * X * (d * (θ * h) - (θ * h) ^ 2)) ≤ 3 / 20 * (θ * h) ^ 2 := by
    have h₁ : 0 ≤ X * (d * (θ * h)) := by positivity
    have h₂ := mul_le_mul_of_nonneg_right hX1 (sq_nonneg (θ * h))
    linarith only [h₁, h₂]
  rw [c₂, c₃]
  linarith only [c₆]

/-- For `c ≥ 1/2`, `0 < h ≤ 1/4`, `0 ≤ θ ≤ 3/4` and `θ * (1 + h/3) ≤ c + h/16`, the normal
approximation polynomial is at most `c - θ * h/3`. -/
private lemma window_normal_end {c θ h : ℝ} (hc : 1 / 2 ≤ c) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4)
    (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 3 / 4) (hθ2 : θ * (1 + h / 3) ≤ c + h / 16) :
    θ - 2 / 3 * θ ^ 3 * h + 2 / 5 * θ ^ 5 * h ^ 2 ≤ c - θ * h / 3 := by
  have hθ5 : θ ^ 2 ≤ 9 / 16 := by nlinarith
  have e₄ : 2 / 5 * θ ^ 5 * h ^ 2 = θ ^ 3 * h * (2 / 5 * (θ ^ 2 * h)) := by ring
  have h₇ : θ ^ 2 * h ≤ 9 / 16 * (1 / 4) := mul_le_mul hθ5 hh1 hh0.le (by norm_num)
  rcases le_total (θ * (1 + h / 3)) c with h₈ | h₈
  · have : 0 ≤ θ ^ 3 * h * (2 / 3 - 2 / 5 * (θ ^ 2 * h)) := mul_nonneg (by positivity) (by linarith)
    rw [e₄]
    linarith only [h₈, this]
  · have h₉ : 6 / 13 ≤ θ := by nlinarith only [hc, hh0, hh1, h₈]
    have h₁₀ : 1 / 16 ≤ 2 / 3 * θ ^ 3 - 1 / 10 * θ ^ 5 := by
      obtain ⟨x, hx⟩ : ∃ x, θ = 6 / 13 + x := ⟨θ - 6 / 13, by ring⟩
      have hx0 : 0 ≤ x := by linarith
      have hx1 : x ≤ 3 / 10 := by linarith
      rw [hx]
      have p₂ := pow_nonneg hx0 2
      have p₃ := pow_nonneg hx0 3
      have p₄ : x ^ 4 ≤ (3 / 10) ^ 3 * x := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 3) hx0
        linarith
      have p₅ : x ^ 5 ≤ (3 / 10) ^ 4 * x := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 4) hx0
        linarith
      linarith only [h₉, hx, p₂, p₃, p₄, p₅]
    have h₁₁ : 2 / 5 * θ ^ 5 * h ^ 2 ≤ h * (1 / 10 * θ ^ 5) := by
      have := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ 2 / 5 * θ ^ 5 * h by positivity)
      linarith only [this]
    have h₁₂ := mul_le_mul_of_nonneg_left h₁₀ hh0.le
    linarith only [hθ2, h₁₁, h₁₂]

/-- For `n ≥ 4`, `0 < k < n`, `1/3 ≤ κ = k / n ≤ 1/2` and `p = κ + θ/n`, the target holds when
`θ ≥ 0` and `θ * (1 + 1/(3*n)) ≤ (2 - κ)/3 + 1/(16*n)`. -/
private lemma err_window_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hn4 : 4 ≤ n) {κ θ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hκ1 : 1 / 3 ≤ κ) (hκ2 : κ ≤ 1 / 2) (hθ : 0 ≤ θ)
    (hθ2 : θ * (1 + 1 / n / 3) ≤ (2 - κ) / 3 + 1 / n / 16) (hp : p = κ + θ / n) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 / 4 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn4'
  rw [← hh] at hθ2
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  have hp' : p = κ + θ * h := by rw [hp, hdiv]
  have hθ3 : θ ≤ 3 / 4 := by
    have : θ ≤ θ * (1 + h / 3) := le_mul_of_one_le_right hθ (by linarith)
    linarith
  have hθh : θ * h ≤ 3 / 4 * (1 / 4) := mul_le_mul hθ3 hh1 hh0.le (by norm_num)
  have hθh0 : 0 ≤ θ * h := mul_nonneg hθ hh0.le
  -- the variance is not small
  have hpq : 1 / 5 ≤ p * (1 - p) := by
    have h₁ : 1 / 3 ≤ p := by linarith
    have h₂ : p ≤ 7 / 10 := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), hκ2, hp', hθh]
  have hσ1 : 1 / 2 ≤ n * (p * (1 - p)) := by
    have := mul_le_mul hn4' hpq (by norm_num) hn.le
    linarith
  have h₁ := err_window hk hkn hκ hκ2 (c₀ := (2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2)))
    (by linarith [anchor_sharp hk hkn hκ hκ1 hκ2]) hθ hθ3 hp hσ1
  have h₂ := window_mass_le hk hkn hκ (p := p) ⟨by linarith only [hκ1, hp', hθh0], by linarith⟩
  rw [stirling_exponent hk hkn hκ hh] at h₂
  have h₃ := mass_factor hκ1 hκ2 hh0 (by linarith only [hh1])
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - 2 * κ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith only [hκ2, hd]
  have hd1 : d ≤ 1 / 3 := by linarith only [hκ1, hd]
  have hs : 0 < 1 - d ^ 2 := by nlinarith only [hκ1, hκ2, hd]
  have hvκ : 0 < κ * (1 - κ) := mul_pos (by linarith only [hκ1]) (by linarith only [hκ2])
  have hbr := window_bracket_mid (θ := θ) hn hh hd hd0 hd1
  have hU := window_factor_mid hd hd0 hd1 hh0 hh1 hθ hp'
  have hE0 : 0 ≤ √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ :=
    mul_nonneg (mul_nonneg sqrt_two_pi_pos.le (sqrt_nonneg _))
      (bmass_nonneg ⟨by linarith only [hκ1], by linarith only [hκ2]⟩)
  have hT := target_ge p
  have hgoal : (2 - p) / 3 = (3 + d) / 6 - θ * h / 3 := by rw [hp', hd]; ring
  rw [hgoal] at hT
  have e₂ : 2 / 3 * θ ^ 3 / n = 2 / 3 * θ ^ 3 * h := hdiv _
  have e₃ : 2 / 5 * θ ^ 5 / n ^ 2 = 2 / 5 * θ ^ 5 * h ^ 2 := by rw [hh]; field_simp
  rw [e₂, e₃] at h₁
  refine h₁.trans (le_trans ?_ hT)
  generalize hY : (1 - d ^ 2) * ((3 + d) / 6 - θ) - h * ((1 - d ^ 2) * (d / 8 * (1 - 2 * h)) +
    (1 - d) * θ ^ 2 - 2 / 3 * θ ^ 3) = Y at hbr
  generalize (2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2)) -
    (θ + θ ^ 2 / n / (2 * (1 - κ)) - θ ^ 3 / n / (6 * (κ * (1 - κ)))) = br at hbr ⊢
  have hEU : √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ ≤
      (1 - h * ((1 / (κ * (1 - κ)) - 1) / 12) + 121 / 1000 * h ^ 2) *
        ((1 + p * (1 - p) / (κ * (1 - κ))) / 2) := by
    refine h₂.trans (mul_le_mul_of_nonneg_right h₃ ?_)
    have : 0 ≤ p * (1 - p) / (κ * (1 - κ)) := div_nonneg (by linarith only [hpq]) hvκ.le
    linarith only [this]
  generalize (1 - h * ((1 / (κ * (1 - κ)) - 1) / 12) + 121 / 1000 * h ^ 2) *
    ((1 + p * (1 - p) / (κ * (1 - κ))) / 2) = U at hU hEU
  generalize √(2 * π) * √(n * (p * (1 - p))) * bmass n k κ = E at hE0 hEU ⊢
  rcases le_total 0 Y with hY0 | hY0
  · have h₄ := window_ineq_mid hd0 hd1 hθ hh0 hh1 hY.symm hY0 hU hθ3
    have h₅ : E * br ≤ U * (Y / (1 - d ^ 2)) :=
      (mul_le_mul_of_nonneg_left hbr hE0).trans
        (mul_le_mul_of_nonneg_right hEU (div_nonneg hY0 hs.le))
    linarith only [h₄, h₅]
  · have h₅ := mul_nonpos_of_nonneg_of_nonpos hE0
      (hbr.trans (div_nonpos_of_nonpos_of_nonneg hY0 hs.le))
    have h₆ := window_normal_end (c := (3 + d) / 6) (by linarith only [hκ2, hd]) hh0 hh1 hθ hθ3
      (by rw [hd]; linarith only [hθ2])
    linarith only [h₅, h₆]

/-- For `n ≥ 3`, `0 < k < n` and `1/3 ≤ κ = k / n ≤ 1/2`, the lower tail at `κ + θ/n` is at most one
half when `θ * (1 + 1/(3*n)) = (2 - κ)/3 + 1/(16*n)`. -/
private lemma window_end_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hn3 : 3 ≤ n) {κ θ : ℝ}
    (hκ : κ = (k : ℝ) / n) (hκ1 : 1 / 3 ≤ κ) (hκ2 : κ ≤ 1 / 2)
    (hθ2 : θ * (1 + 1 / n / 3) = (2 - κ) / 3 + 1 / n / 16) :
    1 - binomTail n (k + 1) (κ + θ / n) ≤ 1 / 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / n := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hh1 : h ≤ 1 / 3 := by rw [hh]; exact one_div_le_one_div_of_le (by norm_num) hn3'
  rw [← hh] at hθ2
  have hdiv (x : ℝ) : x / n = x * h := by rw [hh]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - 2 * κ := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 / 3 := by linarith
  have hs : 0 < 1 - d ^ 2 := by nlinarith only [hκ1, hκ2, hd]
  have hκd : κ = (1 - d) / 2 := by linarith
  have hθ0 : 0 ≤ θ := by
    by_contra hcon
    have := mul_neg_of_neg_of_pos (not_le.mp hcon) (show 0 < 1 + h / 3 by linarith)
    linarith
  have hlow : 15 / 32 + 3 / 20 * d ≤ θ := by
    by_contra hcon
    have h₁ := mul_lt_mul_of_pos_right (not_le.mp hcon) (show 0 < 1 + h / 3 by linarith)
    have h₂ : (15 / 32 + 3 / 20 * d) * (1 + h / 3) ≤ (15 / 32 + 3 / 20 * d) * (1 + h / 3) := le_rfl
    nlinarith only [hκ2, hθ2, hh0, hh1, hd, hcon]
  have hup : θ ≤ (3 + d) / 6 := by
    by_contra hcon
    have h₁ := mul_lt_mul_of_pos_right (not_le.mp hcon) (show 0 < 1 + h / 3 by linarith)
    nlinarith only [hκ2, hθ2, hh0, hd, hcon]
  apply window_end hk hkn hκ hκ2 (c₀ := (2 - κ) / 3 - (1 - 2 * κ) / (8 * (n + 2)))
    (by linarith [anchor_sharp hk hkn hκ hκ1 hκ2]) hθ0 (by linarith)
  have hpoly : 0 ≤ (1 - d) * θ ^ 2 - 2 / 3 * θ ^ 3 +
      (1 - d ^ 2) * (1 / 16 - θ / 3 + 3 / 40 * d) := by
    rcases le_total (θ - 15 / 32) ((5 / 9 - 15 / 32) * 3 * d) with h' | h'
    · exact cert_mid_end_b (by linarith) (by linarith only [h']) (by linarith)
    · exact cert_mid_end_a (by linarith) (by linarith) (by linarith)
  have b₁ : 3 / 40 * d * h ≤ (1 - 2 * κ) / (8 * (n + 2)) := by
    rw [← hd, hh, le_div_iff₀ (by positivity)]
    have : 3 / 40 * d * (1 / n) * (8 * (n + 2)) = d * (3 / 5 + 6 / 5 * (1 / n)) := by
      field_simp
      ring
    rw [this, ← hh]
    nlinarith only [hκ2, hh1, hd]
  have b₃ : θ ^ 2 / n / (2 * (1 - κ)) = θ ^ 2 * h * (1 - d) / (1 - d ^ 2) := by
    have h₁ : 2 * (1 - κ) = 1 + d := by rw [hd]; ring
    have h₂ : (0 : ℝ) < 1 + d := by linarith
    rw [hdiv, h₁, div_eq_div_iff h₂.ne' hs.ne']
    ring
  have b₄ : θ ^ 3 / n / (6 * (κ * (1 - κ))) = 2 / 3 * θ ^ 3 * h / (1 - d ^ 2) := by
    have h₁ : κ * (1 - κ) = (1 - d ^ 2) / 4 := by rw [hκd]; ring
    rw [hdiv, h₁]
    field_simp
    ring
  have b₅ : h * (θ / 3 - 1 / 16 - 3 / 40 * d) ≤
      θ ^ 2 * h * (1 - d) / (1 - d ^ 2) - 2 / 3 * θ ^ 3 * h / (1 - d ^ 2) := by
    rw [← sub_div, le_div_iff₀ hs]
    have := mul_nonneg hh0.le hpoly
    linarith only [this]
  rw [b₃, b₄]
  linarith only [hθ2, b₁, b₅]

/-- The target holds for `n ≥ 4`, `0 < k < n`, `1/3 ≤ κ = k / n ≤ 1/2` and `κ ≤ p < 1`. -/
private lemma err_right_mid {n k : ℕ} (hk : 0 < k) (hkn : k < n) (hn4 : 4 ≤ n) {κ p : ℝ}
    (hκ : κ = (k : ℝ) / n) (hκ1 : 1 / 3 ≤ κ) (hκ2 : κ ≤ 1 / 2) (hp : p ∈ Ico κ 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn4' : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hh0 : 0 < 1 / (n : ℝ) := by positivity
  have hh1 : 1 / (n : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn4'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((2 - κ) / 3 + 1 / n / 16) / (1 + 1 / n / 3) := ⟨_, rfl⟩
  have hden : 0 < 1 + 1 / (n : ℝ) / 3 := by positivity
  have hθ2 : θ * (1 + 1 / n / 3) = (2 - κ) / 3 + 1 / n / 16 := by
    rw [hθ, div_mul_cancel₀ _ hden.ne']
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos _ hden; linarith
  have hnp : n * (p - κ) / n = p - κ := by field_simp
  rcases le_total (n * (p - κ)) θ with h | h
  · refine err_window_mid hk hkn hn4 hκ hκ1 hκ2 (θ := n * (p - κ))
      (mul_nonneg hn.le (sub_nonneg.mpr hp.1)) ?_ (by rw [hnp]; ring)
    rw [← hθ2]
    exact mul_le_mul_of_nonneg_right h hden.le
  · have hend := window_end_mid hk hkn (by omega) hκ hκ1 hκ2 hθ2
    have hK : κ + θ / n ≤ p := by
      have : θ / n ≤ n * (p - κ) / n := div_le_div_of_nonneg_right h hn.le
      rw [hnp] at this
      linarith
    have hθn : 0 < θ / n := by positivity
    rcases hK.eq_or_lt with h' | h'
    · refine err_window_mid hk hkn hn4 hκ hκ1 hκ2 (θ := θ) hθ0.le hθ2.le h'.symm
    · refine err_right_small hkn (K := κ + θ / n) (μ := 1 / n / 16)
        ⟨by linarith, h'.trans hp.2⟩ ?_ (by positivity) ?_ (by linarith) hend ⟨h', hp.2⟩
      · have hk' : (k : ℝ) = n * κ := by rw [hκ]; field_simp
        have e : ((n : ℝ) + 1 / 3) * (κ + θ / n) = n * κ + κ / 3 + θ * (1 + 1 / n / 3) := by
          field_simp
        rw [e, hθ2, hk']
        ring
      · rw [div_div, mul_comm]

/-! ### Two-point laws -/

/-- For `n > 0` and `0 < p < 1`, the target holds at every lattice point `0 ≤ k ≤ n`. -/
private lemma err_le {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    err n k p ≤ cE * (1 - 2 * (p * (1 - p))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact err_bottom hn hp
  rcases hkn.eq_or_lt with rfl | hlt
  · exact err_top hn hp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = k / n := ⟨_, rfl⟩
  rcases le_total p κ with h | h
  · exact err_left hk hlt hκ ⟨hp.1, h⟩
  rcases le_or_gt n (2 * k) with h2 | h2
  · refine err_right_of_half_le hk hlt hκ ?_ ⟨h, hp.2⟩
    rw [hκ, div_le_div_iff₀ (by norm_num) hn']
    have : (n : ℝ) ≤ 2 * k := by exact_mod_cast h2
    linarith
  by_cases h3 : 3 * k < n ∨ n = 3
  · exact err_right_low hk h2 h3 hκ ⟨h, hp.2⟩
  · refine err_right_mid hk hlt (by omega) hκ ?_ ?_ ⟨h, hp.2⟩
    · rw [hκ, div_le_div_iff₀ (by norm_num) hn']
      have : (n : ℝ) ≤ 3 * k := by exact_mod_cast (show n ≤ 3 * k by omega)
      linarith
    · rw [hκ, div_le_div_iff₀ hn' (by norm_num)]
      have : 2 * (k : ℝ) ≤ n := by exact_mod_cast h2.le
      linarith

/-- For a standardized two-point law `μ`, there are `0 < p < 1` and `s > 0` with `s² = p * (1 - p)`
such that `μ` is concentrated on `{(1 - p)/s, -p/s}`, assigns mass `p` to `(1 - p)/s` and has third
absolute moment `(1 - 2 * p * (1 - p))/s`. -/
private lemma two_point_shape {μ : Measure ℝ} (hμ : IsBernoulliLaw μ) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ s : ℝ, 0 < s ∧ s ^ 2 = p * (1 - p) ∧
      thirdMoment μ = (1 - 2 * (p * (1 - p))) / s ∧ μ.real {(1 - p) / s} = p ∧
        ∀ᵐ x ∂μ, x = (1 - p) / s ∨ x = -p / s := by
  obtain ⟨hstd, a₀, b₀, hab₀, h₀⟩ := hμ
  -- the larger point is `a`
  obtain ⟨a, b, hab, h₁⟩ : ∃ a b : ℝ, b < a ∧ μ ({a, b}ᶜ) = 0 := by
    rcases lt_or_gt_of_ne hab₀ with h | h
    · exact ⟨b₀, a₀, h, by rwa [pair_comm]⟩
    · exact ⟨a₀, b₀, h, h₀⟩
  have hprob : IsProbabilityMeasure μ := hstd.probability
  have hae : ∀ᵐ x ∂μ, x ∈ ({a, b} : Set ℝ) := h₁
  have hint (f : ℝ → ℝ) : ∫ x, f x ∂μ = μ.real {a} * f a + μ.real {b} * f b := by
    have hdec : μ = μ {a} • Measure.dirac a + μ {b} • Measure.dirac b := by
      rw [← Measure.restrict_singleton, ← Measure.restrict_singleton,
        ← Measure.restrict_union (by simpa using hab.ne') (measurableSet_singleton b)]
      exact (Measure.restrict_eq_self_of_ae_mem hae).symm
    have i₁ : Integrable f (μ {a} • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)
    have i₂ : Integrable f (μ {b} • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure (measure_ne_top μ _)
    calc ∫ x, f x ∂μ = ∫ x, f x ∂(μ {a} • Measure.dirac a + μ {b} • Measure.dirac b) := by
          rw [← hdec]
      _ = _ := by
          rw [integral_add_measure i₁ i₂, integral_smul_measure, integral_smul_measure,
            integral_dirac, integral_dirac]
          rfl
  obtain ⟨p, hp⟩ : ∃ p, p = μ.real {a} := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = μ.real {b} := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hp]; exact measureReal_nonneg
  have hq0 : 0 ≤ q := by rw [hq]; exact measureReal_nonneg
  have hsum : p + q = 1 := by
    have h := hint (fun _ ↦ 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, ← hp, ← hq] at h
    exact h.symm
  have hmean : p * a + q * b = 0 := by
    have h := hint (fun x ↦ x)
    rw [hstd.mean_zero, ← hp, ← hq] at h
    exact h.symm
  have hvar : p * a ^ 2 + q * b ^ 2 = 1 := by
    have h := hint (fun x ↦ x ^ 2)
    have h₂ := variance_eq_sub (hstd.third_moment.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3))
    rw [hstd.variance_one] at h₂
    have h₃ : (∫ x, (id : ℝ → ℝ) x ∂μ) = 0 := hstd.mean_zero
    rw [h₃] at h₂
    simp only [Pi.pow_apply, id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h₂
    rw [← h₂, ← hp, ← hq] at h
    exact h.symm
  have hqp : q = 1 - p := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = a - b := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; linarith
  have ha : a = q * L := by rw [hL]; linear_combination hmean - a * hsum
  have hb : b = -(p * L) := by rw [hL]; linear_combination hmean - b * hsum
  have hpq : p * q * L ^ 2 = 1 := by
    rw [ha, hb] at hvar
    linear_combination hvar - p * q * L ^ 2 * hsum
  have hpq0 : 0 < p * q := by
    have : 0 < p * q * L ^ 2 := by rw [hpq]; norm_num
    exact pos_of_mul_pos_left this (sq_nonneg L)
  have hp1 : 0 < p := lt_of_le_of_ne hp0 (fun h ↦ by rw [← h] at hpq0; simp at hpq0)
  have hq1 : 0 < q := lt_of_le_of_ne hq0 (fun h ↦ by rw [← h] at hpq0; simp at hpq0)
  have e₁ : (1 - p) / (1 / L) = a := by rw [← hqp, ha]; field_simp
  have e₂ : -p / (1 / L) = b := by rw [hb]; field_simp
  refine ⟨p, ⟨hp1, by linarith⟩, 1 / L, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [← hqp]
    field_simp
    linarith
  · rw [thirdMoment, hint (fun x ↦ |x| ^ 3), ← hp, ← hq, ha, hb, abs_neg,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have : 1 - 2 * (p * (1 - p)) = p ^ 2 + q ^ 2 := by rw [hqp]; ring
    rw [this]
    field_simp
    linear_combination (p ^ 2 + q ^ 2) * hpq
  · rw [e₁, hp]
  · rw [e₁, e₂]
    exact hae

/-- For a standardized law concentrated on `(1 - p)/s` and `-p/s` with `s > 0` and sample size
`n ≥ 1`, the CDF of the normalized sum at `x` is the probability that the count of `(1 - p)/s` is at
most `n * p + x * √n * s`. -/
private lemma cdf_eq_count {μ : Measure ℝ} (hstd : IsStandardizedLaw μ) {p s : ℝ} (hs : 0 < s)
    (hae : ∀ᵐ x ∂μ, x = (1 - p) / s ∨ x = -p / s) (n : ℕ+) (x : ℝ) :
    cdf (normalizedLaw μ n) x = (iidLaw μ).real
      {ω | ({i : Fin n.1 | ω i = (1 - p) / s}.ncard : ℝ) ≤ n.1 * p + x * (√(n.1 : ℝ) * s)} := by
  classical
  have hn : (0 : ℝ) < n.1 := Nat.cast_pos.mpr n.2
  have hσ : 0 < √(n.1 : ℝ) * s := mul_pos (sqrt_pos.mpr hn) hs
  have hall : ∀ᵐ ω ∂iidLaw μ, ∀ i : ℕ, ω i = (1 - p) / s ∨ ω i = -p / s := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have h := hae
    rw [← iidLaw_map_eval hstd i] at h
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
  rw [normalized_cdf_eq hstd]
  apply measureReal_congr
  filter_upwards [hall] with ω hω
  have hcoord (i : ℕ) : ω i * s = (if ω i = (1 - p) / s then 1 else 0) - p := by
    split_ifs with h
    · rw [h]; field_simp
    · rw [(hω i).resolve_left h]; field_simp; ring
  have hsum : (∑ i ∈ Finset.range n.1, ω i) * s =
      ({i : Fin n.1 | ω i = (1 - p) / s}.ncard : ℝ) - n.1 * p := by
    rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range (fun i ↦ ω i * s)]
    simp only [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
    congr 3
    ext i
    simp
  have hiff : normalizedSum n ω ≤ x ↔
      ({i : Fin n.1 | ω i = (1 - p) / s}.ncard : ℝ) ≤ n.1 * p + x * (√(n.1 : ℝ) * s) := by
    rw [normalizedSum, div_le_iff₀ (sqrt_pos.mpr hn), ← mul_le_mul_iff_left₀ hs, hsum,
      sub_le_iff_le_add', mul_assoc]
  exact hiff

/-- For a standardized law assigning mass `p` to `a`, the probability of at least `k` occurrences of
`a` in `n` independent draws is `binomTail n k p`. -/
private lemma count_tail {μ : Measure ℝ} (hstd : IsStandardizedLaw μ) {p a : ℝ}
    (hpa : μ.real {a} = p)
    (n k : ℕ) :
    (iidLaw μ).real {ω | k ≤ {i : Fin n | ω i = a}.ncard} = binomTail n k p := by
  have hmeas (i : Fin n) : MeasurableSet {ω : ℕ → ℝ | ω i = a} :=
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hind : iIndepSet (fun i : Fin n ↦ {ω : ℕ → ℝ | ω i = a}) (iidLaw μ) := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le ((iIndepFun_iff_iIndep _ _ _).mp
      ((iidLaw_independent hstd).precomp (g := Fin.val (n := n)) Fin.val_injective)) fun i ↦ ?_
    apply MeasurableSpace.generateFrom_le
    rintro _ rfl
    exact ⟨{a}, measurableSet_singleton a, rfl⟩
  refine hind.measureReal_le_ncard hmeas (fun i ↦ ?_) k
  rw [← hpa]
  nth_rw 2 [← iidLaw_map_eval hstd (i : ℕ)]
  exact (map_measureReal_apply (μ := iidLaw μ) (measurable_pi_apply (i : ℕ))
    (measurableSet_singleton a)).symm

/-- The unscaled one-sided error bound for `n > 0`, `k ≤ n`, `0 < p < 1` and `σ > 0` satisfying
`σ² = n * p * (1 - p)`. -/
private lemma lattice_le {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) {p σ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = n * (p * (1 - p))) :
    1 - binomTail n (k + 1) p - cdf (gaussianReal 0 1) ((k - n * p) / σ) ≤
      esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by
  have h := err_le hn hkn hp
  have e₁ : √(n * (p * (1 - p))) = σ := by rw [← hσ2, sqrt_sq hσ.le]
  have e₂ : esseenConstant = cE / √(2 * π) := by
    rw [esseenConstant, cE, div_div]
  rw [err, e₁, Psi] at h
  rw [e₂, le_div_iff₀ hσ, div_mul_eq_mul_div, le_div_iff₀ sqrt_two_pi_pos]
  linarith

/-- The Berry–Esseen bound with Esseen’s constant for a standardized two-point law and every
positive sample size `n`. -/
private lemma two_point_error_le {μ : Measure ℝ} (hμ : IsBernoulliLaw μ) (n : ℕ+) :
    kolmogorovError μ n ≤ esseenConstant * thirdMoment μ / √(n.1 : ℝ) := by
  obtain ⟨p, hp, s, hs, hs2, hthird, hpa, hae⟩ := two_point_shape hμ
  have hstd := hμ.1
  have hn : (0 : ℝ) < n.1 := Nat.cast_pos.mpr n.2
  have hν : IsProbabilityMeasure (iidLaw μ) := iidLaw_probability hstd
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = √(n.1 : ℝ) * s := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact mul_pos (sqrt_pos.mpr hn) hs
  have hσ2 : σ ^ 2 = n.1 * (p * (1 - p)) := by rw [hσ, mul_pow, sq_sqrt hn.le, hs2]
  have hσ2' : σ ^ 2 = n.1 * ((1 - p) * (1 - (1 - p))) := by rw [hσ2]; ring
  have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩
  have hbound : esseenConstant * thirdMoment μ / √(n.1 : ℝ) =
      esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by
    rw [hthird, hσ, mul_div_assoc', div_div, mul_comm s]
  have hbound' : esseenConstant * (1 - 2 * ((1 - p) * (1 - (1 - p)))) / σ =
      esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by ring
  rw [hbound, error_le_iff]
  intro x
  rw [cdf_eq_count hstd hs hae, ← hσ]
  set y := n.1 * p + x * σ with hy
  have hxy : x = (y - n.1 * p) / σ := by rw [hy]; field_simp; ring
  set C := fun ω : ℕ → ℝ ↦ {i : Fin n.1 | ω i = (1 - p) / s}.ncard
  have hmono (u v : ℝ) (huv : u ≤ v) : normalCDF u ≤ normalCDF v :=
    (cdf (gaussianReal 0 1)).mono huv
  have hneg (u : ℝ) : normalCDF (-u) = 1 - normalCDF u := cdf_gaussianReal_neg u
  -- a lower comparison at the lattice point `j`, with successes and failures exchanged
  have lower (j : ℕ) (hj : j ≤ n.1) (hyj : y ≤ j) :
      normalCDF x - (1 - binomTail n.1 j p) ≤ esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by
    have h₁ := lattice_le n.2 (Nat.sub_le n.1 j) hp' hσ0 hσ2'
    rw [hbound'] at h₁
    have h₂ : ((n.1 - j : ℕ) - n.1 * (1 - p)) / σ = -((j - n.1 * p) / σ) := by
      rw [Nat.cast_sub hj, ← neg_div]; congr 1; ring
    have h₃ : 1 - binomTail n.1 (n.1 - j + 1) (1 - p) = binomTail n.1 j p := by
      rw [binomTail_symm (Nat.sub_le n.1 j), Nat.sub_sub_self hj]; simp
    have h₄ : normalCDF x ≤ normalCDF ((j - n.1 * p) / σ) := by
      apply hmono
      rw [hxy]
      exact div_le_div_of_nonneg_right (by linarith) hσ0.le
    have h₅ := hneg ((j - n.1 * p) / σ)
    rw [h₂, h₃] at h₁
    have h₆ : cdf (gaussianReal 0 1) (-((j - n.1 * p) / σ)) = normalCDF (-((j - n.1 * p) / σ)) :=
      rfl
    rw [h₆, h₅] at h₁
    linarith
  have upper (j : ℕ) (hj : j ≤ n.1) (hyj : (j : ℝ) ≤ y) :
      1 - binomTail n.1 (j + 1) p - normalCDF x ≤
        esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by
    have h₁ := lattice_le n.2 hj hp hσ0 hσ2
    have h₄ : normalCDF ((j - n.1 * p) / σ) ≤ normalCDF x := by
      apply hmono
      rw [hxy]
      exact div_le_div_of_nonneg_right (by linarith) hσ0.le
    have h₆ : cdf (gaussianReal 0 1) ((j - n.1 * p) / σ) = normalCDF ((j - n.1 * p) / σ) := rfl
    rw [h₆] at h₁
    linarith
  have hnonneg : 0 ≤ esseenConstant * (1 - 2 * (p * (1 - p))) / σ := by
    have : 0 ≤ 1 - 2 * (p * (1 - p)) := by linarith only [sq_nonneg (p - 1 / 2)]
    have := esseenConstant_positive
    positivity
  have hx01 : normalCDF x ≤ 1 := cdf_le_one _ _
  have hx00 : 0 ≤ normalCDF x := cdf_nonneg _ _
  rcases lt_or_ge y 0 with hy0 | hy0
  · -- left of all lattice points
    have hempty : {ω : ℕ → ℝ | (C ω : ℝ) ≤ y} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hy0.trans_le (Nat.cast_nonneg _)
    have h₁ := lower 0 (Nat.zero_le _) (by simpa using hy0.le)
    rw [binomTail_zero] at h₁
    rw [hempty, measureReal_empty, zero_sub, abs_neg, abs_of_nonneg hx00]
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, k = ⌊y⌋₊ := ⟨_, rfl⟩
    have hky : (k : ℝ) ≤ y := by rw [hk]; exact Nat.floor_le hy0
    have hyk : y < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one y
    rcases le_or_gt n.1 k with hnk | hnk
    · -- right of all lattice points
      have huniv : {ω : ℕ → ℝ | (C ω : ℝ) ≤ y} = univ := by
        ext ω
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        have h₁ : C ω ≤ n.1 := (Set.ncard_le_card _).trans_eq (Nat.card_fin _)
        have h₂ : (C ω : ℝ) ≤ k := by exact_mod_cast h₁.trans hnk
        linarith
      have h₁ := upper n.1 le_rfl (by
        have : (n.1 : ℝ) ≤ k := by exact_mod_cast hnk
        linarith)
      rw [binomTail_of_lt (Nat.lt_succ_self _)] at h₁
      rw [huniv, probReal_univ, abs_of_nonneg (by linarith)]
      linarith
    · -- between two consecutive lattice points
      have hCm : Measurable C := by
        refine (measurable_of_finite Set.ncard).comp (measurable_set_iff.mpr fun i ↦ ?_)
        exact measurableSet_setOfPred.mp
          (measurableSet_eq_fun (measurable_pi_apply (i : ℕ)) measurable_const)
      have hcompl : {ω : ℕ → ℝ | (C ω : ℝ) ≤ y} = {ω | k + 1 ≤ C ω}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff, not_le]
        constructor
        · intro h
          have : (C ω : ℝ) < k + 1 := by linarith
          exact_mod_cast this
        · intro h
          have : (C ω : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp h
          linarith
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le measurable_const hCm),
        count_tail hstd hpa, abs_le]
      have h₁ := upper k hnk.le hky
      have h₂ := lower (k + 1) hnk (by push_cast; exact hyk.le)
      constructor <;> linarith

/-- **Statement of Schulz's Bernoulli Berry–Esseen optimum.** Let $C_B$ be the infimum of all
real $C$ such that for every real probability law $\mu$ with mean $0$, variance $1$ and finite
third absolute moment $\rho = \int |x|^3\,d\mu$ that is concentrated on two points, that is,
$\mu(\mathbb{R} \setminus \{a, b\}) = 0$ for some reals $a \ne b$, and every integer $n \ge 1$,
the distribution function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, for independent
$X_1, \dots, X_n$ with law $\mu$, satisfies $\sup_x |F_n(x) - \Phi(x)| \le C \rho / \sqrt{n}$,
where $\Phi$ is the standard normal distribution function. This is the proposition
$C_B = (\sqrt{10} + 3)/(6\sqrt{2\pi})$.

Source: catalogue C19a, Bernoulli/binomial comment and Sch2016 reference.
The actual subclass consists of centered variance-one two-point laws. The full
Schulz primary proof has not been acquired or verified in this lane. -/
def schulz2016BernoulliOptimum : Prop := bernoulliValue = esseenConstant

/-- **Schulz's Bernoulli Berry–Esseen optimum.** Let $C_B$ be the infimum of all
real $C$ such that for every real probability law $\mu$ with mean $0$, variance $1$ and finite
third absolute moment $\rho = \int |x|^3\,d\mu$ that is concentrated on two points, that is,
$\mu(\mathbb{R} \setminus \{a, b\}) = 0$ for some reals $a \ne b$, and every integer $n \ge 1$,
the distribution function $F_n$ of $(X_1 + \dots + X_n)/\sqrt{n}$, for independent
$X_1, \dots, X_n$ with law $\mu$, satisfies $\sup_x |F_n(x) - \Phi(x)| \le C \rho / \sqrt{n}$,
where $\Phi$ is the standard normal distribution function. Then
$C_B = (\sqrt{10} + 3)/(6\sqrt{2\pi})$.

Source: catalogue C19a, Bernoulli/binomial comment, Schulz2016. -/
theorem schulz2016BernoulliOptimum_holds : schulz2016BernoulliOptimum := by
  apply le_antisymm
    (csInf_le bernoulliAdmissible_bddBelow fun _ hμ n ↦ two_point_error_le hμ n)
  refine le_csInf bernoulliAdmissible_nonempty fun C hC ↦ ?_
  obtain ⟨μ, hμ, h⟩ := esseenBernoulliAsymptoticLowerBound_holds
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, -, hn⟩ := h ε hε 0
  have h₁ := hn.trans (hC μ hμ n)
  have hn' : (0 : ℝ) < n.1 := Nat.cast_pos.mpr n.2
  rw [div_le_div_iff_of_pos_right (sqrt_pos.mpr hn'),
    mul_le_mul_iff_left₀ (thirdMoment_positive hμ.1)] at h₁
  linarith

end BerryEsseenWanted
