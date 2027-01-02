/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.LayerMoment

/-!
# Restriction-sensitive fourth moment of a Fourier truncation

Adding one rank layer costs a fixed factor in the fourth moment. Its squared energy and that
of the preceding truncation are each bounded by the squared energy of the enlarged truncation.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)
local notation "rk " X:arg => finrank 𝔽₂ (LinearMap.range X)

private noncomputable local instance instTruncMap (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

private lemma cutoff_succ {p q : ℕ} (f : HomV p q → ℝ) (d : ℕ) (T : HomV p q) :
    shortcodeLowProjection f (d + 1) T = shortcodeLowProjection f d T + rankLayer f (d + 1) T := by
  classical
  simp only [shortcodeLowProjection, rankLayer, frequencySeries, finsum_eq_sum_of_fintype,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  by_cases h : rk X ≤ d
  · simp [h, Nat.le_succ_of_le h, show rk X ≠ d + 1 by omega]
  · by_cases he : rk X = d + 1
    · simp [he]
    · simp [h, he, show ¬rk X ≤ d + 1 by omega]

private lemma cutoff_energy {p q : ℕ} (f : HomV p q → ℝ) (d : ℕ) :
    homMoment 2 (shortcodeLowProjection f d) + homMoment 2 (rankLayer f (d + 1)) =
      homMoment 2 (shortcodeLowProjection f (d + 1)) := by
  classical
  have hp (g : HomV p q → ℝ) : homMoment 2 g = ∑ X, shortcodeCoeff g X ^ 2 := by
    simpa only [homMoment, finsum_eq_sum_of_fintype] using shortcode_parseval g
  simp only [hp, rankLayer, shortcodeCoeff_frequencySeries, shortcodeCoeff_lowProjection,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro X _
  by_cases h : rk X ≤ d
  · simp [h, Nat.le_succ_of_le h, show rk X ≠ d + 1 by omega]
  · by_cases he : rk X = d + 1
    · simp [he]
    · simp [h, he, show ¬rk X ≤ d + 1 by omega]

private lemma fourth_add (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a-b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

private lemma moment_add {p q : ℕ} (f g : HomV p q → ℝ) :
    homMoment 4 (fun T ↦ f T + g T) ≤ 8 * (homMoment 4 f + homMoment 4 g) := by
  simp_rw [homMoment_eq_expect]
  rw [← expect_add_distrib, mul_expect]
  exact expect_le_expect fun T _ ↦ fourth_add _ _

/-- **Binary global fourth-moment estimate.** For every cutoff $D$ there is a constant
$C_D>0$, independent of the dimensions $p,q$. If $f$ is a real function on binary maps
$\mathbb F_2^p\to\mathbb F_2^q$ and all affine restrictions through order $D$ have square mean
at most $\delta>0$, its projection $g$ to ranks at most $D$ satisfies
$\mathbb E[g^4]\le C_D\delta\mathbb E[g^2]$. No quantitative growth rate for $C_D$ is asserted.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorem 5, binary case)][ellis2022linear]. -/
theorem binary_global_fourth_moment (D : ℕ) : ∃ C > (0 : ℝ), ∀ (p q : ℕ) (f : HomV p q → ℝ)
    (δ : ℝ), 0 < δ → CoordGlobal f D δ → homMoment 4 (shortcodeLowProjection f D) ≤
      C * δ * homMoment 2 (shortcodeLowProjection f D) := by
  classical
  induction D with
  | zero =>
    obtain ⟨C, hC, hc⟩ := pure_rank_fourth_moment 0
    refine ⟨C, hC, fun p q f δ hδ hf ↦ ?_⟩
    have he : shortcodeLowProjection f 0 = rankLayer f 0 := by
      funext T; simp [shortcodeLowProjection, rankLayer, frequencySeries]
    rw [he]
    exact hc p q f δ hδ hf
  | succ d ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨B, hB, hb⟩ := pure_rank_fourth_moment (d + 1)
    refine ⟨8 * (A + B), by positivity, ?_⟩
    intro p q f δ hδ hf
    let a := shortcodeLowProjection f d
    let b := rankLayer f (d + 1)
    have h1 := ha p q f δ hδ (fun u v π i T hs hi hr ↦ hf u v π i T hs hi (by omega))
    have h2 := hb p q f δ hδ hf
    have h3 := moment_add a b
    have he : shortcodeLowProjection f (d + 1) = (fun T ↦ a T + b T) := funext (cutoff_succ f d)
    have h0 (z : HomV p q → ℝ) : 0 ≤ homMoment 2 z := by
      rw [homMoment_eq_expect]; exact expect_nonneg fun T _ ↦ sq_nonneg _
    rw [← cutoff_energy, he]
    apply h3.trans
    change homMoment 4 a ≤ A * δ * homMoment 2 a at h1
    change homMoment 4 b ≤ B * δ * homMoment 2 b at h2
    change 8 * (homMoment 4 a + homMoment 4 b) ≤ 8 * (A + B) * δ * (homMoment 2 a + homMoment 2 b)
    nlinarith only [h1, h2, mul_nonneg (mul_nonneg hA.le hδ.le) (h0 b),
      mul_nonneg (mul_nonneg hB.le hδ.le) (h0 a)]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
