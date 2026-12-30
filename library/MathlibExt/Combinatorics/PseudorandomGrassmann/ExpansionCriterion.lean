/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ChartAveraging
public import MathlibExt.Combinatorics.PseudorandomGrassmann.DensityTransfer
import MathlibExt.Combinatorics.PseudorandomGrassmann.ChartSize
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A fourth-moment criterion for Grassmann expansion

Globality on a space of linear maps uses uniform square means on affine restrictions. For
indicators the square mean is exactly the corresponding restriction density.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset Filter
open MathlibExt.TheoryOfComputation.GrassmannZoomWanted

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)

/-- **Restriction globality of a real shortcode function.** For a real function on linear maps
$V=\mathbb F_2^p\to W=\mathbb F_2^q$, every restriction based at a linear map $T$ and subspaces
$P\subseteq V$, $B\subseteq W$ with $\dim P+\operatorname{codim}B\le D$ must have uniform square
mean at most $\delta$. The average is over all linear maps $H:V/P\to B$ at arguments
$x\mapsto Tx+H(x+P)$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Definition 62)][ellis2022linear]. -/
def RestrictionGlobal {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) (δ : ℝ) : Prop :=
  ∀ (P : Submodule 𝔽₂ (Vec p)) (B : Submodule 𝔽₂ (Vec q)) (T : HomV p q),
    finrank 𝔽₂ P + (q - finrank 𝔽₂ B) ≤ D →
      (∑ᶠ H, f (restrictionMap P B T H) ^ 2) / Nat.card ((Vec p ⧸ P) →ₗ[𝔽₂] B) ≤ δ

private lemma finite_maps {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module 𝔽₂ V]
    [Module 𝔽₂ W] [Finite V] [Finite W] : Finite (V →ₗ[𝔽₂] W) :=
  Finite.of_injective (fun F : V →ₗ[𝔽₂] W ↦ (F : V → W)) DFunLike.coe_injective

private lemma global_chart {k p q : ℕ} (e : (Vec p × Vec q) ≃ₗ[𝔽₂] Vec k)
    (S : Finset (GrVertex k p)) {D : ℕ} {ε : ℝ}
    (hS : (zoomInAndZoomOut k p).val.pseudorandom S D ε) :
    RestrictionGlobal (chartIndicator S e) D (4 * ε) := by
  classical
  intro P B T hr
  let instFin : Finite ((Vec p ⧸ P) →ₗ[𝔽₂] B) := finite_maps
  let instMaps := Fintype.ofFinite ((Vec p ⧸ P) →ₗ[𝔽₂] B)
  have hcount := restriction_density_le_of_pseudorandom P B e T hS hr
  rw [finsum_eq_sum_of_fintype]
  convert! hcount using 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [chartIndicator, ite_pow, Finset.sum_boole]

private lemma chart_mean_le {k p q : ℕ} (e : (Vec p × Vec q) ≃ₗ[𝔽₂] Vec k)
    (S : Finset (GrVertex k p)) : shortcodeCoeff (chartIndicator S e) 0 ≤
      4 * (S.card / (Fintype.card (GrVertex k p) : ℝ)) := by
  classical
  let instMaps := Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr 𝔽₂).toEquiv
  have hsub : (univ.filter fun T : HomV p q ↦ chartVertex e T ∈ S).card ≤ S.card :=
    card_le_card_of_injOn (chartVertex e) (fun T h ↦ (mem_filter.mp h).2)
      (chartVertex_injective e).injOn
  have hk : p + q = k := by simpa [finrank_prod] using e.finrank_eq
  have hn : (Fintype.card (GrVertex k p) : ℝ) ≤ 4 * 2 ^ (p * q) := by
    subst k
    have h := card_grVertex_le p q
    rw [Nat.card_eq_fintype_card, Nat.mul_comm q p] at h
    exact_mod_cast h
  have hv : 0 < Fintype.card (GrVertex k p) := Fintype.card_pos_iff.mpr ⟨chartVertex e 0⟩
  rw [shortcodeCoeff, finsum_eq_sum_of_fintype]
  simp only [traceSign, zero_comp, map_zero, ↓reduceIte, mul_one, chartIndicator, sum_boole]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by exact_mod_cast hv)]
  calc
    _ ≤ (S.card : ℝ) * Fintype.card (GrVertex k p) := by gcongr
    _ ≤ (S.card : ℝ) * (4 * 2 ^ (p * q)) := by gcongr
    _ = _ := by ring

open Classical in
/-- **Grassmann expansion from a uniform Boolean fourth-moment estimate.** Assume that for
 each natural $D$ some $C>0$ works in every pair of binary coordinate dimensions: for any
 indicator $f$ and $\delta>0$, restriction globality at $(D,\delta)$ implies that the rank
 truncation $g$ at $D$ satisfies $\mathbb E[g^4]\le C\delta\mathbb E[g^2]$. Then for every
 $0<\alpha<1$ there exist $\varepsilon>0$ and $r$ such that, for all sufficiently large
 $p$ and then all sufficiently large $k$, every nonempty vertex set in $\mathrm{Gr}(k,p)$ of
 size at most half and expansion at most $\alpha$ has density at least $\varepsilon$ on an
 interval of combined dimension and codimension at most $r$. The estimate is a hypothesis.
 The hypotheses $0<\alpha$ and $2|S|\le|\mathrm{Gr}(k,p)|$ match the source theorem; given the
 expansion and fourth-moment bounds, the proof needs only $\alpha<1$ and $S\ne\varnothing$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorems 5 and 6 and Hypothesis 3)][ellis2022linear]. -/
theorem grassmann_expansion_of_fourth_bound
    (hfour : ∀ D : ℕ, ∃ C > (0 : ℝ), ∀ (p q : ℕ) (f : HomV p q → ℝ) (δ : ℝ),
      0 < δ → (∀ T, f T = 0 ∨ f T = 1) → RestrictionGlobal f D δ →
      (∑ᶠ T, (shortcodeLowProjection f D T) ^ 4) / 2 ^ (p * q) ≤
        C * δ * ((∑ᶠ T, (shortcodeLowProjection f D T) ^ 2) / 2 ^ (p * q)))
    (α : ℝ) (hα : α ∈ Set.Ioo 0 1) :
    ∃ ε > 0, ∃ r, ∀ᶠ (ℓ : ℕ) (k : ℕ) in atTop, ∀ S : Finset (GrVertex k ℓ),
      (hS : S.Nonempty) → 2 * #S ≤ Fintype.card (GrVertex k ℓ) →
        Φ (Gr k ℓ) S hS ≤ α → ∃ (A B : Submodule 𝔽₂ (Fin k → 𝔽₂)), A ≤ B ∧
          letI a := finrank 𝔽₂ A; letI b := k - finrank 𝔽₂ B
          a + b ≤ r ∧ #(S ∩ SubGr k ℓ A B) / #(SubGr k ℓ A B) ≥ (ε : ℝ) := by
  classical
  let t := 1 - α
  have ht : 0 < t := sub_pos.mpr hα.2
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (show 0 < t / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have htail : 1 / (2 : ℝ) ^ (D + 1) < t / 4 := by
    apply lt_of_le_of_lt _ hD
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨C, hC, hbound⟩ := hfour D
  let ε := min (t / 16) ((t / 2) ^ 4 / (8 * C))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : C * (4 * ε) < (t / 2) ^ 4 := by
    have h := (le_div_iff₀ (show 0 < 8 * C by positivity)).mp
      (min_le_right (t / 16) ((t / 2) ^ 4 / (8 * C)))
    change ε * (8 * C) ≤ (t / 2) ^ 4 at h
    nlinarith only [h, show 0 < (t / 2) ^ 4 by positivity]
  refine ⟨ε, he, D, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with p hp
  filter_upwards [eventually_ge_atTop (p + 1)] with k hk
  intro S hS _hhalf hΦ
  let q := k - p
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨e, hμ, hret⟩ := exists_chart_retention (q := q) hp hq (by dsimp [q]; omega) S hS α hΦ
  by_contra hnone
  have hps : (zoomInAndZoomOut k p).val.pseudorandom S D ε := by
    apply ((zoomInAndZoomOut k p).property.2.2 S D ε).mpr
    intro A B hAB hd
    exact (lt_of_not_ge (fun hg ↦ hnone ⟨A, B, hAB, hd, hg⟩)).le
  let f := chartIndicator S e
  let μ := shortcodeCoeff f 0
  have hf (T : HomV p q) : f T = 0 ∨ f T = 1 := by unfold f chartIndicator; split <;> simp
  have hall := ((zoomInAndZoomOut k p).property.2.2 S D ε).mp hps ⊥ ⊤ bot_le (by simp)
  have hden : S.card / (Fintype.card (GrVertex k p) : ℝ) ≤ ε := by simpa [SubGr] using hall
  have hu : μ ≤ 4 * ε := (chart_mean_le e S).trans (mul_le_mul_of_nonneg_left hden (by norm_num))
  have hε : ε ≤ t / 16 := min_le_left _ _
  have hgap : t / 2 ≤ t - μ - 1 / (2 : ℝ) ^ (D + 1) := by linarith
  have hlow := (mul_le_mul_of_nonneg_left hgap hμ.le).trans
    (lowRankWeight_ge_of_retention f D t hf hret)
  have hupper := lowRankWeight_le_of_fourth_moment f hf D (C * (4 * ε)) (by positivity)
    (hbound p q f (4 * ε) (by positivity) hf (global_chart e S hps))
  have hpow := (pow_le_pow_left₀ (mul_nonneg hμ.le (by positivity)) hlow 4).trans hupper
  rw [mul_pow, mul_comm (μ ^ 4)] at hpow
  exact (not_lt_of_ge (le_of_mul_le_mul_right hpow (pow_pos hμ 4))) hsmall

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
