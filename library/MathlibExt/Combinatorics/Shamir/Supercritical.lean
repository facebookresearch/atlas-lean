/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.ProcessReduction
public import MathlibExt.Combinatorics.Shamir.WeightBalance
import Mathlib.Tactic.Linarith

/-! # Existence of a matching above the threshold -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## The supercritical uniform triple system contains a perfect matching -/

section
open Filter Topology Finset Real

/-- **Perfect matchings above the triple-system threshold.** For each fixed $\varepsilon>0$,
the fraction of systems of $\lceil(1+\varepsilon)n\log n\rceil$ triples on $3n$ labelled
vertices that contain a perfect matching tends to one. The proof uses the coupled deletion process,
regularity before each deletion, and a uniform bound on the fraction of matchings lost in one
deletion. The finitely many infeasible layers have fraction zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Theorems 1.2 and 1.5)][kahn2023shamir]. -/
lemma supercritical_matching {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => perfectLayerProbability n ⌈(1 + ε) * n * log n⌉₊) atTop (𝓝 1) := by
  classical
  let M := fun n : ℕ => ⌈(1 + ε) * n * log n⌉₊
  obtain ⟨c, hc, r, hr₀, hr, hreg⟩ := process_regularity hε
  let f := min 1 (c / 16)
  let J := max (1 / f ^ 2) (2 / f ^ 3)
  have hJ : 0 ≤ J := (by positivity : (0 : ℝ) ≤ 1 / f ^ 2).trans (le_max_left ..)
  let a := fun n : ℕ => processAllowance J n (M n) / n
  have hsize (n : ℕ) : n * log n ≤ (M n : ℝ) := by
    apply le_trans _ (Nat.le_ceil ((1 + ε) * n * log n))
    have hnon := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (log_natCast_nonneg n)
    nlinarith only [mul_nonneg hε.le hnon]
  have ha : Tendsto a atTop (𝓝 0) := processAllowance_sublinear J M (Eventually.of_forall hsize)
  have hbal := weight_balance_tail ha hr (fun n => (hr₀ n).le) hc
    (by positivity : 0 ≤ exp 1 + 8) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 5)
  apply supercritical_of_failures hε hJ (fun n => degreeRegularity n c (exp 1 + 8) (r n))
  · apply hreg M
    filter_upwards [ceiling_layer_feasible hε] with n hcap
    exact ⟨hcap.1, Nat.le_ceil _, hcap.2⟩
  · filter_upwards [hbal, ceiling_layer_feasible hε, eventually_ge_atTop 1] with n hb hcap hn
    intro s hs
    let V := (univ : Finset (Vertex n))
    let K := V.powersetCard 3
    let j := K.card - s
    let L := K.powersetCard j
    have hK : K.card = (3 * n).choose 3 := by simp [K, V]
    change s < (3 * n).choose 3 - M n at hs
    have hlow : M n ≤ j := by dsimp only [j]; omega
    have hjpos := hcap.1.trans_le hlow
    have he := hb j (by simpa only [one_mul] using (hsize n).trans (Nat.cast_le.mpr hlow))
      ((Nat.sub_le K.card s).trans_eq hK)
    have hp : (n : ℝ) ^ (-(5 : ℝ)) = 1 / (n : ℝ) ^ (5 : ℕ) := by
      rw [rpow_neg (Nat.cast_nonneg _), one_div, show (n : ℝ) ^ (5 : ℝ) = (n : ℝ) ^ (5 : ℕ)
        from rpow_natCast ..]
    apply le_trans _ (he.trans_eq hp)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro H hH
    simp only [mem_filter] at hH ⊢
    obtain ⟨hL, hcount, hR, hnB⟩ := hH
    obtain ⟨hHK, hcard⟩ := mem_powersetCard.mp hL
    have hne : H.Nonempty := card_pos.mp (hcard ▸ hjpos)
    have hprof := profile_of_count hn H hne hHK hR hcount
    have hmin (x : Vertex n) : c * (j / (n : ℝ)) ≤ (degreeOf H {x} : ℝ) := by
      have hh := hR.1 x
      change H.card = j at hcard
      rwa [hcard] at hh
    exact ⟨hL, hprof, hmin, hnB⟩

end

end MathlibExt.Combinatorics.Shamir
