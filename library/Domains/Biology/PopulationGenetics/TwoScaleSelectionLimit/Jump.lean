/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Generator
import Mathlib.Tactic.LinearCombination

/-!
# Centered powers of the empirical averages

A jump changes only one group, so its fourth power is controlled by its second power times
an extra factor of order `m⁻²`. This yields bounds uniform in the centering configuration.
-/

open MeasureTheory Filter Topology Set
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {m n : ℕ+} {w σ ρ : ℝ}

private lemma accelerated_linear (x : Configuration m n) (F G H : Configuration m n → ℝ)
    (a b : ℝ) (h : ∀ y, H y - H x = a * (F y - F x) + b * (G y - G x)) :
    accelerated w σ ρ H x = a * accelerated w σ ρ F x + b * accelerated w σ ρ G x := by
  simp only [accelerated, particleGenerator, h]
  rw [← mul_assoc a, mul_comm a, mul_assoc, ← mul_assoc b, mul_comm b, mul_assoc,
    ← mul_add, mul_add a, mul_add b, add_add_add_comm]
  congr 2
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma accelerated_mono (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (x : Configuration m n) (F G : Configuration m n → ℝ)
    (h : ∀ i z, F (Function.update x i z) - F x ≤ G (Function.update x i z) - G x) :
    accelerated w σ ρ F x ≤ accelerated w σ ρ G x := by
  refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ => ?_)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)) (Nat.cast_nonneg _)
  · have hn : ((x i).val : ℝ) ≤ n.val := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
    have hsub := sub_nonneg.mpr hn
    exact add_le_add (mul_le_mul_of_nonneg_left (h i _) (by positivity))
      (mul_le_mul_of_nonneg_left (h i _) (by positivity))
  · have hi := (position n (x i)).property.1
    exact mul_le_mul_of_nonneg_left (h j _) (by positivity)

/-- The accelerated drift of the squared empirical average centered at any `c` is twice
the centered value times its drift plus the rate of squared jumps. -/
public lemma accelerated_sq (w σ ρ : ℝ) (f : ℝ → ℝ) (x : Configuration m n) (c : ℝ) :
    accelerated w σ ρ (fun y => (obs f y - c) ^ 2) x =
      2 * (obs f x - c) * accelerated w σ ρ (obs f) x + jumpSquare w σ ρ f x := by
  rw [← one_mul (jumpSquare w σ ρ f x)]
  apply accelerated_linear
  intro y
  ring

private lemma fourth_le (z d J : ℝ) (hd : |d| ≤ J) :
    (z + d) ^ 4 - z ^ 4 ≤ 4 * z ^ 3 * d + (8 * z ^ 2 + 3 * J ^ 2) * d ^ 2 := by
  have hsq : d ^ 2 ≤ J ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hd 2
  nlinarith [sq_nonneg (d * (z - d)), mul_le_mul_of_nonneg_right hsq (sq_nonneg d)]

private lemma accelerated_fourth (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (f : ℝ → ℝ) (x : Configuration m n) (c J : ℝ)
    (hJ : ∀ i z, |obs f (Function.update x i z) - obs f x| ≤ J) :
    accelerated w σ ρ (fun y => (obs f y - c) ^ 4) x ≤
      4 * (obs f x - c) ^ 3 * accelerated w σ ρ (obs f) x +
        (8 * (obs f x - c) ^ 2 + 3 * J ^ 2) * jumpSquare w σ ρ f x := by
  let a := 4 * (obs f x - c) ^ 3
  let b := 8 * (obs f x - c) ^ 2 + 3 * J ^ 2
  let H := fun y : Configuration m n => a * obs f y + b * (obs f y - obs f x) ^ 2
  refine (accelerated_mono hw hσ hρ x _ H ?_).trans_eq
    (accelerated_linear x (obs f) (fun y => (obs f y - obs f x) ^ 2) H a b
      (by intro y; unfold H; ring))
  intro i z
  have h := fourth_le (obs f x - c) _ _ (hJ i z)
  unfold H a b
  linear_combination h

private lemma power_bound {A B D d b v : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hd : |d| ≤ D) (hb : |b| ≤ B) (hv : |v| ≤ B) (r : ℝ) :
    2 * d * b + v ≤ 2 * D * B + B ∧
    4 * d ^ 3 * b + (8 * d ^ 2 + 3 * (A * r) ^ 2) * v ≤
      (4 * D * B + 8 * B + 3 * A ^ 2 * B) * (d ^ 2 + r ^ 2) := by
  have hdb : d * b ≤ D * B := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul hd hb (abs_nonneg _) hD)
  have hv' := (abs_le.mp hv).2
  constructor
  · linarith
  · have h₁ := mul_le_mul_of_nonneg_left hdb (sq_nonneg d)
    have h₂ := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ 8 * d ^ 2 + 3 * (A * r) ^ 2)
    linarith only [h₁, h₂, (by positivity : 0 ≤ (4 * D * B + 8 * B) * r ^ 2),
      (by positivity : 0 ≤ A ^ 2 * B * d ^ 2)]

variable {p q : ℕ → ℕ+} {θ : ℝ} {f : ℝ → ℝ}

private lemma generator_bounds (w σ ρ : ℝ)
    (hp : Tendsto (fun k => (p k : ℕ)) atTop atTop)
    (hq : Tendsto (fun k => (q k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (q k : ℝ) / (p k : ℝ)) atTop (𝓝 θ))
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ x : Configuration (p k) (q k),
      |accelerated w σ ρ (obs f) x| ≤ B ∧ |jumpSquare w σ ρ f x| ≤ B := by
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_drift w θ σ ρ hf).continuousOn
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_varianceRate w θ hf.continuousOn).continuousOn
  refine ⟨1 + (|A| + |B|), by positivity, ?_⟩
  filter_upwards [drift_uniform w θ σ ρ hq hr hf 1 zero_lt_one,
    jumpSquare_uniform w θ σ ρ hp hq hr hf 1 zero_lt_one] with k ha hb x
  simp only [Real.norm_eq_abs] at hA hB
  have aux (a b : ℝ) (h : |a - b| ≤ 1) (h' : |b| ≤ |A| + |B|) : |a| ≤ 1 + (|A| + |B|) := by
    simpa using (abs_sub_le a b 0).trans (add_le_add h (by simpa using h'))
  exact ⟨aux _ _ (ha x) ((hA _ (mem_univ _)).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right (abs_nonneg _)))),
    aux _ _ (hb x) ((hB _ (mem_univ _)).trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))))⟩

/-- For nonnegative rates `w, σ, ρ`, positive sizes `p, q` tending to infinity with
`q/p → θ`, and a `C²` test on `[0,1]`, one positive constant eventually bounds the drift
of the centered square and bounds the drift of the centered fourth power divided by the
centered square plus `1/p²`, for all current and centering configurations. -/
public theorem centered_powers (hw : 0 ≤ w) (hσ : 0 ≤ σ) (hρ : 0 ≤ ρ)
    (hp : Tendsto (fun k => (p k : ℕ)) atTop atTop)
    (hq : Tendsto (fun k => (q k : ℕ)) atTop atTop)
    (hr : Tendsto (fun k => (q k : ℝ) / (p k : ℝ)) atTop (𝓝 θ))
    (hf : ContDiffOn ℝ 2 f (Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ x y : Configuration (p k) (q k),
      accelerated w σ ρ (fun z => (obs f z - obs f y) ^ 2) x ≤ C ∧
      accelerated w σ ρ (fun z => (obs f z - obs f y) ^ 4) x ≤
        C * ((obs f x - obs f y) ^ 2 + ((p k : ℝ)⁻¹) ^ 2) := by
  obtain ⟨B, hB, hb⟩ := generator_bounds w σ ρ hp hq hr hf
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_pairing hf.continuousOn).continuousOn
  simp only [Real.norm_eq_abs] at hK hL
  let A := |K| + |K|
  let D := |L| + |L|
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max 1 (max (2 * D * B + B) (4 * D * B + 8 * B + 3 * A ^ 2 * B)), by positivity, ?_⟩
  filter_upwards [hb] with k hk x y
  have hd : |obs f x - obs f y| ≤ D := (abs_sub _ _).trans (add_le_add
    ((hL _ (mem_univ _)).trans (le_abs_self L)) ((hL _ (mem_univ _)).trans (le_abs_self L)))
  obtain ⟨h₂, h₄⟩ := power_bound (A := A) hB hD hd (hk x).1 (hk x).2 (p k : ℝ)⁻¹
  rw [accelerated_sq]
  refine ⟨h₂.trans (le_max_of_le_right (le_max_left _ _)), ?_⟩
  refine (accelerated_fourth hw hσ hρ f x (obs f y) (A * (p k : ℝ)⁻¹) ?_).trans
    (h₄.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)))
  intro i z
  rw [obs_update, div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p k : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add
    ((hK _ (position (q k) z).property).trans (le_abs_self K))
    ((hK _ (position (q k) (x i)).property).trans (le_abs_self K)))) (by positivity)

end Domains.Biology.PopulationGenetics.TwoScaleSelection
