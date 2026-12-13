/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.RadiusLiminf

/-!
# Diagonal transformations preserving power series radii

Multiplying coefficients by weights of asymptotic root size one preserves every convergence
radius, including zero and infinity. Conversely, two probe series suffice to force that root
limit. The second probe uses a geometric coefficient wherever a weight vanishes: using the
ordinary totalized reciprocal alone would discard the evidence of these holes.
-/

public section

open FormalMultilinearSeries Filter
open scoped Topology ENNReal NNReal

namespace MathlibExt.RadiusWeights

variable {𝕂 : Type*} [RCLike 𝕂]

private noncomputable abbrev rad (u : ℕ → 𝕂) := (ofScalars 𝕂 u).radius
private noncomputable abbrev root (u : ℕ → 𝕂) (n : ℕ) : ℝ≥0∞ :=
  ((‖u n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)

private lemma growth (u : ℕ → 𝕂) : (rad u)⁻¹ = limsup (root u) atTop := by
  have hn (n : ℕ) : ‖ofScalars 𝕂 u n‖₊ = ‖u n‖₊ := NNReal.eq (ofScalars_norm 𝕂 u n)
  simpa only [hn] using (ofScalars 𝕂 u).radius_inv_eq_limsup

private lemma root_mul (u v : ℕ → 𝕂) : root (fun n ↦ u n * v n) = root u * root v := by
  funext n; simp [root, NNReal.mul_rpow]

/-- **A positive finite root limit scales the radius of every weighted power series.**
Let $w_n$ be real or complex weights and suppose $|w_n|^{1/n}\to r$ with $0<r<\infty$.
Multiplying each coefficient of any scalar power series by $w_n$ divides its radius by $r$,
including when the original radius is zero or infinite.

Source: proved here. -/
theorem radius_div_of_root_limit (w u : ℕ → 𝕂) (r : ℝ≥0) (hr : r ≠ 0)
    (hw : Tendsto (fun n ↦ ((‖w n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 r)) :
    (ofScalars 𝕂 (fun n ↦ u n * w n)).radius = (ofScalars 𝕂 u).radius / r := by
  change Tendsto (root w) atTop (𝓝 r) at hw
  have eq : limsup (root u * root w) atTop = limsup (root u) atTop * r := by
    apply le_antisymm
    · have hz : limsup (root w) atTop ≠ 0 := hw.limsup_eq ▸ ENNReal.coe_ne_zero.mpr hr
      have ht : limsup (root w) atTop ≠ ⊤ := hw.limsup_eq ▸ ENNReal.coe_ne_top
      simpa only [hw.limsup_eq] using (ENNReal.limsup_mul_le' (u := root u) (Or.inr ht) (Or.inr hz))
    · simpa only [hw.liminf_eq] using
        (ENNReal.le_limsup_mul (f := atTop) (u := root u) (v := root w))
  apply inv_injective; rw [growth, root_mul, eq, ← growth]
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inr (by simpa using hr)) (Or.inr (by simp)), inv_inv]

private noncomputable def probe (w : ℕ → 𝕂) (n : ℕ) : 𝕂 :=
  if w n = 0 then 2 ^ n else (w n)⁻¹

private lemma ones : rad (fun _ : ℕ ↦ (1 : 𝕂)) = 1 := by
  simpa using ofScalars_radius_eq_inv_of_tendsto 𝕂 (fun _ : ℕ ↦ (1 : 𝕂)) (r := 1)
    one_ne_zero (by simp)

private lemma tests_force_root (w : ℕ → 𝕂) (hw : 1 ≤ rad w) (hp : 1 ≤ rad (probe w)) :
    Tendsto (root w) atTop (𝓝 1) := by
  have up (u : ℕ → 𝕂) (h : 1 ≤ rad u) : limsup (root u) atTop ≤ 1 := by
    rw [← growth, ENNReal.inv_le_one]; exact h
  have small := eventually_lt_of_limsup_lt ((up _ hp).trans_lt (by norm_num : (1 : ℝ≥0∞) < 2))
  have nz : ∀ᶠ n in atTop, w n ≠ 0 := by
    filter_upwards [small, eventually_gt_atTop 0] with n hs hn hnw
    have norm2 : ‖(2 : 𝕂)‖₊ = 2 := by apply NNReal.eq; simp
    have en : (n : ℝ) ≠ 0 := by positivity
    simp only [root, probe, hnw, ite_true, nnNorm_pow, norm2, ← NNReal.rpow_natCast,
      ← NNReal.rpow_mul, mul_one_div_cancel en, NNReal.rpow_one] at hs
    norm_num at hs
  have reciprocal : ∀ᶠ n in atTop, (root (probe w) n)⁻¹ = root w n := by
    filter_upwards [nz] with n hn
    have a : ‖w n‖₊ ^ (1 / (n : ℝ)) ≠ 0 := (NNReal.rpow_pos (nnNorm_pos.mpr hn)).ne'
    simp only [root, probe, ite_eq_right hn, nnNorm_inv, NNReal.inv_rpow,
      ENNReal.coe_inv a, inv_inv]
  apply tendsto_of_le_liminf_of_limsup_le _ (up w hw)
  rw [← liminf_congr reciprocal, ← ENNReal.inv_limsup, ENNReal.one_le_inv]; exact up _ hp

/-- **Two probe series detect all radius-preserving coefficient weights.**
For real or complex weights $w_n$, multiplying coefficients by $w_n$ preserves the radius of
all scalar power series exactly when two particular series have radius at least one: the
series with coefficients $w_n$, and the one with coefficients $1/w_n$ at nonzero weights and
$2^n$ at zero weights. No nonvanishing hypothesis on the original weights is needed.

Source: proved here. -/
theorem preserves_radius_iff_two_probes (w : ℕ → 𝕂) :
    (∀ u : ℕ → 𝕂, (ofScalars 𝕂 (fun n ↦ u n * w n)).radius = (ofScalars 𝕂 u).radius) ↔
    1 ≤ (ofScalars 𝕂 w).radius ∧
      1 ≤ (ofScalars 𝕂 (fun n ↦ if w n = 0 then 2 ^ n else (w n)⁻¹)).radius := by
  constructor
  · intro H
    have a := H (fun _ ↦ 1); simp only [one_mul] at a
    refine ⟨(a.trans ones).ge, ?_⟩
    change 1 ≤ (ofScalars 𝕂 (probe w)).radius
    rw [← H (probe w)]
    apply le_trans (ones (𝕂 := 𝕂)).ge; apply FormalMultilinearSeries.radius_le_of_le
    intro n; simp only [ofScalars_norm]; by_cases h : w n = 0 <;> simp [probe, h]
  · rintro ⟨h, hp⟩ u
    simpa using radius_div_of_root_limit w u 1 one_ne_zero (tests_force_root w h hp)

/-- **Universal preservation of power series radii is equivalent to unit root growth.**
A real or complex sequence $w_n$ preserves every radius under coefficientwise multiplication
if and only if $|w_n|^{1/n}$ tends to one. Finitely many zero weights are allowed; no boundedness
of the weights or of the input coefficients is assumed.

Source: proved here. -/
theorem preserves_radius_iff_root_limit (w : ℕ → 𝕂) :
    (∀ u : ℕ → 𝕂, (ofScalars 𝕂 (fun n ↦ u n * w n)).radius = (ofScalars 𝕂 u).radius) ↔
    Tendsto (fun n ↦ ((‖w n‖₊ ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 1) := by
  constructor
  · intro H; obtain ⟨h, hp⟩ := (preserves_radius_iff_two_probes w).mp H
    exact tests_force_root w h hp
  · intro h u; simpa using radius_div_of_root_limit w u 1 one_ne_zero h

end MathlibExt.RadiusWeights
