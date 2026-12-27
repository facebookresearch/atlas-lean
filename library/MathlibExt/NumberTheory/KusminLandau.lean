/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The Kusmin–Landau inequality

Weights on the vertical line of real part $1/2$ convert each summand into a difference.
Monotonicity then makes their total variation equal to the distance between the endpoints.
-/

namespace Real

open Complex (I)
open Finset

private noncomputable def midpointWeight (s : ℝ) : ℂ := (1 + I * (s : ℂ)) / 2

private lemma weight_dist {s t : ℝ} (h : t ≤ s) :
    ‖midpointWeight t - midpointWeight s‖ = (s - t) / 2 := by
  rw [show midpointWeight t - midpointWeight s = I * ((t - s : ℝ) : ℂ) / 2 by
    unfold midpointWeight
    push_cast
    ring]
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h)]
  norm_num

-- The center attached to point n can slide down the vertical line from height s to t.
-- At the actual step height it is also a center attached to the preceding point.
private lemma polygon_bound {N : ℕ} {z : ℕ → ℂ} {r : ℕ → ℝ} {b : ℝ}
    (hz : ∀ j, ‖z j‖ = 1) (hb : 0 ≤ b) (hr : AntitoneOn r (Set.Iio N))
    (hbounds : ∀ j < N, -b ≤ r j ∧ r j ≤ b)
    (hstep : ∀ j < N, midpointWeight (r j) * z j = z j + midpointWeight (r j) * z (j + 1)) :
    ‖∑ j ∈ range (N + 1), z j‖ ≤ 2 * ‖midpointWeight b‖ + b := by
  let S (n : ℕ) := ∑ j ∈ range n, z j
  have slide (n : ℕ) {s t : ℝ} (hts : t ≤ s) :
      ‖S n + midpointWeight t * z n‖ ≤ ‖S n + midpointWeight s * z n‖ + (s - t) / 2 := by
    calc
      _ = ‖(S n + midpointWeight s * z n) + (midpointWeight t - midpointWeight s) * z n‖ := by
        congr 1
        ring
      _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [norm_mul, hz, mul_one, weight_dist hts])
  have center (n : ℕ) (hn : n ≤ N) (t : ℝ) (ht : t ≤ b) (hprev : ∀ j < n, t ≤ r j) :
      ‖S n + midpointWeight t * z n‖ ≤ ‖midpointWeight b‖ + (b - t) / 2 := by
    induction n generalizing t with
    | zero => simpa [S, hz, norm_mul] using slide 0 ht
    | succ n ih =>
      have hn' : n < N := hn
      have h := ih (by omega) (r n) (hbounds n hn').2 fun j hj ↦
        hr (hj.trans hn') hn' hj.le
      have e : S (n + 1) + midpointWeight (r n) * z (n + 1) = S n + midpointWeight (r n) * z n := by
        rw [hstep n hn', show S (n + 1) = S n + z n from sum_range_succ z n, add_assoc]
      have h' := slide (n + 1) (hprev n (by omega))
      rw [e] at h'
      linarith
  have h := center N le_rfl (-b) (by linarith) fun j hj ↦ (hbounds j hj).1
  have he : midpointWeight (-b) + midpointWeight b = 1 := by
    unfold midpointWeight
    push_cast
    ring
  calc
    _ = ‖(S N + midpointWeight (-b) * z N) + midpointWeight b * z N‖ := by
      rw [sum_range_succ, add_assoc, ← add_mul, he, one_mul]
    _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul, hz, mul_one]; linarith)

private lemma cot_anti : AntitoneOn cot (Set.Ioo 0 π) := by
  have eq_tan (x : ℝ) : cot x = tan (π / 2 - x) := by
    rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, cot_eq_cos_div_sin]
  have mem {x : ℝ} (h : x ∈ Set.Ioo 0 π) : π / 2 - x ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    ⟨by linarith [h.2], by linarith [h.1]⟩
  intro x hx y hy hxy
  rw [eq_tan, eq_tan]
  exact strictMonoOn_tan.monotoneOn (mem hy) (mem hx) (sub_le_sub_left hxy _)

private lemma cot_reflect (x : ℝ) : cot (π - x) = -cot x := by
  rw [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, cot_eq_cos_div_sin]

private noncomputable abbrev phase (t : ℝ) := Complex.exp (2 * (π : ℂ) * I * (t : ℂ))

private lemma chord_length {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖1 - phase t‖ = 2 * sin (π * t) := by
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht) (mul_lt_of_lt_one_right pi_pos ht')
  rw [norm_sub_rev, show phase t = Complex.exp (I * ((2 * π * t : ℝ) : ℂ)) by
    unfold phase
    push_cast
    ring_nf, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * t / 2 = π * t by ring,
    Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) hs)]

private lemma weight_chord {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    midpointWeight (cot (π * t)) * (1 - phase t) = 1 := by
  have hn : 1 - phase t ≠ 0 := by
    apply norm_pos_iff.mp
    rw [chord_length ht ht']
    exact mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht)
      (mul_lt_of_lt_one_right pi_pos ht'))
  unfold midpointWeight
  rw [Complex.ofReal_cot, Complex.ofReal_mul, Complex.cot_pi_eq_exp_ratio]
  change (1 + I * ((phase t + 1) / (I * (1 - phase t)))) / 2 * (1 - phase t) = 1
  field_simp [Complex.I_ne_zero, hn]
  ring

-- The two end radii and the length of the vertical segment give one half-angle cotangent.
private lemma endpoint_budget {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    2 * ‖midpointWeight (cot (π * δ))‖ + cot (π * δ) = cot (π * δ / 2) := by
  have hpos := mul_pos pi_pos hδ
  have hlt := mul_lt_of_lt_one_right pi_pos hδ'
  have hs := sin_pos_of_pos_of_lt_pi hpos hlt
  have hh := sin_pos_of_pos_of_lt_pi (by linarith only [hpos] : 0 < π * δ / 2)
    (by linarith only [hpos, hlt])
  have hw := congrArg (fun w : ℂ ↦ ‖w‖) (weight_chord hδ hδ')
  change ‖midpointWeight (cot (π * δ)) * (1 - phase δ)‖ = ‖(1 : ℂ)‖ at hw
  rw [norm_mul, chord_length hδ hδ', norm_one] at hw
  have radius : 2 * ‖midpointWeight (cot (π * δ))‖ = 1 / sin (π * δ) :=
    (eq_div_iff hs.ne').mpr (by linarith only [hw])
  rw [radius, cot_eq_cos_div_sin, ← add_div, cot_eq_cos_div_sin,
    div_eq_div_iff hs.ne' hh.ne']
  set x := π * δ / 2
  rw [show π * δ = 2 * x by dsimp [x]; ring, cos_two_mul, sin_two_mul]
  ring

/-- **Kusmin–Landau inequality.** Let $a_0,\ldots,a_N$ be real phases and let
$0<\delta\le 1/2$. If their successive differences $a_{j+1}-a_j$ are nondecreasing
and lie in $[\delta,1-\delta]$ for $0\le j<N$, then
$$\left|\sum_{j=0}^N e^{2\pi i a_j}\right|\le \cot(\pi\delta/2).$$
The bound also applies to a single phase, for which the difference conditions are empty.

Source: [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory II: Primes and Sieves*
(§16.2, Theorem 16.5, p. 6)][montgomeryVaughan2026primes]. -/
public theorem kusmin_landau {N : ℕ} {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hmono : MonotoneOn (fun j ↦ a (j + 1) - a j) (Set.Iio N))
    (hgap : ∀ j < N, a (j + 1) - a j ∈ Set.Icc δ (1 - δ)) :
    ‖∑ j ∈ range (N + 1), Complex.exp (2 * (π : ℂ) * I * (a j : ℂ))‖ ≤ cot (π * δ / 2) := by
  let g (j : ℕ) := a (j + 1) - a j
  have angle {u : ℝ} (hl : δ ≤ u) (hu : u ≤ 1 - δ) : π * u ∈ Set.Ioo 0 π :=
    ⟨mul_pos pi_pos (hδ.trans_le hl), mul_lt_of_lt_one_right pi_pos (by linarith)⟩
  have anti {x y : ℝ} (hx : δ ≤ x) (hy : y ≤ 1 - δ) (hxy : x ≤ y) :
      cot (π * y) ≤ cot (π * x) :=
    cot_anti (angle hx (hxy.trans hy)) (angle (hx.trans hxy) hy)
      (mul_le_mul_of_nonneg_left hxy pi_pos.le)
  have hreflect : cot (π * (1 - δ)) = -cot (π * δ) := by rw [mul_sub, mul_one, cot_reflect]
  refine (polygon_bound (N := N) (z := fun j ↦ phase (a j)) (r := fun j ↦ cot (π * g j))
    (b := cot (π * δ)) ?_ ?_ ?_ ?_ ?_).trans_eq (endpoint_budget hδ (by linarith))
  · intro j
    simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · have h := anti le_rfl le_rfl (by linarith : δ ≤ 1 - δ)
    linarith [hreflect]
  · intro j hj k hk hjk
    exact anti (hgap j hj).1 (hgap k hk).2 (hmono hj hk hjk)
  · intro j hj
    exact ⟨hreflect ▸ anti (hgap j hj).1 le_rfl (hgap j hj).2,
      anti le_rfl (hgap j hj).2 (hgap j hj).1⟩
  · intro j hj
    have hw := weight_chord (hδ.trans_le (hgap j hj).1)
      ((hgap j hj).2.trans_lt (by linarith))
    have he : phase (g j) * phase (a j) = phase (a (j + 1)) := by
      unfold phase g
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [← he]
    change midpointWeight (cot (π * g j)) * phase (a j) = _
    linear_combination phase (a j) * hw

end Real
