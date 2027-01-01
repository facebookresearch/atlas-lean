/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Klartag's construction of lattice sphere packings

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
The statement is taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.KlartagPacking` —
klartag_packing (manifest `manifests/problems/klartag_packing.toml`, rev 1, submitter Junyan Xu,
status active) — distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. The statement was moved into the `MathlibExt.Geometry.KlartagPackingWanted`
namespace, stripped of its evaluation marker and quantified directly over positive dimensions
`Fin n` with `0 < n` instead of the source's shifted `Fin (n + 1)` indexing. A Lean proof has
been added.
-/

module

public import Mathlib
import MathlibExt.Analysis.InnerProductSpace.PowerIteration
import MathlibExt.NumberTheory.IntegerTranslatePackingBallAndCube

/-!
# Klartag's lattice packing theorem

Perturb a positive quadratic form in a symmetric traceless direction, keeping its values
fixed at short vectors. A backward recursion bounds the cost of freezing these vectors.
It suffices to average over the two signs of an orthonormal basis of the allowed directions.
All the sets used in this averaging argument are finite.

Write `q(x) = ‖T x‖²`. The volume of the open ellipsoid `q < 1` is the unit ball volume
divided by `|det T|`. Each perturbation gains at least `δ` in log volume. With `j` steps
remaining, the potential charges each short vector at least a weight growing with
`j`. Thus the fraction of directions lost to the constraints is small early in the evolution,
and its cumulative effect on the volume estimate stays bounded independently of the horizon.
The leading rate comes from the identity `variance n * dim n = 1 - 1/n`.

## References

* Boaz Klartag. Lattice packing of spheres in high dimensions using a stochastically evolving
  ellipsoid. https://arxiv.org/abs/2504.05042
* https://gilkalai.wordpress.com/2025/04/09/boaz-klartag-striking-new-lower-bounds-for-sphere-packing-in-high-dimensions/
* https://www.quantamagazine.org/new-sphere-packing-record-stems-from-an-unexpected-source-20250707/
-/

noncomputable section

namespace MathlibExt.Geometry.KlartagPackingWanted.Geometry.KlartagPacking

open Finset Filter Real Metric MeasureTheory
open scoped Topology RealInnerProductSpace

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### The radial cost and its second differences -/

private def cost (n q : ℝ) : ℝ := max (n + 2 - n * q) 0 ^ 3

private def diff (F : ℝ → ℝ) (q h : ℝ) : ℝ :=
  F (q * (1 + h)) + F (q * (1 - h)) - 2 * F q

private def Regular (F : ℝ → ℝ) : Prop :=
  ∀ q h : ℝ, 0 ≤ diff F q h ∧ ∀ z : ℝ, |z| ≤ 1 → diff F q (h * z) ≤ z ^ 2 * diff F q h

private lemma cubic_diff (a v : ℝ) :
    max (a + v) 0 ^ 3 + max (a - v) 0 ^ 3 - 2 * max a 0 ^ 3 =
      6 * max a 0 * v ^ 2 + max (|v| - |a|) 0 ^ 3 := by
  suffices ∀ u : ℝ, 0 ≤ u → max (a + u) 0 ^ 3 + max (a - u) 0 ^ 3 - 2 * max a 0 ^ 3 =
      6 * max a 0 * u ^ 2 + max (u - |a|) 0 ^ 3 by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]; exact this _ hv
    · rw [abs_of_nonpos hv, ← neg_sq v, ← this _ (neg_nonneg.mpr hv), sub_neg_eq_add,
        ← sub_eq_add_neg, add_comm]
  intro u hu
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_left (add_nonneg ha hu)]
    rcases le_total a u with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_right (by linarith : a - u ≤ 0),
      sub_neg_eq_add, add_comm u]; ring

private lemma regular_cost (n : ℝ) : Regular (cost n) := by
  intro q h
  let a := n + 2 - n * q
  let v := n * q * h
  have eq (t : ℝ) : diff (cost n) q t =
      6 * max a 0 * (n * q * t) ^ 2 + max (|n * q * t| - |a|) 0 ^ 3 := by
    rw [← cubic_diff, diff, cost, cost, cost, add_comm]
    unfold a
    ring_nf
  rw [eq]
  refine ⟨by positivity, fun z hz ↦ ?_⟩
  rw [eq, ← mul_assoc _ h, mul_pow, abs_mul, mul_add]
  apply add_le_add (by exact le_of_eq (by ring))
  let b := max (|v| - |a|) 0
  have hb : 0 ≤ b := le_max_right _ _
  have hl : max (|v| * |z| - |a|) 0 ≤ b * |z| := by
    refine max_le ?_ (by positivity)
    calc
      _ ≤ (|v| - |a|) * |z| := by nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg a)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z)
  calc
    _ ≤ (b * |z|) ^ 3 := pow_le_pow_left₀ (le_max_right _ _) hl _
    _ = z ^ 2 * b ^ 3 * |z| := by rw [← sq_abs z]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hz

private lemma Regular.scaled {F : ℝ → ℝ} (hf : Regular F) (r : ℝ) :
    Regular (fun q ↦ F (q * r)) := by
  intro q h
  simpa only [diff, mul_right_comm q r] using hf (q * r) h

private lemma Regular.add {F G : ℝ → ℝ} (hf : Regular F) (hg : Regular G) :
    Regular (fun q ↦ F q + G q) := by
  intro q h
  have eq (t : ℝ) : diff (fun q ↦ F q + G q) q t = diff F q t + diff G q t := by
    unfold diff; ring
  rw [eq]
  refine ⟨add_nonneg (hf q h).1 (hg q h).1, fun z hz ↦ ?_⟩
  rw [eq, mul_add]
  exact add_le_add ((hf q h).2 z hz) ((hg q h).2 z hz)

private lemma Regular.mul {F : ℝ → ℝ} (hf : Regular F) {c : ℝ} (hc : 0 ≤ c) :
    Regular (fun q ↦ c * F q) := by
  intro q h
  have eq (t : ℝ) : diff (fun q ↦ c * F q) q t = c * diff F q t := by unfold diff; ring
  rw [eq]
  refine ⟨mul_nonneg hc (hf q h).1, fun z hz ↦ ?_⟩
  rw [eq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hf q h).2 z hz) hc

private def avg (p h : ℝ) (F : ℝ → ℝ) (q : ℝ) : ℝ :=
  (1 - p) * F q + (p / 2) * (F (q * (1 + h)) + F (q * (1 - h)))

private lemma regular_avg {p h : ℝ} {F : ℝ → ℝ} (hf : Regular F) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Regular (avg p h F) :=
  (hf.mul (sub_nonneg.mpr hp')).add
    (((hf.scaled (1 + h)).add (hf.scaled (1 - h))).mul (by positivity : 0 ≤ p / 2))

private lemma avg_eq (p h : ℝ) (F : ℝ → ℝ) (q : ℝ) :
    avg p h F q = F q + p / 2 * diff F q h := by unfold avg diff; ring

/-! ### Choosing a step size

The loss in the leading growth rate must be arbitrarily small. We use the second derivative
test at 1, with a little slack, for both the determinant and the two counting exponents.
-/

private lemma local_quad {f g : ℝ → ℝ} {b k : ℝ}
    (hf : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt f (g x) x) (hg : HasDerivAt g b 1) (hk : b < 2 * k) :
    ∀ᶠ x in 𝓝 (1 : ℝ), f x ≤ f 1 + g 1 * (x - 1) + k * (x - 1) ^ 2 := by
  let F := fun x ↦ f x - g 1 * (x - 1) - k * (x - 1) ^ 2
  let G := fun x ↦ g x - g 1 - k * (2 * (x - 1))
  have H : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt F (G x) x := by
    filter_upwards [hf] with x hx
    have hd := (hasDerivAt_id' x).sub_const 1
    simpa [F, G] using! (hx.sub (hd.const_mul (g 1))).sub ((hd.pow 2).const_mul k)
  have hG : HasDerivAt (deriv F) (b - k * 2) 1 := by
    have aux : HasDerivAt G (b - k * 2) 1 := by
      simpa [G] using! (hg.sub_const (g 1)).sub
        ((((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul 2).const_mul k)
    exact aux.congr_of_eventuallyEq (H.mono fun _ h ↦ h.deriv)
  have hF := H.self_of_nhds
  have hmax := isLocalMax_of_deriv_deriv_neg (f := F) (x₀ := 1) (by rw [hG.deriv]; linarith)
    (by simp [hF.deriv, G]) hF.continuousAt
  filter_upwards [show ∀ᶠ x in 𝓝 (1 : ℝ), F x ≤ F 1 from hmax] with x hx
  simp only [F, sub_self, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    sub_zero] at hx
  linarith

private def variance (n : ℝ) : ℝ := 2 / (n * (n + 2))

private def moment (a h : ℝ) : ℝ := ((1 + h) ^ (-a) + (1 - h) ^ (-a)) / 2 - 1

private lemma local_moment {a d s b : ℝ} (hs : 0 < s) (hb : s * a * (a + 1) < 2 * (b * d)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), s * moment a h ≤ b * (d * h ^ 2) := by
  let k := b * d / s
  have hk : -a * (-a - 1) < 2 * k := by
    rw [show 2 * k = 2 * (b * d) / s by unfold k; ring, lt_div_iff₀ hs]
    linarith
  have hf : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt (fun y : ℝ ↦ y ^ (-a)) (-a * x ^ (-a - 1)) x :=
    (eventually_ne_nhds one_ne_zero).mono fun _ h ↦ hasDerivAt_rpow_const (.inl h)
  have hg : HasDerivAt (fun x : ℝ ↦ -a * x ^ (-a - 1)) (-a * (-a - 1)) 1 := by
    simpa using (hasDerivAt_rpow_const (p := -a - 1) (.inl one_ne_zero)).const_mul (-a)
  have H := local_quad hf hg hk
  have hp : Tendsto (fun h : ℝ ↦ 1 + h) (𝓝 0) (𝓝 1) := by
    simpa using! (continuousAt_const.add (continuousAt_id' (y := (0 : ℝ))) :
      ContinuousAt (fun h : ℝ ↦ 1 + h) 0).tendsto
  have hm : Tendsto (fun h : ℝ ↦ 1 - h) (𝓝 0) (𝓝 1) := by
    simpa using! (continuousAt_const.sub (continuousAt_id' (y := (0 : ℝ))) :
      ContinuousAt (fun h : ℝ ↦ 1 - h) 0).tendsto
  filter_upwards [hp.eventually H, hm.eventually H] with h h₁ h₂
  simp only [one_rpow, mul_one] at h₁ h₂
  have hmom : moment a h ≤ k * h ^ 2 := by unfold moment; linarith
  calc
    _ ≤ s * (k * h ^ 2) := by gcongr
    _ = _ := by unfold k; field_simp

private structure Step (n ε : ℝ) where
  h : ℝ
  δ : ℝ
  pos : 0 < h
  small : h * (n + 1) ≤ 1
  lt : h < 1
  gain : 0 < δ
  bound : δ ≤ 1
  log_le : ∀ x : ℝ, |x| ≤ 1 → log (1 + h * x) ≤ h * x - 2 * δ * x ^ 2
  main : variance n * moment (n / 2) h ≤ (1 + ε) * δ
  error : variance n * moment (n / 4) h ≤ (7 / 20) * δ

private lemma variance_bounds {n : ℝ} (hn : 4 ≤ n) :
    0 < variance n ∧ variance n ≤ 1 / 2 := by
  have : 0 < n := by linarith
  unfold variance
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

private lemma step_nonempty {n ε : ℝ} (hn : 4 ≤ n) (he : 0 < ε) (he' : ε ≤ 1 / 100) :
    Nonempty (Step n ε) := by
  have hn' : 0 < n := by linarith
  let d := (1 - ε / 4) / 4
  have hd : 0 < d := by unfold d; linarith
  have hf : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt log x⁻¹ x :=
    (eventually_ne_nhds one_ne_zero).mono fun _ h ↦ hasDerivAt_log h
  have hg : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-1) 1 := by
    simpa using! (hasDerivAt_id' (1 : ℝ)).inv one_ne_zero
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff.mp
    (local_quad hf hg (k := -2 * d) (by unfold d; linarith))
  have hs := (variance_bounds hn).1
  have h₁ := local_moment (a := n / 2) (d := d) (b := 1 + ε) hs (by
    rw [show variance n * (n / 2) * (n / 2 + 1) = 1 / 2 by unfold variance; field_simp]
    unfold d; nlinarith)
  have h₂ := local_moment (a := n / 4) (d := d) (b := 7 / 20) hs (by
    have : variance n * (n / 4) * (n / 4 + 1) ≤ 1 / 6 := by
      unfold variance; field_simp; nlinarith
    unfold d; linarith)
  have H : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 / (n + 1) ∧ h < r ∧ 0 < h := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / (n + 1) by positivity),
      Ioo_mem_nhdsGT hr] with h hh hr' using ⟨hh.2, hr'.2, hh.1⟩
  obtain ⟨h, ⟨hm, herr⟩, hsmall, hr', hpos⟩ :=
    (((h₁.and h₂).filter_mono nhdsWithin_le_nhds).and H).exists
  have hsm : h * (n + 1) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hsmall).le
  have hlt : h < 1 := by nlinarith
  refine ⟨⟨h, d * h ^ 2, hpos, hsm, hlt, by positivity,
    (mul_le_of_le_one_left (sq_nonneg _) (by unfold d; linarith : d ≤ 1)).trans
      (by nlinarith), ?_, hm, herr⟩⟩
  intro x hx
  have H := hlog (y := 1 + h * x) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right hpos.le hx).trans_lt hr')
  rw [log_one, inv_one] at H
  linarith

/-! ### Backward recursion -/

private def weight (δ : ℝ) (j : ℕ) : ℝ := (1 + δ / 8) ^ j

private lemma weight_one {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 1 ≤ weight δ j :=
  one_le_pow₀ (by linarith : 1 ≤ 1 + δ / 8)

private lemma weight_succ (δ : ℝ) (j : ℕ) :
    weight δ (j + 1) = weight δ j * (1 + δ / 8) := pow_succ _ _

private lemma weight_inc {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : weight δ j ≤ weight δ (j + 1) := by
  rw [weight_succ]
  exact le_mul_of_one_le_right (by linarith [weight_one hδ j]) (by linarith)

private def prob (n w : ℝ) : ℝ := variance n * (1 + 1 / (16 * w))

private lemma prob_bounds {n w : ℝ} (hn : 4 ≤ n) (hw : 1 ≤ w) :
    0 ≤ prob n w ∧ prob n w ≤ 1 := by
  obtain ⟨hs, hs'⟩ := variance_bounds hn
  have hw' : 0 < w := by linarith
  have h : 1 / (16 * w) ≤ 1 / 16 := by gcongr; linarith
  unfold prob
  exact ⟨by positivity, by nlinarith⟩

variable {n ε : ℝ}

private def potential (s : Step n ε) : ℕ → ℝ → ℝ
  | 0 => cost n
  | j + 1 => fun q ↦ avg (prob n (weight s.δ (j + 1))) s.h (potential s j) q +
      (weight s.δ (j + 1) - weight s.δ j) * cost n q

private lemma potential_spec (s : Step n ε) (hn : 4 ≤ n) (j : ℕ) :
    Regular (potential s j) ∧ ∀ q, weight s.δ j * cost n q ≤ potential s j q := by
  induction j with
  | zero => exact ⟨regular_cost n, by simp [weight, potential]⟩
  | succ j ih =>
    obtain ⟨hp, hp'⟩ := prob_bounds hn (weight_one s.gain (j + 1))
    rw [potential]
    refine ⟨(regular_avg ih.1 hp hp').add
      ((regular_cost n).mul (sub_nonneg.mpr (weight_inc s.gain j))), fun q ↦ ?_⟩
    simp only [avg_eq]
    linarith [ih.2 q, mul_nonneg (div_nonneg hp zero_le_two) (ih.1 q s.h).1]

/- Work in log-volume coordinates: a shift by `L` scales lengths by `exp (L/n)`. -/
private def radial (n L x : ℝ) : ℝ := exp (-2 * L / n) * x

private def Envelope {ι : Type} (S : Finset ι) (r : ι → ℝ) (n : ℝ) (F : ℝ → ℝ)
    (A B : ℝ) : Prop :=
  ∀ L, ∑ v ∈ S, F (radial n L (r v)) ≤ A * exp L + B * exp (L / 2)

variable {ι : Type} {S : Finset ι} {r : ι → ℝ} {A B : ℝ} {F : ℝ → ℝ}

private lemma Envelope.scale (H : Envelope S r n F A B) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    Envelope S r n (fun q ↦ F (q * x)) (A * x ^ (-(n / 2))) (B * x ^ (-(n / 4))) := by
  intro L
  have eq (u : ℝ) : radial n L u * x = radial n (L - n / 2 * log x) u := by
    unfold radial
    rw [show -2 * (L - n / 2 * log x) / n = -2 * L / n + log x by field_simp; ring,
      exp_add, exp_log hx]; ring
  simp_rw [eq]
  apply (H _).trans_eq
  rw [rpow_def_of_pos hx, rpow_def_of_pos hx, mul_assoc A, mul_assoc B, ← exp_add, ← exp_add]
  ring_nf

private lemma Envelope.average (H : Envelope S r n F A B) (hn : 0 < n) {h p : ℝ} (hh : 0 < h)
    (hh' : h < 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Envelope S r n (avg p h F) (A * (1 + p * moment (n / 2) h))
      (B * (1 + p * moment (n / 4) h)) := by
  intro L
  have h₁ := H.scale hn (by positivity : 0 < 1 + h) L
  have h₂ := H.scale hn (sub_pos.mpr hh') L
  simp only [avg, sum_add_distrib, ← mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left (H L) (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (div_nonneg hp zero_le_two))).trans_eq
  unfold moment; ring

private def upper (w X : ℝ) : ℝ := 2 * exp X - w

private lemma upper_step {w w' X Y δ z : ℝ} (hw : 1 ≤ w) (hw' : w' = w * (1 + δ / 8))
    (hδ : 0 < δ) (hX : w ≤ exp X) (hY : δ / 4 ≤ Y - X) (hz : z ≤ Y - X) :
    w' ≤ exp Y ∧ upper w X * (1 + z) + (w' - w) ≤ upper w' Y := by
  have hw0 : 0 ≤ w := by linarith
  have he := Real.add_one_le_exp (Y - X)
  have hw1 : 1 + δ / 4 ≤ exp (Y - X) := by linarith
  have hXY : exp X * exp (Y - X) = exp Y := by rw [← exp_add]; congr 1; ring
  have ha := mul_le_mul_of_nonneg_right hX (exp_pos (Y - X)).le
  have hb := mul_le_mul_of_nonneg_left hw1 hw0
  have hc := mul_le_mul_of_nonneg_left (by linarith : 1 + z ≤ exp (Y - X))
    (by linarith : 0 ≤ 2 * exp X - w)
  unfold upper
  constructor
  · linarith [mul_pos hδ (by linarith : 0 < w)]
  · linarith

private def leading (s : Step n ε) (j : ℕ) : ℝ :=
  (1 + ε) * (j * s.δ) + (1 - 1 / weight s.δ j)

private def secondary (s : Step n ε) (j : ℕ) : ℝ := 3 * (j * s.δ) / 8

private lemma rates (s : Step n ε) (he : 0 < ε) (he' : ε ≤ 1 / 100) (j : ℕ) :
    let p := prob n (weight s.δ (j + 1))
    s.δ / 4 ≤ leading s (j + 1) - leading s j ∧
    p * moment (n / 2) s.h ≤ leading s (j + 1) - leading s j ∧
    s.δ / 4 ≤ secondary s (j + 1) - secondary s j ∧
    p * moment (n / 4) s.h ≤ secondary s (j + 1) - secondary s j := by
  intro p
  have hδ := s.gain
  let w := weight s.δ (j + 1)
  have hw : 1 ≤ w := weight_one hδ _
  have hw' : 0 < w := by linarith
  have hv : 0 < weight s.δ j := by linarith [weight_one hδ j]
  have hdiff : leading s (j + 1) - leading s j = (1 + ε) * s.δ + s.δ / (8 * w) := by
    have aux : 1 / weight s.δ j - 1 / w = s.δ / (8 * w) := by
      field_simp
      rw [show w = _ from weight_succ s.δ j]; ring
    unfold leading; push_cast; unfold w at *; linarith
  have hdiff' : secondary s (j + 1) - secondary s j = 3 * s.δ / 8 := by
    unfold secondary; push_cast; ring
  rw [hdiff, hdiff']
  have hz : 0 ≤ 1 + 1 / (16 * w) := by positivity
  have hm (a b : ℝ) (h : variance n * moment a s.h ≤ b * s.δ) :
      p * moment a s.h ≤ b * s.δ * (1 + 1 / (16 * w)) := by
    change variance n * (1 + 1 / (16 * w)) * moment a s.h ≤ _
    rw [mul_right_comm (variance n)]
    exact mul_le_mul_of_nonneg_right h hz
  refine ⟨by nlinarith [show 0 < s.δ / (8 * w) by positivity], (hm _ _ s.main).trans ?_,
    by linarith, (hm _ _ s.error).trans ?_⟩
  · field_simp; nlinarith
  · field_simp; nlinarith

private lemma potential_bound (s : Step n ε) (hn : 4 ≤ n) (he : 0 < ε) (he' : ε ≤ 1 / 100)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (H : Envelope S r n (cost n) A B) (j : ℕ) :
    weight s.δ j ≤ exp (leading s j) ∧ weight s.δ j ≤ exp (secondary s j) ∧
    Envelope S r n (potential s j) (A * upper (weight s.δ j) (leading s j))
      (B * upper (weight s.δ j) (secondary s j)) := by
  induction j with
  | zero => norm_num [weight, leading, secondary, potential, upper]; exact H
  | succ j ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := rates s he he' j
    obtain ⟨hw₁, hX⟩ := upper_step (weight_one s.gain j) (weight_succ s.δ j) s.gain ih.1 h₁ h₂
    obtain ⟨hw₂, hY⟩ := upper_step (weight_one s.gain j) (weight_succ s.δ j) s.gain ih.2.1 h₃ h₄
    refine ⟨hw₁, hw₂, fun L ↦ ?_⟩
    obtain ⟨hp, hp'⟩ := prob_bounds hn (weight_one s.gain (j + 1))
    have ht := ih.2.2.average (by linarith) s.pos s.lt hp hp' L
    have hu := mul_le_mul_of_nonneg_left (H L) (sub_nonneg.mpr (weight_inc s.gain j))
    simp only [potential, sum_add_distrib, ← mul_sum]
    apply (add_le_add ht hu).trans
    linarith only [mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ A * exp L),
      mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ B * exp (L / 2))]

/-! ### Traceless perturbations

Use the product of the coordinate sets for the Euclidean space of matrices. Pairing a
matrix with `rankOne x` evaluates its quadratic form at `x`. Subtracting the scalar part
of `rankOne x` before applying Bessel's inequality saves the essential factor `1 - 1/n`.
-/

section Directions

variable {N : ℕ}

private abbrev Direction (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin N)

private def matrix (H : Direction N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ H (i, j)

private def rankOne (x : Space N) : Direction N := WithLp.toLp 2 fun ij ↦ x ij.1 * x ij.2

private def eye (N : ℕ) : Direction N := WithLp.toLp 2 fun ij ↦ if ij.1 = ij.2 then 1 else 0

private lemma pair_eye (H : Direction N) : ⟪H, eye N⟫ = (matrix H).trace := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, eye, matrix, Matrix.trace]

private lemma pair_rank (H : Direction N) (x : Space N) :
    ⟪H, rankOne x⟫ = ⟪x, (matrix H).toEuclideanLin x⟫ := by
  change _ = ⟪x, WithLp.toLp 2 ((matrix H).mulVec x.ofLp)⟫
  simp only [PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, rankOne,
    matrix, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

private lemma rank_sq (x : Space N) : ‖rankOne x‖ ^ 2 = (‖x‖ ^ 2) ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, rankOne, Fintype.sum_prod_type,
    norm_mul, mul_pow, sq (∑ _ : Fin N, _), sum_mul_sum]

private lemma rank_norm (x : Space N) : ‖rankOne x‖ = ‖x‖ ^ 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (rank_sq x)

private def tilt (H : Direction N) (x : Space N) := ⟪H, rankOne x⟫ / ‖x‖ ^ 2

private lemma tilt_bound {H : Direction N} (hH : ‖H‖ = 1) (x : Space N) : |tilt H x| ≤ 1 := by
  have h := abs_real_inner_le_norm H (rankOne x)
  rw [rank_norm, hH, one_mul] at h
  rw [tilt, abs_div]
  exact div_le_one_of_le₀ (h.trans (le_abs_self _)) (abs_nonneg _)

private lemma tilt_mul (H : Direction N) (x : Space N) :
    ‖x‖ ^ 2 * tilt H x = ⟪H, rankOne x⟫ := by
  by_cases hx : x = 0
  · simp [hx, pair_rank]
  · rw [tilt, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

private lemma bessel {m : ℕ} {H : Fin m → Direction N} (hN : 0 < (N : ℝ))
    (ho : Orthonormal ℝ H) (ht : ∀ i, ⟪H i, eye N⟫ = 0) (x : Space N) :
    ∑ i, tilt (H i) x ^ 2 ≤ 1 - 1 / (N : ℝ) := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hN : 0 < N)
  by_cases hx : x = 0
  · simp only [hx, tilt, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      div_zero, sum_const_zero]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hn |>.trans_eq one_div_one)
  let c := ‖x‖ ^ 2 / (N : ℝ)
  have he : ‖eye N‖ ^ 2 = (N : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, pair_eye]
    simp [matrix, eye, Matrix.trace]
  have hx' : ⟪rankOne x, eye N⟫ = ‖x‖ ^ 2 := by
    rw [pair_eye, EuclideanSpace.norm_sq_eq]
    simp [Matrix.trace, matrix, rankOne, Real.norm_eq_abs, sq]
  have hnorm : ‖rankOne x - c • eye N‖ ^ 2 = (1 - 1 / (N : ℝ)) * (‖x‖ ^ 2) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he,
      real_inner_smul_right, hx', rank_sq]
    unfold c; field_simp; ring
  have h := Orthonormal.sum_inner_products_le (rankOne x - c • eye N) (s := univ) ho
  simp only [inner_sub_right, real_inner_smul_right, ht, mul_zero, sub_zero, Real.norm_eq_abs,
    sq_abs, hnorm] at h
  simp only [tilt, div_pow, ← sum_div]
  exact (div_le_iff₀ (by positivity : 0 < (‖x‖ ^ 2) ^ 2)).mpr h

private lemma trace_square {H : Direction N} (hs : (matrix H).IsSymm) :
    (matrix H * matrix H).trace = ‖H‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hs.apply i j, Real.norm_eq_abs, sq_abs, sq]
  rfl

private lemma diagonalize {H : Direction N} (hs : (matrix H).IsSymm)
    (ht : ⟪H, eye N⟫ = 0) (hu : ‖H‖ = 1) :
    ∃ (b : OrthonormalBasis (Fin N) ℝ (Space N)) (e : Fin N → ℝ),
      LinearMap.toMatrix b.toBasis b.toBasis (matrix H).toEuclideanLin = Matrix.diagonal e ∧
      ∑ i, e i = 0 ∧ ∑ i, e i ^ 2 = 1 := by
  have ha := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs)
  have hn : Module.finrank ℝ (Space N) = N := by simp
  let b := ha.eigenvectorBasis hn
  let b₀ := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  let T := (matrix H).toEuclideanLin
  have h₀ : LinearMap.toMatrix b₀ b₀ T = matrix H := by
    unfold T b₀
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have h₁ := ha.toMatrix_eigenvectorBasis hn
  refine ⟨b, _, h₁, ?_, ?_⟩
  · rw [← Matrix.trace_diagonal, ← h₁, ← LinearMap.trace_eq_matrix_trace,
      LinearMap.trace_eq_matrix_trace ℝ b₀, h₀, ← pair_eye, ht]
  · simp_rw [sq]
    rw [← Matrix.trace_diagonal, ← Matrix.diagonal_mul_diagonal, ← h₁,
      ← LinearMap.toMatrix_comp, ← LinearMap.trace_eq_matrix_trace,
      LinearMap.trace_eq_matrix_trace ℝ b₀, LinearMap.toMatrix_comp b₀ b₀ b₀,
      h₀, trace_square hs, hu, one_pow]

private lemma diagonal_coord {T : Space N →ₗ[ℝ] Space N}
    {b : OrthonormalBasis (Fin N) ℝ (Space N)} {e : Fin N → ℝ}
    (h : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal e) (x : Space N) (i : Fin N) :
    ⟪b i, T x⟫ = e i * ⟪b i, x⟫ := by
  have he (j : Fin N) : T (b j) = e j • b j := by
    rw [← Matrix.toLin_toMatrix b.toBasis b.toBasis T, h]
    exact (hasEigenvector_toLin_diagonal e j b.toBasis).apply_eq_smul
  simpa using MathlibExt.Analysis.InnerProductSpace.PowerIteration.inner_pow_apply b he 1 i x

private lemma perturb (s : Step N ε) {H : Direction N} (hs : (matrix H).IsSymm)
    (ht : ⟪H, eye N⟫ = 0) (hu : ‖H‖ = 1) :
    ∃ T : Space N →ₗ[ℝ] Space N, 0 < T.det ∧ log T.det ≤ -s.δ ∧
      ∀ x, ‖T x‖ ^ 2 = ‖x‖ ^ 2 * (1 + s.h * tilt H x) := by
  obtain ⟨b, e, hdiag, he, he'⟩ := diagonalize hs ht hu
  have hle (i : Fin N) : |e i| ≤ 1 := by
    have hi := (single_le_sum (f := fun j ↦ e j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (mem_univ i)).trans_eq he'
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hpos (i : Fin N) : 0 < 1 + s.h * e i := by
    nlinarith [s.pos, s.lt, (abs_le.mp (hle i)).1]
  let g i := √(1 + s.h * e i)
  let T := Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal g)
  have hT : LinearMap.toMatrix b.toBasis b.toBasis T = Matrix.diagonal g :=
    LinearMap.toMatrix_toLin _ _ _
  have hdet : T.det = ∏ i, g i := by
    rw [← LinearMap.det_toMatrix b.toBasis, hT, Matrix.det_diagonal]
  have hg (i : Fin N) : 0 < g i := Real.sqrt_pos.2 (hpos i)
  refine ⟨T, hdet.symm ▸ prod_pos (fun i _ ↦ hg i), ?_, ?_⟩
  · rw [hdet, Real.log_prod (fun i _ ↦ (hg i).ne')]
    calc
      _ ≤ ∑ i, (s.h * e i - 2 * s.δ * e i ^ 2) / 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [show log (g i) = _ from Real.log_sqrt (hpos i).le]
        exact div_le_div_of_nonneg_right (s.log_le _ (hle i)) zero_le_two
      _ = -s.δ := by rw [← sum_div, sum_sub_distrib, ← mul_sum, ← mul_sum, he, he']; ring
  · intro x
    rw [mul_add, mul_one, mul_left_comm _ s.h, tilt_mul, pair_rank,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← b.sum_inner_mul_inner, ← b.sum_inner_mul_inner x x,
      ← b.sum_inner_mul_inner x ((matrix H).toEuclideanLin x), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm _ (T x), real_inner_comm _ x, diagonal_coord hT,
      diagonal_coord hdiag]
    have hsq : g i ^ 2 = 1 + s.h * e i := Real.sq_sqrt (hpos i).le
    linear_combination ⟪b i, x⟫ ^ 2 * hsq

private def dim (n : ℝ) : ℝ := (n - 1) * (n + 2) / 2

private abbrev Lower (N : ℕ) := Σ i : Fin N, Fin i.val

private def skew (H : Direction N) (p : Lower N) : ℝ :=
  let j : Fin N := ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩
  H (p.1, j) - H (j, p.1)

private lemma symm_of_skew {H : Direction N} (h : skew H = 0) : (matrix H).IsSymm := by
  have he (i j : Fin N) (hij : j < i) : H (i, j) = H (j, i) :=
    sub_eq_zero.mp (congrFun h ⟨i, ⟨j.val, hij⟩⟩)
  refine Matrix.ext fun i j ↦ ?_
  change H (j, i) = H (i, j)
  rcases lt_trichotomy i j with h' | h' | h'
  · exact he _ _ h'
  · rw [h']
  · exact (he _ _ h').symm

private def constraints (Z : Finset ι) (v : ι → Space N) :
    Direction N →ₗ[ℝ] (Lower N → ℝ) × ℝ × (Z → ℝ) where
  toFun H := (skew H, ⟪H, eye N⟫, fun i ↦ ⟪H, rankOne (v i)⟫)
  map_add' H G := by ext <;> simp [skew, inner_add_left]; ring
  map_smul' a H := by ext <;> simp [skew, real_inner_smul_left]; ring

private lemma directions (hN : 4 ≤ (N : ℝ)) (Z : Finset ι) (v : ι → Space N) :
    ∃ (m : ℕ) (H : Fin m → Direction N), dim N - Z.card ≤ (m : ℝ) ∧
      Orthonormal ℝ H ∧ ∀ i, (matrix (H i)).IsSymm ∧ ⟪H i, eye N⟫ = 0 ∧
        ∀ a ∈ Z, tilt (H i) (v a) = 0 := by
  let L := constraints Z v
  let b := stdOrthonormalBasis ℝ (LinearMap.ker L)
  refine ⟨_, _, ?_, b.orthonormal.comp_linearIsometry (LinearMap.ker L).subtypeₗᵢ, ?_⟩
  · have h := L.finrank_range_add_finrank_ker
    have hl := L.range.finrank_le
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at h
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_coe, Fintype.card_sigma] at hl
    simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ i)] at hl
    have hc := sum_range_id_mul_two N
    have hN' : 1 ≤ N := by exact_mod_cast (by linarith : 1 ≤ (N : ℝ))
    have hc' := congrArg Nat.cast (α := ℕ) (β := ℝ) hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN'] at hc'
    have h' : (Module.finrank ℝ L.range : ℝ) + Module.finrank ℝ L.ker = (N : ℝ) * N := by
      exact_mod_cast h
    have hl' : (Module.finrank ℝ L.range : ℝ) ≤ ((∑ i ∈ range N, i : ℕ) : ℝ) + (1 + Z.card) := by
      exact_mod_cast hl
    push_cast at hc' hl'
    unfold dim
    linarith
  · intro i
    have hm : L (b i) = 0 := (b i).property
    have hsym : skew (b i).val = 0 := congrArg Prod.fst hm
    have ht : ⟪(b i).val, eye N⟫ = 0 := congrArg (fun t ↦ t.2.1) hm
    refine ⟨symm_of_skew hsym, ht, fun a ha ↦ ?_⟩
    have he : ⟪(b i).val, rankOne (v a)⟫ = 0 := congrArg (fun t ↦ t.2.2 ⟨a, ha⟩) hm
    change ⟪(b i).val, rankOne (v a)⟫ / _ = 0
    rw [he, zero_div]

private lemma dimension_budget {m k w : ℝ} (hn : 4 ≤ n) (hw : 1 ≤ w)
    (hk : 0 ≤ k) (hf : k * w < dim n / 32) (hm : dim n - k ≤ m) :
    0 < m ∧ 1 - 1 / n ≤ m * prob n w := by
  have hn' : 0 < n := by linarith
  have hw' : 0 < w := by linarith
  have he : 1 - 1 / n = dim n * variance n := by unfold dim variance; field_simp
  have hkw : k ≤ k * w := le_mul_of_one_le_right hk hw
  refine ⟨by linarith, ?_⟩
  rw [he, prob, mul_left_comm m, mul_comm (dim n)]
  apply mul_le_mul_of_nonneg_left _ (variance_bounds hn).1.le
  calc
    dim n ≤ (dim n - k) * (1 + 1 / (16 * w)) := by field_simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

private lemma mean_cost {m : ℕ} {p h : ℝ} {H : Fin m → Direction N}
    (ho : Orthonormal ℝ H) (ht : ∀ i, ⟪H i, eye N⟫ = 0) (hr : Regular F)
    (hN : 0 < (N : ℝ)) (hm : 1 - 1 / (N : ℝ) ≤ m * p) (x : Space N) :
    ∑ i, diff F (‖x‖ ^ 2) (h * tilt (H i) x) ≤ ∑ _ : Fin m, p * diff F (‖x‖ ^ 2) h := by
  let q := ‖x‖ ^ 2
  calc
    _ ≤ ∑ i, tilt (H i) x ^ 2 * diff F q h :=
      sum_le_sum fun i _ ↦ (hr q h).2 _ (tilt_bound (ho.norm_eq_one i) x)
    _ ≤ _ := by
      rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((bessel hN ho ht x).trans hm) (hr q h).1

private lemma choose_direction (hN : 4 ≤ (N : ℝ)) {w : ℝ} (hw : 1 ≤ w)
    (S Z : Finset ι) (v : ι → Space N) (hf : Z.card * w < dim N / 32) (h : ℝ)
    (hr : Regular F) :
    ∃ H : Direction N, (matrix H).IsSymm ∧ ⟪H, eye N⟫ = 0 ∧ ‖H‖ = 1 ∧
      (∀ a ∈ Z, tilt H (v a) = 0) ∧
      ∑ a ∈ S, F (‖v a‖ ^ 2 * (1 + h * tilt H (v a))) ≤
        ∑ a ∈ S, avg (prob N w) h F (‖v a‖ ^ 2) := by
  obtain ⟨m, H, hm, ho, ht⟩ := directions hN Z v
  obtain ⟨hm', hp⟩ := dimension_budget hN hw (by positivity) hf hm
  let p := prob N w
  let q a := ‖v a‖ ^ 2
  have ha : (∑ i, ∑ a ∈ S, diff F (q a) (h * tilt (H i) (v a))) ≤
      ∑ _ : Fin m, ∑ a ∈ S, p * diff F (q a) h := by
    rw [sum_comm, sum_comm (s := univ) (t := S) (f := fun _ : Fin m ↦ fun a ↦ p * diff F (q a) h)]
    exact sum_le_sum fun a _ ↦ mean_cost ho (fun i ↦ (ht i).2.1) hr (by linarith) hp (v a)
  have hmn : 0 < m := by exact_mod_cast hm'
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le ⟨⟨0, hmn⟩, mem_univ _⟩ ha
  let f (D : Direction N) := ∑ a ∈ S, F (q a * (1 + h * tilt D (v a)))
  let M := ∑ a ∈ S, avg p h F (q a)
  have hav : f (H i) + f (-H i) ≤ 2 * M := by
    have eq (x : Space N) : 1 + h * tilt (-H i) x = 1 - h * tilt (H i) x := by
      simp [tilt, inner_neg_left, neg_div, sub_eq_add_neg]
    unfold f M q
    simp only [eq, avg_eq, sum_add_distrib, ← mul_sum]
    simp only [q, diff, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hi ⊢
    linarith
  obtain ⟨hs, htr, hz⟩ := ht i
  rcases le_or_gt (f (H i)) M with hgood | hbad
  · exact ⟨H i, hs, htr, ho.norm_eq_one i, hz, hgood⟩
  · refine ⟨-H i, hs.neg, by rw [inner_neg_left, htr, neg_zero],
      by rw [norm_neg, ho.norm_eq_one], fun a ha ↦ ?_, (show f (-H i) ≤ M by linarith)⟩
    rw [tilt, inner_neg_left, neg_div, ← tilt, hz a ha, neg_zero]

private lemma move (s : Step N ε) (hN : 4 ≤ (N : ℝ)) (j : ℕ) (S : Finset ι) (v : ι → Space N)
    (hmin : ∀ a ∈ S, 1 ≤ ‖v a‖ ^ 2)
    (hcheap : ∑ a ∈ S, potential s (j + 1) (‖v a‖ ^ 2) < dim N / 32) :
    ∃ T : Space N →ₗ[ℝ] Space N, 0 < T.det ∧ log T.det ≤ -s.δ ∧
      (∀ x, (1 - s.h) * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) ∧ (∀ a ∈ S, 1 ≤ ‖T (v a)‖ ^ 2) ∧
      ∑ a ∈ S, potential s j (‖T (v a)‖ ^ 2) < dim N / 32 := by
  classical
  let w := weight s.δ (j + 1)
  let Z := S.filter fun a ↦ (N : ℝ) * ‖v a‖ ^ 2 ≤ N + 1
  have hw : 1 ≤ w := weight_one s.gain _
  have hwp : 0 ≤ w := by linarith
  have hcost (q : ℝ) : 0 ≤ cost N q := by unfold cost; positivity
  have hb := (potential_spec s hN (j + 1)).2
  have hf : Z.card * w < dim N / 32 := by
    apply lt_of_le_of_lt _ hcheap
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum Z (fun a ↦ potential s (j + 1) (‖v a‖ ^ 2)) w ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · intro a ha
      apply le_trans _ (hb _)
      apply le_mul_of_one_le_right hwp
      exact one_le_pow₀ (le_max_of_le_left (by linarith [(mem_filter.mp ha).2]))
    · exact fun a _ _ ↦ (mul_nonneg hwp (hcost _)).trans (hb _)
  obtain ⟨H, hs, ht, hu, hz, hsum⟩ := choose_direction hN hw S Z v hf s.h (potential_spec s hN j).1
  obtain ⟨T, hpos, hdet, hT⟩ := perturb s hs ht hu
  have hlow (x : Space N) : (1 - s.h) * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [hT, mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [s.pos, (abs_le.mp (tilt_bound hu x)).1])
      (sq_nonneg _)
  refine ⟨T, hpos, hdet, hlow, ?_, ?_⟩
  · intro a ha
    by_cases hh : (N : ℝ) * ‖v a‖ ^ 2 ≤ N + 1
    · simpa [hT, hz a (mem_filter.mpr ⟨ha, hh⟩)] using hmin a ha
    apply le_trans _ (hlow _)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (N : ℝ))
    nlinarith [mul_nonneg (sub_nonneg.mpr s.lt.le) (sub_nonneg.mpr (le_of_not_ge hh)), s.small]
  · simp_rw [hT]
    apply lt_of_le_of_lt hsum
    refine lt_of_le_of_lt (sum_le_sum ?_) hcheap
    intro a _
    rw [potential]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (weight_inc s.gain j)) (hcost _))

private lemma iterate_moves (s : Step N ε) (hN : 4 ≤ (N : ℝ)) (j : ℕ) (S : Finset ι)
    (v : ι → Space N) (hmin : ∀ a ∈ S, 1 ≤ ‖v a‖ ^ 2)
    (hcheap : ∑ a ∈ S, potential s j (‖v a‖ ^ 2) < dim N / 32) :
    ∃ T : Space N →ₗ[ℝ] Space N, 0 < T.det ∧ log T.det ≤ -(j * s.δ) ∧
      (∀ x, (1 - s.h) ^ j * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2) ∧ ∀ a ∈ S, 1 ≤ ‖T (v a)‖ ^ 2 := by
  induction j generalizing v with
  | zero => exact ⟨LinearMap.id, by simp, by simp, by simp, hmin⟩
  | succ j ih =>
    obtain ⟨T, ht, hd, hl, hv, hc⟩ := move s hN j S v hmin hcheap
    obtain ⟨U, hu, he, hb, ha⟩ := ih (fun a ↦ T (v a)) hv hc
    refine ⟨U.comp T, ?_, ?_, fun x ↦ ?_, ha⟩
    · rw [LinearMap.det_comp]; exact mul_pos hu ht
    · rw [LinearMap.det_comp, Real.log_mul hu.ne' ht.ne', Nat.cast_succ]; linarith
    · rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hl _) (pow_nonneg (sub_nonneg.mpr s.lt.le) j)).trans
        (hb _)

end Directions

/-! ### Counting integer vectors

Count by disjoint open unit cubes. At large radii the boundary error costs only a constant
factor. At small radii use a dimension-dependent bound times the square root of the volume
scale. This second term will decay as the time horizon increases.
-/

section Count

variable {N : ℕ}

private abbrev Point (N : ℕ) := Fin N → ℤ

private def center (a : Point N) : Space N := WithLp.toLp 2 fun i ↦ (a i : ℝ)

private def vol (N : ℕ) : ℝ := volume.real (ball (0 : Space N) 1)

private lemma center_lower {a : Point N} (ha : a ≠ 0) : 1 ≤ ‖center a‖ := by
  have : NeZero N := ⟨fun h ↦ by subst N; exact ha (Subsingleton.elim _ _)⟩
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hp := (MathlibExt.NumberTheory.integer_translate_packing_ball_and_cube N _ hr).1.mpr le_rfl
  have h := (disjoint_ball_ball_iff hr hr).mp (hp ha)
  have h0 : center (0 : Point N) = 0 := by ext; simp [center]
  change 1 / 2 + 1 / 2 ≤ dist (center a) (center 0) at h
  simpa only [h0, dist_zero_right, add_halves] using h

private def cube (a : Point N) : Set (Space N) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (a i + 1))

private lemma cube_subset (a : Point N) {u : ℝ} (ha : ‖center a‖ ≤ u) :
    cube a ⊆ closedBall (0 : Space N) (u + N) := by
  intro x hx
  have h : ‖x - center a‖ ^ 2 ≤ (N : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        have hxi : (a i : ℝ) < x i ∧ x i < a i + 1 := hx i trivial
        change ‖x i - (a i : ℝ)‖ ^ 2 ≤ 1
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      _ = _ := by simp
  rw [mem_closedBall, dist_zero_right]
  have h' : (N : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N
  have hb : ‖x - center a‖ ≤ (N : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact (norm_le_norm_sub_add x (center a)).trans (by linarith)

private lemma vol_pos (N : ℕ) : 0 < vol N :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

private lemma count_cubes [NeZero N] (Z : Finset (Point N)) {u : ℝ} (hu : 0 < u)
    (hZ : ∀ a ∈ Z, ‖center a‖ ≤ u) : (Z.card : ℝ) ≤ (u + N) ^ N * vol N := by
  have hd := (MathlibExt.NumberTheory.integer_translate_packing_ball_and_cube N 1
    zero_lt_one).2.2.1
  have hd' : (↑Z : Set (Point N)).PairwiseDisjoint cube :=
    fun _ _ _ _ h ↦ (hd h).preimage WithLp.ofLp
  have hp := PiLp.volume_preserving_ofLp (Fin N)
  have hm (a : Point N) : MeasurableSet (Set.univ.pi fun i ↦ Set.Ioo (a i : ℝ) (a i + 1)) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ioo
  have hv (a : Point N) : volume (cube a) = 1 := by
    rw [cube, hp.measure_preimage (hm a).nullMeasurableSet, Real.volume_pi_Ioo]; simp
  have hl : (⋃ a ∈ Z, cube a) ⊆ closedBall (0 : Space N) (u + N) :=
    Set.iUnion₂_subset fun a ha ↦ cube_subset _ (hZ _ ha)
  have H := measureReal_mono (μ := volume) hl measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd' (fun a _ ↦ (hm a).preimage hp.measurable)
      (fun a _ ↦ by rw [hv]; simp), volume.addHaar_real_closedBall _ (by positivity)] at H
  simpa [measureReal_def, hv, vol] using H

private def remainder (N : ℕ) : ℝ := ((N : ℝ) ^ 2 + N) ^ N * vol N

private lemma remainder_nonneg (N : ℕ) : 0 ≤ remainder N := by
  have := vol_pos N
  unfold remainder; positivity

private lemma count_ball (hn : 0 < (N : ℝ)) (Z : Finset (Point N)) (h0 : ∀ a ∈ Z, a ≠ 0)
    (L : ℝ) (hZ : ∀ a ∈ Z, ‖center a‖ ≤ exp (L / N)) :
    (Z.card : ℝ) ≤ exp 1 * vol N * exp L + remainder N * exp (L / 2) := by
  have : NeZero N := ⟨(by exact_mod_cast hn : 0 < N).ne'⟩
  have hv := vol_pos N
  have hb := remainder_nonneg N
  rcases Z.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have hc := count_cubes Z (exp_pos _) hZ
  let u := exp (L / N)
  have hu : 1 ≤ u := (center_lower (h0 a ha)).trans (hZ _ ha)
  rcases le_total u ((N : ℝ) ^ 2) with h | h
  · have hL : 0 ≤ L := by
      have h1 : exp 0 ≤ exp (L / N) := (exp_zero ▸ hu : exp 0 ≤ u)
      simpa using (le_div_iff₀ hn).mp (exp_le_exp.mp h1)
    apply hc.trans
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (le_mul_of_one_le_right hb (one_le_exp (by positivity : 0 ≤ L / 2)))
    unfold remainder; gcongr
  · have hu' : u + N ≤ u * exp (1 / N) := by
      have h1 : (N : ℝ) ≤ u * (1 / N) := by
        rw [← mul_div_assoc, mul_one, le_div_iff₀ hn]
        simpa [sq] using h
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (1 / (N : ℝ))) (show 0 ≤ u by linarith)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply hc.trans
    calc
      _ ≤ (u * exp (1 / N)) ^ N * vol N := by gcongr
      _ = _ := by
        unfold u
        rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul, mul_div_cancel₀ L hn.ne',
          mul_div_cancel₀ 1 hn.ne']; ring

private def shell (L : ℝ) (k : ℕ) : ℝ := L + (3 - k) / 2

private lemma in_shell (hn : 0 < (N : ℝ)) (L : ℝ) (k : ℕ) (x : Space N)
    (hx : (N : ℝ) * radial N L (‖x‖ ^ 2) ≤ N + 3 - k) :
    ‖x‖ ≤ exp (shell L k / N) := by
  have h : radial N L (‖x‖ ^ 2) ≤ exp ((3 - k) / N) := by
    apply le_trans _ (add_one_le_exp _)
    apply le_of_mul_le_mul_left _ hn
    rw [mul_add, mul_div_cancel₀ _ hn.ne']; linarith
  have h' : ‖x‖ ^ 2 ≤ exp (shell L k / N) ^ 2 := by
    apply le_of_mul_le_mul_left _ (exp_pos (-2 * L / N))
    apply h.trans_eq
    rw [sq, ← exp_add, ← exp_add]
    unfold shell; congr 1; ring
  nlinarith [exp_pos (shell L k / N)]

private lemma cost_shells (hn : 0 < (N : ℝ)) (L : ℝ) (x : Space N) :
    cost N (radial N L (‖x‖ ^ 2)) ≤ ∑ k ∈ range (N + 4),
      if ‖x‖ ≤ exp (shell L k / N) then (k : ℝ) ^ 3 else 0 := by
  let y := (N : ℝ) + 2 - N * radial N L (‖x‖ ^ 2)
  change max y 0 ^ 3 ≤ _
  have hx (k : ℕ) (_ : k ∈ range (N + 4)) :
      0 ≤ if ‖x‖ ≤ exp (shell L k / N) then (k : ℝ) ^ 3 else 0 := by split <;> positivity
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, zero_pow (by decide : 3 ≠ 0)]; exact sum_nonneg hx
  let k := ⌊y⌋₊ + 1
  have hk : (k : ℝ) ≤ y + 1 := by simpa [k] using Nat.floor_le hy
  have hk' : y ≤ (k : ℝ) := by simpa [k] using (Nat.lt_floor_add_one y).le
  have hkN : k ∈ range (N + 4) := by
    apply mem_range.mpr
    have : (k : ℝ) < N + 4 := by
      have hp : 0 ≤ (N : ℝ) * radial N L (‖x‖ ^ 2) := by unfold radial; positivity
      unfold y at hk; linarith
    exact_mod_cast this
  apply le_trans _ (single_le_sum hx hkN)
  rw [ite_eq_left (in_shell hn L k x (by unfold y at hk; linarith)), max_eq_left hy]
  exact pow_le_pow_left₀ hy hk' _

private def series (k : ℕ) := (k : ℝ) ^ 3 * exp (-1 / 4) ^ k

private lemma series_nonneg (k : ℕ) : 0 ≤ series k := by unfold series; positivity

private lemma series_summable : Summable series := by
  apply summable_pow_mul_geometric_of_norm_lt_one
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_lt_one_iff]
  norm_num

private def factor : ℝ := exp 3 * ∑' k, series k

private lemma factor_nonneg : 0 ≤ factor := mul_nonneg (exp_pos _).le (tsum_nonneg series_nonneg)

private lemma shell_bound (N k : ℕ) (L : ℝ) :
    (exp 1 * vol N * exp (shell L k) + remainder N * exp (shell L k / 2)) * (k : ℝ) ^ 3 ≤
    (exp 3 * vol N * exp L + exp 3 * remainder N * exp (L / 2)) * series k := by
  have hv := vol_pos N
  have hb := remainder_nonneg N
  have hk : 0 ≤ (k : ℝ) := by positivity
  have h₁ : exp 1 * exp (shell L k) ≤ exp 3 * exp L * exp (-1 / 4) ^ k := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]; unfold shell; linarith
  have h₂ : exp (shell L k / 2) ≤ exp 3 * exp (L / 2) * exp (-1 / 4) ^ k := by
    rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; unfold shell; linarith
  unfold series
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ vol N * (k : ℝ) ^ 3),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ remainder N * (k : ℝ) ^ 3)]

private lemma count_cost (hn : 0 < (N : ℝ)) (Z : Finset (Point N)) (h0 : ∀ a ∈ Z, a ≠ 0) :
    Envelope Z (fun a ↦ ‖center a‖ ^ 2) N (cost N) (factor * vol N) (factor * remainder N) := by
  intro L
  have hv := vol_pos N
  have hb := remainder_nonneg N
  apply (sum_le_sum (fun a _ ↦ cost_shells hn L (center a))).trans
  rw [sum_comm]
  let C := exp 3 * vol N * exp L + exp 3 * remainder N * exp (L / 2)
  calc
    _ ≤ ∑ k ∈ range (N + 4), C * series k := by
      refine sum_le_sum fun k _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply le_trans _ (shell_bound N k L)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact count_ball hn _ (fun a ha ↦ h0 _ (mem_filter.mp ha).1) _
        (fun a ha ↦ (mem_filter.mp ha).2)
    _ ≤ C * ∑' k, series k := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (series_summable.sum_le_tsum _ (fun k _ ↦ series_nonneg k)) (by unfold C; positivity)
    _ = _ := by unfold C factor; ring

/-! ### The initial scale

First take a long enough time horizon to suppress the counting error. Only then choose
the step size: the excess in the leading exponent times the horizon must stay bounded.
-/

private lemma small_error {u : ℝ} (hu : 0 < u) (B D : ℝ) :
    ∃ U : ℝ, 0 < U ∧ D ≤ U ∧ ∀ t ≥ U, 2 * B * exp (D / 2 - t / 8) < u := by
  have ht : Tendsto (fun t : ℝ ↦ 2 * B * exp (D / 2 - t / 8)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (show (0 : ℝ) < 8 by norm_num))
    have h := H.const_mul (2 * B * exp (D / 2))
    simp only [Function.comp_def, id_eq, mul_zero] at h
    simpa only [sub_eq_add_neg, exp_add, mul_assoc] using h
  obtain ⟨U, hU⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hu))
  exact ⟨max 1 (max D U), by positivity, (le_max_left _ _).trans (le_max_right _ _),
    fun t ht ↦ hU _ ((le_max_right D U).trans ((le_max_right _ _).trans ht))⟩

private lemma select_steps (hn : 4 ≤ n) {U : ℝ} (hU : 0 < U) :
    ∃ (ε : ℝ) (s : Step n ε) (j : ℕ), 0 < ε ∧ ε ≤ 1 / 100 ∧
      U ≤ j * s.δ ∧ leading s j ≤ j * s.δ + 2 := by
  let e := min (1 / 100) (1 / (U + 1))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 / 100 := min_le_left _ _
  obtain ⟨s⟩ := step_nonempty hn he he'
  let j := ⌈U / s.δ⌉₊
  have hδ := s.gain
  have hu : U ≤ j * s.δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hv : j * s.δ ≤ U + 1 := by
    have H := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hU hδ).le) hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne'] at H
    unfold j; linarith [s.bound]
  have hb : e * (U + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hw : 0 < weight s.δ j := by linarith [weight_one hδ j]
  refine ⟨e, s, j, he, he', hu, ?_⟩
  unfold leading
  linarith [mul_le_mul_of_nonneg_left hv he.le, one_div_pos.mpr hw]

private lemma scaled_bound {w X L C Y : ℝ} (hw : 1 ≤ w) (hc : 0 ≤ C) (h : X + L ≤ Y) :
    C * upper w X * exp L ≤ 2 * C * exp Y := by
  calc
    _ ≤ C * (2 * exp X) * exp L := by
      unfold upper; gcongr; linarith
    _ = 2 * C * exp (X + L) := by rw [exp_add]; ring
    _ ≤ _ := by gcongr

private lemma initial_cost (hn : 4 ≤ (N : ℝ)) {c D : ℝ} (hD : vol N * exp D = c * (N : ℝ) ^ 2)
    (hc : 2 * factor * exp 2 * c < 1 / 256) :
    ∃ (ε : ℝ) (s : Step N ε) (j : ℕ) (L : ℝ), L ≤ 0 ∧ L + j * s.δ = D ∧
      ∀ Z : Finset (Point N), (∀ a ∈ Z, a ≠ 0) →
        ∑ a ∈ Z, potential s j (radial N L (‖center a‖ ^ 2)) < dim N / 32 := by
  have hn' : 0 < (N : ℝ) := by linarith
  have hA := mul_nonneg factor_nonneg (vol_pos N).le
  have hB := mul_nonneg factor_nonneg (remainder_nonneg N)
  obtain ⟨U, hU, hu, herr⟩ := small_error (show 0 < (N : ℝ) ^ 2 / 256 by positivity)
    (factor * remainder N) D
  obtain ⟨ε, s, j, he, he', ht, hlead⟩ := select_steps hn hU
  let L := D - j * s.δ
  refine ⟨ε, s, j, L, by unfold L; linarith, by unfold L; ring, fun Z hZ ↦ ?_⟩
  have h := (potential_bound s hn he he' hA hB (count_cost hn' Z hZ) j).2.2 L
  have hw := weight_one s.gain j
  have hx := scaled_bound hw hA (show leading s j + L ≤ D + 2 by unfold L; linarith)
  have hy := scaled_bound hw hB (show secondary s j + L / 2 ≤ D / 2 - j * s.δ / 8 by
    unfold L secondary; linarith)
  have hlead' : 2 * (factor * vol N) * exp (D + 2) < (N : ℝ) ^ 2 / 256 := by
    rw [exp_add]
    calc
      _ = 2 * factor * exp 2 * (vol N * exp D) := by ring
      _ < _ := by rw [hD]; linarith [mul_lt_mul_of_pos_right hc (sq_pos_of_pos hn')]
  apply h.trans_lt
  unfold dim
  nlinarith [herr _ ht]

private lemma finite_test (N : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ Z : Finset (Point N), (∀ a ∈ Z, a ≠ 0) ∧
      ∀ a : Point N, a ≠ 0 → a ∉ Z → 1 ≤ d * ‖center a‖ ^ 2 := by
  let M := ⌈√(1 / d)⌉
  let f : Fin N → Set ℤ := fun _ ↦ Set.Icc (-M) M
  have hf : (Set.univ.pi f).Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine ⟨hf.toFinset.erase 0, fun _ ha ↦ (mem_erase.mp ha).1, ?_⟩
  intro a ha hnot
  by_contra! h
  have hb : ‖center a‖ ≤ √(1 / d) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [le_div_iff₀ hd, mul_comm]; exact h.le
  apply hnot
  refine mem_erase.mpr ⟨ha, hf.mem_toFinset.mpr (fun i _ ↦ ?_)⟩
  have hi : |(a i : ℝ)| ≤ (M : ℝ) :=
    (PiLp.norm_apply_le (center a) i).trans (hb.trans (Int.le_ceil _))
  exact abs_le.mp (by exact_mod_cast hi : |a i| ≤ M)

private lemma det_dilate (hn : 0 < (N : ℝ)) (L : ℝ) (T : Space N →ₗ[ℝ] Space N) :
    (exp (L / N) • T).det = exp L * T.det := by
  rw [LinearMap.det_smul, finrank_euclideanSpace, Fintype.card_fin, ← exp_nat_mul,
    mul_div_cancel₀ L hn.ne']

private lemma pack_large (hn : 4 ≤ (N : ℝ)) {c D : ℝ} (hD : vol N * exp D = c * (N : ℝ) ^ 2)
    (hc : 2 * factor * exp 2 * c < 1 / 256) :
    ∃ T : Space N →ₗ[ℝ] Space N, 0 < T.det ∧ log T.det ≤ -D ∧
      ∀ a : Point N, a ≠ 0 → 1 ≤ ‖T (center a)‖ ^ 2 := by
  have hn' : 0 < (N : ℝ) := by linarith
  obtain ⟨ε, s, j, L, hL, he, hcost⟩ := initial_cost hn hD hc
  obtain ⟨Z, hZ, hout⟩ := finite_test N (pow_pos (sub_pos.mpr s.lt) j)
  let α := exp (-L / N)
  let v (a : Point N) := α • center a
  have hα : 1 ≤ α := one_le_exp (div_nonneg (neg_nonneg.mpr hL) hn'.le)
  have hv (a : Point N) : ‖center a‖ ≤ ‖v a‖ := by
    unfold v α
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact le_mul_of_one_le_left (norm_nonneg _) hα
  have hmin (a : Point N) (ha : a ∈ Z) : 1 ≤ ‖v a‖ ^ 2 :=
    one_le_pow₀ ((center_lower (hZ _ ha)).trans (hv a))
  have hq (a : Point N) : ‖v a‖ ^ 2 = radial N L (‖center a‖ ^ 2) := by
    unfold v α radial
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq (exp _), ← exp_add]
    congr 2; ring
  obtain ⟨T, ht, hd, hl, hi⟩ := iterate_moves s hn j Z v hmin (by
    simp_rw [hq]; exact hcost _ hZ)
  have hdet : (α • T).det = exp (-L) * T.det :=
    det_dilate hn' (-L) T
  refine ⟨α • T, by rw [hdet]; positivity, ?_, fun a ha ↦ ?_⟩
  · rw [hdet, log_mul (exp_pos _).ne' ht.ne', log_exp]; linarith
  · rw [LinearMap.smul_apply, ← map_smul]
    by_cases h : a ∈ Z
    · exact hi _ h
    · apply (hout _ ha h).trans
      apply le_trans _ (hl (v a))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv a) _)
        (pow_nonneg (sub_nonneg.mpr s.lt.le) _)

/-! ### Normalizing the volume -/

private lemma exact_det (hn : 0 < (N : ℝ)) {D : ℝ} {T : Space N →ₗ[ℝ] Space N}
    (ht : 0 < T.det) (hd : log T.det ≤ -D)
    (hmin : ∀ a : Point N, a ≠ 0 → 1 ≤ ‖T (center a)‖ ^ 2) :
    ∃ U : Space N ≃ₗ[ℝ] Space N, U.toLinearMap.det = exp (-D) ∧
      ∀ a : Point N, a ≠ 0 → 1 ≤ ‖U (center a)‖ ^ 2 := by
  let L := -D - log T.det
  let U := exp (L / N) • T
  have he : U.det = exp (-D) := by
    rw [show U.det = _ from det_dilate hn L T]
    unfold L; rw [exp_sub, exp_log ht, div_mul_cancel₀ _ ht.ne']
  have hi : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    exact (exp_pos (-D)).ne' (he.symm.trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))
  refine ⟨LinearEquiv.ofBijective U ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩,
    he, fun a ha ↦ ?_⟩
  change 1 ≤ ‖U (center a)‖ ^ 2
  apply (hmin a ha).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold U
  rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (div_nonneg (sub_nonneg.mpr hd) hn.le))

private lemma volume_eq {c D : ℝ} (U : Space N ≃ₗ[ℝ] Space N)
    (hd : U.toLinearMap.det = exp (-D)) (hD : vol N * exp D = c * (N : ℝ) ^ 2) :
    (volume (U.symm.toLinearMap '' ball (0 : Space N) 1) : EReal) = c * N ^ 2 := by
  have he : U.symm.toLinearMap.det = exp D := by
    rw [LinearEquiv.det_coe_symm, hd, exp_neg, inv_inv]
  rw [volume.addHaar_image_linearMap, he, abs_of_pos (exp_pos _),
    ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le]
  change ((exp D * vol N : ℝ) : EReal) = _
  rw [mul_comm, hD, EReal.coe_mul, EReal.coe_pow, EReal.coe_natCast]

private lemma sole_point (U : Space N ≃ₗ[ℝ] Space N)
    (hmin : ∀ a : Point N, a ≠ 0 → 1 ≤ ‖U (center a)‖ ^ 2) :
    {v ∈ U.symm.toLinearMap '' ball (0 : Space N) 1 |
      ∀ i, v i ∈ Set.range ((↑) : ℤ → ℝ)} = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨⟨0, mem_ball_self zero_lt_one, map_zero _⟩, fun i ↦ ⟨0, by simp⟩⟩, ?_⟩
  rintro y ⟨⟨x, hx, hy⟩, hint⟩
  choose a ha using hint
  have h : center a = y := by ext i; exact ha i
  by_cases h0 : a = 0
  · rw [← h, h0]; ext; simp [center]
  have hv := hmin a h0
  rw [h, ← hy, LinearEquiv.coe_coe, U.apply_symm_apply] at hv
  rw [mem_ball, dist_zero_right] at hx
  nlinarith [norm_nonneg x]

private lemma constant_exists :
    ∃ c : ℝ, 0 < c ∧ 2 * factor * exp 2 * c < 1 / 256 ∧
      ∀ n : ℕ, 0 < n → n < 4 → c * (n : ℝ) ^ 2 ≤ vol n := by
  have h₁ := vol_pos 1
  have h₂ := vol_pos 2
  have h₃ := vol_pos 3
  have h₀ := factor_nonneg
  let C := 2 * factor * exp 2
  have hC : 0 ≤ C := by unfold C; positivity
  let c := min (1 / 256 / (C + 1)) (min (vol 1) (min (vol 2 / 4) (vol 3 / 9)))
  have hc : 0 < c := by unfold c; positivity
  have hcap : c * (C + 1) ≤ 1 / 256 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  refine ⟨c, hc, show C * c < 1 / 256 by linarith, ?_⟩
  have hl : c ≤ min (vol 1) (min (vol 2 / 4) (vol 3 / 9)) := min_le_right _ _
  simp only [le_min_iff] at hl
  intro n hn hn'
  interval_cases n <;> norm_num <;> linarith

end Count

-- The frozen declaration name repeats `Geometry`.
set_option linter.dupNamespace false in
/-- **Klartag's lattice packing theorem.** There is a real constant $c > 0$ such that for every
integer $n \ge 1$ there is a linear map $\varphi : \mathbb{R}^n \to \mathbb{R}^n$ for which the
ellipsoid $E = \varphi(B)$, the image of the open Euclidean unit ball $B$ about the origin, has
volume exactly $c n^2$ and the origin is the only point of $E$ whose coordinates are all integers.

The map $\varphi$ is not required to be invertible; a degenerate $\varphi$ would give volume $0$.

Source: see manifest Via leanprover/lean-eval@38361be, problem `klartag_packing`. -/
public theorem klartag_packing : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    let V := EuclideanSpace ℝ (Fin n)
    ∃ φ : V →ₗ[ℝ] V, let E := φ '' Metric.ball (0 : V) 1
      (MeasureTheory.volume E : EReal) = c * n ^ 2 ∧
      {v ∈ E | ∀ i, v i ∈ Set.range ((↑) : ℤ → ℝ)} = {0} := by
  obtain ⟨c, hc, hcap, hsmall⟩ := constant_exists
  refine ⟨c, hc, fun N hN ↦ ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let D := log (c * (N : ℝ) ^ 2 / vol N)
  have hv := vol_pos N
  have hD : vol N * exp D = c * (N : ℝ) ^ 2 := by
    unfold D; rw [exp_log (by positivity), mul_div_cancel₀ _ hv.ne']
  have hp : ∃ T : Space N →ₗ[ℝ] Space N, 0 < T.det ∧ log T.det ≤ -D ∧
      ∀ a : Point N, a ≠ 0 → 1 ≤ ‖T (center a)‖ ^ 2 := by
    rcases lt_or_ge N 4 with h | h
    · have hd : D ≤ 0 := log_nonpos (by positivity) ((div_le_one hv).mpr (hsmall N hN h))
      exact ⟨LinearMap.id, by simp, by simp [hd], fun _ ha ↦ one_le_pow₀ (center_lower ha)⟩
    · exact pack_large (by exact_mod_cast h) hD hcap
  obtain ⟨T, ht, hd, hmin⟩ := hp
  obtain ⟨U, hu, hsep⟩ := exact_det hn ht hd hmin
  exact ⟨U.symm.toLinearMap, volume_eq U hu hD, sole_point U hsep⟩

end MathlibExt.Geometry.KlartagPackingWanted.Geometry.KlartagPacking
