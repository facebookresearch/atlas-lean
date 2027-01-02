/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomMatrix.TracyWidom.EdgeSystem

import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

/-!
# Normalisation of the scaled edge system

Limits of the constants and of the comparison function attached to a finite Wishart matrix, as its
dimensions tend to infinity.

## Main results

* `tendsto_edgeEps`, `tendsto_edgeDel` : the small parameters tend to `0`.
* `tendsto_logComp` : the comparison function tends to the leading term of the Airy function.
* `tendsto_edgeCoeffLim` : the limit at `+∞` of the function `K` tends to `1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.Probability.TracyWidom

noncomputable section

private lemma edgeEps_cube_le (b j : ℕ) : edgeEps b j ^ 3 ≤ 4 / (j + 1) := by
  have h1 := shapeMean_pos b j
  have h2 := edgeCentre_pos b j
  have h3 := edgeScale_pos b j
  have h4 := edgeScale_cube b j
  have h5 := shapeMean_sq b j
  have hA := shapeA_pos b j
  have hB := shapeB_pos j
  have hAB : shapeB j ≤ shapeA b j := by
    have : (0:ℝ) ≤ b := by positivity
    unfold shapeA shapeB
    linarith
  have haB : shapeB j ≤ shapeMean b j := by
    refine le_of_sq_le_sq ?_ h1.le; rw [h5]; nlinarith
  have e1 : edgeEps b j ^ 3 = edgeCentre b j / shapeMean b j ^ 2 := by
    unfold edgeEps
    have : edgeScale b j ^ 3 = edgeCentre b j ^ 2 / shapeMean b j := by rw [← h4]; field_simp
    have e : (edgeScale b j ^ 2 / edgeCentre b j) ^ 3
        = (edgeScale b j ^ 3) ^ 2 / edgeCentre b j ^ 3 := by ring
    rw [e, this]; field_simp
  have hBj : shapeB j = (j : ℝ) + 1 := rfl
  rw [e1, ← hBj, div_le_div_iff₀ (by positivity) hB]
  have h6 : shapeMean b j ≤ shapeA b j := by
    refine le_of_sq_le_sq ?_ hA.le; rw [h5]; nlinarith
  have h7 : edgeCentre b j ≤ 4 * shapeA b j := by unfold edgeCentre; linarith
  rw [h5]; nlinarith

section Limits

variable {ι : Type*} {ℓ : Filter ι} {b j : ι → ℕ}

/-- Let the natural numbers `j_k` tend to `∞` along a filter and let the natural numbers `b_k` be
arbitrary. Then `edgeEps b_k j_k → 0`. -/
lemma tendsto_edgeEps (hj : Tendsto j ℓ atTop) :
    Tendsto (fun k => edgeEps (b k) (j k)) ℓ (𝓝 0) := by
  have h1 : Tendsto (fun k => (4:ℝ) / ((j k : ℝ) + 1)) ℓ (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hj))
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < η ^ 3 by positivity))] with k hk
  have h2 := (scaleRel (b k) (j k)).hε
  rw [Real.dist_eq, sub_zero, abs_of_pos h2]
  exact lt_of_pow_lt_pow_left₀ 3 hη.le ((edgeEps_cube_le _ _).trans_lt hk)

/-- Let the natural numbers `j_k` tend to `∞` along a filter and let the natural numbers `b_k` be
arbitrary. Then `edgeDel b_k j_k → 0`. -/
lemma tendsto_edgeDel (hj : Tendsto j ℓ atTop) :
    Tendsto (fun k => edgeDel (b k) (j k)) ℓ (𝓝 0) := by
  have h1 := ((tendsto_edgeEps (b := b) hj).pow 2).div_const 4
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at h1
  refine squeeze_zero (fun k => (scaleRel (b k) (j k)).hδ.le) (fun k => ?_) h1
  have := edgeDel_le (b k) (j k)
  linarith

-- Stirling's formula in logarithmic form.
private lemma log_factorial_eq {n : ℕ} (hn : n ≠ 0) : Real.log (n.factorial : ℝ)
    = Real.log (Stirling.stirlingSeq n) + 1 / 2 * Real.log (2 * n) + n * Real.log n - n := by
  have h1 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h2 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Stirling.stirlingSeq, Real.log_div h2.ne' (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_sqrt (by positivity), Real.log_pow, Real.log_div h1.ne'
    (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma tendsto_log_stirling {n : ι → ℕ} (hn : Tendsto n ℓ atTop) :
    Tendsto (fun k => Real.log (Stirling.stirlingSeq (n k))) ℓ (𝓝 (1 / 2 * Real.log Real.pi)) := by
  have h1 := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hn)
  rw [Real.log_sqrt Real.pi_pos.le] at h1
  have : Real.log Real.pi / 2 = 1 / 2 * Real.log Real.pi := by ring
  rw [this] at h1
  exact h1

-- The value of the potential part at the edge.
private lemma edge_value (b j : ℕ) :
    (edgeCentre b j / 2 - shapeMean b j) * Real.log (edgeCentre b j) -
    edgeCentre b j / 2
    - edgePot (shapeA b j) (shapeB j) (shapeMean b j) 1 = 1 / 2 *
        (shapeA b j * Real.log (shapeA b j))
      + 1 / 2 * (shapeB j * Real.log (shapeB j)) - (shapeA b j + shapeB j) / 2 := by
  have hA := shapeA_pos b j
  have hB := shapeB_pos j
  have ha := shapeMean_pos b j
  have h5 := shapeMean_sq b j
  have hs : edgeCentre b j = (√(shapeA b j) + √(shapeB j)) ^ 2 := by
    have e1 := Real.sq_sqrt hA.le
    have e2 := Real.sq_sqrt hB.le
    have e3 : shapeMean b j = √(shapeA b j) * √(shapeB j) := Real.sqrt_mul hA.le _
    unfold edgeCentre; rw [e3]; linear_combination -e1 - e2
  have hrA := Real.sqrt_pos.2 hA
  have hrB := Real.sqrt_pos.2 hB
  have e3 : shapeMean b j = √(shapeA b j) * √(shapeB j) := Real.sqrt_mul hA.le _
  have l1 : Real.log (1 + shapeMean b j * 1 / shapeA b j) = 1 / 2 * Real.log (edgeCentre b j)
      - 1 / 2 * Real.log (shapeA b j) := by
    have : 1 + shapeMean b j * 1 / shapeA b j = (√(shapeA b j) + √(shapeB j)) / √(shapeA b j) := by
      have e4 : shapeA b j = √(shapeA b j) * √(shapeA b j) := (Real.mul_self_sqrt hA.le).symm
      rw [e3]
      field_simp
      linear_combination √(shapeB j) * (Real.mul_self_sqrt hA.le)
    rw [this, Real.log_div (by positivity) hrA.ne', hs, Real.log_pow, Real.log_sqrt hA.le]
    push_cast; ring
  have l2 : Real.log (1 + shapeMean b j * 1 / shapeB j) = 1 / 2 * Real.log (edgeCentre b j)
      - 1 / 2 * Real.log (shapeB j) := by
    have : 1 + shapeMean b j * 1 / shapeB j = (√(shapeA b j) + √(shapeB j)) / √(shapeB j) := by
      rw [e3]
      field_simp
      linear_combination √(shapeA b j) * (Real.mul_self_sqrt hB.le)
    rw [this, Real.log_div (by positivity) hrB.ne', hs, Real.log_pow, Real.log_sqrt hB.le]
    push_cast; ring
  rw [edgePot, l1, l2]
  have h6 : edgeCentre b j / 2 - shapeMean b j = (shapeA b j + shapeB j) / 2 := by
    unfold edgeCentre; ring
  have h7 : edgeCentre b j / 2 = (shapeA b j + shapeB j) / 2 + shapeMean b j := by
    unfold edgeCentre; ring
  rw [h6, h7]; ring

-- The constant term of the comparison function tends to zero.
private lemma tendsto_edge_const (hj : Tendsto j ℓ atTop) : Tendsto (fun k =>
    -(1 / 2) * Real.log (normSqLim (b k) (j k)) +
        ((edgeCentre (b k) (j k) / 2 - shapeMean (b k) (j k))
      * Real.log (edgeCentre (b k) (j k)) - edgeCentre (b k) (j k) / 2
      - edgePot (shapeA (b k) (j k)) (shapeB (j k)) (shapeMean (b k) (j k)) 1)
      + 1 / 2 * Real.log (2 * Real.pi * shapeMean (b k) (j k))) ℓ (𝓝 0) := by
  have h1 : Tendsto (fun k => j k + 1) ℓ atTop := tendsto_atTop_mono (fun k => Nat.le_succ _) hj
  have h2 : Tendsto (fun k => j k + 1 + (2 * b k + 1)) ℓ atTop :=
    tendsto_atTop_mono (fun k => by omega) h1
  have h3 := ((tendsto_log_stirling h1).add (tendsto_log_stirling h2)).const_mul (-(1 / 2) : ℝ)
  have h4 := h3.add_const (1 / 2 * Real.log Real.pi)
  have e0 : -(1 / 2) * (1 / 2 * Real.log Real.pi + 1 / 2 * Real.log Real.pi)
      + 1 / 2 * Real.log Real.pi = 0 := by ring
  rw [e0] at h4
  refine h4.congr fun k => ?_
  have hA := shapeA_pos (b k) (j k)
  have hB := shapeB_pos (j k)
  have ha := shapeMean_pos (b k) (j k)
  have eA : ((j k + 1 + (2 * b k + 1) : ℕ) : ℝ) = shapeA (b k) (j k) := by
    unfold shapeA; push_cast; ring
  have eB : ((j k + 1 : ℕ) : ℝ) = shapeB (j k) := by unfold shapeB; push_cast; ring
  rw [edge_value, normSqLim, Real.log_mul (by positivity) (by positivity),
    log_factorial_eq (by omega), log_factorial_eq (by omega), eA, eB]
  have l1 : Real.log (shapeMean (b k) (j k)) = 1 / 2 *
      (Real.log (shapeA (b k) (j k)) + Real.log (shapeB (j k))) := by
    unfold shapeMean
    rw [Real.log_sqrt (by positivity), Real.log_mul hA.ne' hB.ne']; ring
  rw [Real.log_mul (by positivity) ha.ne', Real.log_mul two_ne_zero Real.pi_ne_zero, l1,
    Real.log_mul two_ne_zero hA.ne', Real.log_mul two_ne_zero hB.ne']
  ring

private lemma discRoot_le {ε x : ℝ} (hx : 0 ≤ x) : discRoot ε x ≤ √x * (1 + ε ^ 2 * x / 8) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hx]
  nlinarith [mul_nonneg hx (sq_nonneg (ε ^ 2 * x))]

private lemma sqrt_le_discRoot {ε x : ℝ} : √x ≤ discRoot ε x := by
  refine Real.sqrt_le_sqrt ?_
  have : 0 ≤ ε ^ 2 * x ^ 2 / 4 := by positivity
  linarith

/-- The difference between the values at `s` and at `0` of the function
`(t₀ / 2 - a₀) log t - t / 2 - V(y)`, where `t₀ = edgeCentre b j`, `a₀ = shapeMean b j`,
`t = t₀ + σ s` with `σ = edgeScale b j`, `y = smallRoot (edgeEps b j) s` and
`V = edgePot (shapeA b j) (shapeB j) a₀`. -/
private def edgePotGap (b j : ℕ) (s : ℝ) : ℝ :=
  (edgeCentre b j / 2 - shapeMean b j) * Real.log (edgeCentre b j + edgeScale b j * s)
    - (edgeCentre b j + edgeScale b j * s) / 2
    - edgePot (shapeA b j) (shapeB j) (shapeMean b j) (smallRoot (edgeEps b j) s)
    - ((edgeCentre b j / 2 - shapeMean b j) * Real.log (edgeCentre b j) - edgeCentre b j / 2
      - edgePot (shapeA b j) (shapeB j) (shapeMean b j) 1)

private lemma hasDerivAt_edgePotGap (b j : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (edgePotGap b j) (-discRoot (edgeEps b j) s / (1 + edgeDel b j * s)) s := by
  have h := scaleRel b j
  have hε := h.hε
  have h1 := hasDerivAt_logComp (H := normSqLim b j) h (shapeA_pos b j) (shapeB_pos j)
      (shapeMean_sq b j)
    (by unfold edgeCentre; ring) hs
  have hw := discRoot_pos (ε := edgeEps b j) hs
  have hy := smallRoot_pos hε hs.le
  have hy1 := smallRoot_lt_one hε hs
  have h1y : 0 < 1 - smallRoot (edgeEps b j) s ^ 2 := by nlinarith
  have dl := (((hasDerivAt_smallRoot (ε := edgeEps b j) hs).fun_pow 2).const_sub 1).log h1y.ne'
  have h2 := (h1.fun_add (dl.const_mul (1 / 2))).add_const (1 / 2 * Real.log (normSqLim b j)
    + 1 / 2 * Real.log (edgeDel b j)
        - ((edgeCentre b j / 2 - shapeMean b j) * Real.log (edgeCentre b j) - edgeCentre b j / 2
      - edgePot (shapeA b j) (shapeB j) (shapeMean b j) 1))
  have h3 : edgePotGap b j = fun x => logComp (shapeA b j) (shapeB j) (normSqLim b j)
      (shapeMean b j) (edgeCentre b j) (edgeScale b j) (edgeEps b j)
      (edgeDel b j) x + 1 / 2 * Real.log (1 - smallRoot (edgeEps b j) x ^ 2) +
          (1 / 2 * Real.log (normSqLim b j)
    + 1 / 2 * Real.log (edgeDel b j)
        - ((edgeCentre b j / 2 - shapeMean b j) * Real.log (edgeCentre b j) - edgeCentre b j / 2
      - edgePot (shapeA b j) (shapeB j) (shapeMean b j) 1)) := by
    funext x; unfold edgePotGap logComp; ring
  rw [h3]
  refine h2.congr_deriv ?_
  rw [one_sub_smallRoot_sq hs.le]
  push_cast; field_simp; ring

private lemma continuousOn_edgePotGap (b j : ℕ) : ContinuousOn (edgePotGap b j) (Ici 0) := by
  have h := scaleRel b j
  have hy : ContinuousOn (smallRoot (edgeEps b j)) (Ici 0) := by
    unfold smallRoot discRoot; fun_prop
  have hA := shapeA_pos b j
  have hB := shapeB_pos j
  have ha := shapeMean_pos b j
  unfold edgePotGap edgePot
  have p1 : ∀ x ∈ Ici (0:ℝ), edgeCentre b j + edgeScale b j * x ≠ 0 := fun x hx => by
    have := h.t0_pos; have := h.sg_pos; have hx' : (0:ℝ) ≤ x := hx; positivity
  have p2 : ∀ x ∈ Ici (0:ℝ), 1 + shapeMean b j * smallRoot (edgeEps b j) x / shapeA b j ≠ 0 :=
      fun x hx => by
    have := smallRoot_pos h.hε (show (0:ℝ) ≤ x from hx); positivity
  have p3 : ∀ x ∈ Ici (0:ℝ), 1 + shapeMean b j * smallRoot (edgeEps b j) x / shapeB j ≠ 0 :=
      fun x hx => by
    have := smallRoot_pos h.hε (show (0:ℝ) ≤ x from hx); positivity
  have c1 : ContinuousOn (fun x => Real.log (edgeCentre b j + edgeScale b j * x)) (Ici 0) :=
    ContinuousOn.log (by fun_prop) p1
  have c2 : ContinuousOn
      (fun x => Real.log (1 + shapeMean b j * smallRoot (edgeEps b j) x / shapeA b j)) (Ici 0) :=
    ContinuousOn.log (by fun_prop) p2
  have c3 : ContinuousOn
      (fun x => Real.log (1 + shapeMean b j * smallRoot (edgeEps b j) x / shapeB j)) (Ici 0) :=
    ContinuousOn.log (by fun_prop) p3
  fun_prop

private lemma edgePotGap_zero (b j : ℕ) : edgePotGap b j 0 = 0 := by
  have : smallRoot (edgeEps b j) 0 = 1 := by simp [smallRoot, discRoot]
  unfold edgePotGap; rw [this]; simp

-- Quantitative comparison with the Airy exponent.
private lemma abs_edgePotGap_add_le (b j : ℕ) {s : ℝ} (hs : 0 < s) :
    |edgePotGap b j s + 2 / 3 * (s * √s)| ≤ edgeEps b j ^ 2 * s * √s * s := by
  have h := scaleRel b j
  have hε := h.hε; have hδ := h.hδ
  have hde := edgeDel_le b j
  have hc : ContinuousOn (fun x => edgePotGap b j x + 2 / 3 * (x * √x)) (Icc 0 s) :=
    ((continuousOn_edgePotGap b j).mono Icc_subset_Ici_self).add (by fun_prop)
  have hd : ∀ x ∈ Ioo 0 s, HasDerivAt (fun x => edgePotGap b j x + 2 / 3 * (x * √x))
      (-discRoot (edgeEps b j) x / (1 + edgeDel b j * x) + √x) x := by
    intro x hx
    have h1 := ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_sqrt hx.1.ne')).const_mul (2 / 3 : ℝ)
    refine ((hasDerivAt_edgePotGap b j hx.1).fun_add h1).congr_deriv ?_
    have h2 := Real.sqrt_pos.2 hx.1
    have h3 : x = √x * √x := (Real.mul_self_sqrt hx.1.le).symm
    have h4 : x * (1 / (2 * √x)) = √x / 2 := by
      rw [mul_one_div, div_eq_iff (by positivity)]
      have h5 : √x / 2 * (2 * √x) = √x * √x := by ring
      rw [h5]; exact h3
    simp only [id]
    rw [h4]; ring
  obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope _ _ hs hc hd
  rw [edgePotGap_zero] at hxe
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at hxe
  have h5 : edgePotGap b j s + 2 / 3 * (s * √s) =
      (-discRoot (edgeEps b j) x / (1 + edgeDel b j * x) + √x) * s := by
    rw [hxe]; field_simp
  rw [h5, abs_mul, abs_of_pos hs]
  refine mul_le_mul_of_nonneg_right ?_ hs.le
  have hx0 := hx.1
  have hT : 0 < 1 + edgeDel b j * x := by positivity
  have h6 : √x ≤ √s := Real.sqrt_le_sqrt hx.2.le
  have h7 := Real.sqrt_pos.2 hx0
  have h8 := discRoot_le (ε := edgeEps b j) hx0.le
  have h9 := sqrt_le_discRoot (ε := edgeEps b j) (x := x)
  have h10 : -discRoot (edgeEps b j) x / (1 + edgeDel b j * x) + √x
      = (√x * (1 + edgeDel b j * x) - discRoot (edgeEps b j) x) / (1 + edgeDel b j * x) := by
    field_simp; ring
  have h11 : |√x * (1 + edgeDel b j * x) - discRoot (edgeEps b j) x|
      ≤ edgeEps b j ^ 2 * x * √x := by
    have h12 : √x * (edgeDel b j * x) ≤ √x * (edgeEps b j ^ 2 / 4 * x) := by gcongr; linarith
    have h13 : 0 ≤ √x * (edgeDel b j * x) := by positivity
    have h14 : 0 ≤ √x * (edgeEps b j ^ 2 * x) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  rw [h10, abs_div, abs_of_pos hT, div_le_iff₀ hT]
  calc _ ≤ edgeEps b j ^ 2 * x * √x := h11
    _ ≤ edgeEps b j ^ 2 * s * √s := by gcongr; exact hx.2.le
    _ = edgeEps b j ^ 2 * s * √s * 1 := by ring
    _ ≤ _ := by gcongr; nlinarith

/-- Let `j_k → ∞` and let the `b_k` be arbitrary. For every `s > 0`, the functions `logComp`
attached to the shapes `(b_k, j_k)` converge at `s` to `-(2/3) s^{3/2} - (1/2) log(4π √s)`, the
logarithm of `e^{-(2/3) s^{3/2}} / (2 √π s^{1/4})`. -/
lemma tendsto_logComp (hj : Tendsto j ℓ atTop) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => logComp (shapeA (b k) (j k)) (shapeB (j k)) (normSqLim (b k) (j k))
      (shapeMean (b k) (j k)) (edgeCentre (b k) (j k)) (edgeScale (b k) (j k)) (edgeEps (b k) (j k))
      (edgeDel (b k) (j k)) s) ℓ
    (𝓝 (-(2 / 3 * (s * √s)) - 1 / 2 * Real.log (4 * Real.pi * √s))) := by
  have hε := tendsto_edgeEps (b := b) hj
  have h1 := tendsto_edge_const (b := b) hj
  have h2 : Tendsto (fun k => edgePotGap (b k) (j k) s) ℓ (𝓝 (-(2 / 3 * (s * √s)))) := by
    have h3 : Tendsto (fun k => edgeEps (b k) (j k) ^ 2 * s * √s * s) ℓ (𝓝 0) := by
      have := (((hε.pow 2).mul_const s).mul_const (√s)).mul_const s
      simpa using this
    have h4 : Tendsto (fun k => edgePotGap (b k) (j k) s + 2 / 3 * (s * √s)) ℓ (𝓝 0) :=
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact abs_edgePotGap_add_le _ _ hs) h3
    have := h4.sub_const (2 / 3 * (s * √s))
    simpa using this
  have h5 : Tendsto (fun k => discRoot (edgeEps (b k) (j k)) s) ℓ (𝓝 (√s)) := by
    have h6 : Tendsto (fun k => √(s + edgeEps (b k) (j k) ^ 2 * s ^ 2 / 4)) ℓ
        (𝓝 (√(s + 0 ^ 2 * s ^ 2 / 4))) :=
      ((((hε.pow 2).mul_const (s ^ 2)).div_const 4).const_add s).sqrt
    simpa [discRoot] using h6
  have h7 : Tendsto (fun k => smallRoot (edgeEps (b k) (j k)) s) ℓ (𝓝 1) := by
    have h8 := (((hε.pow 2).mul_const s).div_const 2).const_add 1 |>.sub (hε.mul h5)
    simpa [smallRoot] using h8
  have h9 := ((h5.mul h7).const_mul (4 * Real.pi)).log
    (by have := Real.sqrt_pos.2 hs; have := Real.pi_pos; positivity)
  have h10 := (h1.add h2).sub (h9.const_mul (1 / 2))
  rw [zero_add, mul_one] at h10
  refine h10.congr fun k => ?_
  have h := scaleRel (b k) (j k)
  have e1 := h.hε; have e2 := h.hδ; have e3 := h.a0_pos
  have e4 := discRoot_pos (ε := edgeEps (b k) (j k)) hs
  have e5 := smallRoot_pos e1 hs.le
  have e6 : 4 * Real.pi * (discRoot (edgeEps (b k) (j k)) s * smallRoot (edgeEps (b k) (j k)) s)
      = 2 * Real.pi * shapeMean (b k) (j k) * (edgeDel (b k) (j k) *
          (1 - smallRoot (edgeEps (b k) (j k)) s ^ 2)) := by
    rw [one_sub_smallRoot_sq hs.le, h.a0_eq]; field_simp; ring
  have e7 : 0 < 1 - smallRoot (edgeEps (b k) (j k)) s ^ 2 := by
    rw [one_sub_smallRoot_sq hs.le]; positivity
  have e8 := Real.pi_pos
  have e9 : Real.log (2 * Real.pi * shapeMean (b k) (j k) * (edgeDel (b k) (j k)
      * (1 - smallRoot (edgeEps (b k) (j k)) s ^ 2)))
          = Real.log (2 * Real.pi * shapeMean (b k) (j k))
        + (Real.log (edgeDel (b k) (j k))
            + Real.log (1 - smallRoot (edgeEps (b k) (j k)) s ^ 2)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul e2.ne' e7.ne']
  rw [e6, e9]
  unfold edgePotGap logComp
  ring

/-- The number `√H L_j / (2 j! (j + 2b + 1)!) / √a₀`, where `H = normSqLim b j`,
`L_j = halfMomentLim b j` and `a₀ = shapeMean b j`: for odd `j + 1`, the limit of
`edgeCoeff b j t / √a₀` as `t → ∞`. -/
def edgeCoeffLim (b j : ℕ) : ℝ := √(normSqLim b j) * halfMomentLim b j
  / (2 * ((j.factorial : ℝ) * ((j + (2 * b + 1)).factorial : ℝ))) / √(shapeMean b j)

private lemma edgeCoeffLim_pow (b i : ℕ) : edgeCoeffLim b (2 * i) ^ 4 = (1 / Real.Wallis.W i)
    * (((2 * (b + i) + 2 : ℕ) : ℝ) / ((2 * (b + i) + 1 : ℕ) : ℝ)) * Real.Wallis.W (b + i) := by
  have hL := halfMomentLim_even b i
  have ha := shapeMean_pos b (2 * i)
  have ha2 := shapeMean_sq b (2 * i)
  have hH := normSqLim_pos b (2 * i)
  have e1 : edgeCoeffLim b (2 * i) ^ 4 = normSqLim b (2 * i) ^ 2 * halfMomentLim b (2 * i) ^ 4
      / (2 * (((2 * i).factorial : ℝ) * ((2 * i + (2 * b + 1)).factorial : ℝ))) ^ 4
      / shapeMean b (2 * i) ^ 2 := by
    have s1 : √(normSqLim b (2 * i)) ^ 4 = normSqLim b (2 * i) ^ 2 := by
      have : √(normSqLim b (2 * i)) ^ 4 = (√(normSqLim b (2 * i)) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt hH.le]
    have s2 : √(shapeMean b (2 * i)) ^ 4 = shapeMean b (2 * i) ^ 2 := by
      have : √(shapeMean b (2 * i)) ^ 4 = (√(shapeMean b (2 * i)) ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt ha.le]
    unfold edgeCoeffLim
    rw [div_pow, div_pow, mul_pow, s1, s2]
  have f1 : (0:ℝ) < (i.factorial : ℝ) := by positivity
  have f2 : (0:ℝ) < ((2 * i).factorial : ℝ) := by positivity
  have f3 : (0:ℝ) < ((b + i).factorial : ℝ) := by positivity
  have f4 : (0:ℝ) < ((2 * (b + i)).factorial : ℝ) := by positivity
  have e2 : halfMomentLim b (2 * i) = 2 ^ (b + 1) * ((2 * i).factorial : ℝ) *
      ((b + i).factorial : ℝ)
      / (i.factorial : ℝ) := by rw [← hL]; field_simp
  have e3 : ((2 * i + (2 * b + 1)).factorial : ℝ)
      = (2 * (b + i) + 1) * ((2 * (b + i)).factorial : ℝ) := by
    rw [show 2 * i + (2 * b + 1) = 2 * (b + i) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have e4 : normSqLim b (2 * i) = (2 * i + 1) * ((2 * i).factorial : ℝ)
      * ((2 * (b + i) + 2) * ((2 * (b + i) + 1) * ((2 * (b + i)).factorial : ℝ))) := by
    unfold normSqLim
    rw [show 2 * i + 1 + (2 * b + 1) = (2 * (b + i) + 1) + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have e5 : shapeMean b (2 * i) ^ 2 = (2 * i + 1) * (2 * (b + i) + 2) := by
    rw [ha2]; unfold shapeA shapeB; push_cast; ring
  rw [e1, e5, e4, e3, e2, Real.Wallis.W_eq_factorial_ratio, Real.Wallis.W_eq_factorial_ratio]
  push_cast
  field_simp
  ring

/-- Let the natural numbers `i_k` tend to `∞` along a filter and let the natural numbers `b_k` be
arbitrary. Then `edgeCoeffLim b_k (2 i_k) → 1`. -/
lemma tendsto_edgeCoeffLim {i : ι → ℕ} (hi : Tendsto i ℓ atTop) :
    Tendsto (fun k => edgeCoeffLim (b k) (2 * i k)) ℓ (𝓝 1) := by
  have hbi : Tendsto (fun k => b k + i k) ℓ atTop := tendsto_atTop_mono (fun k => by omega) hi
  have hW := Real.Wallis.tendsto_W_nhds_pi_div_two
  have h1 := ((hW.comp hi).inv₀ (by positivity)).mul (hW.comp hbi)
  have h2 : Tendsto (fun k => ((2 * (b k + i k) + 2 : ℕ) : ℝ) / ((2 * (b k + i k) + 1 : ℕ) : ℝ)) ℓ
      (𝓝 1) := by
    have h3 : Tendsto (fun k => (1:ℝ) + 1 / ((2 * (b k + i k) + 1 : ℕ) : ℝ)) ℓ (𝓝 (1 + 0)) := by
      refine Tendsto.const_add 1 (tendsto_const_nhds.div_atTop ?_)
      exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k => by omega) hbi)
    rw [add_zero] at h3
    refine h3.congr fun k => ?_
    push_cast; field_simp; ring
  have h4 : Tendsto (fun k => edgeCoeffLim (b k) (2 * i k) ^ 4) ℓ (𝓝 1) := by
    have h5 := h1.mul h2
    rw [inv_mul_cancel₀ (by positivity), one_mul] at h5
    refine h5.congr fun k => ?_
    rw [edgeCoeffLim_pow]; simp only [Function.comp]; ring
  have hpos : ∀ k, 0 ≤ edgeCoeffLim (b k) (2 * i k) := by
    intro k
    have hL : 0 ≤ halfMomentLim (b k) (2 * i k) := by
      have h6 := halfMomentLim_even (b k) (i k)
      have f1 : (0:ℝ) < ((i k).factorial : ℝ) := by positivity
      by_contra hcon
      push Not at hcon
      have h7 : halfMomentLim (b k) (2 * i k) * ((i k).factorial : ℝ) < 0 :=
          mul_neg_of_neg_of_pos hcon f1
      rw [h6] at h7
      exact absurd h7 (not_lt.2 (by positivity))
    unfold edgeCoeffLim; positivity
  have h8 := h4.rpow_const (p := 1 / 4) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h8
  refine h8.congr fun k => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos k)]
  norm_num

end Limits

end

end MathlibExt.Probability.TracyWidom
