/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstant
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Distributions.BinomialEventCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Esseen’s asymptotic Bernoulli lower bound

For one fixed mean-zero, variance-one two-point law, the normalized Kolmogorov error
`√n Δₙ / β₃` is at least `c` at arbitrarily large positive sample sizes for every
`c < (√10 + 3) / (6 √(2π))`.

## References

* [C. G. Esseen, *A moment inequality with an application to the central limit theorem*
  (pp. 160–170)][esseen1956moment] (not read; unverified).
-/

open Real Set ProbabilityTheory

@[expose] public section

namespace BerryEsseenWanted

private lemma compare_deriv {a b : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, 0 ≤ deriv g x ∧ DifferentiableAt ℝ g x) : g a ≤ g b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc _ _ (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) hab
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).2.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hd x hx).1

/-- A cubic lower bound for the difference of a beta density and its reflection. -/
private lemma density_reflection {m r : ℝ} {f : ℝ → ℝ} (hm : 0 ≤ m)
    (hhalf : r < 1 / 2) (hpos : ∀ x ∈ Ioo 0 1, 0 < f x)
    (hf : ∀ x ∈ Ioo 0 1, HasDerivAt f (f x * m * (r - x) / (x * (1 - x))) x)
    {t : ℝ} (ht : 0 < t) (htr : t < r) :
    (2 * m * (1 - 2 * r) / (3 * (r * (1 - r)) ^ 2)) * t ^ 3 * f (r - t) ≤
      f (r + t) - f (r - t) := by
  let L := 2 * m * (1 - 2 * r) / (3 * (r * (1 - r)) ^ 2)
  let g := fun u ↦ log (f (r + u)) - log (f (r - u)) - L * u ^ 3
  have args (u : ℝ) (hu : u ∈ Icc 0 t) : r + u ∈ Ioo 0 1 ∧ r - u ∈ Ioo 0 1 :=
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith [hu.2], by linarith [hu.1]⟩⟩
  have D (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt g
      (2 * m * (1 - 2 * r) * u ^ 2 /
        (((r + u) * (r - u)) * ((1 - r + u) * (1 - r - u))) - 3 * L * u ^ 2) u := by
    obtain ⟨hp, hn⟩ := args u hu
    have a := ((hf _ hp).log (hpos _ hp).ne').comp u ((hasDerivAt_id u).const_add r)
    have b := ((hf _ hn).log (hpos _ hn).ne').comp u ((hasDerivAt_id u).const_sub r)
    convert (a.sub b).sub (((hasDerivAt_id u).pow 3).const_mul L) using 1 <;> try rfl
    have h₁ : 0 < 1 - r + u := by linarith [hn.2]
    have h₂ : 0 < 1 - r - u := by linarith [hp.2]
    have h₃ := sub_pos.mpr hp.2
    have h₄ := sub_pos.mpr hn.2
    dsimp
    field_simp [hp.1.ne', hn.1.ne', (hpos _ hp).ne', (hpos _ hn).ne',
      h₁.ne', h₂.ne', h₃.ne', h₄.ne']
    ring
  have incr : g 0 ≤ g t := by
    apply compare_deriv ht.le (fun u hu ↦ (D u hu).continuousAt.continuousWithinAt)
    intro u hu
    have du := D u (Ioo_subset_Icc_self hu)
    refine ⟨du.deriv ▸ ?_, du.differentiableAt⟩
    obtain ⟨hp, hn⟩ := args u (Ioo_subset_Icc_self hu)
    have h₁ : 0 < 1 - r + u := by linarith [hn.2]
    have h₂ : 0 < 1 - r - u := by linarith [hp.2]
    have hdiff : 0 ≤ 1 - 2 * r := by linarith
    have hnum : 0 ≤ 2 * m * (1 - 2 * r) * u ^ 2 := by positivity
    have hden : ((r + u) * (r - u)) * ((1 - r + u) * (1 - r - u)) ≤ (r * (1 - r)) ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul _ _ (by positivity) (sq_nonneg _)
      · nlinarith [sq_nonneg u]
      · nlinarith [sq_nonneg u]
    have h := div_le_div_of_nonneg_left hnum
      (mul_pos (mul_pos hp.1 hn.1) (mul_pos h₁ h₂)) hden
    apply sub_nonneg.mpr
    calc 3 * L * u ^ 2 = 2 * m * (1 - 2 * r) * u ^ 2 / (r * (1 - r)) ^ 2 := by
           simp only [L, div_eq_mul_inv, mul_inv_rev]
           ring
         _ ≤ _ := h
  have lg : L * t ^ 3 ≤ log (f (r + t)) - log (f (r - t)) := by simpa [g] using incr
  obtain ⟨hp, hn⟩ := args t (right_mem_Icc.mpr ht.le)
  have ex := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr lg)
  rw [Real.exp_sub, Real.exp_log (hpos _ hp), Real.exp_log (hpos _ hn)] at ex
  linarith only [(le_div_iff₀ (hpos _ hn)).mp ex]

private noncomputable def skewC (r h : ℝ) : ℝ :=
  2 * (r * (1 - r)) * (1 + 3 * h) + 6 * (2 * r - 1) ^ 2 * h

private noncomputable def skewK (r h : ℝ) : ℝ :=
  (2 * r - 1) * skewC r h + 3 * (r * (1 - r)) * (2 * r - 1) * (1 + 2 * h)

private noncomputable def skewW (r h : ℝ) : ℝ :=
  (1 - 2 * r) / (3 * (r * (1 - r)) ^ 2 * ((1 + 2 * h) * (1 + 3 * h) * (1 + 4 * h)))

/-- A lower estimate for the mass to the right of the mode, minus one half.
The quadratic multiplier integrates the cubic term from `density_reflection` exactly. -/
private lemma at_mode {r h : ℝ} {H f : ℝ → ℝ} (hr : 0 < r) (hh : 0 < h)
    (hrh : r < 1 / 2) (cf : Continuous f) (hH : ∀ x, HasDerivAt H (f x) x)
    (hzero : H 0 = 0) (hle : ∀ x ∈ Icc 0 1, H x ≤ 1)
    (fp : ∀ x ∈ Ioo 0 1, 0 < f x)
    (df : ∀ x ∈ Ioo 0 1, HasDerivAt f (f x * h⁻¹ * (r - x) / (x * (1 - x))) x) :
    h * skewW r h * (r * (1 - r) * f r * skewC r h + skewK r h) ≤ 1 / 2 - H r := by
  let v := r * (1 - r)
  let s := 2 * r - 1
  let A := (1 + 2 * h) * (1 + 3 * h)
  let B := 3 * s * h * (1 + 2 * h)
  let C := h * skewC r h
  let K := h * skewK r h
  let Z := A * (1 + 4 * h)
  let D := fun t ↦ (r - t) * (1 - (r - t))
  let P := fun t ↦ A * t ^ 2 + B * t + C
  -- Choose `P` so that `(D(t) f(r − t) P(t))′ = f(r − t) (K − Z t³ / h)`.
  -- The `K H(r − t)` term cancels the constant, leaving just the cubic to compare.
  let G := fun t ↦ H (r + t) + H (r - t) + 2 * skewW r h *
    (D t * f (r - t) * P t + K * H (r - t))
  have hw : 0 ≤ skewW r h := by
    unfold skewW
    exact div_nonneg (by linarith) (by positivity)
  have hz : Z ≠ 0 := by dsimp [Z, A]; positivity
  have hHr : Continuous H := continuous_iff_continuousAt.mpr fun x ↦ (hH x).continuousAt
  have inc : G 0 ≤ G r := by
    apply compare_deriv hr.le
    · dsimp [G, D, P]
      fun_prop
    intro t ht
    have h₁ : r - t ∈ Ioo 0 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hD : D t ≠ 0 := (mul_pos h₁.1 (sub_pos.mpr h₁.2)).ne'
    have dt := (hasDerivAt_id t).const_sub r
    have dH₁ := (hH _).comp t ((hasDerivAt_id t).const_add r)
    have dH₂ := (hH _).comp t dt
    have dD := dt.mul (dt.const_sub 1)
    have dP := ((((hasDerivAt_id t).pow 2).const_mul A).add
      ((hasDerivAt_id t).const_mul B)).add_const C
    have dF := (df _ h₁).comp t dt
    have dProd : HasDerivAt (fun u ↦ D u * f (r - u) * P u)
        (f (r - t) * (K - h⁻¹ * Z * t ^ 3)) t := by
      convert ((dD.mul dF).mul dP) using 1 <;> try rfl
      dsimp only [Function.comp_apply, id_eq, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
      change f (r - t) * (K - h⁻¹ * Z * t ^ 3) =
        (((-1 * (1 - (r - t)) + (r - t) * -(-1)) * f (r - t) +
           D t * (f (r - t) * h⁻¹ * (r - (r - t)) / D t * -1)) * P t +
           (D t * f (r - t)) * (A * (2 * t ^ (2 - 1) * 1) + B * 1))
      field_simp [hD, hh.ne']
      dsimp [D, P, Z, A, B, C, K, s, skewC, skewK]
      ring
    have dG := (dH₁.add dH₂).add ((dProd.add (dH₂.const_mul K)).const_mul (2 * skewW r h))
    change HasDerivAt G _ t at dG
    refine ⟨dG.deriv ▸ ?_, dG.differentiableAt⟩
    have hhpos := density_reflection (inv_nonneg.mpr hh.le) hrh fp df ht.1 ht.2
    have he : 2 * skewW r h * Z = 2 * (1 - 2 * r) / (3 * v ^ 2) := by
      change 2 * ((1 - 2 * r) / (3 * v ^ 2 * Z)) * Z = _
      field_simp
    have hex : (2 * h⁻¹ * (1 - 2 * r) / (3 * v ^ 2)) * t ^ 3 * f (r - t) =
        2 * skewW r h * (h⁻¹ * Z * t ^ 3) * f (r - t) := by
      calc _ = h⁻¹ * (2 * (1 - 2 * r) / (3 * v ^ 2)) * t ^ 3 * f (r - t) := by ring
           _ = _ := by rw [← he]; ring
    dsimp only [v] at hex
    rw [hex] at hhpos
    simp only [id_eq]
    linarith only [hhpos]
  have h₂ := hle (r + r) ⟨by linarith, by linarith⟩
  have h₃ := hle r ⟨hr.le, by linarith⟩
  have hK : skewK r h ≤ 0 := by
    have hs : 2 * r - 1 ≤ 0 := by linarith
    have hv : 0 < r * (1 - r) := mul_pos hr (by linarith)
    have hC : 0 ≤ skewC r h := by unfold skewC; positivity
    unfold skewK
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hs hC)
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
        (by positivity))
  have hKH := mul_le_mul_of_nonpos_left h₃ hK
  simp only [G, D, P, C, K, sub_self, hzero, add_zero, sub_zero, zero_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_add, zero_mul] at inc
  nlinarith only [inc, h₂, mul_nonneg (mul_nonneg hh.le hw) (sub_nonneg.mpr hKH)]

private noncomputable def betaHeight (m k : ℕ) (x : ℝ) : ℝ :=
  (m + 1 : ℝ) * (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k)

private lemma pow_deriv_quot (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ u ^ j) (x ^ j * (j : ℝ) / x) x := by
  cases j with
  | zero => simpa using (hasDerivAt_const x (1 : ℝ))
  | succ j =>
    convert hasDerivAt_pow (j + 1) x using 1
    simp [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp

private lemma betaHeight_deriv {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) {x : ℝ}
    (hx : x ∈ Ioo 0 1) : HasDerivAt (betaHeight m k)
      (betaHeight m k x * (m : ℝ) * ((k : ℝ) / m - x) / (x * (1 - x))) x := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h₁ := pow_deriv_quot k hx.1.ne'
  have h₂ := (pow_deriv_quot (m - k) (sub_pos.mpr hx.2).ne').comp x
    ((hasDerivAt_id x).const_sub 1)
  convert (h₁.const_mul ((m + 1 : ℝ) * m.choose k)).mul h₂ using 1 <;> try rfl
  dsimp [betaHeight]
  rw [Nat.cast_sub hk]
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
  ring

private lemma tail_finite_bound {m k : ℕ} (hk : k ≤ m) (hm : 0 < m) {p r : ℝ}
    (hr : 0 < r) (hrh : r < 1 / 2) (he : r = (k : ℝ) / m) (hrp : r ≤ p) (hp : p < 1) :
    (m : ℝ)⁻¹ * skewW r (m : ℝ)⁻¹ *
        (r * (1 - r) * betaHeight m k r * skewC r (m : ℝ)⁻¹ + skewK r (m : ℝ)⁻¹) -
        (p - r) * betaHeight m k r ≤ 1 / 2 - binomTail (m + 1) (k + 1) p := by
  let H := binomTail (m + 1) (k + 1)
  let f := betaHeight m k
  have cf : Continuous f := by unfold f betaHeight; fun_prop
  have dh (x : ℝ) : HasDerivAt H (f x) x := by
    simpa [H, f, betaHeight, Nat.cast_add] using
      (hasDerivAt_binomTail (k := k + 1) (n := m + 1) (by omega) (by omega) x)
  have fp (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 < f x := by
    have hC : (0 : ℝ) < m.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    dsimp [f, betaHeight]
    exact mul_pos (mul_pos (mul_pos (by positivity) hC) (pow_pos hx.1 _))
      (pow_pos (sub_pos.mpr hx.2) _)
  have df (x : ℝ) (hx : x ∈ Ioo 0 1) :
      HasDerivAt f (f x * (m : ℝ) * (r - x) / (x * (1 - x))) x := he ▸ betaHeight_deriv hk hm hx
  have mpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have mode := at_mode hr (inv_pos.mpr mpos) hrh cf dh (binomTail_zero_right (by omega))
    (fun x hx ↦ (monotoneOn_binomTail (m + 1) (k + 1) hx (right_mem_Icc.mpr zero_le_one) hx.2).trans
      (binomTail_one_right (by omega)).le) fp (by simpa using df)
  have bound (x : ℝ) (hx : x ∈ Icc r p) : f x ≤ f r := by
    have anti := compare_deriv hx.1 (cf.neg.continuousOn : ContinuousOn (fun x ↦ -f x) _)
    apply neg_le_neg_iff.mp (anti ?_)
    intro u hu
    have hu' : u ∈ Ioo 0 1 := ⟨hr.trans hu.1, hu.2.trans_le (hx.2.trans hp.le)⟩
    have d := (df u hu').neg
    refine ⟨d.deriv ▸ neg_nonneg.mpr ?_, d.differentiableAt⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (fp u hu').le mpos.le) (by linarith [hu.1]))
      (mul_nonneg hu'.1.le (sub_nonneg.mpr hu'.2.le))
  have dG (x : ℝ) := ((hasDerivAt_id x).mul_const (f r)).sub (dh x)
  have inc := compare_deriv (g := fun x ↦ x * f r - H x) hrp
    (fun x _ ↦ (dG x).continuousAt.continuousWithinAt) (fun x hx ↦
      ⟨(dG x).deriv ▸ by simpa using sub_nonneg.mpr (bound x (Ioo_subset_Icc_self hx)),
       (dG x).differentiableAt⟩)
  change _ ≤ 1 / 2 - H p
  dsimp only [f, H] at *
  linarith only [mode, inc]

open Filter Topology Stirling

private lemma betaHeight_mode {m k : ℕ} (hk : 0 < k) (hkm : k < m) :
    let r := (k : ℝ) / m
    betaHeight m k r / √(m : ℝ) = (1 + (m : ℝ)⁻¹) * stirlingSeq m /
      (stirlingSeq k * stirlingSeq (m - k) * √(2 * r * (1 - r))) := by
  intro r
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have ha : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hqr : 1 - r = ((m - k : ℕ) : ℝ) / m := by
    dsimp [r]
    rw [Nat.cast_sub hkm.le]
    field_simp
  have hinv : 1 + (m : ℝ)⁻¹ = (m + 1 : ℝ) / m := by field_simp
  rw [hinv, hqr]
  dsimp only [r, betaHeight, stirlingSeq]
  rw [hqr, Nat.cast_choose ℝ hkm.le]
  apply Real.log_injOn_pos (by change 0 < _; positivity) (by change 0 < _; positivity)
  simp (disch := positivity) only [log_div, log_mul, log_sqrt, log_pow, log_exp]
  rw [Nat.cast_sub hkm.le]
  ring

private lemma mode_converges {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {k : ℕ → ℕ} (hkm : ∀ m, k m ≤ m) (hr : Tendsto (fun m ↦ (k m : ℝ) / m) atTop (𝓝 p)) :
    Tendsto (fun m ↦ betaHeight m (k m) ((k m : ℝ) / m) / √(m : ℝ)) atTop
      (𝓝 ((√(2 * π))⁻¹ / √(p * (1 - p)))) := by
  let r := fun m : ℕ ↦ (k m : ℝ) / m
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hi := tendsto_inv_atTop_zero.comp hn
  have hr' : Tendsto r atTop (𝓝 p) := hr
  have hkR := Filter.Tendsto.pos_mul_atTop hp hr' hn
  have hq := (tendsto_const_nhds (x := (1 : ℝ))).sub hr'
  have hqR := Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hp1) hq hn
  have hk : Tendsto k atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hkR.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    simp [r, Nat.ne_of_gt hm]
  have hl : Tendsto (fun m ↦ m - k m) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply hqR.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    dsimp [r]
    rw [Nat.cast_sub (hkm m)]
    field_simp
  have hS := tendsto_stirlingSeq_sqrt_pi
  have hroot := ((hr'.const_mul 2).mul hq).sqrt
  have hnz : √π * √π * √(2 * p * (1 - p)) ≠ 0 := by
    have hqpos := sub_pos.mpr hp1
    positivity
  have lim := (((tendsto_const_nhds (x := (1 : ℝ))).add hi).mul hS).div
    (((hS.comp hk).mul (hS.comp hl)).mul hroot) hnz
  have hc : (1 + 0) * √π / (√π * √π * √(2 * p * (1 - p))) = (√(2 * π))⁻¹ / √(p * (1 - p)) := by
    simp only [add_zero, one_mul]
    rw [mul_assoc 2 p, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [hc] at lim
  apply lim.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0), hl.eventually (eventually_gt_atTop 0)]
    with m hm hlm
  exact (betaHeight_mode hm (by simpa using hlm)).symm

open MeasureTheory BerryEsseenModel BerryEsseenConstant

private noncomputable def cut (p : ℝ) (m : ℕ) : ℕ := ⌊(m : ℝ) * p⌋₊

private noncomputable def score (p : ℝ) (m : ℕ) : ℝ :=
  ((cut p m : ℝ) - (m + 1 : ℝ) * p) / (√(m + 1 : ℝ) * √(p * (1 - p)))

/-- A first-order lower estimate at a central lattice point. The fractional part of
`m*p` enters both the binomial comparison and the normal slope, with opposite signs. -/
private lemma binomial_lower {p d : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2)
    (hd : d < (2 - p) / 3 * ((√(2 * π))⁻¹ / √(p * (1 - p)))) : ∀ᶠ m : ℕ in atTop,
    d ≤ √(m : ℝ) * (1 - binomTail (m + 1) (cut p m + 1) p - normalCDF (score p m)) := by
  let k := cut p
  let r := fun m : ℕ ↦ (k m : ℝ) / m
  let h := fun m : ℕ ↦ (m : ℝ)⁻¹
  let z := fun m : ℕ ↦ (√(m : ℝ))⁻¹
  let θ := fun m : ℕ ↦ (m : ℝ) * p - k m
  let s := √(p * (1 - p))
  let a := (√(2 * π))⁻¹ / s
  let b := fun m : ℕ ↦ betaHeight m (k m) (r m) / √(m : ℝ)
  let R := fun m : ℕ ↦ √(m : ℝ) / √(m + 1 : ℝ)
  have hp1 : p < 1 := by linarith
  have hs : 0 < s := sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp1))
  have hfloor (m : ℕ) : (k m : ℝ) ≤ m * p := Nat.floor_le (by positivity)
  have hθ (m : ℕ) : 0 ≤ θ m ∧ θ m < 1 :=
    ⟨sub_nonneg.mpr (hfloor m), by dsimp [θ, k, cut]; linarith [Nat.lt_floor_add_one ((m : ℝ) * p)]⟩
  have hθbounded : IsBoundedUnder (· ≤ ·) atTop (norm ∘ θ) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hθ m).1] using (hθ m).2.le
  have hkm (m : ℕ) : k m ≤ m := by
    have h' := (hfloor m).trans (mul_le_of_le_one_right (Nat.cast_nonneg m) hp1.le)
    exact_mod_cast h'
  have natlim := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp natlim
  have zlim : Tendsto z atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp natlim)
  have rlim : Tendsto r atTop (𝓝 p) := by
    have l := (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hlim hθbounded).const_sub p
    rw [sub_zero] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    dsimp [r, θ, h]
    field_simp
    ring
  have blim : Tendsto b atTop (𝓝 a) := mode_converges hp hp1 hkm rlim
  have Rlim : Tendsto R atTop (𝓝 1) := by
    have l := ((hlim.const_add 1).sqrt).inv₀ (by norm_num)
    simp only [add_zero, sqrt_one, inv_one] at l
    apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have he : 1 + h m = (m + 1 : ℝ) / m := by dsimp [h]; field_simp
    rw [he, Real.sqrt_div (by positivity), inv_div]
  have xlim : Tendsto (score p) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have negligible := NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded zlim hθbounded
      have l := (((zlim.const_mul p).add negligible).neg.mul Rlim).div_const s
      simp only [mul_zero, add_zero, neg_zero, zero_mul, zero_div] at l
      apply l.congr'
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      dsimp [score, θ, k, z, R, s]
      field_simp
      ring
    · apply Eventually.of_forall
      intro m
      have hneg : score p m < 0 := div_neg_of_neg_of_pos (by linarith [hfloor m])
        (mul_pos (by positivity) hs)
      exact hneg.ne
  let G := fun m : ℕ ↦ slope normalCDF 0 (score p m)
  have glim : Tendsto G atTop (𝓝 (√(2 * π))⁻¹) := by
    have l := (ProbabilityTheory.hasDerivAt_stdNormal_cdf 0).tendsto_slope.comp xlim
    change Tendsto (slope (fun y ↦ cdf (gaussianReal 0 1) y) 0 ∘ score p) _ _
    simpa [gaussianPDFReal] using l
  let T := fun m ↦ R m * G m / s
  have Tlim : Tendsto T atTop (𝓝 a) := by simpa [T, a] using (Rlim.mul glim).div_const s
  have diff := Tlim.sub blim
  rw [sub_self] at diff
  have qlim := (tendsto_const_nhds (x := (1 : ℝ))).sub rlim
  have Wlim : Tendsto (fun m ↦ skewW (r m) (h m)) atTop (𝓝 (skewW p 0)) := by
    have hq := sub_pos.mpr hp1
    have hc : ContinuousAt (fun x : ℝ × ℝ ↦ skewW x.1 x.2) (p, 0) := by
      unfold skewW
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num [hp.ne', hq.ne']
    exact hc.tendsto.comp (rlim.prodMk_nhds hlim)
  have Clim : Tendsto (fun m ↦ skewC (r m) (h m)) atTop (𝓝 (skewC p 0)) := by
    have hc : Continuous (fun x : ℝ × ℝ ↦ skewC x.1 x.2) := by unfold skewC; fun_prop
    exact hc.continuousAt.tendsto.comp (rlim.prodMk_nhds hlim)
  have Klim : Tendsto (fun m ↦ skewK (r m) (h m)) atTop (𝓝 (skewK p 0)) := by
    have hc : Continuous (fun x : ℝ × ℝ ↦ skewK x.1 x.2) := by unfold skewK skewC; fun_prop
    exact hc.continuousAt.tendsto.comp (rlim.prodMk_nhds hlim)
  have central := (((rlim.mul qlim).mul blim).mul Clim).add (zlim.mul Klim)
  have lower := ((Wlim.mul central).add (Tlim.const_mul p)).add
    (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded diff hθbounded)
  have endpoint : skewW p 0 * (p * (1 - p) * a * skewC p 0 + 0 * skewK p 0) + p * a + 0 =
      (2 - p) / 3 * a := by
    have hq := sub_pos.mpr hp1
    simp only [skewW, skewC, mul_zero, zero_mul, add_zero, mul_one]
    field_simp
    ring
  rw [endpoint] at lower
  filter_upwards [lower.eventually (lt_mem_nhds hd), eventually_gt_atTop 0,
    rlim.eventually (lt_mem_nhds hp), rlim.eventually (gt_mem_nhds hp2)] with m hlow hm hr hr2
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt : 0 < √(m : ℝ) := sqrt_pos.mpr hm'
  have hrp : r m ≤ p := (div_le_iff₀ hm').mpr (by linarith only [hfloor m])
  have fin := mul_le_mul_of_nonneg_left
    (tail_finite_bound (hkm m) hm hr hr2 rfl hrp hp1) hsqrt.le
  have hrθ : p - r m = θ m / m := by dsimp [r, θ]; field_simp
  rw [hrθ] at fin
  have sq := Real.sq_sqrt hm'.le
  have hscale : √(m : ℝ) * h m = z m := by dsimp [h, z]; field_simp; linarith
  have hscaled (w : ℝ) : √(m : ℝ) * (w / m) = z m * w := by
    rw [div_eq_mul_inv]
    dsimp [h, z] at hscale ⊢
    linear_combination w * hscale
  have hbin : skewW (r m) (h m) *
      (r m * (1 - r m) * b m * skewC (r m) (h m) + z m * skewK (r m) (h m)) -
      θ m * b m ≤ √(m : ℝ) * (1 / 2 - binomTail (m + 1) (k m + 1) p) := by
    apply le_trans _ fin
    dsimp only [b]
    change _ ≤ √(m : ℝ) * (h m * skewW _ _ * _ - θ m / m * _)
    rw [mul_sub (√(m : ℝ)), ← mul_assoc (√(m : ℝ)), ← mul_assoc (√(m : ℝ)), hscale,
      ← mul_assoc (√(m : ℝ)), hscaled]
    dsimp [z, h]
    exact le_of_eq (by ring)
  have hx : score p m ≠ 0 := (div_neg_of_neg_of_pos (by linarith [hfloor m])
    (mul_pos (by positivity) hs)).ne
  have norm : √(m : ℝ) * (1 / 2 - normalCDF (score p m)) = (p + θ m) * T m := by
    have eq : G m * score p m = normalCDF (score p m) - 1 / 2 := by
      rw [show G m = _ from slope_def_field normalCDF 0 (score p m), sub_zero, div_mul_cancel₀ _ hx]
      rw [show normalCDF 0 = 1 / 2 from cdf_gaussianReal_zero]
    have he : √(m : ℝ) * score p m = -(p + θ m) * R m / s := by
      dsimp [score, θ, R, s, k]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    dsimp only [T]
    linear_combination √(m : ℝ) * eq - G m * he
  change d < _ + p * T m + (T m - b m) * θ m at hlow
  change d ≤ √(m : ℝ) * (1 - binomTail (m + 1) (k m + 1) p - normalCDF (score p m))
  linarith only [hlow, hbin, norm]

private noncomputable def twoPoint (p : unitInterval) (s : ℝ) : Measure ℝ :=
  bernoulliMeasure ((1 - (p : ℝ)) / s) (-(p : ℝ) / s) p

private lemma twoPoint_facts (p : unitInterval) {s : ℝ} (hs : 0 < s)
    (hsq : s ^ 2 = (p : ℝ) * (1 - p)) : IsBernoulliLaw (twoPoint p s) ∧
      thirdMoment (twoPoint p s) = ((p : ℝ) ^ 2 + (1 - p : ℝ) ^ 2) / s := by
  let a := (1 - (p : ℝ)) / s
  let b := -(p : ℝ) / s
  have hab : a ≠ b := by dsimp [a, b]; apply mt (div_left_inj₀ hs.ne').mp; linarith
  have h₃ : MemLp id 3 (twoPoint p s) := (memLp_three_iff_integrable_absCube _).2
    (integrable_bernoulliMeasure a b p _)
  have mean : (∫ x, x ∂twoPoint p s) = 0 := by
    rw [twoPoint, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    ring
  have var : variance id (twoPoint p s) = 1 := by
    let hprob : IsProbabilityMeasure (twoPoint p s) := by unfold twoPoint; infer_instance
    rw [variance_eq_sub (h₃.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3))]
    change (∫ x, x ^ 2 ∂twoPoint p s) - (∫ x, x ∂twoPoint p s) ^ 2 = 1
    rw [mean, twoPoint, integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    field_simp
    linarith only [hsq]
  have laws : IsStandardizedLaw (twoPoint p s) :=
    ⟨by unfold twoPoint; infer_instance, mean, var, h₃⟩
  refine ⟨⟨laws, a, b, hab, bernoulliMeasure_apply_of_notMem_of_notMem p (by measurability)
    (by simp [a]) (by simp [b])⟩, ?_⟩
  rw [thirdMoment, twoPoint, integral_bernoulliMeasure]
  have ha : 0 ≤ (1 - (p : ℝ)) / s := div_nonneg (sub_nonneg.mpr p.2.2) hs.le
  have hb : -(p : ℝ) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.2.1) hs.le
  rw [abs_of_nonneg ha, abs_of_nonpos hb]
  simp only [smul_eq_mul]
  field_simp
  linear_combination -((p : ℝ) ^ 2 + (1 - p : ℝ) ^ 2) * hsq

private lemma cdf_twoPoint (p : unitInterval) {s : ℝ} (hs : 0 < s)
    (hsq : s ^ 2 = (p : ℝ) * (1 - p)) (n : ℕ+) (k : ℕ) :
    cdf (normalizedLaw (twoPoint p s) n) (((k : ℝ) - n.1 * (p : ℝ)) / (√(n.1 : ℝ) * s)) =
      1 - binomTail n.1 (k + 1) p := by
  classical
  let a := (1 - (p : ℝ)) / s
  let b := -(p : ℝ) / s
  let μ := twoPoint p s
  let ν := iidLaw μ
  have hab : b ≠ a := by dsimp [a, b]; apply mt (div_left_inj₀ hs.ne').mp; linarith
  have hμ : IsStandardizedLaw μ := (twoPoint_facts p hs hsq).1.1
  let hν : IsProbabilityMeasure ν := iidLaw_probability hμ
  let E := fun (i : Fin n.1) ↦ (fun ω : ℕ → ℝ ↦ ω i.val) ⁻¹' {a}
  have hm (i) : MeasurableSet (E i) := (measurable_pi_apply _) (measurableSet_singleton a)
  have hi : iIndepSet E ν := by
    apply (iIndepSet_iff_meas_biInter hm).2
    intro I
    exact ((iidLaw_independent hμ).precomp (g := Fin.val) Fin.val_injective).meas_biInter
      (S := I) (fun _ _ ↦ ⟨{a}, measurableSet_singleton a, rfl⟩)
  have mass (i) : ν.real (E i) = p := by
    rw [show ν.real (E i) = (ν.map (fun ω : ℕ → ℝ ↦ ω i.val)).real {a} from
      (map_measureReal_apply (μ := ν) (measurable_pi_apply i.val) (measurableSet_singleton a)).symm,
      iidLaw_map_eval hμ]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton a) rfl hab
  let C := fun (ω : ℕ → ℝ) ↦ {i | ω ∈ E i}.ncard
  have supp (i : ℕ) : ∀ᵐ ω ∂ν, ω i ∈ ({a, b} : Set ℝ) := by
    have hh : ∀ᵐ x ∂μ, x ∈ ({a, b} : Set ℝ) := by
      rw [ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem p (by measurability)
        (by simp [a]) (by simp [b])
    rw [← iidLaw_map_eval hμ i] at hh
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable (by measurability)).mp hh
  have eq : ∀ᵐ ω ∂ν, normalizedSum n ω = ((C ω : ℝ) - n.1 * p) / (√(n.1 : ℝ) * s) := by
    filter_upwards [ae_all_iff.mpr supp] with ω hω
    have hc : (C ω : ℝ) = ∑ i : Fin n.1, if ω ∈ E i then (1 : ℝ) else 0 := by
      simp [C, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have pt (i : Fin n.1) : ω i = ((if ω ∈ E i then 1 else 0) - (p : ℝ)) / s := by
      rcases (Set.mem_insert_iff.mp (hω i)) with h | h
      · simp [E, h, a]
      · change ω i = b at h
        simp [E, h, hab, b]
    rw [normalizedSum, ← Fin.sum_univ_eq_sum_range, Finset.sum_congr rfl (fun i _ ↦ pt i),
      ← Finset.sum_div, Finset.sum_sub_distrib, ← hc]
    simp [div_div, mul_comm s]
  rw [normalized_cdf_eq hμ]
  have same : {ω | normalizedSum n ω ≤ ((k : ℝ) - n.1 * p) / (√(n.1 : ℝ) * s)} =ᵐ[ν]
      {ω | k + 1 ≤ C ω}ᶜ := by
    filter_upwards [eq] with ω hω
    have hn : 0 < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hω, div_le_div_iff_of_pos_right (mul_pos
      (sqrt_pos.mpr hn) hs), sub_le_sub_iff_right, Nat.cast_le, not_le, Nat.lt_succ_iff]
  rw [measureReal_congr same, measureReal_compl₀]
  · simpa [ν, C] using hi.measureReal_le_ncard hm mass (k + 1)
  · have hC : Measurable C := by
      have hf (ω : ℕ → ℝ) : C ω = ∑ i : Fin n.1, (E i).indicator (1 : (ℕ → ℝ) → ℕ) ω := by
        simp [C, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Set.indicator_apply]
      rw [funext hf]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hm i)
    exact (measurableSet_le measurable_const hC).nullMeasurableSet

/-- **Statement of Esseen's asymptotic lower bound for a two-point law.** For a probability
measure $\mu$ on $\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, let $\beta_3(\mu) = \int |x|^3 \, d\mu$, and let
$C_E = (\sqrt{10} + 3)/(6\sqrt{2\pi})$. This is the proposition that there is a probability
measure $\mu$ on $\mathbb{R}$ with mean $0$ and variance $1$ that is concentrated on two distinct
points, such that for every real $\varepsilon > 0$ and every $N \in \mathbb{N}$ there is a positive
integer $n \ge N$ with
$$\Delta_n(\mu) \ge \frac{(C_E - \varepsilon)\,\beta_3(\mu)}{\sqrt{n}}.$$

Source: catalogue C19a, lower-row Bernoulli asymptotic comment. A single
actual standardized two-point law is chosen before epsilon and the sample-size
threshold. Its normalized sums approach the lower coefficient along arbitrarily
large sample sizes; an original Esseen primary comparison remains a source gap. -/
def esseenBernoulliAsymptoticLowerBound : Prop :=
  ∃ μ : Measure ℝ, IsBernoulliLaw μ ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n : ℕ+, N ≤ n.1 ∧
      (esseenConstant - ε) * thirdMoment μ / Real.sqrt (n.1 : ℝ) ≤ kolmogorovError μ n

/-- **Esseen's asymptotic lower bound for a two-point law.** For a probability measure $\mu$ on
$\mathbb{R}$ and an integer $n \ge 1$, let $F_n$ be the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ for independent random variables $X_1, X_2, \dots$ each with law
$\mu$, let $\Delta_n(\mu) = \sup_{x \in \mathbb{R}} |F_n(x) - \Phi(x)|$, where $\Phi$ is the
standard normal distribution function, let $\beta_3(\mu) = \int |x|^3 \, d\mu$, and let
$C_E = (\sqrt{10} + 3)/(6\sqrt{2\pi})$. There is a probability measure $\mu$ on $\mathbb{R}$ with
mean $0$ and variance $1$ that is concentrated on two distinct points, such that for every real
$\varepsilon > 0$ and every $N \in \mathbb{N}$ there is a positive integer $n \ge N$ with
$$\Delta_n(\mu) \ge \frac{(C_E - \varepsilon)\,\beta_3(\mu)}{\sqrt{n}}.$$

In other words, $\limsup_{n \to \infty} \sqrt{n}\,\Delta_n(\mu) / \beta_3(\mu) \ge C_E$.

Source: catalogue C19a, the asymptotic normalized Bernoulli lower-row clause. -/
theorem esseenBernoulliAsymptoticLowerBound_holds : esseenBernoulliAsymptoticLowerBound := by
  let t := √(10 : ℝ)
  have ht : t ^ 2 = 10 := sq_sqrt (by norm_num)
  have ht₀ : 0 ≤ t := sqrt_nonneg _
  have ht₃ : 3 < t := by nlinarith
  have ht₄ : t < 4 := by nlinarith
  let p : unitInterval := ⟨(4 - t) / 2, by constructor <;> linarith⟩
  have hp : 0 < (p : ℝ) := by change 0 < (4 - t) / 2; linarith
  have hp₂ : (p : ℝ) < 1 / 2 := by change (4 - t) / 2 < 1 / 2; linarith
  let s := √((p : ℝ) * (1 - p))
  have hv : 0 < (p : ℝ) * (1 - p) := mul_pos hp (by linarith)
  have hs : 0 < s := sqrt_pos.mpr hv
  have hsq : s ^ 2 = (p : ℝ) * (1 - p) := sq_sqrt hv.le
  let μ := twoPoint p s
  obtain ⟨hμ, hthird⟩ := twoPoint_facts p hs hsq
  refine ⟨μ, hμ, ?_⟩
  intro ε hε N
  have key : (t + 3) * ((p : ℝ) ^ 2 + (1 - p : ℝ) ^ 2) = 2 * (2 - (p : ℝ)) := by
    dsimp [p]
    linear_combination ((t - 3) / 2) * ht
  have coef : esseenConstant * thirdMoment μ = (2 - (p : ℝ)) / 3 * ((√(2 * π))⁻¹ / s) := by
    rw [show thirdMoment μ = _ from hthird]
    change (t + 3) / (6 * √(2 * π)) * (((p : ℝ) ^ 2 + (1 - p : ℝ) ^ 2) / s) = _
    field_simp
    linarith only [key]
  let d := (esseenConstant - ε) * thirdMoment μ
  have hd : d < (2 - (p : ℝ)) / 3 * ((√(2 * π))⁻¹ / s) := by
    rw [← coef]
    exact mul_lt_mul_of_pos_right (by linarith) (thirdMoment_positive hμ.1)
  obtain ⟨m, hm, h⟩ := ((eventually_ge_atTop N).and (binomial_lower hp hp₂ hd)).exists
  let n : ℕ+ := ⟨m + 1, Nat.succ_pos _⟩
  refine ⟨n, hm.trans (Nat.le_succ _), ?_⟩
  have hc : cdf (normalizedLaw μ n) (score p m) = 1 - binomTail (m + 1) (cut p m + 1) p := by
    simpa only [score, n, Nat.cast_add, Nat.cast_one] using cdf_twoPoint p hs hsq n (cut p m)
  rw [← hc] at h
  have hΔ := (le_abs_self _).trans (pointwise_le_kolmogorovError μ n (score p m))
  have hn : (0 : ℝ) < n.val := Nat.cast_pos.mpr n.pos
  apply (div_le_iff₀ (sqrt_pos.mpr hn)).mpr
  calc d ≤ √(m : ℝ) * (cdf (normalizedLaw μ n) (score p m) - normalCDF (score p m)) := h
       _ ≤ √(m : ℝ) * kolmogorovError μ n := mul_le_mul_of_nonneg_left hΔ (sqrt_nonneg _)
       _ ≤ √(n.val : ℝ) * kolmogorovError μ n := mul_le_mul_of_nonneg_right
          (sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)) (kolmogorovError_nonnegative _ _)
       _ = _ := mul_comm _ _

end BerryEsseenWanted
