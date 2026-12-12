/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Generosity-response equilibria

When a fraction `x > 0` of a population contributes, an individual contributes if their
willingness to pay exceeds `1 / x`. For types uniform on `[0, θ]` with `0 < θ`, the next
fraction is `max 0 (1 - 1 / (θ * x))`. At `x = 0` it is zero. The equilibrium concept is a
fixed point of this aggregate response, not a Nash claim about a finite-player game.

Zero is always an equilibrium. Positive equilibria exist exactly for `4 ≤ θ`, where they
are the two quadratic roots (coinciding when `θ = 4`). Above the threshold the upper root
contracts small deviations, whereas the lower root expands them. The upper root is strictly
increasing in `θ` on `[4, ∞)` and tends to one. This is the model without service differentiation.

## References

* M. Feldman, C. Papadimitriou, J. Chuang and I. Stoica, "Free-riding and whitewashing in
  peer-to-peer systems", *IEEE Journal on Selected Areas in Communications* 24(5), 2006,
  pp. 1010–1019, §II, equations (1)–(2) and Claim 1 (uniform-type case).
* M. Babaioff, J. Chuang and M. Feldman, "Incentives in peer-to-peer systems", in
  *Algorithmic Game Theory*, Cambridge University Press, 2007, §23.3.1, pp. 597–599,
  Figure 23.2(a) and Claim 23.1.
-/

namespace MathlibExt.GameTheory.GenerosityEquilibrium

open Filter Set
open scoped Topology

/-- Aggregate contribution after applying the threshold `1 / x` to a uniform population.
Clipping at zero accounts for a threshold above the largest type. The response is zero
when the current contribution is zero; it is extended by zero to nonpositive parameters
or fractions. -/
noncomputable def response (θ x : ℝ) : ℝ :=
  if 0 < θ ∧ 0 < x then max 0 (1 - 1 / (θ * x)) else 0

/-- A contribution equilibrium is a fraction in `[0, 1]` unchanged by the response. -/
def IsEquilibrium (θ x : ℝ) : Prop := x ∈ Icc (0 : ℝ) 1 ∧ response θ x = x

@[simp] theorem response_zero (θ : ℝ) : response θ 0 = 0 := by
  simp [response]

/-- For every maximum type, zero contribution is an equilibrium. -/
theorem isEquilibrium_zero (θ : ℝ) : IsEquilibrium θ 0 := by
  simp [IsEquilibrium]

/-- The response always lies in the interval of fractions. -/
theorem response_mem_Icc (θ x : ℝ) : response θ x ∈ Icc (0 : ℝ) 1 := by
  unfold response
  split
  · rename_i h
    have hf : 0 ≤ 1 / (θ * x) := div_nonneg zero_le_one (mul_pos h.1 h.2).le
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem response_eq_self_iff {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    response θ x = x ↔ θ * x * (1 - x) = 1 := by
  have hp : 0 < θ * x := mul_pos hθ hx
  rw [response, ite_eq_left ⟨hθ, hx⟩]
  constructor
  · intro h
    have hc : 0 ≤ 1 - 1 / (θ * x) := by
      by_contra! hn
      rw [max_eq_left hn.le] at h
      linarith
    rw [max_eq_right hc] at h
    have hv : 1 / (θ * x) = 1 - x := by linarith
    have he := (div_eq_iff hp.ne').mp hv
    nlinarith only [he]
  · intro h
    have hv : 1 / (θ * x) = 1 - x := (div_eq_iff hp.ne').2 (by nlinarith only [h])
    rw [hv, sub_sub_cancel, max_eq_right hx.le]

/-- Half the gap between the positive equilibrium fractions for `4 ≤ θ`.
The square root is zero for `0 < θ < 4`, is `1 / 2` at `θ = 0` by totalized division,
and exceeds `1 / 2` when `θ < 0`. -/
noncomputable def rootGap (θ : ℝ) : ℝ := Real.sqrt (1 / 4 - 1 / θ)

/-- The lower positive equilibrium for `4 ≤ θ`, given by the quadratic formula.
Outside that range the formula gives `1 / 2` for `0 < θ < 4`, zero at `θ = 0`,
and a negative value for `θ < 0`. -/
noncomputable def lower (θ : ℝ) : ℝ := 1 / 2 - rootGap θ

/-- The upper positive equilibrium for `4 ≤ θ`, given by the quadratic formula.
Outside that range the formula gives `1 / 2` for `0 < θ < 4`, one at `θ = 0`,
and a value greater than one for `θ < 0`. -/
noncomputable def upper (θ : ℝ) : ℝ := 1 / 2 + rootGap θ

private theorem quarterBound {θ : ℝ} (hθ : 4 ≤ θ) : 1 / θ ≤ 1 / 4 :=
  (div_le_iff₀ (by linarith : 0 < θ)).mpr (by linarith)

private theorem gap_nonneg (θ : ℝ) : 0 ≤ rootGap θ := Real.sqrt_nonneg _

private theorem gap_sq {θ : ℝ} (hθ : 4 ≤ θ) : rootGap θ ^ 2 = 1 / 4 - 1 / θ :=
  Real.sq_sqrt (sub_nonneg.mpr (quarterBound hθ))

private theorem gap_lt_half {θ : ℝ} (hθ : 4 ≤ θ) : rootGap θ < 1 / 2 := by
  have hdiv : 0 < 1 / θ := one_div_pos.mpr (by linarith)
  calc
    rootGap θ < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr (quarterBound hθ)) (by nlinarith only [hdiv])
    _ = 1 / 2 := Real.sqrt_sq (by norm_num)

private theorem gap_pos {θ : ℝ} (hθ : 4 < θ) : 0 < rootGap θ := by
  apply Real.sqrt_pos.mpr
  apply sub_pos.mpr
  exact (div_lt_iff₀ (by linarith : 0 < θ)).mpr (by linarith)

private theorem factor {θ : ℝ} (hθ : 4 ≤ θ) (x : ℝ) :
    (x - lower θ) * (x - upper θ) = x ^ 2 - x + 1 / θ := by
  calc
    _ = (x - 1 / 2) ^ 2 - rootGap θ ^ 2 := by unfold lower upper; ring
    _ = _ := by rw [gap_sq hθ]; ring

/-- For a positive maximum type, a fraction is a positive equilibrium if and only if
`4 ≤ θ` and it equals one of the two quadratic roots. -/
theorem positive_equilibrium_iff {θ x : ℝ} (hθ : 0 < θ) :
    0 < x ∧ IsEquilibrium θ x ↔ 4 ≤ θ ∧ (x = lower θ ∨ x = upper θ) := by
  constructor
  · intro h
    have he := (response_eq_self_iff hθ h.1).mp h.2.2
    have hb : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    have hθ' : 4 ≤ θ := by
      have hh := mul_le_mul_of_nonneg_left hb hθ.le
      nlinarith only [hh, he]
    have hi : 1 / θ = x * (1 - x) := (div_eq_iff hθ.ne').mpr (by nlinarith only [he])
    have hz : (x - lower θ) * (x - upper θ) = 0 := by rw [factor hθ', hi]; ring
    exact ⟨hθ', (mul_eq_zero.mp hz).imp (fun h ↦ sub_eq_zero.mp h) (fun h ↦ sub_eq_zero.mp h)⟩
  · rintro ⟨hθ', he⟩
    have hg := gap_nonneg θ
    have hg' := gap_lt_half hθ'
    have hx : 0 < x ∧ x < 1 := by
      rcases he with ha | ha
      · rw [ha, lower]
        constructor <;> linarith
      · rw [ha, upper]
        constructor <;> linarith
    have hz : (x - lower θ) * (x - upper θ) = 0 :=
      mul_eq_zero.mpr (he.imp (fun h ↦ sub_eq_zero.mpr h) (fun h ↦ sub_eq_zero.mpr h))
    rw [factor hθ'] at hz
    have hi : 1 / θ = x * (1 - x) := by nlinarith only [hz]
    have hh := (div_eq_iff hθ.ne').mp hi
    exact ⟨hx.1, ⟨hx.1.le, hx.2.le⟩, (response_eq_self_iff hθ hx.1).mpr (by nlinarith only [hh])⟩

/-- The two branches lie strictly on opposite sides of one half above the threshold. -/
theorem lower_lt_half_and_half_lt_upper {θ : ℝ} (hθ : 4 < θ) : lower θ < 1 / 2 ∧ 1 / 2 < upper θ :=
  ⟨sub_lt_self _ (gap_pos hθ), lt_add_of_pos_right _ (gap_pos hθ)⟩

/-- If `0 < θ` and `θ < 4`, every equilibrium contribution fraction is zero. -/
theorem equilibrium_eq_zero_of_lt_four {θ x : ℝ} (hθ : 0 < θ) (hθ' : θ < 4)
    (h : IsEquilibrium θ x) : x = 0 := by
  by_contra hne
  exact hθ'.not_ge ((positive_equilibrium_iff hθ).mp ⟨lt_of_le_of_ne h.1.1 (Ne.symm hne), h⟩).1

/-- At the threshold, the only positive equilibrium is one half. -/
theorem positive_equilibrium_four_iff {x : ℝ} : 0 < x ∧ IsEquilibrium 4 x ↔ x = 1 / 2 := by
  rw [positive_equilibrium_iff (by norm_num : (0 : ℝ) < 4)]
  norm_num [lower, upper, rootGap]

/-- The upper branch strictly increases from the threshold onward. -/
theorem upper_strictMonoOn : StrictMonoOn upper (Ici (4 : ℝ)) := by
  intro a ha b hb hab
  have hapos : 0 < a := by linarith only [show 4 ≤ a from ha]
  have hinv : 1 / b < 1 / a := one_div_lt_one_div_of_lt hapos hab
  have hsq : rootGap a < rootGap b :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr (quarterBound ha)) (by linarith)
  unfold upper
  linarith only [hsq]

/-- The upper contribution fraction converges to one as the maximum type grows. -/
theorem tendsto_upper : Tendsto upper atTop (𝓝 1) := by
  have hi : Tendsto (fun a : ℝ ↦ 1 / a) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ ↦ a⁻¹) atTop (𝓝 0))
  have hq : Tendsto (fun a : ℝ ↦ 1 / 4 - 1 / a) atTop (𝓝 (1 / 4 - 0)) :=
    tendsto_const_nhds.sub hi
  have hs : Tendsto rootGap atTop (𝓝 (Real.sqrt (1 / 4 - 0))) :=
    (Real.continuous_sqrt.tendsto _).comp hq
  have ht : Tendsto upper atTop (𝓝 (1 / 2 + Real.sqrt (1 / 4 - 0))) :=
    tendsto_const_nhds.add hs
  have hhalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num) using 1; norm_num
  have hend : (1 / 2 + Real.sqrt (1 / 4 - 0) : ℝ) = 1 := by
    rw [sub_zero, hhalf]
    norm_num
  simpa only [hend] using ht

private theorem equilibrium_inv {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (h : IsEquilibrium θ x) : 1 / θ = x * (1 - x) := by
  have he := (response_eq_self_iff hθ hx).mp h.2
  exact (div_eq_iff hθ.ne').mpr (by nlinarith only [he])

private theorem response_sub_eq {θ x y : ℝ} (hθ : 0 < θ) (hx : 0 < x)
    (h : IsEquilibrium θ x) (hy : 1 / θ < y) :
    response θ y - x = ((1 - x) / y) * (y - x) := by
  have hy₀ : 0 < y := (one_div_pos.mpr hθ).trans hy
  have hty : 1 < θ * y := by
    have hh := (div_lt_iff₀ hθ).mp hy
    simpa only [mul_comm] using hh
  have hclip : 0 ≤ 1 - 1 / (θ * y) :=
    sub_nonneg.mpr ((div_le_iff₀ (mul_pos hθ hy₀)).mpr (by simpa using hty.le))
  rw [response, ite_eq_left ⟨hθ, hy₀⟩, max_eq_right hclip, ← div_div, equilibrium_inv hθ hx h]
  field_simp [hy₀.ne']; ring

/-- Above the threshold, the upper equilibrium contracts all sufficiently small perturbations
by a uniform factor strictly less than one per step. -/
theorem upper_locally_contracts {θ : ℝ} (ht : 4 < θ) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ ε > 0, ∀ y, |y - upper θ| < ε →
      |response θ y - upper θ| ≤ c * |y - upper θ| := by
  have hθ : 0 < θ := by linarith
  have hh := (lower_lt_half_and_half_lt_upper ht).2
  have h := (positive_equilibrium_iff hθ).mpr ⟨ht.le, Or.inr rfl⟩
  let c : ℝ := 2 * (1 - upper θ)
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (sub_nonneg.mpr h.2.1.2)
  have hc' : c < 1 := by dsimp [c]; linarith only [hh]
  refine ⟨c, hc, hc', upper θ - 1 / 2, sub_pos.mpr hh, ?_⟩
  intro y hy
  have hy' : 1 / 2 < y := by linarith only [(abs_lt.mp hy).1]
  have hy₀ : 0 < y := by linarith only [hy']
  have hcut : 1 / θ < y := by linarith only [quarterBound ht.le, hy']
  have hr : 0 ≤ (1 - upper θ) / y := div_nonneg (sub_nonneg.mpr h.2.1.2) hy₀.le
  rw [response_sub_eq hθ h.1 h.2 hcut, abs_mul, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (div_le_iff₀ hy₀).mpr
  have hmul := mul_le_mul_of_nonneg_left hy'.le hc
  dsimp [c] at hmul ⊢
  nlinarith only [hmul]

/-- Above the threshold, the lower equilibrium expands all sufficiently small nonzero
perturbations by at least a uniform factor strictly greater than one per step. -/
theorem lower_locally_expands {θ : ℝ} (ht : 4 < θ) :
    ∃ c : ℝ, 1 < c ∧ ∃ ε > 0, ∀ y, |y - lower θ| < ε →
      c * |y - lower θ| ≤ |response θ y - lower θ| := by
  have hθ : 0 < θ := by linarith
  have hh := (lower_lt_half_and_half_lt_upper ht).1
  have h := (positive_equilibrium_iff hθ).mpr ⟨ht.le, Or.inl rfl⟩
  have hcut : 1 / θ < lower θ := by
    rw [equilibrium_inv hθ h.1 h.2]
    nlinarith only [mul_pos h.1 h.1]
  let c : ℝ := 2 * (1 - lower θ)
  have hc : 1 < c := by dsimp [c]; linarith only [hh]
  let ε := min (lower θ - 1 / θ) (1 / 2 - lower θ)
  refine ⟨c, hc, ε, lt_min (sub_pos.mpr hcut) (sub_pos.mpr hh), ?_⟩
  intro y hy
  obtain ⟨hleft, hright⟩ := abs_lt.mp hy
  have hyl : 1 / θ < y := by
    have hle : ε ≤ lower θ - 1 / θ := min_le_left _ _
    linarith only [hleft, hle]
  have hyr : y < 1 / 2 := by
    have hle : ε ≤ 1 / 2 - lower θ := min_le_right _ _
    linarith only [hright, hle]
  have hy₀ : 0 < y := (one_div_pos.mpr hθ).trans hyl
  have hr : 0 ≤ (1 - lower θ) / y := div_nonneg (sub_nonneg.mpr h.2.1.2) hy₀.le
  rw [response_sub_eq hθ h.1 h.2 hyl, abs_mul, abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (le_div_iff₀ hy₀).mpr
  have hmul := mul_le_mul_of_nonneg_left hyr.le (by linarith only [hc] : 0 ≤ c)
  dsimp [c] at hmul ⊢
  nlinarith only [hmul]

end MathlibExt.GameTheory.GenerosityEquilibrium
