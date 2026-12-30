/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal allocations for two binary treatment arms

Proof note for `neyman_rosenberger_optimal_allocations`. The reciprocal objective has an exact
nonnegative squared gap above its minimum. After expansion, the failure objective differs from a
positive multiple of `pA/ρ + pB/(1-ρ)` only by a constant. Both equality cases therefore follow
from the same squared gap.

Source: D. S. Robertson, K. M. Lee, B. C. López-Kolkovska and S. S. Villar,
*Response-adaptive randomization in clinical trials: from myths to practical considerations*,
Statist. Sci. 38(2) (2023), 185–208, §§2.3 and 3.2, Eqs. (4)–(6),
[open article](https://pmc.ncbi.nlm.nih.gov/articles/PMC7614644/).
-/

namespace WantedExt.Probability.NeymanRosenbergerAllocationsWanted

open Set

private noncomputable def risk (A B x : ℝ) := A / x + B / (1 - x)

private lemma risk_strict {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictConvexOn ℝ (Ioo 0 1) (risk A B) := by
  have inv : StrictConvexOn ℝ (Ioi 0) (fun x : ℝ => x⁻¹) := by
    simpa using (strictConvexOn_zpow (m := -1) (by decide) (by decide))
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h₁ := inv.2 hx.1 hy.1 hxy ha hb hab
  have h₂ := inv.2 (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) (sub_right_injective.ne hxy) ha hb hab
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  rw [show a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) by linarith only [hab]] at h₂
  unfold risk
  simp only [div_eq_mul_inv]
  linarith only [mul_lt_mul_of_pos_left h₁ hA, mul_lt_mul_of_pos_left h₂ hB]

-- Completing the square gives the global comparison and its equality case on the open interval.
private lemma risk_min {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let r := √A / (√A + √B)
    r ∈ Ioo 0 1 ∧ IsMinOn (risk A B) (Ioo 0 1) r ∧
      ∀ x ∈ Ioo 0 1, risk A B x = risk A B r ↔ x = r := by
  let u := Real.sqrt A
  let v := Real.sqrt B
  let r := u / (u + v)
  change r ∈ Ioo 0 1 ∧ IsMinOn _ _ r ∧ _
  have hu : 0 < u := Real.sqrt_pos.mpr hA
  have hv : 0 < v := Real.sqrt_pos.mpr hB
  have hs := add_pos hu hv
  have hr : r ∈ Ioo 0 1 := ⟨div_pos hu hs, (div_lt_one hs).mpr (lt_add_of_pos_right _ hv)⟩
  have gap (x : ℝ) (hx : x ∈ Ioo 0 1) :
      risk A B x = (u + v) ^ 2 + ((u + v) * x - u) ^ 2 / (x * (1 - x)) := by
    rw [risk, ← Real.sq_sqrt hA.le, ← Real.sq_sqrt hB.le]
    change u ^ 2 / x + v ^ 2 / (1 - x) = _
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  have val : risk A B r = (u + v) ^ 2 := by
    rw [gap r hr, show (u + v) * r = u by dsimp [r]; field_simp]
    simp
  refine ⟨hr, isMinOn_iff.mpr (fun x hx => ?_), fun x hx => ?_⟩
  · rw [val, gap x hx]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos hx.1 (sub_pos.mpr hx.2)).le)
  · constructor
    · intro e
      rw [val, gap x hx] at e
      have e₀ : ((u + v) * x - u) ^ 2 / (x * (1 - x)) = 0 := by linarith only [e]
      have en := (div_eq_zero_iff.mp e₀).resolve_right (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
      apply (eq_div_iff hs.ne').mpr
      linarith only [sq_eq_zero_iff.mp en]
    · rintro rfl
      rfl

/-- **Neyman and Rosenberger optimal binary-trial allocations.** For success probabilities
`pA, pB ∈ (0, 1)`, put `qA = 1 - pA`, `qB = 1 - pB`,
`V ρ = pA * qA / ρ + pB * qB / (1 - ρ)` and
`F ρ = (ρ * qA + (1 - ρ) * qB) * V ρ`.
On `(0, 1)`, `V` is strictly convex and has the unique global minimizer
`ρN = √(pA * qA) / (√(pA * qA) + √(pB * qB))`.
The unique global minimizer of `F` is
`ρR = √pA / (√pA + √pB)`, and `ρR > 1 / 2` if and only if `pA > pB`.
Both minimizers belong to `(0, 1)`.
For every positive variance bound `v₀` and interior allocation `ρ`, the real-valued
sample size `n = V ρ / v₀` is positive, satisfies `V ρ / n = v₀`, and has expected
failures `n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀`.
Fixed power is interpreted through this Wald variance surrogate.

Source: W. F. Rosenberger, N. Stallard, A. Ivanova, C. N. Harper, and M. L. Ricks,
"Optimal adaptive designs for binary response trials", Biometrics 57(3) (2001),
909–913, Section 2, https://doi.org/10.1111/j.0006-341X.2001.00909.x.

Source: F. Hu and W. F. Rosenberger, The Theory of Response-Adaptive Randomization in
Clinical Trials, Wiley (2006), Chapter 2, https://doi.org/10.1002/047005588X. -/
public theorem neyman_rosenberger_optimal_allocations
    (pA pB : ℝ) (hpA : pA ∈ Set.Ioo 0 1) (hpB : pB ∈ Set.Ioo 0 1) :
    let qA := 1 - pA
    let qB := 1 - pB
    let V : ℝ → ℝ := fun ρ => pA * qA / ρ + pB * qB / (1 - ρ)
    let F : ℝ → ℝ := fun ρ => (ρ * qA + (1 - ρ) * qB) * V ρ
    let ρN := Real.sqrt (pA * qA) / (Real.sqrt (pA * qA) + Real.sqrt (pB * qB))
    let ρR := Real.sqrt pA / (Real.sqrt pA + Real.sqrt pB)
    StrictConvexOn ℝ (Set.Ioo 0 1) V ∧
    (ρN ∈ Set.Ioo 0 1 ∧ IsMinOn V (Set.Ioo 0 1) ρN ∧
      ∀ ρ ∈ Set.Ioo 0 1, V ρ = V ρN ↔ ρ = ρN) ∧
    (ρR ∈ Set.Ioo 0 1 ∧ IsMinOn F (Set.Ioo 0 1) ρR ∧
      ∀ ρ ∈ Set.Ioo 0 1, F ρ = F ρR ↔ ρ = ρR) ∧
    ((1 : ℝ) / 2 < ρR ↔ pB < pA) ∧
    ∀ v₀ : ℝ, 0 < v₀ → ∀ ρ ∈ Set.Ioo 0 1,
      let n := V ρ / v₀
      0 < n ∧ V ρ / n = v₀ ∧ n * (ρ * qA + (1 - ρ) * qB) = F ρ / v₀ := by
  let qA := 1 - pA
  let qB := 1 - pB
  let V := risk (pA * qA) (pB * qB)
  let F (x : ℝ) := (x * qA + (1 - x) * qB) * V x
  let rN := √(pA * qA) / (√(pA * qA) + √(pB * qB))
  let rR := √pA / (√pA + √pB)
  change StrictConvexOn ℝ (Ioo 0 1) V ∧
    (rN ∈ Ioo 0 1 ∧ IsMinOn V (Ioo 0 1) rN ∧ _) ∧
    (rR ∈ Ioo 0 1 ∧ IsMinOn F (Ioo 0 1) rR ∧ _) ∧ _
  have qa : 0 < qA := sub_pos.mpr hpA.2
  have qb : 0 < qB := sub_pos.mpr hpB.2
  have hA := mul_pos hpA.1 qa
  have hB := mul_pos hpB.1 qb
  have hN := risk_min hA hB
  obtain ⟨hR, hm, he⟩ := risk_min hpA.1 hpB.1
  -- On the interior the failure objective is an increasing affine function of a
  -- second variance - type objective, now with success probabilities as weights.
  have transform (x : ℝ) (hx : x ∈ Ioo 0 1) :
      F x = (qA - qB) * (pA * qA - pB * qB) + (qA * qB) * risk pA pB x := by
    unfold F V risk
    field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']
    ring
  have hQ := mul_pos qa qb
  refine ⟨risk_strict hA hB, hN, ⟨hR, isMinOn_iff.mpr (fun x hx => ?_), fun x hx => ?_⟩,
    ?_, ?_⟩
  · rw [transform _ hR, transform _ hx]
    gcongr
    exact (isMinOn_iff.mp hm) x hx
  · change F x = F rR ↔ x = rR
    rw [transform _ hx, transform _ hR, add_right_inj, mul_right_inj' hQ.ne']
    exact he x hx
  · have hsum := add_pos (Real.sqrt_pos.mpr hpA.1) (Real.sqrt_pos.mpr hpB.1)
    change 1 / 2 < √pA / (√pA + √pB) ↔ _
    rw [lt_div_iff₀ hsum, ← Real.sqrt_lt_sqrt_iff hpB.1.le]
    constructor <;> intro h <;> linarith
  · intro v₀ hv₀ x hx
    have hV : 0 < V x := add_pos (div_pos hA hx.1) (div_pos hB (sub_pos.mpr hx.2))
    change 0 < V x / v₀ ∧ V x / (V x / v₀) = v₀ ∧ _
    exact ⟨div_pos hV hv₀, by field_simp [hV.ne'], by dsimp [F, V, risk, qA, qB]; ring⟩

end WantedExt.Probability.NeymanRosenbergerAllocationsWanted
