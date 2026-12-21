/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TaskAllocation.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two task groups in the response threshold colony model

For two task groups, `s = 2` and mortalities `μ₁ < μ₂`, this module describes the equilibria
with workers: their inside allocation `x₁*` is the root in `(0, 1)` of the allocation equation,
their colony sizes are the two roots `N₋* < N₊*` of `r N / (b + N²) = μ₁ x₁* + μ₂ (1 - x₁*)`, and
the demands are `γ i / (α i x i*)`. It also proves the monotonicity of `x₁*` and `N₊*` in the
parameters and the threshold `x̂₁ < x₁*`. These are the supporting results of
`Domains.Biology.Ecology.TaskAllocation.ResponseThresholdColony.two_task_allocation`; the module
has no documented declarations.

## Implementation notes

The allocation equation `(1 - x)² = μ₁ ρ x² / μ₂ + x (1 - x) ((1 + ρ) x - 1) / μ₂`, with
`ρ = D̂₂ / D̂₁`, is studied through its quotient by `x (1 - x)`,
`allocationGap μ₁ μ₂ ρ x = (1 - x) / x - μ₁ ρ x / (μ₂ (1 - x)) - ((1 + ρ) x - 1) / μ₂`, which
strictly decreases on `(0, 1)`; at a point with `D i = γ i / (α i x i)` and recruitment equal to
the allocation-weighted mortality, the inside allocation changes at the rate
`D̂₁ μ₂ allocationGap(x₁) / Σ`. The monotonicity of `x₁*` follows from that of `allocationGap` in
the parameters: it decreases with `ρ` and `μ₁`, and when `allocationGap(x) = 0` for `μ₂`, it equals
`(1 - x) (1 - μ₂ / μ₂') / x > 0` for `μ₂' > μ₂`. For the threshold,
`μ₂ x (1 - x) allocationGap μ₁ μ₂ ρ x = μ₂ (1 - x)² + (1 + ρ) x q(x)`, where `q` is the threshold's
quadratic, which does not involve `μ₂`; so `allocationGap μ₁ μ₂ ρ x̂₁ > 0`, and `x̂₁` lies below the
inside allocation.

## References

* Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect colonies*,
  Bull. Math. Biol. 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>; numbering of
  arXiv:1511.04769v1 (the version read): Section 3, Lemma 3.2 and Theorem 3.2.
-/

@[expose] public section

open Set

namespace Domains.Biology.Ecology.TaskAllocation

/-! ### The allocation equation -/

-- The allocation equation divided by `x (1 - x)`:
-- `(1 - x) / x - μ₁ ρ x / (μ₂ (1 - x)) - ((1 + ρ) x - 1) / μ₂`.
noncomputable def allocationGap (μ₁ μ₂ ρ x : ℝ) : ℝ :=
  (1 - x) / x - μ₁ * ρ / μ₂ * (x / (1 - x)) - ((1 + ρ) * x - 1) / μ₂

theorem allocationGap_strictAntiOn {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 < μ₂) (hρ : 0 ≤ ρ) :
    StrictAntiOn (allocationGap μ₁ μ₂ ρ) (Ioo 0 1) := by
  intro x hx y hy hxy
  unfold allocationGap
  have h1 : (1 - y) / y < (1 - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]
    nlinarith
  have h2 : x / (1 - x) ≤ y / (1 - y) := by
    rw [div_le_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
    nlinarith
  have h3 : 0 ≤ μ₁ * ρ / μ₂ := by positivity
  have h4 : ((1 + ρ) * x - 1) / μ₂ ≤ ((1 + ρ) * y - 1) / μ₂ :=
    div_le_div_of_nonneg_right (by nlinarith) hμ₂.le
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

theorem allocationGap_mul {μ₁ μ₂ ρ x : ℝ} (hμ₂ : 0 < μ₂) (hx : x ∈ Ioo 0 1) :
    allocationGap μ₁ μ₂ ρ x * (x * (1 - x)) =
      (1 - x) ^ 2 - (μ₁ * ρ / μ₂ * x ^ 2 + x * (1 - x) / μ₂ * ((1 + ρ) * x - 1)) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  unfold allocationGap
  field_simp
  ring

theorem allocationGap_eq_zero_iff {μ₁ μ₂ ρ x : ℝ} (hμ₂ : 0 < μ₂) (hx : x ∈ Ioo 0 1) :
    allocationGap μ₁ μ₂ ρ x = 0 ↔
      (1 - x) ^ 2 = μ₁ * ρ / μ₂ * x ^ 2 + x * (1 - x) / μ₂ * ((1 + ρ) * x - 1) := by
  have key := allocationGap_mul (μ₁ := μ₁) (ρ := ρ) hμ₂ hx
  have hne : x * (1 - x) ≠ 0 := mul_ne_zero hx.1.ne' (sub_pos.2 hx.2).ne'
  constructor
  · intro h
    rw [h, zero_mul] at key
    linarith
  · intro h
    have : allocationGap μ₁ μ₂ ρ x * (x * (1 - x)) = 0 := by rw [key, h, sub_self]
    exact (mul_eq_zero.1 this).resolve_right hne

theorem existsUnique_allocationGap_eq_zero {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hρ : 0 < ρ) : ∃! x, x ∈ Ioo 0 1 ∧ allocationGap μ₁ μ₂ ρ x = 0 := by
  set c : ℝ → ℝ := fun x =>
    (1 - x) ^ 2 - (μ₁ * ρ / μ₂ * x ^ 2 + x * (1 - x) / μ₂ * ((1 + ρ) * x - 1))
  have hc : Continuous c := by fun_prop
  have hκ : 0 < μ₁ * ρ / μ₂ := by positivity
  obtain ⟨x, hx, hcx⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, c x = 0 := intermediate_value_Ioo' zero_le_one
    hc.continuousOn ⟨by simp only [c]; norm_num; linarith, by simp only [c]; norm_num⟩
  have hgx : allocationGap μ₁ μ₂ ρ x = 0 :=
    (allocationGap_eq_zero_iff hμ₂ hx).2 (by simp only [c] at hcx; linarith)
  refine ⟨x, ⟨hx, hgx⟩, fun y ⟨hy, hgy⟩ => ?_⟩
  exact (allocationGap_strictAntiOn hμ₁.le hμ₂ hρ.le).injOn hy hx (by rw [hgy, hgx])

-- The inside allocation `x₁*`, the root of the allocation equation in `(0, 1)`.
noncomputable def insideAllocation (μ₁ μ₂ ρ : ℝ) : ℝ :=
  sInf {x | x ∈ Ioo 0 1 ∧ allocationGap μ₁ μ₂ ρ x = 0}

theorem insideAllocation_spec {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) :
    insideAllocation μ₁ μ₂ ρ ∈ Ioo 0 1 ∧ allocationGap μ₁ μ₂ ρ (insideAllocation μ₁ μ₂ ρ) = 0 := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_allocationGap_eq_zero hμ₁ hμ₂ hρ
  have : {x | x ∈ Ioo 0 1 ∧ allocationGap μ₁ μ₂ ρ x = 0} = {x} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => huniq y hy⟩
  rw [insideAllocation, this, csInf_singleton]
  exact hx

theorem eq_insideAllocation {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) {y : ℝ}
    (hy : y ∈ Ioo 0 1) (hgy : allocationGap μ₁ μ₂ ρ y = 0) : y = insideAllocation μ₁ μ₂ ρ := by
  obtain ⟨x, -, huniq⟩ := existsUnique_allocationGap_eq_zero hμ₁ hμ₂ hρ
  rw [huniq y ⟨hy, hgy⟩, huniq _ (insideAllocation_spec hμ₁ hμ₂ hρ)]

private theorem lt_insideAllocation {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hρ : 0 < ρ)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (hpos : 0 < allocationGap μ₁ μ₂ ρ y) :
    y < insideAllocation μ₁ μ₂ ρ := by
  obtain ⟨hx, hgx⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with h | h
  · rw [h] at hgx
    linarith
  · linarith [allocationGap_strictAntiOn hμ₁.le hμ₂ hρ.le hx hy h]

private theorem insideAllocation_lt {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hρ : 0 < ρ)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (hneg : allocationGap μ₁ μ₂ ρ y < 0) :
    insideAllocation μ₁ μ₂ ρ < y := by
  obtain ⟨hx, hgx⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  by_contra h
  push Not at h
  rcases eq_or_lt_of_le h with h | h
  · rw [← h] at hgx
    linarith
  · linarith [allocationGap_strictAntiOn hμ₁.le hμ₂ hρ.le hy hx h]

-- The inside allocation decreases with `ρ = D̂₂ / D̂₁`.
theorem insideAllocation_strictAntiOn_ratio {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    StrictAntiOn (insideAllocation μ₁ μ₂) (Ioi 0) := by
  intro ρ hρ ρ' hρ' hlt
  obtain ⟨hx, hgx⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  set x := insideAllocation μ₁ μ₂ ρ
  refine insideAllocation_lt hμ₁ hμ₂ hρ' hx ?_
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1' : 1 - x ≠ 0 := hx1.ne'
  have hμ₂' : μ₂ ≠ 0 := hμ₂.ne'
  have e : allocationGap μ₁ μ₂ ρ' x = allocationGap μ₁ μ₂ ρ x -
      (ρ' - ρ) * (μ₁ / μ₂ * (x / (1 - x)) + x / μ₂) := by
    unfold allocationGap
    field_simp
    ring
  rw [e, hgx]
  have : 0 < (ρ' - ρ) * (μ₁ / μ₂ * (x / (1 - x)) + x / μ₂) := by
    have := hx.1
    have : 0 < ρ' - ρ := sub_pos.2 hlt
    positivity
  linarith

-- The inside allocation decreases with `μ₁`.
theorem insideAllocation_strictAntiOn_mortality_inside {μ₂ ρ : ℝ} (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) :
    StrictAntiOn (fun μ₁ => insideAllocation μ₁ μ₂ ρ) (Ioi 0) := by
  intro μ₁ hμ₁ μ₁' hμ₁' hlt
  obtain ⟨hx, hgx⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  set x := insideAllocation μ₁ μ₂ ρ
  refine insideAllocation_lt hμ₁' hμ₂ hρ hx ?_
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1' : 1 - x ≠ 0 := hx1.ne'
  have hμ₂' : μ₂ ≠ 0 := hμ₂.ne'
  have e : allocationGap μ₁' μ₂ ρ x = allocationGap μ₁ μ₂ ρ x -
      (μ₁' - μ₁) * (ρ / μ₂ * (x / (1 - x))) := by
    unfold allocationGap
    field_simp
    ring
  rw [e, hgx]
  have : 0 < (μ₁' - μ₁) * (ρ / μ₂ * (x / (1 - x))) := by
    have := hx.1
    have : 0 < μ₁' - μ₁ := sub_pos.2 hlt
    positivity
  linarith

-- The inside allocation increases with `μ₂`.
theorem insideAllocation_strictMonoOn_mortality_outside {μ₁ ρ : ℝ} (hμ₁ : 0 < μ₁) (hρ : 0 < ρ) :
    StrictMonoOn (fun μ₂ => insideAllocation μ₁ μ₂ ρ) (Ioi 0) := by
  intro μ₂ hμ₂ μ₂' hμ₂' hlt
  obtain ⟨hx, hgx⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  set x := insideAllocation μ₁ μ₂ ρ
  refine lt_insideAllocation hμ₁ hμ₂' hρ hx ?_
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hμ₂0 : (0 : ℝ) < μ₂ := hμ₂
  have hμ₂'0 : (0 : ℝ) < μ₂' := hμ₂'
  -- `allocationGap = (1 - x) / x - B / μ₂` with `B = μ₁ ρ x / (1 - x) + (1 + ρ) x - 1`
  have eB : ∀ m : ℝ, 0 < m → allocationGap μ₁ m ρ x =
      (1 - x) / x - (μ₁ * ρ * (x / (1 - x)) + ((1 + ρ) * x - 1)) / m := fun m hm => by
    unfold allocationGap
    field_simp
    ring
  have hB : μ₁ * ρ * (x / (1 - x)) + ((1 + ρ) * x - 1) = μ₂ * ((1 - x) / x) := by
    have := eB μ₂ hμ₂0
    rw [hgx] at this
    field_simp at this ⊢
    linarith
  rw [eB μ₂' hμ₂'0, hB]
  have : μ₂ * ((1 - x) / x) / μ₂' < (1 - x) / x := by
    rw [div_lt_iff₀ hμ₂'0]
    have : 0 < (1 - x) / x := by positivity
    nlinarith
  linarith

/-! ### Colony sizes -/

-- The larger root of `μ N² - r N + b μ = 0`.
noncomputable def colonySizePlus (r b μ : ℝ) : ℝ := (r + √(r ^ 2 - 4 * b * μ ^ 2)) / (2 * μ)

-- The smaller root of `μ N² - r N + b μ = 0`.
noncomputable def colonySizeMinus (r b μ : ℝ) : ℝ := (r - √(r ^ 2 - 4 * b * μ ^ 2)) / (2 * μ)

theorem colonySize_spec {r b μ : ℝ} (hr : 0 < r) (hb : 0 < b) (hμ : 0 < μ)
    (hD : 4 * b * μ ^ 2 < r ^ 2) :
    0 < colonySizeMinus r b μ ∧ colonySizeMinus r b μ < colonySizePlus r b μ ∧
      ∀ N, 0 < N → (r * N / (b + N ^ 2) = μ ↔ N = colonySizeMinus r b μ ∨
        N = colonySizePlus r b μ) := by
  set S := √(r ^ 2 - 4 * b * μ ^ 2) with hSdef
  have hS2 : S ^ 2 = r ^ 2 - 4 * b * μ ^ 2 := Real.sq_sqrt (by linarith)
  have hS0 : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hSr : S < r := by
    rw [hSdef]
    exact (Real.sqrt_lt' hr).2 (by nlinarith [mul_pos hb (pow_pos hμ 2)])
  refine ⟨div_pos (by linarith) (by positivity), div_lt_div_of_pos_right (by linarith)
    (by positivity), fun N hN => ?_⟩
  have hfac : μ * ((N - colonySizeMinus r b μ) * (N - colonySizePlus r b μ)) =
      μ * N ^ 2 - r * N + b * μ := by
    unfold colonySizeMinus colonySizePlus
    rw [← hSdef]
    field_simp
    ring_nf
    rw [hS2]
    ring
  have hden : 0 < b + N ^ 2 := by positivity
  rw [div_eq_iff hden.ne']
  constructor
  · intro h
    have : μ * ((N - colonySizeMinus r b μ) * (N - colonySizePlus r b μ)) = 0 := by
      rw [hfac]
      linarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hμ.ne') with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · have : μ * ((N - colonySizeMinus r b μ) * (N - colonySizePlus r b μ)) = 0 := by
        rw [h, sub_self, zero_mul, mul_zero]
      linarith
    · have : μ * ((N - colonySizeMinus r b μ) * (N - colonySizePlus r b μ)) = 0 := by
        rw [h, sub_self, mul_zero, mul_zero]
      linarith

theorem colonySizeMinus_mul_colonySizePlus {r b μ : ℝ} (hμ : 0 < μ)
    (hD : 4 * b * μ ^ 2 < r ^ 2) : colonySizeMinus r b μ * colonySizePlus r b μ = b := by
  have hS2 : √(r ^ 2 - 4 * b * μ ^ 2) ^ 2 = r ^ 2 - 4 * b * μ ^ 2 := Real.sq_sqrt (by linarith)
  unfold colonySizeMinus colonySizePlus
  generalize √(r ^ 2 - 4 * b * μ ^ 2) = S at hS2
  field_simp
  linear_combination -hS2

-- The larger colony size decreases with the mortality.
theorem colonySizePlus_strictAntiOn {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    StrictAntiOn (colonySizePlus r b) {μ | 0 < μ ∧ 4 * b * μ ^ 2 ≤ r ^ 2} := by
  intro μ hμ μ' hμ' hlt
  unfold colonySizePlus
  have hS : √(r ^ 2 - 4 * b * μ' ^ 2) ≤ √(r ^ 2 - 4 * b * μ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_pos hb (mul_pos (sub_pos.2 hlt) (add_pos hμ.1 hμ'.1))])
  have hS0 := Real.sqrt_nonneg (r ^ 2 - 4 * b * μ' ^ 2)
  calc (r + √(r ^ 2 - 4 * b * μ' ^ 2)) / (2 * μ') < (r + √(r ^ 2 - 4 * b * μ' ^ 2)) / (2 * μ) :=
        div_lt_div_of_pos_left (by linarith) (by linarith [hμ.1]) (by linarith)
    _ ≤ (r + √(r ^ 2 - 4 * b * μ ^ 2)) / (2 * μ) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith [hμ.1])

/-! ### The threshold -/

-- The threshold `x̂₁`, the smaller root of `x² - (ρ (1 + μ₁) + 2) x / (1 + ρ) + 1 / (1 + ρ)`.
noncomputable def allocationThreshold (μ₁ ρ : ℝ) : ℝ :=
  (ρ * (1 + μ₁) + 2 - √(ρ ^ 2 * (1 + μ₁) ^ 2 + 4 * ρ * μ₁)) / (2 * (1 + ρ))

theorem allocationThreshold_spec {μ₁ ρ : ℝ} (hμ₁ : 0 < μ₁) (hρ : 0 < ρ) :
    allocationThreshold μ₁ ρ ^ 2 - (ρ * (1 + μ₁) + 2) / (1 + ρ) * allocationThreshold μ₁ ρ +
        1 / (1 + ρ) = 0 ∧
      (∀ y, y ^ 2 - (ρ * (1 + μ₁) + 2) / (1 + ρ) * y + 1 / (1 + ρ) = 0 →
        allocationThreshold μ₁ ρ ≤ y) ∧
      0 < allocationThreshold μ₁ ρ ∧ allocationThreshold μ₁ ρ < 1 / (1 + ρ) := by
  set S := √(ρ ^ 2 * (1 + μ₁) ^ 2 + 4 * ρ * μ₁) with hSdef
  have hS2 : S ^ 2 = ρ ^ 2 * (1 + μ₁) ^ 2 + 4 * ρ * μ₁ := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSlo : ρ * (1 + μ₁) < S := by
    rw [hSdef]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hShi : S < ρ * (1 + μ₁) + 2 := by
    rw [hSdef]
    exact (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  have hρ1 : 0 < 1 + ρ := by linarith
  -- the factorization through the other root
  have hfac : ∀ y, y ^ 2 - (ρ * (1 + μ₁) + 2) / (1 + ρ) * y + 1 / (1 + ρ) =
      (y - allocationThreshold μ₁ ρ) * (y - (ρ * (1 + μ₁) + 2 + S) / (2 * (1 + ρ))) := by
    intro y
    unfold allocationThreshold
    rw [← hSdef]
    field_simp
    ring_nf
    rw [hS2]
    ring
  refine ⟨by rw [hfac, sub_self, zero_mul], fun y hy => ?_, ?_, ?_⟩
  · rw [hfac] at hy
    rcases mul_eq_zero.1 hy with h | h
    · linarith
    · have : allocationThreshold μ₁ ρ ≤ (ρ * (1 + μ₁) + 2 + S) / (2 * (1 + ρ)) := by
        unfold allocationThreshold
        rw [← hSdef]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  · unfold allocationThreshold
    rw [← hSdef]
    exact div_pos (by linarith) (by positivity)
  · unfold allocationThreshold
    rw [← hSdef, div_lt_div_iff₀ (by positivity) hρ1]
    nlinarith

theorem allocationThreshold_lt_insideAllocation {μ₁ μ₂ ρ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hρ : 0 < ρ) : allocationThreshold μ₁ ρ < insideAllocation μ₁ μ₂ ρ := by
  obtain ⟨hq, -, hpos, hlt⟩ := allocationThreshold_spec hμ₁ hρ
  set y := allocationThreshold μ₁ ρ
  have hρ1 : 0 < 1 + ρ := by linarith
  have hy1 : y < 1 := hlt.trans (by rw [div_lt_one hρ1]; linarith)
  have hy : y ∈ Ioo 0 1 := ⟨hpos, hy1⟩
  -- `y (1 - y) allocationGap μ₁ μ₂ ρ y = (1 - y)² + (1 + ρ) y q(y) / μ₂`, where `q(y) = 0`
  have key := allocationGap_mul (μ₁ := μ₁) (ρ := ρ) hμ₂ hy
  have hgap : 0 < allocationGap μ₁ μ₂ ρ y := by
    have e : (1 - y) ^ 2 - (μ₁ * ρ / μ₂ * y ^ 2 + y * (1 - y) / μ₂ * ((1 + ρ) * y - 1)) =
        (1 - y) ^ 2 + (1 + ρ) * y / μ₂ *
          (y ^ 2 - (ρ * (1 + μ₁) + 2) / (1 + ρ) * y + 1 / (1 + ρ)) := by
      field_simp
      ring
    rw [e, hq, mul_zero, add_zero] at key
    have h1 : 0 < (1 - y) ^ 2 := by have := sub_pos.2 hy1; positivity
    have h2 : 0 < y * (1 - y) := mul_pos hpos (sub_pos.2 hy1)
    by_contra h
    push Not at h
    have : allocationGap μ₁ μ₂ ρ y * (y * (1 - y)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h2.le
    linarith
  exact lt_insideAllocation hμ₁ hμ₂ hρ hy hgap

/-! ### Equilibria of the model with two task groups -/

namespace ResponseThresholdColony

variable {P : ResponseThresholdColony (Fin 2)}

-- The relative demand `D̂ i = γ i / (θ i α i)`.
noncomputable def relativeDemand {ι : Type*} (P : ResponseThresholdColony ι) (i : ι) : ℝ :=
  P.γ i / (P.θ i * P.α i)

-- The point with colony size `N`, inside allocation `x` and demands `γ i / (α i x i)`.
noncomputable def twoTaskPoint (P : ResponseThresholdColony (Fin 2)) (N x : ℝ) :
    ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (N, ![x, 1 - x], ![P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))])

-- For `s = 2`, `f(N_c(μ), μ) < 0` exactly when `r² > 4 b μ²`.
theorem alleeGap_criticalSize_neg_iff {ι : Type*} {Q : ResponseThresholdColony ι} (hs : Q.s = 2)
    {μ : ℝ} (hμ : 0 < μ) : Q.alleeGap μ (Q.criticalSize μ) < 0 ↔ 4 * Q.b * μ ^ 2 < Q.r ^ 2 := by
  unfold alleeGap criticalSize
  rw [hs, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  have e : μ * (Q.b + (Q.r * 1 / (μ * 2)) ^ 2) - Q.r * (Q.r * 1 / (μ * 2)) =
      (4 * Q.b * μ ^ 2 - Q.r ^ 2) / (4 * μ) := by
    field_simp
    ring
  rw [e, div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith
    · linarith
  · intro h
    exact Or.inr ⟨by linarith, by positivity⟩

-- For `N ≥ 0` and `x ∈ (0, 1)`, the point with colony size `N`, inside allocation `x` and the
-- equilibrium demands lies in the state space.
theorem twoTaskPoint_mem_stateSpace (hP : P.Positive) {N x : ℝ} (hN : 0 ≤ N) (hx : x ∈ Ioo 0 1) :
    P.twoTaskPoint N x ∈ stateSpace (Fin 2) := by
  obtain ⟨-, -, -, -, -, hγ, hα⟩ := hP
  have h1 := sub_pos.2 hx.2
  have h0 := hx.1
  refine ⟨hN, fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i
    · exact h0.le
    · exact h1.le
  · simp [twoTaskPoint, Fin.sum_univ_two]
  · fin_cases i
    · have := hγ 0; have := hα 0
      change 0 ≤ P.γ 0 / (P.α 0 * x)
      positivity
    · have := hγ 1; have := hα 1
      change 0 ≤ P.γ 1 / (P.α 1 * (1 - x))
      positivity

theorem recruitment_of_two (hs : P.s = 2) (N : ℝ) : P.recruitment N = P.r * N / (P.b + N ^ 2) := by
  unfold recruitment
  rw [hs, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]

theorem totalStimulus_twoTaskPoint_pos (hP : P.Positive) {N x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < P.totalStimulus (P.twoTaskPoint N x).2.2 := by
  obtain ⟨-, -, -, -, hθ, hγ, hα⟩ := hP
  have h1 := sub_pos.2 hx.2
  have h0 := hx.1
  have := hθ 0; have := hθ 1; have := hγ 0; have := hγ 1; have := hα 0; have := hα 1
  simp only [totalStimulus, twoTaskPoint, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  positivity

-- At a point with the equilibrium demands and recruitment equal to the allocation-weighted
-- mortality, the inside allocation changes at the rate `D̂₁ μ₂ allocationGap(x) / Σ`.
theorem colonyField_twoTaskPoint_inside (hP : P.Positive) {N x : ℝ} (hx : x ∈ Ioo 0 1)
    (hΦ : P.recruitment N = P.μ 0 * x + P.μ 1 * (1 - x)) :
    (P.colonyField (P.twoTaskPoint N x)).2.1 0 * P.totalStimulus (P.twoTaskPoint N x).2.2 =
      P.relativeDemand 0 * P.μ 1 *
        allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) x := by
  have hP' := hP
  obtain ⟨-, -, -, hμ, hθ, hγ, hα⟩ := hP'
  have hW := totalStimulus_twoTaskPoint_pos hP (N := N) hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  have hD0 : P.relativeDemand 0 = x * (P.γ 0 / (P.α 0 * x) / P.θ 0) := by
    unfold relativeDemand
    have := (hθ 0).ne'
    have := (hα 0).ne'
    field_simp
  have hD1 : P.relativeDemand 1 = (1 - x) * (P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1) := by
    unfold relativeDemand
    have := (hθ 1).ne'
    have := (hα 1).ne'
    field_simp
  have hw0 : 0 < P.γ 0 / (P.α 0 * x) / P.θ 0 := by
    have := hγ 0; have := hα 0; have := hθ 0; have := hx.1
    positivity
  rw [hD0, hD1]
  simp only [colonyField, twoTaskPoint, totalStimulus, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hΦ] at hW ⊢
  generalize P.γ 0 / (P.α 0 * x) / P.θ 0 = w₀ at hW hw0 ⊢
  generalize P.γ 1 / (P.α 1 * (1 - x)) / P.θ 1 = w₁ at hW ⊢
  have hW' : w₀ + w₁ ≠ 0 := hW.ne'
  have hw0' : w₀ ≠ 0 := hw0.ne'
  have := (hμ 1).ne'
  unfold allocationGap
  field_simp
  ring

theorem colonyField_twoTaskPoint_eq_zero (hP : P.Positive) {N x : ℝ} (hx : x ∈ Ioo 0 1)
    (hΦ : P.recruitment N = P.μ 0 * x + P.μ 1 * (1 - x))
    (hgap : allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) x = 0) :
    P.colonyField (P.twoTaskPoint N x) = 0 := by
  have hW := totalStimulus_twoTaskPoint_pos hP (N := N) hx
  have hx0 : (P.colonyField (P.twoTaskPoint N x)).2.1 0 = 0 := by
    have := colonyField_twoTaskPoint_inside hP hx hΦ
    rw [hgap, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hW.ne'
  have hsum := sum_colonyField_x (P := P) (N := N) (x := ![x, 1 - x])
    (D := ![P.γ 0 / (P.α 0 * x), P.γ 1 / (P.α 1 * (1 - x))]) hW.ne'
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel,
    sub_self, mul_zero, neg_zero] at hsum
  have hx1 : (P.colonyField (P.twoTaskPoint N x)).2.1 1 = 0 := by
    have : (P.colonyField (P.twoTaskPoint N x)).2.1 0 +
        (P.colonyField (P.twoTaskPoint N x)).2.1 1 = 0 := hsum
    linarith
  obtain ⟨-, -, -, -, -, hγ, hα⟩ := hP
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change N * (P.recruitment N - ∑ j, P.μ j * (![x, 1 - x] : Fin 2 → ℝ) j) = 0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hΦ, sub_self,
      mul_zero]
  · funext i
    fin_cases i
    · exact hx0
    · exact hx1
  · funext i
    fin_cases i
    · change N * (P.γ 0 - P.α 0 * x * (P.γ 0 / (P.α 0 * x))) = 0
      have := (hα 0).ne'
      have : x ≠ 0 := hx.1.ne'
      field_simp
      ring
    · change N * (P.γ 1 - P.α 1 * (1 - x) * (P.γ 1 / (P.α 1 * (1 - x)))) = 0
      have := (hα 1).ne'
      have : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
      field_simp
      ring

theorem relativeDemand_pos {ι : Type*} {Q : ResponseThresholdColony ι} (hP : Q.Positive)
    (i : ι) : 0 < Q.relativeDemand i := by
  obtain ⟨-, -, -, -, hθ, hγ, hα⟩ := hP
  have := hθ i; have := hγ i; have := hα i
  unfold relativeDemand
  positivity

-- In the state space, the equilibria with workers are the two points with the inside allocation
-- `x₁*` and the colony sizes `N₊*` and `N₋*`.
theorem colonyField_eq_zero_iff (hP : P.Positive) (hs : P.s = 2) (hμ : P.μ 0 < P.μ 1)
    (hH : 4 * P.b * P.μ 1 ^ 2 < P.r ^ 2) {w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hw : w ∈ stateSpace (Fin 2)) (hN : w.1 ≠ 0) :
    P.colonyField w = 0 ↔
      w = P.twoTaskPoint (colonySizePlus P.r P.b
        (P.μ 0 * insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) +
          P.μ 1 * (1 - insideAllocation (P.μ 0) (P.μ 1)
            (P.relativeDemand 1 / P.relativeDemand 0))))
          (insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0)) ∨
      w = P.twoTaskPoint (colonySizeMinus P.r P.b
        (P.μ 0 * insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0) +
          P.μ 1 * (1 - insideAllocation (P.μ 0) (P.μ 1)
            (P.relativeDemand 1 / P.relativeDemand 0))))
          (insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0)) := by
  have hP' := hP
  obtain ⟨hr, hb, -, hμp, -, -, -⟩ := hP'
  have hρ : 0 < P.relativeDemand 1 / P.relativeDemand 0 :=
    div_pos (relativeDemand_pos hP 1) (relativeDemand_pos hP 0)
  obtain ⟨hxsI, hgaps⟩ := insideAllocation_spec (hμp 0) (hμp 1) hρ
  set xs := insideAllocation (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0)
  set μbar := P.μ 0 * xs + P.μ 1 * (1 - xs)
  obtain ⟨hμlo, hμhi⟩ : P.μ 0 < μbar ∧ μbar < P.μ 1 := by
    simp only [μbar]
    constructor <;> nlinarith [hxsI.1, hxsI.2]
  have hμbar : 0 < μbar := (hμp 0).trans hμlo
  have hD : 4 * P.b * μbar ^ 2 < P.r ^ 2 := by
    have : μbar ^ 2 < P.μ 1 ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hNm, hNlt, hiff⟩ := colonySize_spec hr hb hμbar hD
  constructor
  · intro hf
    obtain ⟨hΦ, hDw⟩ := equilibrium_relations hP hf hN
    have hx0 : 0 < w.2.1 0 := lt_of_le_of_ne (hw.2.1 0) (hDw 0).1.symm
    have hx1 : 0 < w.2.1 1 := lt_of_le_of_ne (hw.2.1 1) (hDw 1).1.symm
    have hsum : w.2.1 0 + w.2.1 1 = 1 := by
      have := hw.2.2.1
      rwa [Fin.sum_univ_two] at this
    have hxI : w.2.1 0 ∈ Ioo 0 1 := ⟨hx0, by linarith⟩
    have hweq : w = P.twoTaskPoint w.1 (w.2.1 0) := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · fin_cases i
        · rfl
        · change w.2.1 1 = 1 - w.2.1 0
          linarith
      · fin_cases i
        · exact (hDw 0).2
        · change w.2.2 1 = P.γ 1 / (P.α 1 * (1 - w.2.1 0))
          rw [(hDw 1).2, show w.2.1 1 = 1 - w.2.1 0 by linarith]
    have hΦ' : P.recruitment w.1 = P.μ 0 * w.2.1 0 + P.μ 1 * (1 - w.2.1 0) := by
      rw [hΦ, Fin.sum_univ_two, show w.2.1 1 = 1 - w.2.1 0 by linarith]
    have hgap : allocationGap (P.μ 0) (P.μ 1) (P.relativeDemand 1 / P.relativeDemand 0)
        (w.2.1 0) = 0 := by
      have h := colonyField_twoTaskPoint_inside hP hxI hΦ'
      rw [← hweq, hf] at h
      have h0 : (0 : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)).2.1 0 = 0 := rfl
      rw [h0, zero_mul] at h
      have := mul_pos (relativeDemand_pos hP 0) (hμp 1)
      exact (mul_eq_zero.1 h.symm).resolve_left this.ne'
    have hxs : w.2.1 0 = xs := eq_insideAllocation (hμp 0) (hμp 1) hρ hxI hgap
    have hNpos : 0 < w.1 := lt_of_le_of_ne hw.1 (Ne.symm hN)
    have hroot : P.r * w.1 / (P.b + w.1 ^ 2) = μbar := by
      rw [← recruitment_of_two hs, hΦ', hxs]
    rcases (hiff w.1 hNpos).1 hroot with h | h
    · right
      rw [hweq, h, hxs]
    · left
      rw [hweq, h, hxs]
  · rintro (h | h)
    · rw [h]
      refine colonyField_twoTaskPoint_eq_zero hP hxsI ?_ hgaps
      rw [recruitment_of_two hs]
      exact (hiff _ (hNm.trans hNlt)).2 (Or.inr rfl)
    · rw [h]
      refine colonyField_twoTaskPoint_eq_zero hP hxsI ?_ hgaps
      rw [recruitment_of_two hs]
      exact (hiff _ hNm).2 (Or.inl rfl)

end ResponseThresholdColony

/-! ### Monotonicity of the larger colony size -/

-- `N₊*` as a function of the allocation-weighted mortality lies in the domain of
-- `colonySizePlus_strictAntiOn` for mortalities in `(0, μ₂]`.
private theorem mem_domain {r b μ μ₂ : ℝ} (hb : 0 < b) (hH : 4 * b * μ₂ ^ 2 < r ^ 2) (hμ : 0 < μ)
    (hμ₂ : μ ≤ μ₂) : μ ∈ {μ | 0 < μ ∧ 4 * b * μ ^ 2 ≤ r ^ 2} := by
  refine ⟨hμ, ?_⟩
  have : μ ^ 2 ≤ μ₂ ^ 2 := by nlinarith
  nlinarith

theorem colonySizePlus_strictMonoOn_inside {r b μ₁ μ₂ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hH : 4 * b * μ₂ ^ 2 < r ^ 2) :
    StrictMonoOn (fun y => colonySizePlus r b (μ₁ * y + μ₂ * (1 - y))) (Icc 0 1) := by
  intro y hy y' hy' hlt
  apply colonySizePlus_strictAntiOn hr hb
  · exact mem_domain hb hH (by nlinarith [hy'.1, hy'.2]) (by nlinarith [hy'.1])
  · exact mem_domain hb hH (by nlinarith [hy.1, hy.2]) (by nlinarith [hy.1])
  · nlinarith

theorem colonySizePlus_strictAntiOn_outside {r b μ₁ μ₂ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hH : 4 * b * μ₂ ^ 2 < r ^ 2) :
    StrictAntiOn (fun y => colonySizePlus r b (μ₁ * (1 - y) + μ₂ * y)) (Icc 0 1) := by
  intro y hy y' hy' hlt
  apply colonySizePlus_strictAntiOn hr hb
  · exact mem_domain hb hH (by nlinarith [hy.1, hy.2]) (by nlinarith [hy.2])
  · exact mem_domain hb hH (by nlinarith [hy'.1, hy'.2]) (by nlinarith [hy'.2])
  · nlinarith

theorem colonySizePlus_strictAntiOn_mortality_inside {r b μ₂ ρ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hμ₂ : 0 < μ₂) (hρ : 0 < ρ) (hH : 4 * b * μ₂ ^ 2 < r ^ 2) :
    StrictAntiOn (fun μ₁ => colonySizePlus r b
      (μ₁ * insideAllocation μ₁ μ₂ ρ + μ₂ * (1 - insideAllocation μ₁ μ₂ ρ))) (Ioo 0 μ₂) := by
  intro m hm m' hm' hlt
  obtain ⟨hx, -⟩ := insideAllocation_spec hm.1 hμ₂ hρ
  obtain ⟨hx', -⟩ := insideAllocation_spec hm'.1 hμ₂ hρ
  have hdec := insideAllocation_strictAntiOn_mortality_inside hμ₂ hρ hm.1 hm'.1 hlt
  simp only at hdec
  set x := insideAllocation m μ₂ ρ
  set x' := insideAllocation m' μ₂ ρ
  obtain ⟨hlo, hhi⟩ : m < m * x + μ₂ * (1 - x) ∧ m * x + μ₂ * (1 - x) < μ₂ := by
    constructor <;> nlinarith [hx.1, hx.2, hm.2]
  obtain ⟨hlo', hhi'⟩ : m' < m' * x' + μ₂ * (1 - x') ∧ m' * x' + μ₂ * (1 - x') < μ₂ := by
    constructor <;> nlinarith [hx'.1, hx'.2, hm'.2]
  apply colonySizePlus_strictAntiOn hr hb (mem_domain hb hH (hm.1.trans hlo) hhi.le)
    (mem_domain hb hH (hm'.1.trans hlo') hhi'.le)
  -- `μ₂ - (μ₂ - m) x < μ₂ - (μ₂ - m') x'`
  have h1 : (μ₂ - m') * x' < (μ₂ - m) * x := by
    have : (μ₂ - m') * x' < (μ₂ - m') * x := mul_lt_mul_of_pos_left hdec (by linarith [hm'.2])
    have : (μ₂ - m') * x ≤ (μ₂ - m) * x := mul_le_mul_of_nonneg_right (by linarith) hx.1.le
    linarith
  nlinarith

theorem colonySizePlus_strictAntiOn_ratio {r b μ₁ μ₂ : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hH : 4 * b * μ₂ ^ 2 < r ^ 2) :
    StrictAntiOn (fun ρ => colonySizePlus r b
      (μ₁ * insideAllocation μ₁ μ₂ ρ + μ₂ * (1 - insideAllocation μ₁ μ₂ ρ))) (Ioi 0) := by
  intro ρ hρ ρ' hρ' hlt
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  obtain ⟨hx, -⟩ := insideAllocation_spec hμ₁ hμ₂ hρ
  obtain ⟨hx', -⟩ := insideAllocation_spec hμ₁ hμ₂ hρ'
  have hdec := insideAllocation_strictAntiOn_ratio hμ₁ hμ₂ hρ hρ' hlt
  set x := insideAllocation μ₁ μ₂ ρ
  set x' := insideAllocation μ₁ μ₂ ρ'
  obtain ⟨hlo, hhi⟩ : μ₁ < μ₁ * x + μ₂ * (1 - x) ∧ μ₁ * x + μ₂ * (1 - x) < μ₂ := by
    constructor <;> nlinarith [hx.1, hx.2]
  obtain ⟨hlo', hhi'⟩ : μ₁ < μ₁ * x' + μ₂ * (1 - x') ∧ μ₁ * x' + μ₂ * (1 - x') < μ₂ := by
    constructor <;> nlinarith [hx'.1, hx'.2]
  apply colonySizePlus_strictAntiOn hr hb (mem_domain hb hH (hμ₁.trans hlo) hhi.le)
    (mem_domain hb hH (hμ₁.trans hlo') hhi'.le)
  nlinarith

end Domains.Biology.Ecology.TaskAllocation
