/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.DensityGame
import Domains.Biology.Dynamics.ReplicatorStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The frequency clock of a two-strategy density game

The two coordinates are indexed by `0, 1`. Time is continuous. The density is a
nonnegative vector with positive total, so either strategy may be absent.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games*, Journal of
Theoretical Biology (2013), Section 3, Eq. (5) and Theorem 2,
<https://doi.org/10.1016/j.jtbi.2013.05.029> (not read; unverified).
-/

@[expose] public noncomputable section

open Filter Set Topology Matrix
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Demography.LifeTable
open MathlibExt.Biology.Dynamics.Replicator
open Domains.Biology.Ecology.DensityGame

namespace Domains.Biology.Ecology.EqualGrowthDensityGame

local notation "V" => Fin 2 → ℝ
local notation "Pay" => Matrix (Fin 2) (Fin 2) ℝ

variable {A : Pay} {r : ℝ}

/-- Payoff `A i 0 * u + A i 1 * (1 - u)` of row `i` against frequencies `u, 1 - u`. -/
def payoff (A : Pay) (i : Fin 2) (u : ℝ) := A i 0 * u + A i 1 * (1 - u)

/-- The weighted mean of the reciprocal carrying capacities at frequency `u`,
with weights `u, 1 - u`. A term with denominator zero is zero. -/
def pressure (A : Pay) (u : ℝ) := u / payoff A 0 u + (1 - u) / payoff A 1 u

/-- The two-strategy replicator field `u(1-u)(K₁-K₂)` for the first frequency `u`,
where `K₁` and `K₂` are the payoffs of rows 0 and 1 against `u, 1-u`. -/
def drift (A : Pay) (u : ℝ) := u * (1 - u) * (payoff A 0 u - payoff A 1 u)

/-- The clock speed `r T/(K₁ K₂)` for equal growth rate `r`, total density `T` and
payoffs `K₁, K₂` against frequencies `u, 1 - u`. Division by zero is zero. -/
def speed (r : ℝ) (A : Pay) (u T : ℝ) := r * T / (payoff A 0 u * payoff A 1 u)

/-- A positive payoff matrix gives positive capacities on the closed frequency interval. -/
theorem payoff_pos (hA : ∀ i j, 0 < A i j) (i : Fin 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < payoff A i u := by
  unfold payoff
  rcases hu.1.eq_or_lt with h | h
  · simpa [← h] using hA i 1
  exact add_pos_of_pos_of_nonneg (mul_pos (hA i 0) h)
    (mul_nonneg (hA i 1).le (sub_nonneg.mpr hu.2))

private theorem pressure_pos (hA : ∀ i j, 0 < A i j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < pressure A u := by
  have hp := payoff_pos hA 0 hu
  have hq := payoff_pos hA 1 hu
  unfold pressure
  rcases hu.1.eq_or_lt with h | h
  · rw [← h] at hq ⊢
    simp only [zero_div, zero_add, sub_zero]
    exact one_div_pos.mpr hq
  exact add_pos_of_pos_of_nonneg (div_pos h hp) (div_nonneg (sub_nonneg.mpr hu.2) hq.le)

/-- The reciprocal-capacity average is continuous at every frequency for positive payoffs. -/
theorem pressure_continuousAt (hA : ∀ i j, 0 < A i j) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (pressure A) u := by
  have h (i : Fin 2) : ContinuousAt (payoff A i) u := by unfold payoff; fun_prop
  exact (continuousAt_id.div (h 0) (payoff_pos hA 0 hu).ne').add
    ((continuousAt_const.sub continuousAt_id).div (h 1) (payoff_pos hA 1 hu).ne')

/-- At any positive-total state of the two-strategy density equation, total growth is
total density times the frequency-weighted per-capita rate. The first frequency derivative
is the product of the frequencies times the difference of per-capita rates. Here growth
rates may differ, and division by a zero carrying capacity is interpreted as zero.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) (not read; unverified). -/
theorem instantaneous_rates {q : V} {x : ℝ → V} {t : ℝ}
    (hx : HasDerivAt x (field q A (x t)) t) (ht : 0 < ∑ i, x t i) :
    let T := fun s => ∑ i, x s i
    let g := fun i => q i * (1 - T t / carryingCapacity A (x t) i)
    let y := populationShare (x t)
    HasDerivAt T (T t * (∑ i, y i * g i)) t ∧
      HasDerivAt (fun s => populationShare (x s) 0) (y 0 * y 1 * (g 0 - g 1)) t := by
  have hsum : HasDerivAt (fun s => ∑ i, x s i) (∑ i, field q A (x t) i) t := by
    simp only [Fin.sum_univ_two]
    exact (hasDerivAt_pi.1 hx 0).fun_add (hasDerivAt_pi.1 hx 1)
  dsimp only
  rw [Fin.sum_univ_two] at ht
  constructor
  · refine hsum.congr_deriv ?_
    simp only [Fin.sum_univ_two, field, populationShare]
    rw [mul_add, ← mul_assoc (x t 0 + x t 1), mul_div_cancel₀ _ ht.ne',
      ← mul_assoc (x t 0 + x t 1), mul_div_cancel₀ _ ht.ne']
    ring
  · refine ((hasDerivAt_pi.1 hx 0).fun_div hsum
      (by rw [Fin.sum_univ_two]; exact ht.ne')).congr_deriv ?_
    simp only [Fin.sum_univ_two, field, populationShare]
    field_simp
    ring

private def chart (x : V) : V := ![populationShare x 0, 1 / ∑ i, x i]

private def densities (z : V) : V := ![z 0 / z 1, (1 - z 0) / z 1]

private def change (r : ℝ) (A : Pay) (z : V) : V :=
  ![drift A (z 0) * speed r A (z 0) (1 / z 1), r * (pressure A (z 0) - z 1)]

private theorem decode {x : V} (hx : IsValidPopulation x) : densities (chart x) = x := by
  have h := hx.sum_pos.ne'
  have hs := sum_populationShare h
  rw [Fin.sum_univ_two] at hs
  funext i
  fin_cases i
  · change populationShare x 0 / (1 / ∑ j, x j) = x 0
    rw [populationShare, div_div_div_cancel_right₀ h, div_one]
  · change (1 - populationShare x 0) / (1 / ∑ j, x j) = x 1
    rw [show 1 - populationShare x 0 = populationShare x 1 by linarith,
      populationShare, div_div_div_cancel_right₀ h, div_one]

private theorem total (z : V) : (∑ i, densities z i) = 1 / z 1 := by
  simp [Fin.sum_univ_two, densities, ← add_div]

private theorem encode {z : V} (hw : 0 < z 1) : chart (densities z) = z := by
  funext i
  fin_cases i
  · change populationShare (densities z) 0 = z 0
    rw [populationShare, total]
    exact (div_div_div_cancel_right₀ hw.ne' _ 1).trans (div_one _)
  · change 1 / (∑ j, densities z j) = z 1
    rw [total, one_div_one_div]

private theorem valid {z : V} (hu : z 0 ∈ Icc (0 : ℝ) 1) (hw : 0 < z 1) :
    IsValidPopulation (densities z) := by
  refine ⟨?_, (total z).symm ▸ one_div_pos.mpr hw⟩
  intro i
  fin_cases i
  · exact div_nonneg hu.1 hw.le
  · exact div_nonneg (sub_nonneg.mpr hu.2) hw.le

/-- The two carrying capacities at a valid population depend only on the first frequency. -/
theorem capacity_eq (A : Pay) {x : V} (hx : IsValidPopulation x) (i : Fin 2) :
    carryingCapacity A x i = payoff A i (populationShare x 0) := by
  have h := sum_populationShare hx.sum_pos.ne'
  rw [Fin.sum_univ_two] at h
  simp only [carryingCapacity, mulVec, dotProduct, Fin.sum_univ_two, payoff]
  rw [show 1 - populationShare x 0 = populationShare x 1 by linarith]

private theorem box_solution (hr : 0 < r) (hA : ∀ i j, 0 < A i j) {x : V}
    (hx : IsValidPopulation x) :
    ∃ (z : ℝ → V) (c : ℝ), z 0 = chart x ∧ 0 < c ∧ IsForwardSolution (change r A) z ∧
      ∀ t ≥ 0, z t 0 ∈ Icc (0 : ℝ) 1 ∧ 0 < z t 1 ∧ c ≤ speed r A (z t 0) (1 / z t 1) := by
  have hc : ContinuousOn (pressure A) (Icc 0 1) :=
    fun _ hu => (pressure_continuousAt hA hu).continuousWithinAt
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  let lo : V := ![0, min (chart x 1) (pressure A a)]
  let hi : V := ![1, max (chart x 1) (pressure A b)]
  have hx₀ : chart x ∈ Icc lo hi := by
    have hu := populationShare_mem_Icc hx 0
    constructor <;> intro i <;> fin_cases i
    · exact hu.1
    · exact min_le_left _ _
    · exact hu.2
    · exact le_max_left _ _
  have freq (y : V) (hy : y ∈ Icc lo hi) : y 0 ∈ Icc (0 : ℝ) 1 := ⟨hy.1 0, hy.2 0⟩
  have pos (y : V) (hy : y ∈ Icc lo hi) : 0 < y 1 :=
    lt_of_lt_of_le (lt_min (one_div_pos.mpr hx.sum_pos) (pressure_pos hA ha)) (hy.1 1)
  let rate := fun y : V => speed r A (y 0) (1 / y 1)
  have smooth (y : V) (hy : y ∈ Icc lo hi) :
      ContDiffAt ℝ 1 rate y ∧ ContDiffAt ℝ 1 (change r A) y := by
    have hw := (pos y hy).ne'
    have h (i : Fin 2) := (payoff_pos hA i (freq y hy)).ne'
    have hd : ContDiffAt ℝ 1 rate y := by
      unfold rate speed payoff
      unfold payoff at h
      fun_prop (disch := first | exact hw | exact mul_ne_zero (h 0) (h 1))
    refine ⟨hd, contDiffAt_pi.2 fun i => ?_⟩
    fin_cases i
    · exact ((show ContDiffAt ℝ 1 (fun u : V => drift A (u 0)) y by
        unfold drift payoff; fun_prop).mul hd)
    · have hh : ContDiffAt ℝ 1 (fun u : V => pressure A (u 0)) y := by
        unfold pressure payoff
        unfold payoff at h
        fun_prop (disch := apply h)
      exact contDiffAt_const.mul (hh.sub (contDiffAt_apply ℝ (fun _ => ℝ) 1 y))
  obtain ⟨v, hv, hvmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hx₀⟩
    (show ContinuousOn rate (Icc lo hi) from fun y hy =>
      (smooth y hy).1.continuousAt.continuousWithinAt)
  have hvp : 0 < rate v := div_pos (mul_pos hr (one_div_pos.mpr (pos v hv)))
    (mul_pos (payoff_pos hA 0 (freq v hv)) (payoff_pos hA 1 (freq v hv)))
  have cd : ContDiffOn ℝ 1 (change r A) (Icc lo hi) :=
    fun y hy => (smooth y hy).2.contDiffWithinAt
  obtain ⟨K, hK⟩ := cd.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  have hin : ∀ y ∈ Icc lo hi, ∀ i,
      (y i = lo i → 0 ≤ change r A y i) ∧ (y i = hi i → change r A y i ≤ 0) := by
    intro y hy i
    fin_cases i
    · change (y 0 = 0 → _) ∧ (y 0 = 1 → _)
      constructor <;> intro e <;> simp [change, drift, e]
    · change (y 1 = lo 1 → 0 ≤ r * (pressure A (y 0) - y 1)) ∧
        (y 1 = hi 1 → r * (pressure A (y 0) - y 1) ≤ 0)
      constructor
      · intro e
        exact mul_nonneg hr.le (sub_nonneg.mpr (e.le.trans
          ((min_le_right _ _).trans (hmin (freq y hy)))))
      · intro e
        exact mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr
          (((hmax (freq y hy)).trans (le_max_right _ _)).trans e.ge))
  obtain ⟨z, h0, hz, hd⟩ := exists_forward_solution_in_Icc (hx₀.1.trans hx₀.2) hK hin 0 hx₀
  exact ⟨z, rate v, h0, hvp, hd, fun t ht =>
    ⟨freq _ (hz t ht), pos _ (hz t ht), hvmin (hz t ht)⟩⟩

private theorem solve_of_box (hA : ∀ i j, 0 < A i j) {z : ℝ → V}
    (hz : IsForwardSolution (change r A) z)
    (hv : ∀ t ≥ 0, z t 0 ∈ Icc (0 : ℝ) 1 ∧ 0 < z t 1) :
    IsForwardSolution (field (fun _ => r) A) (densities ∘ z) := by
  intro t ht
  obtain ⟨hu, hw⟩ := hv t ht
  have hk := (payoff_pos hA 0 hu).ne'
  have hl := (payoff_pos hA 1 hu).ne'
  have h₀ := hasDerivAt_pi.1 (hz t ht) 0
  have h₁ := hasDerivAt_pi.1 (hz t ht) 1
  have hy : populationShare (densities (z t)) 0 = z t 0 := congrFun (encode hw) 0
  refine hasDerivAt_pi.2 fun i => ?_
  rw [Function.comp_apply, field, capacity_eq A (valid hu hw), hy, total]
  fin_cases i
  · change HasDerivAt _ (r * (z t 0 / z t 1) * (1 - 1 / z t 1 / payoff A 0 (z t 0))) t
    refine (h₀.fun_div h₁ hw.ne').congr_deriv ?_
    simp only [change, Matrix.cons_val_zero, Matrix.cons_val_one, pressure, drift, speed]
    field_simp
    ring
  · change HasDerivAt _ (r * ((1 - z t 0) / z t 1) * (1 - 1 / z t 1 / payoff A 1 (z t 0))) t
    refine ((h₀.const_sub 1).fun_div h₁ hw.ne').congr_deriv ?_
    simp only [change, Matrix.cons_val_zero, Matrix.cons_val_one, pressure, drift, speed]
    field_simp
    ring

private theorem smooth_field (hA : ∀ i j, 0 < A i j) {x : V} (hx : IsValidPopulation x) :
    ContDiffAt ℝ 1 (field (fun _ => r) A) x := by
  have hp (i : Fin 2) : (A *ᵥ x) i ≠ 0 := by
    have hk := payoff_pos hA i (populationShare_mem_Icc hx 0)
    rw [← capacity_eq A hx, carryingCapacity_apply] at hk
    exact fun h => by simp [h] at hk
  have hf : field (fun _ => r) A = fun y i =>
      r * y i * (1 - (∑ j, y j) ^ 2 / (A *ᵥ y) i) := by
    funext y i
    exact field_apply ..
  rw [hf]
  refine contDiffAt_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct] at hp ⊢
  fun_prop (disch := exact hp i)

-- Uniqueness only needs smoothness along the reference solution, not at the origin.
private theorem follow (hA : ∀ i j, 0 < A i j) {x y : ℝ → V}
    (hx : IsForwardSolution (field (fun _ => r) A) x)
    (hy : IsForwardSolution (field (fun _ => r) A) y)
    (hv : ∀ t ≥ 0, IsValidPopulation (y t)) (h0 : x 0 = y 0) : EqOn x y (Ici 0) := by
  intro t ht
  have hc {w : ℝ → V} (hw : IsForwardSolution (field (fun _ => r) A) w)
      {s b : ℝ} (hs : 0 ≤ s) : ContinuousOn w (Icc s b) :=
    fun u hu => (hw u (hs.trans hu.1)).continuousAt.continuousWithinAt
  have he : Icc 0 t ⊆ {s | x s = y s} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin _ h0
    · rintro s ⟨hs, hs0, -⟩
      change x s = y s at hs
      obtain ⟨K, U, hU, hK⟩ := (smooth_field (r := r) hA (hv s hs0)).exists_lipschitzOnWith
      have hxy : ∀ᶠ a in 𝓝 s, x a ∈ U ∧ y a ∈ U :=
        ((hx s hs0).continuousAt.eventually (show ∀ᶠ v in 𝓝 (x s), v ∈ U by rwa [hs])).and
          ((hy s hs0).continuousAt.eventually hU)
      obtain ⟨l, u, hsu, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hxy
      have hmem : ∀ a ∈ Ico s u, x a ∈ U ∧ y a ∈ U :=
        fun a ha => sub ⟨hsu.1.trans_le ha.1, ha.2⟩
      have heq : EqOn x y (Icc s u) := ODE_solution_unique_of_mem_Icc_right
        (v := fun _ => field (fun _ => r) A) (s := fun _ => U) (fun _ _ => hK)
        (hc hx hs0) (fun a ha => (hx a (hs0.trans ha.1)).hasDerivWithinAt)
        (fun a ha => (hmem a ha).1) (hc hy hs0)
        (fun a ha => (hy a (hs0.trans ha.1)).hasDerivWithinAt)
        (fun a ha => (hmem a ha).2) hs
      exact mem_of_superset (Ioo_mem_nhdsGT hsu.2) fun _ ha => heq (Ioo_subset_Icc_self ha)
    · rw [inter_comm]
      exact isClosed_Icc.isClosed_eq (hc hx le_rfl) (hc hy le_rfl)
  exact he ⟨ht, le_rfl⟩

/-- From every nonnegative initial density with positive total, a positive payoff matrix
and a common positive growth rate give a forward solution of the density game.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) and Theorem 2 (not read; unverified). -/
theorem exists_density (hr : 0 < r) (hA : ∀ i j, 0 < A i j) {x : V}
    (hx : IsValidPopulation x) :
    ∃ y : ℝ → V, y 0 = x ∧ IsForwardSolution (field (fun _ => r) A) y := by
  obtain ⟨z, _, h0, _, hz, hv⟩ := box_solution hr hA hx
  exact ⟨densities ∘ z, by rw [Function.comp_apply, h0, decode hx],
    solve_of_box hA hz fun t ht => ⟨(hv t ht).1, (hv t ht).2.1⟩⟩

private theorem coordinates (hr : 0 < r) (hA : ∀ i j, 0 < A i j) {x : ℝ → V}
    (hx : IsForwardSolution (field (fun _ => r) A) x) (h0 : IsValidPopulation (x 0)) :
    (∀ t ≥ 0, IsValidPopulation (x t)) ∧ IsForwardSolution (change r A) (chart ∘ x) ∧
    ∃ c > 0, ∀ t ≥ 0, c ≤ speed r A (populationShare (x t) 0) (∑ j, x t j) := by
  obtain ⟨z, c, hz0, hc, hz, hb⟩ := box_solution hr hA h0
  have eq := follow hA hx (solve_of_box hA hz fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩)
    (fun t ht => valid (hb t ht).1 (hb t ht).2.1)
    (by rw [Function.comp_apply, hz0, decode h0])
  have hv (t : ℝ) (ht : 0 ≤ t) : IsValidPopulation (x t) := by
    rw [eq ht]
    exact valid (hb t ht).1 (hb t ht).2.1
  have he : EqOn (chart ∘ x) z (Ici 0) := by
    intro t ht
    rw [Function.comp_apply, eq ht, Function.comp_apply, encode (hb t ht).2.1]
  refine ⟨hv, ?_, c, hc, ?_⟩
  · intro t ht
    have hd : DifferentiableAt ℝ (chart ∘ x) t := by
      refine DifferentiableAt.comp t ?_ (hx t ht).differentiableAt
      refine differentiableAt_pi.2 fun i => ?_
      have hs := (hv t ht).sum_pos.ne'
      fin_cases i
      · change DifferentiableAt ℝ (fun y : V => y 0 / ∑ j, y j) (x t)
        fun_prop (disch := exact hs)
      · change DifferentiableAt ℝ (fun y : V => 1 / ∑ j, y j) (x t)
        fun_prop (disch := exact hs)
    have h := (hz t ht).hasDerivWithinAt.congr (fun _ hu => he hu) (he ht)
    have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
    rw [he ht]
    exact hd.hasDerivAt.congr_deriv
      ((hd.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (h.derivWithin hu))
  · intro t ht
    have hu : populationShare (x t) 0 = z t 0 := congrFun (he ht) 0
    rw [hu, eq ht, Function.comp_apply, total]
    exact (hb t ht).2.2

/-- In a positive two-strategy game with equal positive growth rates, a forward
solution starting with nonnegative densities and positive total stays in that domain.
The first frequency has derivative `u(1-u)(K₁-K₂) r T/(K₁K₂)`, with speed bounded
below by a positive constant along the solution. The inverse total `w` has derivative
`r (pressure A u - w)`. The two strategies are numbered 0 and 1.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) and Theorem 2 (not read; unverified). -/
theorem frequency_equation (hr : 0 < r) (hA : ∀ i j, 0 < A i j) {x : ℝ → V}
    (hx : IsForwardSolution (field (fun _ => r) A) x) (h0 : IsValidPopulation (x 0)) :
    let u := fun t => populationShare (x t) 0
    let T := fun t => ∑ j, x t j
    (∀ t ≥ 0, IsValidPopulation (x t)) ∧
    (∃ c > 0, ∀ t ≥ 0, c ≤ speed r A (u t) (T t)) ∧
    (∀ t ≥ 0, HasDerivAt u (drift A (u t) * speed r A (u t) (T t)) t) ∧
    ∀ t ≥ 0, HasDerivAt (fun s => 1 / T s) (r * (pressure A (u t) - 1 / T t)) t := by
  obtain ⟨hv, hz, hb⟩ := coordinates hr hA hx h0
  refine ⟨hv, hb, fun t ht => ?_, fun t ht => hasDerivAt_pi.1 (hz t ht) 1⟩
  have he := hasDerivAt_pi.1 (hz t ht) 0
  simp only [Function.comp_apply, change, chart, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_div_one_div] at he
  exact he

/-- On the two-strategy simplex, the derivative of the first coordinate of a
replicator solution is the scalar cubic `drift A` at that coordinate. -/
theorem replicator_deriv {y : ℝ → V} (hy : IsSolution (fun v => A *ᵥ v) y)
    (h0 : (∀ i, 0 ≤ y 0 i) ∧ ∑ i, y 0 i = 1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => y s 0) (drift A (y t 0)) t := by
  have hs := (hy.mem_simplex (continuous_mulVec_fitness A) h0.1 h0.2 ht).2
  rw [Fin.sum_univ_two] at hs
  apply (hy.hasDerivAt 0 t ht).congr_deriv
  simp only [meanFitness, mulVec, dotProduct, Fin.sum_univ_two, drift, payoff]
  rw [show y t 1 = 1 - y t 0 by linarith]
  ring

private theorem scalar_agreement {u v f : ℝ → ℝ} (hf : Continuous f)
    (hu : ∀ t ≥ 0, HasDerivAt u (drift A (u t) * f t) t)
    (hv : ∀ t ≥ 0, HasDerivAt v (drift A (v t) * f t) t) (h0 : u 0 = v 0) :
    EqOn u v (Ici 0) := by
  let g := fun t => ((1 - u t - v t) * (payoff A 0 (u t) - payoff A 1 (u t)) +
    v t * (1 - v t) * (A 0 0 - A 0 1 - A 1 0 + A 1 1)) * f t
  have hg : ContinuousOn g (Ici 0) := by
    have hcu : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
    have hcv : ContinuousOn v (Ici 0) := fun t ht => (hv t ht).continuousAt.continuousWithinAt
    unfold g payoff
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun s => u s - v s) (g t * (u t - v t)) t := by
    apply ((hu t ht).sub (hv t ht)).congr_deriv
    unfold g drift payoff
    ring
  exact fun _ ht => sub_eq_zero.mp (MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul
    isPreconnected_Ici hg hd self_mem_Ici (sub_eq_zero.mpr h0) _ ht)

/-- For every equal-growth density solution starting with nonnegative densities of
positive total, there is a strictly increasing clock from `[0,∞)` onto itself, with
derivative `r T/(K₁ K₂) > 0`, that identifies its frequencies with every replicator
solution of the same matrix game starting at those frequencies. Payoffs and the common
growth rate are strictly positive.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) and Theorem 2 (not read; unverified). -/
theorem frequency_clock (hr : 0 < r) (hA : ∀ i j, 0 < A i j) {x : ℝ → V}
    (hx : IsForwardSolution (field (fun _ => r) A) x) (h0 : IsValidPopulation (x 0)) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop ∧
      SurjOn τ (Ici 0) (Ici 0) ∧
      (∀ t ≥ 0, HasDerivAt τ (speed r A (populationShare (x t) 0) (∑ i, x t i)) t ∧
        0 < speed r A (populationShare (x t) 0) (∑ i, x t i)) ∧
      ∀ y : ℝ → V, IsSolution (fun v => A *ᵥ v) y → y 0 = populationShare (x 0) →
        ∀ t ≥ 0, populationShare (x t) = y (τ t) := by
  obtain ⟨hv, ⟨c, hc, hl⟩, hu, -⟩ := frequency_equation hr hA hx h0
  let f := fun t => speed r A (populationShare (x (max t 0)) 0) (∑ i, x (max t 0) i)
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hxt : ContinuousAt (fun s => x (max s 0)) t :=
      (hx _ (le_max_right t 0)).continuousAt.comp (f := fun s => max s 0)
        (continuous_id.max continuous_const).continuousAt
    have hT := (hv _ (le_max_right t 0)).sum_pos.ne'
    have hk := fun i => payoff_pos hA i (populationShare_mem_Icc (hv _ (le_max_right t 0)) 0)
    have hS : ContinuousAt (fun s => ∑ i, x (max s 0) i) t := by
      simp only [Fin.sum_univ_two]
      exact (continuousAt_pi.mp hxt 0).add (continuousAt_pi.mp hxt 1)
    have hp : ContinuousAt (fun s => populationShare (x (max s 0)) 0) t :=
      ((continuous_apply 0).continuousAt.comp hxt).div hS hT
    have hK (i : Fin 2) : ContinuousAt (fun s => payoff A i (populationShare (x (max s 0)) 0)) t :=
      (show Continuous (payoff A i) by unfold payoff; fun_prop).continuousAt.comp hp
    exact (continuousAt_const.mul hS).div ((hK 0).mul (hK 1)) (mul_pos (hk 0) (hk 1)).ne'
  let τ := fun t => ∫ s in (0 : ℝ)..t, f s
  have hτ (t : ℝ) : HasDerivAt τ (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hτ0 : τ 0 = 0 := intervalIntegral.integral_same
  have hge (t : ℝ) : c ≤ f t := hl _ (le_max_right t 0)
  have hd : Differentiable ℝ τ := fun t => (hτ t).differentiableAt
  have hm : StrictMonoOn τ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici _)
    hd.continuous.continuousOn fun t _ => by rw [(hτ t).deriv]; exact hc.trans_le (hge t)
  have htop : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := mul_sub_le_image_sub_of_le_deriv hd (C := c)
      (fun s => by rw [(hτ s).deriv]; exact hge s) ht
    simpa [hτ0] using h
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ τ t := hτ0 ▸ hm.monotoneOn self_mem_Ici ht ht
  refine ⟨τ, hτ0, hm, htop, ?_, ?_, ?_⟩
  · change Ici 0 ⊆ τ '' Ici 0
    simpa only [hτ0] using intermediate_value_Ici (a := 0) hd.continuous.continuousOn htop
  · intro t ht
    simpa only [f, max_eq_left ht] using And.intro (hτ t) (hc.trans_le (hge t))
  intro y hy hy0
  have hy₀ : (∀ i, 0 ≤ y 0 i) ∧ ∑ i, y 0 i = 1 := by
    rw [hy0]
    exact ⟨fun i => (populationShare_mem_Icc h0 i).1, sum_populationShare h0.sum_pos.ne'⟩
  have eq : EqOn (fun s => populationShare (x s) 0) (fun s => y (τ s) 0) (Ici 0) := by
    apply scalar_agreement (A := A) hf
    · intro t ht
      simpa only [f, max_eq_left ht] using hu t ht
    · intro t ht
      exact (replicator_deriv hy hy₀ (τ t) (hn t ht)).comp t (hτ t)
    · rw [hτ0, hy0]
  intro t ht
  have hh := eq ht
  have h₁ := sum_populationShare (hv t ht).sum_pos.ne'
  have h₂ := (hy.mem_simplex (continuous_mulVec_fitness A) hy₀.1 hy₀.2 (hn t ht)).2
  rw [Fin.sum_univ_two] at h₁ h₂
  funext i
  fin_cases i
  · exact hh
  · change populationShare (x t) 1 = y (τ t) 1
    linarith

end Domains.Biology.Ecology.EqualGrowthDensityGame
