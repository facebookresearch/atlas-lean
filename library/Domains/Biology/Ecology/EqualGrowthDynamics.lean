/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.EqualGrowthStability
import Domains.Biology.Dynamics.ReplicatorStability
import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coexistence and bistability for two equally fast growing strategies

For `A = !![a, b; c, d]`, write `S = (a-c) + (d-b)`. The equilibrium formulas
in this file are used only when the two differences have the same nonzero sign.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) and Theorem 2, <https://doi.org/10.1016/j.jtbi.2013.05.029> (not read; unverified).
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

variable {A : Pay} {r : ℝ} {e : V} {x y : ℝ → V}

/-- For `A = !![a, b; c, d]`, the slope `(a-c) + (d-b)` of the payoff difference. -/
def slope (A : Pay) : ℝ := A 0 0 - A 1 0 + (A 1 1 - A 0 1)

/-- The interior first-strategy frequency `(d-b)/S` in the two strict regimes,
where `S = (a-c) + (d-b)`. The quotient is zero for `S = 0`. -/
def threshold (A : Pay) : ℝ := (A 1 1 - A 0 1) / slope A

/-- The candidate interior densities `((d-b)(ad-bc)/S², (a-c)(ad-bc)/S²)`,
where `S = (a-c) + (d-b)`. Both quotients are zero for `S = 0`. -/
def mixed (A : Pay) : V :=
  let D := A 0 0 * A 1 1 - A 0 1 * A 1 0
  ![(A 1 1 - A 0 1) * D / slope A ^ 2, (A 0 0 - A 1 0) * D / slope A ^ 2]

private theorem split_sign (h : (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1) ∨
    (A 1 0 < A 0 0 ∧ A 0 1 < A 1 1)) :
    slope A ≠ 0 ∧ threshold A ∈ Ioo (0 : ℝ) 1 := by
  unfold threshold slope
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · have hs : A 0 0 - A 1 0 + (A 1 1 - A 0 1) < 0 := by linarith
    exact ⟨hs.ne, div_pos_of_neg_of_neg (by linarith) hs, (div_lt_one_of_neg hs).2 (by linarith)⟩
  · have hs : 0 < A 0 0 - A 1 0 + (A 1 1 - A 0 1) := by linarith
    exact ⟨hs.ne', div_pos (by linarith) hs, (div_lt_one hs).2 (by linarith)⟩

private theorem gap (hs : slope A ≠ 0) (u : ℝ) :
    payoff A 0 u - payoff A 1 u = slope A * (u - threshold A) := by
  rw [threshold, mul_sub, mul_div_cancel₀ _ hs]
  unfold payoff slope
  ring

private theorem valid_pos (h : ∀ i, 0 < e i) : IsValidPopulation e :=
  ⟨fun i => (h i).le, by rw [Fin.sum_univ_two]; exact add_pos (h 0) (h 1)⟩

private theorem share_ext {v w : V} (hv : IsValidPopulation v) (hw : IsValidPopulation w)
    (he : populationShare v 0 = populationShare w 0) : populationShare v = populationShare w := by
  have h₁ := sum_populationShare hv.sum_pos.ne'
  have h₂ := sum_populationShare hw.sum_pos.ne'
  rw [Fin.sum_univ_two] at h₁ h₂
  funext i
  fin_cases i
  · exact he
  · change populationShare v 1 = populationShare w 1
    linarith

/-- For positive payoffs `A = !![a, b; c, d]` with `a-c` and `d-b` of the same
nonzero sign, `mixed A` is the unique positive equilibrium of the density game with
common growth rate `r > 0`. Its total is `(ad-bc)/S` and its first frequency is
`(d-b)/S`, where `S = a-c+d-b`.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem interior_equilibrium (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (h : (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1) ∨ (A 1 0 < A 0 0 ∧ A 0 1 < A 1 1)) :
    (∀ i, 0 < mixed A i) ∧ field (fun _ => r) A (mixed A) = 0 ∧
    (∑ i, mixed A i) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) / slope A ∧
    populationShare (mixed A) 0 = threshold A ∧
    ∀ v : V, (∀ i, 0 < v i) → field (fun _ => r) A v = 0 → v = mixed A := by
  obtain ⟨hs, hu⟩ := split_sign h
  let k := (A 0 0 * A 1 1 - A 0 1 * A 1 0) / slope A
  have hk : payoff A 0 (threshold A) = k := by
    unfold k payoff threshold
    field_simp
    unfold slope
    ring
  have kp : 0 < k := hk ▸ payoff_pos hA 0 (Ioo_subset_Icc_self hu)
  have first : mixed A 0 = threshold A * k := by
    simp only [mixed, Matrix.cons_val_zero, threshold, k]
    ring
  have second : mixed A 1 = (1 - threshold A) * k := by
    simp only [mixed, Matrix.cons_val_one, Matrix.cons_val_zero, threshold, k]
    field_simp
    unfold slope
    ring
  have hpos : ∀ i, 0 < mixed A i := by
    intro i
    fin_cases i
    · exact first.symm ▸ mul_pos hu.1 kp
    · exact second.symm ▸ mul_pos (sub_pos.mpr hu.2) kp
  have hm := valid_pos hpos
  have hsum : ∑ i, mixed A i = k := by rw [Fin.sum_univ_two, first, second]; ring
  have hf : populationShare (mixed A) 0 = threshold A := by
    rw [populationShare, hsum, first, mul_div_cancel_right₀ _ kp.ne']
  have nep {v : V} (hv : ∀ i, 0 < v i) : v ≠ 0 := fun h => (hv 0).ne' (congrFun h 0)
  have he : field (fun _ => r) A (mixed A) = 0 := by
    apply (field_eq_zero_iff (fun _ => hr) hA hm.nonneg (nep hpos)).2
    intro i _
    rw [capacity_eq A hm, hf, hsum]
    have hdiff := gap hs (threshold A)
    fin_cases i
    · exact hk
    · change payoff A 1 (threshold A) = k
      rw [sub_self, mul_zero] at hdiff
      linarith
  refine ⟨hpos, he, hsum, hf, fun v hv hrest => ?_⟩
  have hvp := valid_pos hv
  have heq := (field_eq_zero_iff (fun _ => hr) hA hvp.nonneg (nep hv)).mp hrest
  have eq : payoff A 0 (populationShare v 0) - payoff A 1 (populationShare v 0) = 0 := by
    rw [← capacity_eq A hvp, ← capacity_eq A hvp, heq 0 (hv 0).ne', heq 1 (hv 1).ne', sub_self]
  rw [gap hs] at eq
  exact (bijOn_populationShare (fun _ => hr) hA).injOn
    ⟨hvp.nonneg, nep hv, hrest⟩ ⟨hm.nonneg, nep hpos, he⟩
    (share_ext hvp hm ((sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hs)).trans hf.symm))

private theorem drift_lip (A : Pay) : LocallyLipschitz (drift A) := by
  have h : ContDiff ℝ 1 (drift A) := by unfold drift payoff; fun_prop
  exact h.locallyLipschitz

private theorem scalar (hy : FrequencyPath A y) :
    IsIntegralCurveOn (fun t => y t 0) (fun _ => drift A) (Ici 0) :=
  fun t ht => (replicator_deriv hy.2 hy.1 t ht).hasDerivWithinAt

private theorem simplex_sum (hy : FrequencyPath A y) {t : ℝ} (ht : 0 ≤ t) :
    y t 1 = 1 - y t 0 := by
  have h := hy.2.sum_eq_one (continuous_mulVec_fitness A) hy.1.2 ht
  rw [Fin.sum_univ_two] at h
  linarith

private theorem scalar_limit (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (he : IsValidPopulation e) (hrest : field (fun _ => r) A e = 0)
    (hx : DensityPath r A x) (hy : FrequencyPath A y) (h0 : y 0 = populationShare (x 0))
    (h : Tendsto (fun t => y t 0) atTop (𝓝 (populationShare e 0))) :
    Tendsto x atTop (𝓝 e) := by
  apply (limit_iff hr hA he hrest hx hy h0).mpr
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h
  · change Tendsto (fun t => y t 1) atTop (𝓝 (populationShare e 1))
    have hs := sum_populationShare he.sum_pos.ne'
    rw [Fin.sum_univ_two] at hs
    rw [show populationShare e 1 = 1 - populationShare e 0 by linarith]
    exact (tendsto_const_nhds.sub h).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (simplex_sum hy ht).symm)

private theorem pure_valid (hA : ∀ i j, 0 < A i j) (i : Fin 2) :
    IsValidPopulation (Pi.single i (A i i)) := by
  constructor
  · intro j
    simp only [Pi.single_apply]
    split <;> simp [le_of_lt (hA i i)]
  · simpa [Pi.single_apply] using hA i i

private theorem pure_share (hA : ∀ i j, 0 < A i j) (i : Fin 2) :
    populationShare (Pi.single i (A i i)) 0 = if i = 0 then 1 else 0 := by
  simp only [populationShare, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : i = 0
  · simp [h, (hA 0 0).ne']
  · simp [h, Ne.symm h]

/-- A trajectory starting on an axis never restores the missing strategy. It converges
to the pure equilibrium on that axis for every positive payoff matrix and common rate `r > 0`.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Eq. (5) (not read; unverified). -/
theorem axis_limit (hr : 0 < r) (hA : ∀ i j, 0 < A i j) (hx : DensityPath r A x)
    (i : Fin 2) (hz : ∀ j, j ≠ i → x 0 j = 0) :
    (∀ t ≥ 0, ∀ j, j ≠ i → x t j = 0) ∧ Tendsto x atTop (𝓝 (Pi.single i (A i i))) := by
  obtain ⟨y, hy, h0⟩ := hx.frequency
  have yz (t : ℝ) (ht : 0 ≤ t) (j : Fin 2) (h : j ≠ i) : y t j = 0 := by
    apply hy.2.eq_zero_of_eq_zero (continuous_mulVec_fitness A) _ ht
    rw [h0, populationShare, hz j h, zero_div]
  constructor
  · intro t ht j h
    obtain ⟨τ, hτ, hm, _, _, _, he⟩ := frequency_clock hr hA hx.2 hx.1
    have hp : 0 ≤ τ t := hτ ▸ hm.monotoneOn self_mem_Ici ht ht
    have hzero := (congrFun (he y hy.2 h0 t ht) j).trans (yz _ hp j h)
    have hT := ((frequency_equation hr hA hx.2 hx.1).1 t ht).sum_pos
    exact (div_eq_zero_iff.mp hzero).resolve_right hT.ne'
  apply scalar_limit hr hA (pure_valid hA i) (field_single_self (hA i i).ne') hx hy h0
  rw [pure_share hA]
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  split
  · next h => subst i; linarith [simplex_sum hy ht, yz t ht 1 (by decide)]
  · next h => exact yz t ht 0 (Ne.symm h)

private theorem scalar_dist (hy : FrequencyPath A y) (he : IsValidPopulation e)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (h : |y t 0 - populationShare e 0| < ε) : dist (y t) (populationShare e) < ε := by
  have hs := sum_populationShare he.sum_pos.ne'
  rw [Fin.sum_univ_two] at hs
  refine (dist_pi_lt_iff hε).mpr fun i => ?_
  rw [Real.dist_eq]
  fin_cases i
  · exact h
  · change |y t 1 - populationShare e 1| < ε
    rw [show y t 1 - populationShare e 1 = -(y t 0 - populationShare e 0) by
      linarith [simplex_sum hy ht], abs_neg]
    exact h

private theorem drift_zero (hs : slope A ≠ 0) : drift A (threshold A) = 0 := by
  rw [drift, gap hs, sub_self, mul_zero, mul_zero]

private theorem scalar_barrier (hs : slope A ≠ 0) (hy : FrequencyPath A y)
    (h0 : y 0 0 = threshold A) : ∀ t ≥ 0, y t 0 = threshold A := by
  have hconst : IsIntegralCurveOn (fun _ => threshold A) (fun _ => drift A) (Ici 0) := by
    intro t _
    change HasDerivWithinAt (fun _ => threshold A) (drift A (threshold A)) (Ici 0) t
    rw [drift_zero hs]
    exact hasDerivWithinAt_const ..
  exact fun _ ht => eqOn_Ici_of_isIntegralCurveOn (drift_lip A) (scalar hy) hconst h0 ht

/-- Under either strict same-sign payoff condition, the ray of initial states with
first frequency `(d-b)/(a-c+d-b)` keeps that frequency and tends to `mixed A`.
The common growth rate and all entries of `A = !![a, b; c, d]` are positive.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem invariant_ray (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (h : (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1) ∨ (A 1 0 < A 0 0 ∧ A 0 1 < A 1 1))
    (hx : DensityPath r A x) (hx₀ : populationShare (x 0) 0 = threshold A) :
    (∀ t ≥ 0, populationShare (x t) 0 = threshold A) ∧ Tendsto x atTop (𝓝 (mixed A)) := by
  obtain ⟨hp, he, _, hf, _⟩ := interior_equilibrium hr hA h
  obtain ⟨y, hy, h0⟩ := hx.frequency
  have hb := scalar_barrier (split_sign h).1 hy ((congrFun h0 0).trans hx₀)
  obtain ⟨τ, hτ, hm, _, _, _, heq⟩ := frequency_clock hr hA hx.2 hx.1
  constructor
  · intro t ht
    rw [heq y hy.2 h0 t ht]
    exact hb _ (hτ ▸ hm.monotoneOn self_mem_Ici ht ht)
  · apply scalar_limit hr hA (valid_pos hp) he hx hy h0
    rw [hf]
    exact tendsto_nhds_of_eventually_eq ((eventually_ge_atTop (0 : ℝ)).mono hb)

/-- For a positive matrix `!![a, b; c, d]` with `a < c` and `d < b`, and equal positive
rates, the positive equilibrium is Lyapunov stable. Its basin among nonnegative states of
positive total consists exactly of starts with both strategies present.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem coexistence (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (ha : A 0 0 < A 1 0) (hd : A 1 1 < A 0 1) :
    Stable (DensityPath r A) (mixed A) ∧
    ∀ x, DensityPath r A x → (Tendsto x atTop (𝓝 (mixed A)) ↔ 0 < x 0 0 * x 0 1) := by
  obtain ⟨hp, he, _, hf, _⟩ := interior_equilibrium hr hA (Or.inl ⟨ha, hd⟩)
  have hv := valid_pos hp
  obtain ⟨hs, h0, h1⟩ := split_sign (A := A) (Or.inl ⟨ha, hd⟩)
  have hneg : slope A < 0 := by unfold slope; linarith
  have left (u : ℝ) (hu : u ∈ Ioo 0 (threshold A)) : 0 < drift A u := by
    rw [drift, gap hs]
    exact mul_pos (mul_pos hu.1 (sub_pos.mpr (hu.2.trans h1)))
      (mul_pos_of_neg_of_neg hneg (sub_neg.mpr hu.2))
  have right (u : ℝ) (hu : u ∈ Ioo (threshold A) 1) : drift A u < 0 := by
    rw [drift, gap hs]
    exact mul_neg_of_pos_of_neg (mul_pos (h0.trans hu.1) (sub_pos.mpr hu.2))
      (mul_neg_of_neg_of_pos hneg (sub_pos.mpr hu.1))
  obtain ⟨hst, hat⟩ := isLyapunovStable_of_pos_of_neg (drift_lip A) h0 h1 (drift_zero hs)
    left right univ
  constructor
  · apply ((equilibrium_correspondence hr hA).2 _ hv he).1.mpr
    intro ε hε
    obtain ⟨δ, hδ, hstay⟩ := hst ε hε
    refine ⟨δ, hδ, fun y hy hnear t ht => scalar_dist hy hv ht hε ?_⟩
    rw [hf]
    refine hstay _ (scalar hy) trivial ?_ t ht
    rw [← hf, ← Real.dist_eq]
    exact (dist_le_pi_dist _ _ 0).trans_lt hnear
  intro x hx
  constructor
  · intro hlim
    have pos (i : Fin 2) : 0 < x 0 i := by
      refine (hx.1.nonneg i).lt_of_ne fun hz => ?_
      let j : Fin 2 := 1 - i
      have hne : i ≠ j := by unfold j; fin_cases i <;> decide
      have hz' : ∀ l, l ≠ j → x 0 l = 0 := by
        intro l hl
        have : l = i := by
          unfold j at hl
          fin_cases i <;> fin_cases l <;> first | rfl | exact (hl (by decide)).elim
        exact this.symm ▸ hz.symm
      have same := tendsto_nhds_unique hlim (axis_limit hr hA hx j hz').2
      have hi := congrFun same i
      rw [Pi.single_eq_of_ne hne] at hi
      exact (hp i).ne' hi
    exact mul_pos (pos 0) (pos 1)
  · intro hboth
    obtain ⟨y, hy, hy₀⟩ := hx.frequency
    apply scalar_limit hr hA hv he hx hy hy₀
    rw [hf]
    refine hat _ (scalar hy) ⟨trivial, ?_⟩
    have hpos := (mul_pos_iff.mp hboth).resolve_right fun h => (hx.1.nonneg 0).not_gt h.1
    have h₂ : 0 < y 0 1 := by rw [hy₀]; exact div_pos hpos.2 hx.1.sum_pos
    constructor
    · rw [hy₀]; exact div_pos hpos.1 hx.1.sum_pos
    · change y 0 0 < 1
      linarith [simplex_sum hy (t := 0) le_rfl]

private theorem side_sign (ha : A 1 0 < A 0 0) (hd : A 0 1 < A 1 1) :
    (∀ u ∈ Ioo 0 (threshold A), drift A u < 0) ∧
    (∀ u ∈ Ioo (threshold A) 1, 0 < drift A u) := by
  have hs : 0 < slope A := by unfold slope; linarith
  have hu := (split_sign (A := A) (Or.inr ⟨ha, hd⟩)).2
  constructor
  · intro u h
    rw [drift, gap hs.ne']
    exact mul_neg_of_pos_of_neg (mul_pos h.1 (sub_pos.mpr (h.2.trans hu.2)))
      (mul_neg_of_pos_of_neg hs (sub_neg.mpr h.2))
  · intro u h
    rw [drift, gap hs.ne']
    exact mul_pos (mul_pos (hu.1.trans h.1) (sub_pos.mpr h.2)) (mul_pos hs (sub_pos.mpr h.1))

private theorem left_limit (ha : A 1 0 < A 0 0) (hd : A 0 1 < A 1 1)
    (hy : FrequencyPath A y) (hlt : y 0 0 < threshold A) :
    Tendsto (fun t => y t 0) atTop (𝓝 0) :=
  (tendsto_of_forall_mem_Ioc_neg (drift_lip A) (scalar hy) (hy.1.1 0)
    (by simp [drift]) (fun u hu => (side_sign ha hd).1 u ⟨hu.1, hu.2.trans_lt hlt⟩)).2.2

private theorem pure_stable (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (i : Fin 2) (h : ∀ j, j ≠ i → A j i < A i i) :
    Stable (DensityPath r A) (Pi.single i (A i i)) ∧
      Attracting (DensityPath r A) (Pi.single i (A i i)) := by
  obtain ⟨_, _, _, hs, ⟨a, ha, hat⟩, _⟩ := monomorphic_stability (fun _ => hr) hA h
  refine ⟨fun ε hε => ?_, a, ha, fun x hx hnear => hat x hx.2 (by rwa [← dist_eq_norm])⟩
  obtain ⟨δ, hδ, hstay⟩ := hs ε hε
  refine ⟨δ, hδ, fun x hx hnear t ht => ?_⟩
  rw [dist_eq_norm] at hnear ⊢
  exact hstay x hx.2 hnear t ht

/-- In the coordination regime `a > c` and `d > b` of a positive two-strategy game
with a common positive growth rate, both pure equilibria are asymptotically stable.
The interior equilibrium is unstable. The first frequency below `(d-b)/(a-c+d-b)`
leads to the second pure equilibrium, above it to the first, and on it to coexistence.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem bistability (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (ha : A 1 0 < A 0 0) (hd : A 0 1 < A 1 1) :
    (∀ i, Stable (DensityPath r A) (Pi.single i (A i i)) ∧
      Attracting (DensityPath r A) (Pi.single i (A i i))) ∧
    ¬ Stable (DensityPath r A) (mixed A) ∧
    ∀ x, DensityPath r A x →
      (populationShare (x 0) 0 < threshold A → Tendsto x atTop (𝓝 (Pi.single 1 (A 1 1)))) ∧
      (threshold A < populationShare (x 0) 0 → Tendsto x atTop (𝓝 (Pi.single 0 (A 0 0)))) ∧
      (populationShare (x 0) 0 = threshold A → Tendsto x atTop (𝓝 (mixed A))) := by
  obtain ⟨hp, he, _, hf, _⟩ := interior_equilibrium hr hA (Or.inr ⟨ha, hd⟩)
  have hu := (split_sign (A := A) (Or.inr ⟨ha, hd⟩)).2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply pure_stable hr hA
    intro j hne
    fin_cases i <;> fin_cases j <;> first | exact ha | exact hd | exact (hne rfl).elim
  · intro hs
    obtain ⟨δ, hδ, hstay⟩ := ((equilibrium_correspondence hr hA).2 _ (valid_pos hp) he).1.mp hs
      (threshold A / 2) (half_pos hu.1)
    let q := threshold A - min δ (threshold A) / 2
    have qlt : q < threshold A := sub_lt_self _ (half_pos (lt_min hδ hu.1))
    have qp : 0 < q := by unfold q; linarith [min_le_right δ (threshold A), hu.1]
    have hinit : (∀ i, 0 ≤ (![q, 1 - q] : V) i) ∧ ∑ i, (![q, 1 - q] : V) i = 1 := by
      constructor
      · intro i
        fin_cases i
        · exact qp.le
        · exact sub_nonneg.mpr (qlt.trans hu.2).le
      · simp [Fin.sum_univ_two]
    obtain ⟨y, hy₀, hy⟩ := exists_isSolution_mulVec A hinit
    have hpath : FrequencyPath A y := ⟨by rw [hy₀]; exact hinit, hy⟩
    have hq : y 0 0 = q := by rw [hy₀]; rfl
    have hnear := scalar_dist hpath (valid_pos hp) (t := 0) le_rfl hδ (by
      rw [hf, hq, abs_of_neg (sub_neg.mpr qlt)]
      unfold q
      linarith [min_le_left δ (threshold A)])
    have hlim := left_limit ha hd hpath (hq ▸ qlt)
    obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hlim.eventually (gt_mem_nhds (half_pos hu.1)))).exists
    have hc := (dist_le_pi_dist _ _ 0).trans_lt (hstay y hpath hnear t ht)
    rw [Real.dist_eq, hf, abs_lt] at hc
    change y t 0 < threshold A / 2 at hsmall
    linarith
  · intro x hx
    obtain ⟨y, hy, h0⟩ := hx.frequency
    refine ⟨?_, ?_, fun h => (invariant_ray hr hA (Or.inr ⟨ha, hd⟩) hx h).2⟩
    · intro h
      apply scalar_limit hr hA (pure_valid hA 1) (field_single_self (hA 1 1).ne') hx hy h0
      rw [pure_share hA, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact left_limit ha hd hy (by rwa [h0])
    · intro h
      apply scalar_limit hr hA (pure_valid hA 0) (field_single_self (hA 0 0).ne') hx hy h0
      rw [pure_share hA, ite_eq_left rfl]
      have hle : y 0 0 ≤ 1 := by linarith [simplex_sum hy (t := 0) le_rfl, hy.1.1 1]
      have hgt : threshold A < y 0 0 := by rwa [h0]
      exact (tendsto_of_forall_mem_Ico_pos (drift_lip A) (scalar hy) hle
        (by simp [drift]) fun u h' => (side_sign ha hd).2 u ⟨hgt.trans_le h'.1, h'.2⟩).2.2

/-- In either strict regime of the positive two-strategy density game with equal
positive growth rates, a trajectory periodic for nonnegative times is constant there.

Source: S. Novak, K. Chatterjee and M. A. Nowak, *Density games* (2013), Section 3,
Theorem 2 (not read; unverified). -/
theorem periodic_constant (hr : 0 < r) (hA : ∀ i j, 0 < A i j)
    (h : (A 0 0 < A 1 0 ∧ A 1 1 < A 0 1) ∨ (A 1 0 < A 0 0 ∧ A 0 1 < A 1 1))
    (hx : DensityPath r A x) {p : ℝ} (hp : 0 < p) (hper : ∀ t ≥ 0, x (t + p) = x t) :
    ∀ t ≥ 0, x t = x 0 := by
  have hlim : ∃ l, Tendsto x atTop (𝓝 l) := by
    rcases h with ⟨ha, hd⟩ | ⟨ha, hd⟩
    · rcases (hx.1.nonneg 0).eq_or_lt with h0 | h0
      · refine ⟨_, (axis_limit hr hA hx 1 ?_).2⟩
        intro j hj
        fin_cases j
        · exact h0.symm
        · exact (hj rfl).elim
      rcases (hx.1.nonneg 1).eq_or_lt with h1 | h1
      · refine ⟨_, (axis_limit hr hA hx 0 ?_).2⟩
        intro j hj
        fin_cases j
        · exact (hj rfl).elim
        · exact h1.symm
      exact ⟨_, ((coexistence hr hA ha hd).2 x hx).mpr (mul_pos h0 h1)⟩
    · obtain ⟨hl, hg, he⟩ := (bistability hr hA ha hd).2.2 x hx
      rcases lt_trichotomy (populationShare (x 0) 0) (threshold A) with h | h | h
      · exact ⟨_, hl h⟩
      · exact ⟨_, he h⟩
      · exact ⟨_, hg h⟩
  obtain ⟨l, hl⟩ := hlim
  have heq (t : ℝ) (ht : 0 ≤ t) : x t = l := by
    have htend := tendsto_atTop_add_const_left atTop t
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp)
    refine tendsto_nhds_unique (tendsto_nhds_of_eventually_eq ?_) (hl.comp htend)
    refine Eventually.of_forall fun n => ?_
    change x (t + (n : ℝ) * p) = x t
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hper _ (by positivity), ih]
  exact fun t ht => (heq t ht).trans (heq 0 le_rfl).symm

end Domains.Biology.Ecology.EqualGrowthDensityGame
