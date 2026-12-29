/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.BCMSelectivity

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for two-input BCM selectivity

The two coordinate inputs have unequal presentation probabilities. The tests specialize the
response equations, all four equilibria, their linearizations and spectra, and the conclusions
about forward dynamics.
-/

namespace DomainsTest.Biology.BCMSelectivity

open MeasureTheory Matrix Filter Topology
open WantedExt.Biology.BCMRuleWanted WantedExt.Biology.BCMSelectivityWanted

private abbrev Response := Fin 2 → ℝ

private noncomputable def μ : Measure (Fin 2) :=
  (1 / 3 : ENNReal) • Measure.dirac 0 + (2 / 3 : ENNReal) • Measure.dirac 1

private instance : IsProbabilityMeasure μ := by
  constructor
  simp only [μ, _root_.add_apply, _root_.smul_apply, Measure.dirac_apply_of_mem, Set.mem_univ,
    smul_eq_mul, mul_one, ← ENNReal.add_div]
  norm_num [ENNReal.div_self]

private def u : Fin 2 → Response := ![![1, 0], ![0, 1]]

private theorem orthogonal (j k : Fin 2) :
    response (u j) (u k) = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [u, response, dotProduct, Fin.sum_univ_two]

private theorem mass₀ : μ {0} = ENNReal.ofReal (1 / 3) := by
  norm_num [μ, ENNReal.ofReal_div_of_pos]

private theorem mass₁ : μ {1} = ENNReal.ofReal (2 / 3) := by
  norm_num [μ, ENNReal.ofReal_div_of_pos]

local notation "properties" =>
  adiabatic_two_input_selectivity μ u (1 / 3) (2 / 3) 2 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    mass₀ mass₁ orthogonal

private noncomputable abbrev θ (v : Response) : ℝ := ((1 / 3) * v 0 ^ 2 + (2 / 3) * v 1 ^ 2) / 2

private noncomputable abbrev p : Response := ![1 / 3, 2 / 3]

private noncomputable abbrev F (v : Response) (k : Fin 2) : ℝ :=
  p k * modification (v k) (θ v) / 4

private noncomputable abbrev J (v : Response) : Matrix (Fin 2) (Fin 2) ℝ := fun j k =>
  (if j = k then p j * (2 * v j - θ v) / 4 else 0) - 2 * p j * p k * v j * v k / (4 * 2)

private theorem response_u (w : Response) : (fun k => response w (u k)) = w := by
  funext k
  fin_cases k <;> simp [u, response, dotProduct, Fin.sum_univ_two]

private theorem weight_response (w : Response) :
    quasiSteadyThreshold μ u 2 w = θ w ∧
      weightField μ u 4 w (quasiSteadyThreshold μ u 2 w) = F w := by
  have hcoord (v : Response) (k : Fin 2) : response v (u k) = v k := congrFun (response_u v) k
  simpa only [response_u, hcoord] using properties.1 w

example :
    quasiSteadyThreshold μ u 2 ![1, 2] = 3 / 2 ∧
      weightField μ u 4 ![1, 2] (quasiSteadyThreshold μ u 2 ![1, 2]) = ![-1 / 24, 1 / 6] := by
  obtain ⟨hθ, hF⟩ := weight_response ![1, 2]
  rw [hF, hθ]
  refine ⟨by norm_num [θ], ?_⟩
  funext k
  fin_cases k <;> norm_num [F, p, θ, modification]

private theorem equilibrium (v : Response) (hv : ∀ k, 0 ≤ v k) :
    F v = 0 ↔ v = 0 ∨ v = ![2, 2] ∨ v = ![(6 : ℝ), 0] ∨ v = ![0, (3 : ℝ)] := by
  convert properties.2.2.1 v hv using 1
  norm_num

example : F 0 = 0 ∧ F ![2, 2] = 0 ∧ F ![6, 0] = 0 ∧ F ![0, 3] = 0 := by
  have h₀ : ∀ k : Fin 2, 0 ≤ (0 : Response) k := fun _ => le_rfl
  refine ⟨(equilibrium 0 h₀).2 (Or.inl rfl), ?_, ?_, ?_⟩
  · exact (equilibrium ![2, 2] (by intro k; fin_cases k <;> norm_num)).2 (Or.inr (Or.inl rfl))
  · exact (equilibrium ![6, 0] (by intro k; fin_cases k <;> norm_num)).2
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact (equilibrium ![0, 3] (by intro k; fin_cases k <;> norm_num)).2
      (Or.inr (Or.inr (Or.inr rfl)))

example : F ![1, 0] ≠ 0 := by
  intro hz
  have h := (equilibrium ![1, 0] (by intro k; fin_cases k <;> norm_num)).1 hz
  rcases h with h | h | h | h <;> norm_num at h

example (t : ℝ) (ht : t ∈ Set.Ico 0 1) :
    HasDerivWithinAt (fun _ : ℝ => (![6, 0] : Response)) (F ![6, 0]) (Set.Ico 0 1) t := by
  have he := (equilibrium ![6, 0] (by intro k; fin_cases k <;> norm_num)).2
    (Or.inr (Or.inr (Or.inl rfl)))
  have hw (s : ℝ) (_ : s ∈ Set.Ico 0 1) : HasDerivWithinAt
      (fun _ : ℝ => (![6, 0] : Response))
      (weightField μ u 4 ![6, 0] (quasiSteadyThreshold μ u 2 ![6, 0])) (Set.Ico 0 1) s := by
    rw [(weight_response ![6, 0]).2, he]
    exact hasDerivWithinAt_const s _ _
  have hcoord (k : Fin 2) : response ![6, 0] (u k) = (![6, 0] : Response) k :=
    congrFun (response_u ![6, 0]) k
  simpa only [response_u, hcoord] using properties.2.1 1 zero_lt_one _ hw t ht

example : HasFDerivAt F (J ![1, 2]).toLin'.toContinuousLinearMap ![1, 2] :=
  properties.2.2.2.1 ![1, 2]

example : J 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) F 0 0 :=
  properties.2.2.2.2.1

example : (Tendsto (fun c : ℝ => F (c • ![1, 2]) 1 / c ^ 2) (𝓝[>] 0) (𝓝 (2 / 3)) ∧
    0 < (2 / 3 : ℝ)) := by
  have h := properties.2.2.2.2.2.1 ![1, 2] (by intro k; fin_cases k <;> norm_num) 1
  have he : (2 / 3 : ℝ) * (2 : ℝ) ^ 2 / 4 = 2 / 3 := by norm_num
  simpa only [F, p, θ, Matrix.cons_val_one, Matrix.cons_val_zero, he] using h

example : ∃ r > 0, ∃ a : Response, (∀ k, 0 < a k) ∧ ‖a‖ < r ∧
    (∃ x, IsForwardResponseSolution F a x) ∧
    ∀ x, IsForwardResponseSolution F a x → ∃ t ≥ 0, r ≤ ‖x t‖ := by
  obtain ⟨r, hr, h⟩ := properties.2.2.2.2.2.2.1
  let a : Response := fun _ => r / 2
  have ha : ∀ k, 0 < a k := fun _ => half_pos hr
  have hn : ‖a‖ < r := by
    apply (pi_norm_lt_iff (x := a) hr).2
    intro k
    change ‖r / 2‖ < r
    rw [Real.norm_of_nonneg (half_pos hr).le]
    linarith
  exact ⟨r, hr, a, ha, hn, h a ha hn⟩

private theorem nonselective :
    θ ![2, 2] = 2 ∧
    J ![2, 2] = !![1 / 18, -2 / 9; -2 / 9, -1 / 9] ∧
    (J ![2, 2]).det = -1 / 18 ∧ (J ![2, 2]).det < 0 ∧
    (∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∀ z : ℂ,
      z ∈ spectrum ℂ ((J ![2, 2]).map (algebraMap ℝ ℂ)) ↔ z = (a : ℂ) ∨ z = (b : ℂ)) ∧
    (∃ ε > 0, ∀ δ > 0, ∃ (a : Response) (x : ℝ → Response) (t : ℝ),
      (∀ k, 0 ≤ a k) ∧ ‖a - ![2, 2]‖ < δ ∧ IsForwardResponseSolution F a x ∧
      0 ≤ t ∧ ε ≤ ‖x t - ![2, 2]‖) := by
  obtain ⟨hθ, hJ, hdet, hneg, hspec, hesc⟩ := properties.2.2.2.2.2.2.2.1
  refine ⟨hθ, ?_, ?_, hneg, hspec, hesc⟩
  · convert hJ using 2
    norm_num
  · convert hdet using 1
    norm_num

example : ∃ ε > 0, ∃ (a : Response) (x : ℝ → Response) (t : ℝ),
    (∀ k, 0 ≤ a k) ∧ ‖a - ![2, 2]‖ < 1 / 100 ∧ IsForwardResponseSolution F a x ∧
    0 ≤ t ∧ ε ≤ ‖x t - ![2, 2]‖ := by
  obtain ⟨ε, hε, h⟩ := nonselective.2.2.2.2.2
  exact ⟨ε, hε, h _ (by norm_num)⟩

private theorem selective₀ :
    θ ![6, 0] = 6 ∧ J ![6, 0] = !![-(1 / 2), 0; 0, -1] ∧
    (∀ z : ℂ, z ∈ spectrum ℂ ((J ![6, 0]).map (algebraMap ℝ ℂ)) ↔
      z = ((-(1 / 2) : ℝ) : ℂ) ∨ z = ((-1 : ℝ) : ℂ)) ∧
    (-(1 / 2) : ℝ) < 0 ∧ (-1 : ℝ) < 0 ∧ IsLocallyAsymptoticallyStable F ![6, 0] := by
  have h₆ : (2 : ℝ) / (1 / 3) = 6 := by norm_num
  have h₀ : (-2 : ℝ) / 4 = -(1 / 2) := by norm_num
  have h₁ : -((2 / 3 : ℝ) / (1 / 3)) * 2 / 4 = -1 := by norm_num
  simpa only [h₆, h₀, h₁] using properties.2.2.2.2.2.2.2.2.1

private theorem selective₁ :
    θ ![0, 3] = 3 ∧ J ![0, 3] = !![-(1 / 4), 0; 0, -(1 / 2)] ∧
    (∀ z : ℂ, z ∈ spectrum ℂ ((J ![0, 3]).map (algebraMap ℝ ℂ)) ↔
      z = ((-(1 / 4) : ℝ) : ℂ) ∨ z = ((-(1 / 2) : ℝ) : ℂ)) ∧
    (-(1 / 4) : ℝ) < 0 ∧ (-(1 / 2) : ℝ) < 0 ∧ IsLocallyAsymptoticallyStable F ![0, 3] := by
  have h₃ : (2 : ℝ) / (2 / 3) = 3 := by norm_num
  have h₀ : -((1 / 3 : ℝ) / (2 / 3)) * 2 / 4 = -(1 / 4) := by norm_num
  have h₁ : (-2 : ℝ) / 4 = -(1 / 2) := by norm_num
  simpa only [h₃, h₀, h₁] using properties.2.2.2.2.2.2.2.2.2

private theorem off_axis_stability (e : Response) (k : Fin 2) (he : e k = 0)
    (h : IsLocallyAsymptoticallyStable F e) :
    ∃ a : Response, a k < 0 ∧ (∃ x, IsForwardResponseSolution F a x) ∧
      ∀ x, IsForwardResponseSolution F a x →
        Tendsto x atTop (𝓝 e) ∧ ∀ t ∈ Set.Ici 0, ‖x t - e‖ < 1 / 100 := by
  obtain ⟨r, hr, hatt⟩ := h.1
  obtain ⟨δ, hδ, hstay⟩ := h.2 (1 / 100) (by norm_num)
  let d := min r δ / 2
  have hd : 0 < d := half_pos (lt_min hr hδ)
  let a : Response := fun i => e i - d
  have hnorm : ‖a - e‖ < min r δ := by
    apply (pi_norm_lt_iff (x := a - e) (lt_min hr hδ)).2
    intro i
    change ‖e i - d - e i‖ < min r δ
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg hd.le]
    exact half_lt_self (lt_min hr hδ)
  obtain ⟨hx, hlim⟩ := hatt a (hnorm.trans_le (min_le_left _ _))
  refine ⟨a, ?_, hx, fun x hx => ⟨hlim x hx, hstay a (hnorm.trans_le (min_le_right _ _)) x hx⟩⟩
  simpa [a, he] using hd

example : ∃ a : Response, a 1 < 0 ∧ (∃ x, IsForwardResponseSolution F a x) ∧
    ∀ x, IsForwardResponseSolution F a x →
      Tendsto x atTop (𝓝 (![6, 0] : Response)) ∧
        ∀ t ∈ Set.Ici 0, ‖x t - ![6, 0]‖ < 1 / 100 :=
  off_axis_stability ![6, 0] 1 rfl selective₀.2.2.2.2.2

example : ∃ a : Response, a 0 < 0 ∧ (∃ x, IsForwardResponseSolution F a x) ∧
    ∀ x, IsForwardResponseSolution F a x →
      Tendsto x atTop (𝓝 (![0, 3] : Response)) ∧
        ∀ t ∈ Set.Ici 0, ‖x t - ![0, 3]‖ < 1 / 100 :=
  off_axis_stability ![0, 3] 0 rfl selective₁.2.2.2.2.2

end DomainsTest.Biology.BCMSelectivity
