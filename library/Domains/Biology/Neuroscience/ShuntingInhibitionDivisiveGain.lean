/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.ConductanceBasedSynapse
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Divisive subthreshold gain control by shunting inhibition

The steady-state voltage of a conductance-based membrane with tonic excitation and shunting
inhibition has a divisive small-excitation gain.
-/

namespace Domains.Biology.Neuroscience

open Asymptotics Filter WantedExt.Biology.ConductanceBasedSynapseWanted
open scoped Topology

/-- **Divisive subthreshold gain control by shunting inhibition.** Consider a membrane with
positive capacitance `C_m` and leak conductance `g_L`, leak reversal `E_L`, excitatory reversal
`E_E > E_L`, inhibitory reversal `E_I = E_L`, and zero applied current. For constant nonnegative
excitatory and inhibitory conductances `g_E` and `g_I`, a voltage is stationary if and only if it
is `V_inf = E_L + g_E * (E_E - E_L) / (g_L + g_E + g_I)`, at every time.

For fixed nonnegative `g_I`, the voltage at zero excitation is `E_L`. Near `g_E = 0` the
remainder after subtracting `(E_E - E_L) / (g_L + g_I) * g_E` from `V_inf - E_L` is
`O(g_E^2)` in the real neighbourhood of zero. For positive `g_E`, `V_inf` is strictly
decreasing on `g_I ≥ 0`, and `0 < V_inf - E_L < E_E - E_L` there.

Source: [P. Dayan and L. F. Abbott, *Theoretical Neuroscience* (Ch. 5, §5.8)
(not read; unverified)][dayanabbott2001theoretical]; [G. R. Holt and C. Koch,
*Shunting inhibition does not have a divisive effect on firing rates* (pp. 1001–1013)
(not read; unverified)][holtkoch1997shunting]. -/
public theorem shuntingInhibitionDivisiveGain (C_m g_L E_L E_E E_I : ℝ)
    (hC : 0 < C_m) (hL : 0 < g_L) (hEL : E_L < E_E) (hEI : ShuntingInhibitory E_L E_I) :
    let g : ℝ → ℝ → Fin 2 → ℝ → ℝ := fun g_E g_I => ![fun _ => g_E, fun _ => g_I]
    let V_inf : ℝ → ℝ → ℝ := fun g_E g_I =>
      E_L + g_E * (E_E - E_L) / totalConductance 2 g_L (g g_E g_I) 0
    (∀ (g_E g_I : ℝ), 0 ≤ g_E → 0 ≤ g_I → ∀ (t V : ℝ),
      membraneField 2 C_m g_L E_L (g g_E g_I) ![E_E, E_I] (fun _ => 0) t V = 0 ↔
        V = V_inf g_E g_I) ∧
    (∀ (g_I : ℝ), 0 ≤ g_I → V_inf 0 g_I = E_L ∧
      IsBigO (𝓝 (0 : ℝ))
        (fun g_E => V_inf g_E g_I - E_L - (E_E - E_L) / (g_L + g_I) * g_E)
        (fun g_E => g_E ^ 2)) ∧
    (∀ (g_E : ℝ), 0 < g_E → StrictAntiOn (V_inf g_E) (Set.Ici 0) ∧
      ∀ (g_I : ℝ), 0 ≤ g_I → 0 < V_inf g_E g_I - E_L ∧ V_inf g_E g_I - E_L < E_E - E_L) := by
  intro g V_inf
  change E_I = E_L at hEI
  have htotal (g_E g_I t : ℝ) : totalConductance 2 g_L (g g_E g_I) t = g_L + g_E + g_I := by
    simp [totalConductance, g, Fin.sum_univ_two, add_assoc]
  have hvoltage (g_E g_I : ℝ) : V_inf g_E g_I = E_L + g_E * (E_E - E_L) / (g_L + g_E + g_I) := by
    simp only [V_inf, htotal]
  refine ⟨?_, ?_, ?_⟩
  · intro g_E g_I hE hI t V
    have hg : ∀ k t, 0 ≤ g g_E g_I k t := Fin.forall_fin_two.mpr ⟨fun _ => hE, fun _ => hI⟩
    have hG := ((conductanceBasedSynapse 2 (by decide) C_m g_L E_L hC hL
      (g g_E g_I) ![E_E, E_I] hg).2.1 0).2.1
    rw [htotal] at hG
    simp only [membraneField, synapticCurrent, Fin.sum_univ_two, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, hEI, add_zero, div_eq_zero_iff, hC.ne', or_false, hvoltage]
    rw [add_comm E_L, ← sub_eq_iff_eq_add, eq_div_iff hG.ne']
    constructor <;> intro h <;> linear_combination -h
  · intro g_I hI
    refine ⟨by simp [hvoltage], ?_⟩
    have hbase : g_L + g_I ≠ 0 := (add_pos_of_pos_of_nonneg hL hI).ne'
    have hD : ContinuousAt (fun x : ℝ => g_L + x + g_I) 0 := by fun_prop
    have hD₀ : g_L + 0 + g_I ≠ 0 := by simpa using hbase
    have hq : ContinuousAt (fun x : ℝ => -(E_E - E_L) / ((g_L + g_I) * (g_L + x + g_I))) 0 :=
      continuousAt_const.div (continuousAt_const.mul hD) (mul_ne_zero hbase hD₀)
    refine ((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝 0)).mul
      (hq.tendsto.isBigO_one ℝ)).congr' ?_ ?_
    · filter_upwards [hD.eventually_ne hD₀] with x hx
      simp only [hvoltage, add_sub_cancel_left]
      field_simp [hbase, hx]
      ring
    · exact EventuallyEq.of_eq (funext fun x => mul_one (x ^ 2))
  · intro g_E hE
    have hEL' := sub_pos.mpr hEL
    have hnum := mul_pos hE hEL'
    have hG (g_I : ℝ) (hI : 0 ≤ g_I) : 0 < g_L + g_E + g_I := by linarith
    constructor
    · intro a ha b _ hab
      simp only [hvoltage]
      exact add_lt_add_right (div_lt_div_of_pos_left hnum (hG a ha)
        (add_lt_add_right hab (g_L + g_E))) E_L
    · intro g_I hI
      simp only [hvoltage, add_sub_cancel_left]
      refine ⟨div_pos hnum (hG _ hI), (div_lt_iff₀ (hG _ hI)).2 ?_⟩
      rw [mul_comm (E_E - E_L)]
      exact mul_lt_mul_of_pos_right (by linarith) hEL'

end Domains.Biology.Neuroscience
