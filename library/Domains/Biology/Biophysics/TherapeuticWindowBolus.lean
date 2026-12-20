/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Therapeutic-window feasibility under periodic bolus dosing

In a linear one-compartment periodic bolus regimen, a maintenance dose keeping the
steady-state concentrations inside a prescribed therapeutic window throughout the dosing
interval exists if and only if the interval does not exceed the maximum
`τmax = k⁻¹ ln (Cmax / Cmin)`, with the exact feasible dose interval below.

## References

* M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics: Concepts
  and Applications*, 4th ed., Lippincott Williams & Wilkins (2011), Chapter 11,
  <https://www.worldcat.org/oclc/641536410>.
* M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed., Marcel Dekker (1982),
  Chapter 3, <https://www.worldcat.org/oclc/8430431>.
-/

@[expose] public section

open Real Set

namespace WantedExt.Biology.TherapeuticWindowBolus

/-- **Periodic steady-state concentration profile.** In a linear one-compartment periodic
bolus schedule with volume `V`, elimination rate `k`, dosing interval `τ` and maintenance
bolus dose `D`, the steady-state concentration over a dosing cycle `u ∈ [0, τ)` is
`Css(u) = (D / V) / (1 - e^{-kτ}) e^{-ku}`.

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
noncomputable def steadyStateConc (V k τ D u : ℝ) : ℝ :=
  (D / V) / (1 - exp (-k * τ)) * exp (-k * u)

/-- **Maximum dosing interval.** `τmax = (1 / k) ln (Cmax / Cmin)` for an elimination rate `k` and a
prescribed window `[Cmin, Cmax]`.

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
noncomputable def maxDosingInterval (k Cmin Cmax : ℝ) : ℝ :=
  (1 / k) * log (Cmax / Cmin)

private theorem dose_bounds {V k τ D Cmin Cmax : ℝ}
    (hV : 0 < V) (hk : 0 < k) (hτ : 0 < τ) (hD : 0 < D) :
    (∀ u ∈ Ico 0 τ,
      Cmin ≤ steadyStateConc V k τ D u ∧ steadyStateConc V k τ D u ≤ Cmax) ↔
      V * Cmin * (exp (k * τ) - 1) ≤ D ∧
        D ≤ V * Cmax * (1 - exp (-k * τ)) := by
  have he : 0 < exp (k * τ) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hk hτ))
  have hs : 0 < 1 - exp (-k * τ) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have hA : 0 < (D / V) / (1 - exp (-k * τ)) := div_pos (div_pos hD hV) hs
  have hzero : steadyStateConc V k τ D 0 = (D / V) / (1 - exp (-k * τ)) := by
    simp [steadyStateConc]
  have hend : steadyStateConc V k τ D τ = D / (V * (exp (k * τ) - 1)) := by
    rw [steadyStateConc, neg_mul, exp_neg]
    field_simp
  have hpeak : steadyStateConc V k τ D 0 ≤ Cmax ↔
      D ≤ V * Cmax * (1 - exp (-k * τ)) := by
    rw [hzero, div_le_iff₀ hs, div_le_iff₀ hV]
    simp only [mul_assoc, mul_comm]
  have htrough : Cmin ≤ steadyStateConc V k τ D τ ↔
      V * Cmin * (exp (k * τ) - 1) ≤ D := by
    rw [hend, le_div_iff₀ (mul_pos hV he)]
    simp only [mul_assoc, mul_left_comm]
  constructor
  · intro h
    have hc : Continuous (steadyStateConc V k τ D) := by
      unfold steadyStateConc
      fun_prop
    have hclosed : IsClosed {u | Cmin ≤ steadyStateConc V k τ D u} :=
      isClosed_le continuous_const hc
    have hmem : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ.ne]
      exact ⟨hτ.le, le_rfl⟩
    have ht := hclosed.closure_subset_iff.mpr (fun u hu ↦ (h u hu).1) hmem
    exact ⟨htrough.mp ht, hpeak.mp (h 0 ⟨le_rfl, hτ⟩).2⟩
  · rintro ⟨hl, hu⟩ u ⟨hu0, huτ⟩
    have hlow : steadyStateConc V k τ D τ ≤ steadyStateConc V k τ D u := by
      unfold steadyStateConc
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hA.le
    have hhigh : steadyStateConc V k τ D u ≤ steadyStateConc V k τ D 0 := by
      unfold steadyStateConc
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hA.le
    exact ⟨(htrough.mpr hl).trans hlow, hhigh.trans (hpeak.mpr hu)⟩

private theorem interval_bound {k τ Cmin Cmax : ℝ}
    (hk : 0 < k) (hCmin : 0 < Cmin) (hCmax : 0 < Cmax) :
    τ ≤ maxDosingInterval k Cmin Cmax ↔ Cmin * exp (k * τ) ≤ Cmax := by
  have hscale : τ ≤ maxDosingInterval k Cmin Cmax ↔ k * τ ≤ log (Cmax / Cmin) := by
    unfold maxDosingInterval
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk]
    rw [mul_comm τ k]
  rw [hscale, le_log_iff_exp_le (div_pos hCmax hCmin), le_div_iff₀ hCmin]
  rw [mul_comm (exp (k * τ)) Cmin]

private theorem interval_nonempty {V k τ Cmin Cmax : ℝ}
    (hV : 0 < V) (hk : 0 < k) (hτ : 0 < τ) :
    V * Cmin * (exp (k * τ) - 1) ≤ V * Cmax * (1 - exp (-k * τ)) ↔
      Cmin * exp (k * τ) ≤ Cmax := by
  have he : 0 < exp (k * τ) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hk hτ))
  have hb : V * Cmax * (1 - exp (-k * τ)) =
      V * (Cmax / exp (k * τ)) * (exp (k * τ) - 1) := by
    rw [neg_mul, exp_neg]
    field_simp
  rw [hb, mul_le_mul_iff_left₀ he, mul_le_mul_iff_right₀ hV, le_div_iff₀ (exp_pos _)]

/-- **Therapeutic-window feasibility under periodic bolus dosing.** In a linear
one-compartment periodic bolus schedule with `V > 0`, `k > 0`, `τ > 0` and prescribed
window `0 < Cmin < Cmax`: (1) a positive maintenance dose keeping
`Cmin ≤ Css(u) ≤ Cmax` for all `u ∈ [0, τ)` exists iff `τ ≤ τmax`; (2) whenever
`τ ≤ τmax`, the feasible doses are exactly
`V * Cmin * (e^{kτ} - 1) ≤ D ≤ V * Cmax * (1 - e^{-kτ})`, a nonempty interval;
at `τ = τmax` both ends equal the unique dose `V * (Cmax - Cmin)`.

Sources: M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*,
4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and
D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3,
<https://www.worldcat.org/oclc/8430431>. -/
public theorem therapeuticWindow_bolus_feasibility {V k τ Cmin Cmax : ℝ}
    (hV : 0 < V) (hk : 0 < k) (hτ : 0 < τ)
    (hCmin : 0 < Cmin) (hlt : Cmin < Cmax) :
    ((∃ D : ℝ, 0 < D ∧ ∀ u ∈ Ico 0 τ,
      Cmin ≤ steadyStateConc V k τ D u ∧ steadyStateConc V k τ D u ≤ Cmax)
      ↔ τ ≤ maxDosingInterval k Cmin Cmax)
    ∧ (τ ≤ maxDosingInterval k Cmin Cmax →
      (∀ D : ℝ, 0 < D →
        ((∀ u ∈ Ico 0 τ,
          Cmin ≤ steadyStateConc V k τ D u ∧ steadyStateConc V k τ D u ≤ Cmax)
          ↔ V * Cmin * (exp (k * τ) - 1) ≤ D ∧
            D ≤ V * Cmax * (1 - exp (-k * τ))))
      ∧ V * Cmin * (exp (k * τ) - 1) ≤ V * Cmax * (1 - exp (-k * τ)))
    ∧ (τ = maxDosingInterval k Cmin Cmax →
      V * Cmin * (exp (k * τ) - 1) = V * (Cmax - Cmin) ∧
        V * Cmax * (1 - exp (-k * τ)) = V * (Cmax - Cmin))
    := by
  have hCmax : 0 < Cmax := hCmin.trans hlt
  have hi := interval_bound hk hCmin hCmax (τ := τ)
  have hn := interval_nonempty hV hk hτ (Cmin := Cmin) (Cmax := Cmax)
  have hl : 0 < V * Cmin * (exp (k * τ) - 1) :=
    mul_pos (mul_pos hV hCmin) (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hk hτ)))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨D, hD, hd⟩
    have hb := (dose_bounds hV hk hτ hD).mp hd
    exact hi.mpr (hn.mp (hb.1.trans hb.2))
  · intro ht
    refine ⟨V * Cmin * (exp (k * τ) - 1), hl, ?_⟩
    exact (dose_bounds hV hk hτ hl).mpr ⟨le_rfl, hn.mpr (hi.mp ht)⟩
  · intro ht
    exact ⟨fun D hD ↦ dose_bounds hV hk hτ hD, hn.mpr (hi.mp ht)⟩
  · intro ht
    have hexp : exp (k * τ) = Cmax / Cmin := by
      have hkt : k * τ = log (Cmax / Cmin) := by
        rw [ht, maxDosingInterval]
        field_simp
      rw [hkt, exp_log (div_pos hCmax hCmin)]
    have hneg : exp (-k * τ) = Cmin / Cmax := by
      rw [neg_mul, exp_neg, hexp, inv_div]
    rw [hexp, hneg]
    constructor <;> field_simp

end WantedExt.Biology.TherapeuticWindowBolus
