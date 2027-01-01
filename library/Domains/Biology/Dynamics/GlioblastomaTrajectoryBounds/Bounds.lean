/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.Field
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ThresholdBarrier
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity and upper bounds along a glioblastoma–immune trajectory

The checkpoint term controls the product of tumor and T-cell counts in the numerator
of the T-cell source. This gives a uniform input bound without bounding T cells first.

## References

* [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
  targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§3, Theorem 5)
  (not read; unverified)][anderson2024glioblastoma].
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open MathlibExt.Analysis.ODE
open Set Filter

variable {P : Parameters} {u : ℝ → State}

private lemma positive_of_inward_deriv {f g : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t) (h0 : 0 < f 0)
    (h : ∀ t, 0 ≤ t → f t = 0 → 0 < g t) : ∀ t, 0 ≤ t → 0 < f t := by
  let y (s : ℝ) := if 0 ≤ s then f s else f 0 + s • g 0
  have hy (s : ℝ) (hs : 0 ≤ s) : y s = f s := ite_eq_left hs
  have key := BandBarrier.forall_lt_of_deriv_neg_at_max (F := fun _ : Unit => -y)
    (F' := fun _ t => -g t) (v := 0) (T₀ := 0)
    (fun _ _ ht => (BarrierDissipation.hasDerivAt_extend hd ht).neg)
    (fun _ => by simpa [hy 0 le_rfl] using h0)
    (fun _ t ht he _ => neg_lt_zero.mpr (h t ht (by simpa [hy t ht] using he)))
  intro t ht
  simpa [hy t ht] using key t ht ()

/-- A solution with strictly positive initial counts has strictly positive counts at all
nonnegative times. -/
theorem Solution.positive (hu : Solution P u) (h0 : Positive (u 0)) :
    ∀ t, 0 ≤ t → Positive (u t) := by
  have hc := continuousOn_pi.mp hu.continuousOn
  have hC (t : ℝ) (ht : 0 ≤ t) : 0 < u t 0 := by
    apply BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul (d := fun t => u t 0)
      (g := fun t => P.lam * (1 - u t 0 / P.cMax) - P.η * u t 1) _ _ (h0 0) ht
    · exact (continuousOn_const.mul (continuousOn_const.sub ((hc 0).div_const _))).sub
        (continuousOn_const.mul (hc 1))
    · intro s hs
      apply (hu.component 0 s hs).congr_deriv
      change P.lam * u s 0 * (1 - u s 0 / P.cMax) - P.η * u s 1 * u s 0 = _
      ring
  have hT := positive_of_inward_deriv (hu.component 1) (h0 1) (by
    intro t _ he
    simpa [Parameters.rhs, field, he] using P.aT_pos)
  have hM := positive_of_inward_deriv (hu.component 2) (h0 2) (by
    intro t ht he
    change 0 < P.sM * u t 0 + P.α * u t 0 / (P.q + u t 0) - P.dM * u t 2
    rw [he, mul_zero, sub_zero]
    have := hC t ht
    have := P.sM_pos
    have := P.α_pos
    have := P.q_pos
    positivity)
  intro t ht i
  fin_cases i
  · exact hC t ht
  · exact hT t ht
  · exact hM t ht

private lemma upper {f g : ℝ → ℝ} {B : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t) (h0 : f 0 ≤ B)
    (h : ∀ t, 0 ≤ t → B < f t → g t ≤ 0) : ∀ t, 0 ≤ t → f t ≤ B := by
  let y (s : ℝ) := if 0 ≤ s then f s else f 0 + s • g 0
  have hy (s : ℝ) (hs : 0 ≤ s) : y s = f s := ite_eq_left hs
  have key := ThresholdBarrier.le_of_deriv_le_mul_sub_Ici (f := y) (f' := g) (L := 0)
    (c := B) (fun _ ht => BarrierDissipation.hasDerivAt_extend hd ht)
    (by rwa [hy 0 le_rfl]) (fun t ht he _ => by rw [zero_mul]; exact h t ht (hy t ht ▸ he))
  intro t ht
  rw [← hy t ht]
  exact key t ht

private lemma input_le {x : State} (P : Parameters) (hx : Positive x) :
    (P.aT + P.sT * x 1 * x 0) / (1 + P.ρ * x 1 * (x 1 + P.εC * x 0)) ≤
      P.aT + P.sT / (P.ρ * P.εC) := by
  have hC := hx 0
  have hT := hx 1
  have hρ := P.ρ_pos
  have hε := P.εC_pos
  have hs := P.sT_pos
  have hd : 1 ≤ 1 + P.ρ * x 1 * (x 1 + P.εC * x 0) := le_add_of_nonneg_right (by positivity)
  rw [add_div]
  refine add_le_add (div_le_self P.aT_pos.le hd) ?_
  calc
    _ ≤ P.sT * x 1 * x 0 / (P.ρ * x 1 * (P.εC * x 0)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT.le) (by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)
    _ = _ := by field_simp

/-- Every solution with positive initial counts admits positive, time-independent upper
bounds. The tumor bound can be taken to be the larger of its initial value and capacity. -/
theorem Solution.bounded (hu : Solution P u) (h0 : Positive (u 0)) :
    ∃ b, Positive b ∧ BoundedBy u b ∧ b 0 = max (u 0 0) P.cMax := by
  have hp := hu.positive h0
  let C := max (u 0 0) P.cMax
  let T := max (u 0 1) ((P.aT + P.sT / (P.ρ * P.εC)) / P.dT)
  let M := max (u 0 2) ((P.sM * C + P.α) / P.dM)
  have hC : ∀ t, 0 ≤ t → u t 0 ≤ C := by
    apply upper (hu.component 0) (le_max_left _ _)
    intro t ht h
    have h1 := (one_le_div P.cMax_pos).mpr ((le_max_right _ _).trans h.le)
    have h2 := hp t ht 0
    have h3 := hp t ht 1
    change P.lam * u t 0 * (1 - u t 0 / P.cMax) - P.η * u t 1 * u t 0 ≤ 0
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_pos P.lam_pos h2).le
      (sub_nonpos.mpr h1)).trans (mul_pos (mul_pos P.η_pos h3) h2).le)
  have hT : ∀ t, 0 ≤ t → u t 1 ≤ T := by
    apply upper (hu.component 1) (le_max_left _ _)
    intro t ht h
    have h1 := (div_le_iff₀' P.dT_pos).mp ((le_max_right _ _).trans h.le)
    have h2 := mul_pos (mul_pos P.r_pos (hp t ht 1)) (hp t ht 2)
    exact sub_nonpos.mpr ((sub_le_self _ h2.le).trans ((input_le P (hp t ht)).trans h1))
  have hM : ∀ t, 0 ≤ t → u t 2 ≤ M := by
    apply upper (hu.component 2) (le_max_left _ _)
    intro t ht h
    have h1 := (div_le_iff₀' P.dM_pos).mp ((le_max_right _ _).trans h.le)
    have h2 : P.α * u t 0 / (P.q + u t 0) ≤ P.α :=
      (div_le_iff₀ (add_pos P.q_pos (hp t ht 0))).mpr
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left P.q_pos.le) P.α_pos.le)
    exact sub_nonpos.mpr ((add_le_add (mul_le_mul_of_nonneg_left (hC t ht) P.sM_pos.le)
      h2).trans h1)
  have hb : BoundedBy u ![C, T, M] := by
    intro t ht i
    fin_cases i
    · exact hC t ht
    · exact hT t ht
    · exact hM t ht
  exact ⟨_, fun i => (h0 i).trans_le (hb 0 le_rfl i), hb, rfl⟩

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
