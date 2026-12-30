/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Even

/-! # Tests for threshold-linear rings

A ring of three inhibitory nodes with unit inputs, and a ring of two nodes, one inhibitory and one
excitatory. In each the box hypotheses hold, every solution starting in the box stays there, and
the box contains a fixed point.
-/

public section

namespace DomainsTest.Biology.Neuroscience.ThresholdLinear.InhibitoryRing

open Domains.Biology.Neuroscience.ThresholdLinear
open Domains.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
open Set

/-- Three inhibitory nodes with unit weights and inputs: solutions starting in `[0, 1]³` stay
there. -/
example {x : ℝ → Fin 3 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field (ringWeights (fun _ => true) fun _ => 1)
      fun _ => 1) (Ici 0))
    (hx₀ : x 0 ∈ Icc 0 fun _ => 1) : ∀ t, 0 ≤ t → x t ∈ Icc 0 fun _ => 1 :=
  mapsTo_box (fun _ => one_pos) (fun _ _ => one_pos) (fun _ h => by simp at h)
    (fun _ _ => rfl) (fun _ h => by simp at h) hx hx₀

/-- The fixed point `(1/2, 1/2, 1/2)` of the all-inhibitory ring with unit weights and inputs. -/
example : field (ringWeights (fun _ : Fin 3 => true) fun _ => 1) (fun _ => 1)
    (fun _ => 1 / 2) = 0 := by
  funext i
  simp only [field, drive, Pi.zero_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · rw [ringWeights_apply, ite_eq_left (sub_add_cancel i 1).symm]
    norm_num
  · intro j _ hj
    have hadj : ¬ i = j + 1 := by
      intro h'; exact hj (by rw [h', add_sub_cancel_right])
    rw [ringWeights_apply, ite_eq_right hadj, zero_mul]
  · simp

/-- Node `0` inhibitory and node `1` excitatory, unit weights: the input is `2` at node `1`, which
follows the inhibitory node, and `0` at node `0`; the corner of the box is `(w₁ h₁, b₁) = (2, 2)`,
and solutions starting in the box stay there. -/
example {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => field (ringWeights ![true, false] fun _ => 1) ![0, 2])
      (Ici 0))
    (hx₀ : x 0 ∈ Icc 0 ![2, 2]) : ∀ t, 0 ≤ t → x t ∈ Icc 0 ![2, 2] := by
  refine mapsTo_box (fun _ => one_pos) (fun i h => ?_) (fun i h => ?_) (fun i h => ?_)
    (fun i h => ?_) hx hx₀ <;> fin_cases i <;> simp_all

/-- The all-inhibitory 3-ring with weights `1/2` and unit inputs meets the hypotheses of the
fixed-point statement and lies strictly inside condition (4) (`w_j h_j = 1/2 < 1 = b_{j+1}`), with
an odd number of inhibitory nodes. -/
example :
    let inh : Fin 3 → Bool := fun _ => true
    let w : Fin 3 → ℝ := fun _ => 1 / 2
    let b : Fin 3 → ℝ := fun _ => 1
    let c : Fin 3 → ℝ := fun _ => 1
    2 ≤ 3 ∧ 0 < (Finset.univ.filter fun j => inh j = true).card ∧
      ((Finset.univ.filter fun j => inh j = true).card = 1 → 3 ≤ 3) ∧ (∀ j, 0 < w j) ∧
      (∀ i, inh (i - 1) = true → 0 < b i) ∧ (∀ i, inh (i - 1) = false → b i = 0) ∧
      (∀ i, inh (i - 1) = true → c i = b i) ∧
      (∀ i, inh (i - 1) = false → c i = w (i - 1) * c (i - 1)) ∧
      Odd (Finset.univ.filter fun j => inh j = true).card ∧
      ∀ j, inh j = true → w j * c j < b (j + 1) := by
  intro inh w b c
  have hcard : (Finset.univ.filter fun j => inh j = true).card = 3 := by decide
  refine ⟨by norm_num, by rw [hcard]; norm_num, fun _ => le_rfl, fun _ => by norm_num,
    fun _ _ => one_pos, fun _ hi => by simp [inh] at hi, fun _ _ => rfl,
    fun _ hi => by simp [inh] at hi, by rw [hcard]; exact ⟨1, rfl⟩,
    fun _ _ => by norm_num [w, c, b]⟩

end DomainsTest.Biology.Neuroscience.ThresholdLinear.InhibitoryRing
