/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MissingAtomForwardRisk
import Mathlib.Tactic.NormNum

open MeasureTheory InformationTheory
open scoped ENNReal BigOperators

example :
    let p := PMF.uniformFintype (Fin 2)
    let q := fun x : Fin 2 → Fin 2 => p.map x
    let P := Measure.pi fun _ : Fin 2 => p.toMeasure
    let K := fun x => klDiv p.toMeasure (q x).toMeasure
    let C := fun x => ∑ a, ENNReal.ofReal (((p a).toReal - (q x a).toReal) ^ 2) / q x a
    (K (fun _ => 0) = ∞ ∧ C (fun _ => 0) = ∞) ∧
      (K id ≠ ∞ ∧ C id ≠ ∞) ∧
      P {x | ∀ i, x i ≠ (1 : Fin 2)} = (1 / 4 : ℝ≥0∞) ∧
      (∫⁻ x, K x ∂P) = ∞ ∧ (∫⁻ x, C x ∂P) = ∞ := by
  intro p q P K C
  have h := missing_atom_forward_risk p 1
  have hp (a : Fin 2) : p a ≠ 0 := by
    simp [p, PMF.uniformFintype_apply]
  have missed : ∃ a : Fin 2, p a ≠ 0 ∧ ∀ _i : Fin 2, (0 : Fin 2) ≠ a :=
    ⟨1, hp 1, fun _ => by decide⟩
  have full : ¬ ∃ a : Fin 2, p a ≠ 0 ∧ ∀ i : Fin 2, id i ≠ a := by
    rintro ⟨a, _, ha⟩
    exact ha a rfl
  have hconst := h.1 (fun _ => (0 : Fin 2))
  have hmixed := h.1 (id : Fin 2 → Fin 2)
  refine ⟨⟨hconst.1.2 missed, hconst.2.2 missed⟩,
    ⟨fun ht => full (hmixed.1.1 ht), fun ht => full (hmixed.2.1 ht)⟩,
    ?_, h.2.2 1 0 (by decide) (hp 1) (hp 0)⟩
  calc
    _ = (1 - p 1) ^ (1 + 1 : ℕ) := h.2.1 1
    _ = _ := by
      norm_num [p, PMF.uniformFintype_apply, Fintype.card_fin]
      rw [← ENNReal.inv_pow];norm_num
