/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BirthDeathMoranLumping
import Domains.Biology.Ecology.IsothermalTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Tests for `Domains.Biology.Ecology.BirthDeathMoranLumping`

The complete graph on three vertices, with all its vertices in one class: the class count is the
number of mutants `k`, the lumped equation is that of the well-mixed Moran process, and its
solution `ψ(k) = (1 - r⁻ᵏ) / (1 - r⁻³)` gives, through `fixationProb_eq_of_lumpedCut`, the
well-mixed fixation probability `moranFixation r 3` for every `r > 0` other than `1`.
-/

namespace DomainsTest.Biology.Ecology.BirthDeathMoranLumping

open Finset Domains.Biology.Ecology Domains.Biology.Ecology.BirthDeathMoranLumping
  WantedExt.Biology.Ecology.IsothermalTheoremWanted

-- The well-mixed solution of the lumped equation of the complete graph on three vertices.
private noncomputable def wellMixed (r : ℝ) (m : Unit → ℕ) : ℝ :=
  (1 - r⁻¹ ^ m ()) / (1 - r⁻¹ ^ 3)

example {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    BirthDeathMoran.fixationProb (⊤ : SimpleGraph (Fin 3)) (fun _ => r) (fun _ => 1) =
      moranFixation r 3 := by
  have hq : r⁻¹ ≠ 1 := fun h => hr1 (inv_eq_one.1 h)
  have hq0 : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
  have hden : 1 - r⁻¹ ^ 3 ≠ 0 := by
    intro h
    have h3 : r⁻¹ ^ 3 = 1 := by linarith
    exact hq ((pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by norm_num)).1 h3)
  have hsize : classCount (fun _ : Fin 3 => ()) univ = fun _ => 3 := by
    funext c
    simp [classCount]
  have h := fixationProb_eq_of_lumpedCut (G := ⊤) (cls := fun _ : Fin 3 => ())
    (A := fun _ _ => True) (d := fun _ => 2) (α := fun _ => r) (β := fun _ => 1)
    (ψ := wellMixed r) SimpleGraph.connected_top (fun _ => hr) (fun _ => one_pos)
    (fun u v huv => by simp [huv]) (fun c => by simp [hsize])
    (by simp [wellMixed]) (by rw [hsize, wellMixed, div_self hden]) (fun m hm hm0 hms => ?_)
  · rw [h, hsize]
    simp [wellMixed, moranFixation]
  · -- the lumped equation at `k = 1` and `k = 2` mutants
    rw [hsize] at hm hms ⊢
    obtain ⟨k, rfl⟩ : ∃ k, m = fun _ => k := ⟨m (), funext fun _ => rfl⟩
    have hk3 : k ≤ 3 := hm ()
    have hk0 : k ≠ 0 := fun h => hm0 (funext fun _ => h)
    have hk3' : k ≠ 3 := fun h => hms (funext fun _ => h)
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> simp only [lumpedCut, wellMixed] <;> simp <;> right <;>
      field_simp <;> ring

end DomainsTest.Biology.Ecology.BirthDeathMoranLumping
