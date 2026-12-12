/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MoranAmplifierBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the lower bounds on the extinction probability of the Moran process

* The directed cycle on three vertices is loopless and strongly connected, so its extinction
  probability exceeds `1 / (5 r √3)`.
* The complete graph on three vertices is connected with three edges, so its extinction
  probability exceeds `1 / (42 r^{4/3} 3^{1/3})` and is at least `1 / (288 r²)`.
* For `r = 2`, the extinction probability tends to `1/2` on large cliques and to `1/4` on large
  stars.
-/

namespace DomainsTest.Biology.Ecology.MoranAmplifierBounds

open Domains.Biology.Ecology.MoranAmplifierBounds
open Filter Topology

/-- The arcs `u → u + 1` of the directed cycle on three vertices. -/
def cycleAdj (u v : Fin 3) : Prop := v = u + 1

instance : DecidableRel cycleAdj := fun u v => inferInstanceAs (Decidable (v = u + 1))

theorem cycleAdj_irrefl (v : Fin 3) : ¬ cycleAdj v v := by
  fin_cases v <;> decide

theorem cycleAdj_strongly_connected (u v : Fin 3) : Relation.ReflTransGen cycleAdj u v := by
  have step : ∀ w : Fin 3, Relation.ReflTransGen cycleAdj w (w + 1) := fun w =>
    Relation.ReflTransGen.single rfl
  have two : ∀ w : Fin 3, Relation.ReflTransGen cycleAdj w (w + 1 + 1) := fun w =>
    (step w).tail rfl
  fin_cases u <;> fin_cases v
  all_goals first
    | exact Relation.ReflTransGen.refl
    | exact step _
    | exact two _

example {r : ℝ} (hr : 1 < r) :
    1 / (5 * r * Real.sqrt 3) < moranExtinctionProb cycleAdj r := by
  have := (moranExtinctionProb_lower_bounds (V := Fin 3) hr (by simp)).1 cycleAdj
    cycleAdj_irrefl cycleAdj_strongly_connected
  simpa using this

example {r : ℝ} (hr : 1 < r) :
    1 / (42 * r ^ ((4 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3)) <
        moranExtinctionProb (⊤ : SimpleGraph (Fin 3)).Adj r ∧
      1 / (288 * r ^ 2) ≤ moranExtinctionProb (⊤ : SimpleGraph (Fin 3)).Adj r := by
  obtain ⟨-, h2, h3⟩ := moranExtinctionProb_lower_bounds (V := Fin 3) hr (by simp)
  have hc : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have he : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    rfl
  refine ⟨by simpa using h2 ⊤ hc, ?_⟩
  have := h3 ⊤ hc
  rw [he] at this
  have hr0 : 0 < r := by linarith
  convert this using 1
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  field_simp

example :
    Tendsto (fun M : ℕ => moranExtinctionProb (⊤ : SimpleGraph (Fin (M + 1))).Adj 2) atTop
        (𝓝 (1 / 2)) ∧
      Tendsto (fun M : ℕ => moranExtinctionProb (SimpleGraph.starGraph (0 : Fin (M + 1))).Adj 2)
        atTop (𝓝 (1 / 4)) := by
  have h := tendsto_moranExtinctionProb_top_and_starGraph (r := 2) (by norm_num)
  norm_num at h
  exact h

end DomainsTest.Biology.Ecology.MoranAmplifierBounds
