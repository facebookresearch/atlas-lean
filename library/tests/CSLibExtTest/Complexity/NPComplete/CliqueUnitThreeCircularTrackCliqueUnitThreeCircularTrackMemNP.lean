/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackCliqueUnitThreeCircularTrackMemNP
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace CSLibExtTest.Complexity.NPComplete
namespace CliqueUnitThreeCircularTrackCliqueUnitThreeCircularTrackMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
open MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
  (CliqueUnitThreeTrackInstance CliqueUnitThreeTrackFeasible Graph)

private def oneEdge : CliqueUnitThreeTrackInstance := (3, [(0, 1)], 2)

private def start (u : Fin 3) : ℝ := if u.val = 2 then 3 else 0

private theorem start_values (u : Fin 3) : start u = 0 ∨ start u = 3 := by
  unfold start
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem oneEdge_arcs : IsUnitCircularTrackGraph 3 (Graph oneEdge) := by
  let instPositivePeriod : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
  let A (a : ℝ) := ((↑) : ℝ → AddCircle (8 : ℝ)) '' Set.Icc a (a + 1)
  refine ⟨fun _ => 8, fun u _ => start u, fun _ => by norm_num, fun u v huv => ?_⟩
  have hGraph : (Graph oneEdge).Adj u v ↔ start u = start v := by
    change (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1)] ∨ (v.val, u.val) ∈ [(0, 1)])) ↔ _
    fin_cases u <;> fin_cases v <;> first | exact False.elim (huv rfl) | norm_num [start]
  change (Graph oneEdge).Adj u v ↔ ∃ _ : Fin 3, (A (start u) ∩ A (start v)).Nonempty
  rw [hGraph]
  constructor
  · intro h
    exact ⟨0, (start u : AddCircle (8 : ℝ)),
      ⟨start u, ⟨le_rfl, by linarith⟩, rfl⟩,
      start v, ⟨le_rfl, by linarith⟩, by rw [h]⟩
  · rintro ⟨_, _, ⟨a, ha, rfl⟩, b, hb, hab⟩
    have inside (w : Fin 3) {p : ℝ} (hp : p ∈ Set.Icc (start w) (start w + 1)) :
        p ∈ Set.Ico (0 : ℝ) (0 + 8) := by
      rw [Set.mem_Ico]
      rcases start_values w with h | h <;> exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (inside v hb) (inside u ha)).mp hab
    rcases start_values u with hu | hu <;> rcases start_values v with hv | hv
    · exact hu.trans hv.symm
    · exfalso
      linarith [ha.2, hb.1]
    · exfalso
      linarith [ha.1, hb.2]
    · exact hu.trans hv.symm

-- The two endpoints form a clique even though the third vertex is isolated.
example :
    ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode oneEdge).length ∧
        v (bitEncode oneEdge, w) = true := by
  obtain ⟨p, v, hv, hs⟩ := cliqueUnitThreeCircularTrack_mem_NP
  refine ⟨p, v, hv, (hs _).mp ?_⟩
  have hwell : WellFormed oneEdge := ⟨by decide, oneEdge_arcs, by decide, by decide⟩
  have hcl : CliqueUnitThreeTrackFeasible oneEdge := by
    refine ⟨({0, 1} : Finset (Fin 3)), by decide, ?_⟩
    intro u hu v hv huv
    have hp : ∀ a b : Fin 3, a ∈ ({0, 1} : Finset (Fin 3)) →
        b ∈ ({0, 1} : Finset (Fin 3)) → a ≠ b →
        a ≠ b ∧ ((a.val, b.val) ∈ [(0, 1)] ∨ (b.val, a.val) ∈ [(0, 1)]) := by decide
    exact hp u v hu hv huv
  simpa [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode] using And.intro hwell hcl

-- Instance encodings with reversed duplicate edges have no accepting certificate.
example :
    ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
      ∀ w : List Bool,
        w.length ≤ p.eval (bitEncode ((4, [(0, 1), (1, 0)], 2) :
          CliqueUnitThreeTrackInstance)).length →
        v (bitEncode ((4, [(0, 1), (1, 0)], 2) : CliqueUnitThreeTrackInstance), w) = false := by
  obtain ⟨p, v, hv, hs⟩ := cliqueUnitThreeCircularTrack_mem_NP
  let i : CliqueUnitThreeTrackInstance := (4, [(0, 1), (1, 0)], 2)
  have hm : ¬ WellFormed i := by
    intro h
    exact (h.1.2 (0, 1) (by decide)).2.2.2 (by decide)
  have hno : cliqueUnitThreeCircularTrackDec (bitEncode i) = false := by
    simp [cliqueUnitThreeCircularTrackDec, bitDecode_bitEncode, hm]
  refine ⟨p, v, hv, fun w hlen => ?_⟩
  change v (bitEncode i, w) = false
  cases hvw : v (bitEncode i, w) with
  | false => rfl
  | true =>
    have hy := (hs (bitEncode i)).mpr ⟨w, hlen, hvw⟩
    simp [hno] at hy

end CliqueUnitThreeCircularTrackCliqueUnitThreeCircularTrackMemNP
end CSLibExtTest.Complexity.NPComplete
