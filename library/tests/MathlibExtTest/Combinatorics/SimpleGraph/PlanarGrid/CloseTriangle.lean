/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.CloseTriangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

example : ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    ((1/4, 1/4) : Point) = mix (0,0) (mix (1,0) (0,1) s) t := by
  obtain ⟨s, hs, t, ht, e, k⟩ := radial_coordinates (o := (0,0)) (i := (1,0))
    (j := (0,1)) (z := (1/4,1/4)) (by norm_num [turn]) (by norm_num [turn])
    (by norm_num [turn])
  norm_num [turn] at k
  exact ⟨s, hs, t, ⟨ht, by linarith⟩, e⟩

example {G : SimpleGraph (Fin 3)} (h : Saturated corner G)
    (h₁ : G.Adj 0 1) (h₂ : G.Adj 0 2) :
    G.Adj 1 2 ∧ Sector corner G 1 2 0 ∧ Sector corner G 2 0 1 := by
  have s : Sector corner G 0 1 2 := by
    refine ⟨h₁, h₂, by norm_num [corner, turn], ?_⟩
    intro w _ a b
    fin_cases w <;> simp [corner, turn] at *
  exact ⟨s.close h, s.rotate h, (s.rotate h).rotate h⟩

example {V : Type*} [Finite V] {p : WithFrame V → Point}
    {G : SimpleGraph (WithFrame V)} (hf : Framed p) (h : Saturated p G)
    (v : V) (d : Point) (hd : d ≠ 0) (hi : Function.Injective (height p d)) :
    (Changes p G (height p d) (.inl v)).ncard = 2 :=
  (hf.surround h v).two_changes h.toGeneral d hd hi
