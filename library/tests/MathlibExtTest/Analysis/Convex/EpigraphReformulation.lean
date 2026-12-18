/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.EpigraphReformulation

/-!
# Tests for the epigraph reformulation
-/

open Set MathlibExt.Analysis.Convex.EpigraphReformulation

-- The constant function `0` on `ℝ²` is convex, so its epigraph `{(x, t) : 0 ≤ t}` is convex.
example : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ((0 : ℝ) : EReal) ≤ p.2} :=
  (epigraph_reformulation (n := 2) univ (fun _ => ((0 : ℝ) : EReal))
    (fun _ => EReal.coe_ne_bot 0) ⟨0, EReal.coe_ne_top 0⟩).1.1 (fun _ _ _ _ _ => by simp)

-- It is continuous, so its epigraph is closed.
example : IsClosed {p : EuclideanSpace ℝ (Fin 2) × ℝ | ((0 : ℝ) : EReal) ≤ p.2} :=
  (epigraph_reformulation (n := 2) univ (fun _ => ((0 : ℝ) : EReal))
    (fun _ => EReal.coe_ne_bot 0) ⟨0, EReal.coe_ne_top 0⟩).2.1.1 lowerSemicontinuous_const

-- For the objective `0` over `C = {0}`, the point `0` is optimal, so the pair `(0, 0)` is optimal
-- for the epigraph form.
example : IsMinOn Prod.snd
    {p : EuclideanSpace ℝ (Fin 2) × ℝ | ((0 : ℝ) : EReal) ≤ p.2 ∧ p.1 ∈ ({0} : Set _)}
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
  have h := ((epigraph_reformulation (n := 2) {0} (fun _ => ((0 : ℝ) : EReal))
    (fun _ => EReal.coe_ne_bot 0) ⟨0, EReal.coe_ne_top 0⟩).2.2.2.2.2.1 0
    ⟨rfl, EReal.coe_ne_top 0⟩).1 (isMinOn_iff.2 fun _ _ => le_rfl)
  simpa using h

-- The function equal to `0` at the origin of `ℝ¹` and to `+∞` elsewhere, minimized over the
-- other points: the problem has value `+∞`, and so has its epigraph form, which has no feasible
-- pair.
open Classical in
example :
    (⨅ p ∈ {p : EuclideanSpace ℝ (Fin 1) × ℝ |
      (if p.1 = 0 then (0 : EReal) else ⊤) ≤ p.2 ∧ p.1 ∈ ({0}ᶜ : Set _)}, (p.2 : EReal)) = ⊤ := by
  have h := (epigraph_reformulation (n := 1) ({0}ᶜ : Set _)
    (fun x => if x = 0 then (0 : EReal) else ⊤) (fun x => by split_ifs <;> simp)
    ⟨0, by simp⟩).2.2.1
  have hP : (⨅ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))),
      (if x = 0 then (0 : EReal) else ⊤)) = ⊤ :=
    iInf₂_eq_top.2 fun x hx => ite_eq_right hx
  exact (h.symm.trans hP)
