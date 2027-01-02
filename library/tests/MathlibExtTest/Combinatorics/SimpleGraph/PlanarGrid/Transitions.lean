/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Transitions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

example : ∃ s : ℝ, s ≠ 0 ∧ 1 - s ≠ 0 := by
  let r : Fin 2 → Point := fun i => if i = 0 then (1,0) else (1,1)
  obtain ⟨s, hs⟩ := avoiding r (by intro i; fin_cases i <;> simp [r])
  exact ⟨s, by simpa [r, det2] using hs 0, by simpa [r, det2] using hs 1⟩

example {V : Type*} [Finite V] {p q : WithFrame V → Point}
    {G : SimpleGraph (WithFrame V)} (hp : Framed p) (h : Saturated p G) (hq : Framed q)
    (hg : General q) (hs : ∀ v, Surround q G (.inl v))
    {v : V} {a b : WithFrame V} (j : Sector p G (.inl v) a b)
    (hj : 0 < turn (q (.inl v)) (q a) (q b)) :
    ∃ c, Sector p G (.inl v) c a ∧ turn (q (.inl v)) (q a) (q c) < 0 := by
  obtain ⟨c, k, _⟩ := ((hp.surround h v).incident h j.fst).2
  exact ⟨c, k, neg_of_mul_neg_right (hp.opposite h hq hg hs j k) hj.le⟩
