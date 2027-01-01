/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.ChooseRows
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.PlanarGrid

example : weightBound Empty = 28 := by
  norm_num [weightBound, WithFrame, Fintype.card_sum]

example : ∃ n : ℕ, 0 < n ∧ n ≤ 3 ∧ n ≠ 1 ∧ n ≠ 2 := by
  obtain ⟨n, hn, he, h⟩ := small_choice (fun i : Fin 2 => fun n => n = i.val + 1)
    (fun _ _ _ _ _ hx hy => hx.trans hy.symm)
  exact ⟨n, hn, by simpa using he, h 0, h 1⟩

example {V : Type*} [Fintype V] {G : SimpleGraph (WithFrame V)}
    {p : WithFrame V → Point} (hp : Framed p) (hs : Saturated p G) :
    ∃ (n : V → WithFrame V → ℕ) (q : WithFrame V → Point),
      (∀ v i, n v i ≤ weightBound V) ∧ Framed q ∧ General q ∧
      Balanced (fun v i => (n v i : ℝ)) q := by
  obtain ⟨w, hw, hb⟩ := hp.weights hs
  obtain ⟨n, hn, ha, hr⟩ := small_weights hw (hb.rigid hw hp hs)
  obtain ⟨q, hq, hg, hc⟩ := hr.placement
  exact ⟨n, q, hn, hq.framed ha hp hs hg hc, hg, hq⟩
