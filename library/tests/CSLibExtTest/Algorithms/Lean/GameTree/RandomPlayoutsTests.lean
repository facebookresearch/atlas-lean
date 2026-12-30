/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.RandomPlayouts

/-!
# Tests for random playouts

* The two moves with `b = 4` replies: the losing move has playout value `3/4`, the winning move
  `1/2`, and with `n` independent observations from each, with values in `[0, 1]` and these means,
  the losing move has the strictly larger sum of observations with probability at least
  `1 - exp (-n / 16)`; for `n = 1` the bound is `1 - exp (-1/16)`.
* `b = 3`: the losing move has playout value `2/3`.
* Two children everywhere and depth two, the first player at the root: a won tree and a lost tree
  with playout value `1/2`, the two bounds.
* Ten children everywhere and depth four: a won position can have playout value `1/100` and a lost
  one `99/100`.
* One child everywhere: the playout value is at least `1` on a won tree and at most `0` on a lost
  tree.
-/

open Finset MeasureTheory ProbabilityTheory Real
open Cslib.Algorithms.Lean.AlphaBeta
open Cslib.Algorithms.Lean.RandomPlayouts

namespace CSLibExtTest.Algorithms.Lean.GameTree.RandomPlayouts

/-! ### The two moves with four replies -/

-- With `b = 4` the losing move has playout value `3/4` and the winning move `1/2`.
example :
    playoutValue (.node (.leaf false :: List.replicate 3 (.leaf true))) = 3 / 4 ∧
      playoutValue (.node (List.replicate 2 (.node [.leaf true, .leaf false]))) = 1 / 2 := by
  obtain ⟨-, -, -, hA, hB, -⟩ := playouts_prefer_losing_move (Ω := Unit)
    (μ := Measure.dirac ()) (b := 4) (m := 2) (by norm_num) (by norm_num)
  refine ⟨hA.trans (by norm_num), hB⟩

-- With `n` independent observations from each move, with values in `[0, 1]` and the playout values
-- as means (taken as hypotheses), the losing move has the strictly larger sum of observations with
-- probability at least `1 - exp (-n / 16)`.
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {X Y : Fin n → Ω → ℝ}
    (hind : iIndepFun (Sum.elim X Y) μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hY : ∀ i, AEMeasurable (Y i) μ) (hX01 : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    (hY01 : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc 0 1) (hXA : ∀ i, μ[X i] = 3 / 4)
    (hYB : ∀ i, μ[Y i] = 1 / 2) :
    1 - exp (-(n / 16)) ≤ μ.real {ω | ∑ i, Y i ω < ∑ i, X i ω} := by
  obtain ⟨-, -, -, hA, hB, h, -⟩ := playouts_prefer_losing_move (μ := μ) (b := 4) (m := 1)
    (by norm_num) (by norm_num)
  have h' := h hind hX hY hX01 hY01 (fun i ↦ by rw [hXA, hA]; norm_num)
    (fun i ↦ by rw [hYB, hB])
  convert h' using 3
  push_cast
  ring

-- For one observation of each move the bound is `1 - exp (-1/16)`.
example : (1 : ℝ) - exp (-((1 : ℕ) * (1 / 2 - 1 / (4 : ℕ)) ^ 2)) = 1 - exp (-(1 / 16)) := by
  norm_num

/-! ### Three replies -/

-- With `b = 3` the losing move has playout value `2/3`, and it is lost while the other is won.
example :
    minimax false (.node (.leaf false :: List.replicate 2 (.leaf true)) : GameTree Bool) = false ∧
      playoutValue (.node (.leaf false :: List.replicate 2 (.leaf true))) = 2 / 3 := by
  obtain ⟨hl, -, -, hA, -⟩ := playouts_prefer_losing_move (Ω := Unit)
    (μ := Measure.dirac ()) (b := 3) (m := 1) (by norm_num) (by norm_num)
  exact ⟨hl, hA.trans (by norm_num)⟩

/-! ### Two children everywhere, depth two -/

-- A won tree with playout value `1/2`, the least that a won tree can have.
example :
    let t : GameTree Bool :=
      .node [.node [.leaf true, .leaf true], .node [.leaf false, .leaf false]]
    Uniform 2 2 t ∧ minimax true t = true ∧ playoutValue t = 1 / 2 ∧
      ∀ u : GameTree Bool, Uniform 2 2 u → minimax true u = true → 1 / 2 ≤ playoutValue u := by
  intro t
  have hu : Uniform 2 2 t := by
    refine .node (by simp) fun c hc ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      exact .node (by simp) fun l hl ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> exact .leaf _
  refine ⟨hu, by simp [t, minimax, minimaxList], ?_, fun u hu hw ↦ ?_⟩
  · simp [t, playoutValue, playoutSum]
  · have h := (playoutValue_bounds two_pos hu true).1 hw
    norm_num at h
    exact h

-- A lost tree with playout value `1/2`, the largest that a lost tree can have.
example :
    let t : GameTree Bool :=
      .node [.node [.leaf false, .leaf true], .node [.leaf false, .leaf true]]
    minimax true t = false ∧ playoutValue t = 1 / 2 ∧
      ∀ u : GameTree Bool, Uniform 2 2 u → minimax true u = false → playoutValue u ≤ 1 / 2 := by
  intro t
  refine ⟨by simp [t, minimax, minimaxList], ?_, fun u hu hl ↦ ?_⟩
  · simp [t, playoutValue, playoutSum]
  · have h := (playoutValue_bounds two_pos hu true).2 hl
    norm_num at h
    linarith

/-! ### Ten children everywhere, depth four -/

-- A won position with playout value `1/100` and a lost one with playout value `99/100`.
example :
    (∃ t : GameTree Bool, Uniform 10 4 t ∧ minimax true t = true ∧ playoutValue t = 1 / 100) ∧
      ∃ t : GameTree Bool, Uniform 10 4 t ∧ minimax true t = false ∧
        playoutValue t = 99 / 100 := by
  obtain ⟨⟨t, ht, hw, hv⟩, u, hu, hl, hv'⟩ := playoutValue_bounds_attained (k := 10)
    (by norm_num) 4 true
  exact ⟨⟨t, ht, hw, hv.trans (by norm_num)⟩, u, hu, hl, hv'.trans (by norm_num)⟩

/-! ### One child everywhere -/

-- With one child everywhere the bounds say that a won tree has playout value at least `1` and a
-- lost tree at most `0`.
example {d : ℕ} {t : GameTree Bool} (ht : Uniform 1 d t) (p : Bool) :
    (minimax p t = true → 1 ≤ playoutValue t) ∧ (minimax p t = false → playoutValue t ≤ 0) := by
  obtain ⟨h1, h2⟩ := playoutValue_bounds one_pos ht p
  exact ⟨fun h ↦ by simpa using h1 h, fun h ↦ by simpa using h2 h⟩

end CSLibExtTest.Algorithms.Lean.GameTree.RandomPlayouts
