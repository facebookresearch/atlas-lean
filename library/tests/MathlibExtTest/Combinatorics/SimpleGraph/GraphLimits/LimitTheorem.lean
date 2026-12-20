/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.SidorenkoFourCycle

namespace MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter Topology
open _root_.SimpleGraph (cycleGraph)

-- A constant sequence converges, so the homomorphism densities of every graph with a vertex are
-- the homomorphism densities of a graphon.
example {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] :
    ∃ W : ℝ → ℝ → ℝ, IsGraphon W ∧ ∀ (k : ℕ) (F : SimpleGraph (Fin k)) [DecidableRel F.Adj],
      graphonHomDensity F W = homDensity F (adjWeight G) := by
  obtain ⟨W, hW, h⟩ := exists_graphon_limit (N := fun _ => m) (fun _ => G) (fun _ => hm)
    (fun k F _ => ⟨_, tendsto_const_nhds⟩)
  exact ⟨W, hW, fun k F _ => tendsto_nhds_unique (h k F) tendsto_const_nhds⟩

-- Sidorenko's inequality `t(C₄, G) ≥ t(K₂, G) ^ 4` for finite graphs passes to the limit graphon of
-- every convergent graph sequence.
example {N : ℕ → ℕ} (G : ∀ n, SimpleGraph (Fin (N n))) [∀ n, DecidableRel (G n).Adj]
    (hN : ∀ n, 0 < N n) (hG : IsConvergentGraphSequence G) :
    ∃ W : ℝ → ℝ → ℝ, IsGraphon W ∧
      graphonHomDensity (⊤ : SimpleGraph (Fin 2)) W ^ 4 ≤
        graphonHomDensity (cycleGraph 4) W := by
  obtain ⟨W, hW, h⟩ := exists_graphon_limit G hN hG
  exact ⟨W, hW, le_of_tendsto_of_tendsto' ((h 2 ⊤).pow 4) (h 4 (cycleGraph 4))
    fun n => homDensity_cycleGraph_four_ge (adjWeight (G n))⟩

/-! ### The shared steps of the limit theorem -/

-- The bit budget grows by `2 (k + 1) ^ 2` at step `k + 1`.
example : bitLevel 1 = 2 ∧ bitLevel 2 = 10 := by decide

-- A bit prefix reads off the first bits of a vertex, and grows by one bit at a time.
example (β : Fin 3 → ℕ → Bool) (v : Fin 3) : bitPrefix β 2 v 1 = β v 1 := rfl

example (β : Fin 3 → ℕ → Bool) (v : Fin 3) :
    bitPrefix β 1 v = Fin.snoc (bitPrefix β 0 v) (β v 0) :=
  bitPrefix_succ β 0 v

-- A constant labelling has one class, containing every vertex.
example : labelCount (fun _ : Fin 3 => ()) () = 3 := by
  simp [labelCount_eq_card]

-- For a constant labelling the class weight is the total weight over ordered pairs, and the
-- partition average is that total divided by the number of ordered pairs.
example (w : Sym2 (Fin 2) → ℝ) :
    labelWeight (fun _ : Fin 2 => ()) w () () = ∑ x, ∑ y, w s(x, y) := by
  simp [labelWeight, Fintype.sum_prod_type]

example (w : Sym2 (Fin 2) → ℝ) (x y : Fin 2) :
    partitionAverage (labelPartition (fun _ : Fin 2 => ())) w s(x, y) =
      labelWeight (fun _ : Fin 2 => ()) w () () / 4 := by
  rw [partitionAverage_labelPartition, labelCount_eq_card]
  norm_num

-- The empty string has its cell starting at `0`; the cell of a string ending in `true` starts after
-- the cell of its sibling ending in `false`.
example (a : ∀ j, (Fin j → Bool) → ℝ) (s : Fin 0 → Bool) : binaryCellLeft a 0 s = 0 := rfl

example (a : ∀ j, (Fin j → Bool) → ℝ) {j : ℕ} (s : Fin j → Bool) :
    binaryCellLeft a (j + 1) (Fin.snoc s true) =
      binaryCellLeft a j s + a (j + 1) (Fin.snoc s false) := by
  simp [binaryCellLeft_snoc]

-- For the halving masses `a j s = 2⁻ʲ`, the point `3 / 4` lies in the cell of the one-bit string
-- `true`, the interval `[1 / 2, 1)`.
example : binaryCell (fun j _ => ((2 : ℝ)⁻¹) ^ j) (3 / 4) 1 = ![true] := by
  rw [binaryCell_eq_iff (fun _ _ => by positivity) (fun _ => by simp) (fun _ _ => by ring)
    (by norm_num) (by norm_num)]
  norm_num [binaryCellLeft]

-- If every edge mass is `c` times the product of the masses, every step kernel is the constant `c`,
-- and so is the step weight between any two cells.
example (a : ∀ j, (Fin j → Bool) → ℝ) (ha : ∀ j s, 0 < a j s) (c : ℝ) (j : ℕ) (p : ℝ × ℝ) :
    binaryStepKernel a (fun j s s' => c * (a j s * a j s')) j p = c := by
  simp only [binaryStepKernel, binaryCellPair, binaryStepWeight]
  rw [mul_div_assoc, div_self (mul_pos (ha _ _) (ha _ _)).ne', mul_one]

-- The limit kernel of any masses and edge masses is symmetric when they are, and has values in
-- `[0, 1]`.
example (a : ∀ j, (Fin j → Bool) → ℝ) (e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ)
    (hsymm : ∀ j s s', e j s s' = e j s' s) (x y : ℝ) :
    binaryLimitKernel a e (x, y) = binaryLimitKernel a e (y, x) ∧
      binaryLimitKernel a e (x, y) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binaryLimitKernel_swap hsymm x y, binaryLimitKernel_mem a e (x, y)⟩

end MathlibExtTest.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
