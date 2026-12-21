/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ThresholdLaplacian
import Mathlib.Data.Fin.Rev
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace ThresholdLaplacianTest
open SimpleGraph SimpleGraph.ThresholdLaplacian Matrix

-- Vertex 2 and vertex 4 dominate the earlier vertices. Positions zero and one start
-- independent; vertex 3 joins none of its predecessors.
private def mixed (i : ℕ) : Bool := decide (i = 2 ∨ i = 4)
example : List.ofFn (value mixed (n := 5)) = [0, 2, 4, 1, 5] := by decide +kernel
example : spectrumList mixed 5 = [5, 4, 2, 1, 0] := by decide +kernel

private abbrev rev : Fin 5 ≃ Fin 5 := Fin.revPerm
private abbrev permuted := (graph mixed 5).comap rev
private instance : DecidableRel permuted.Adj := fun x y =>
  inferInstanceAs (Decidable ((graph mixed 5).Adj (rev x) (rev y)))
private theorem order : CreationOrder permuted mixed rev := creationOrder_comap mixed rev

-- The original labels are reversed: the same matrix in creation coordinates is not
-- silently reused as the adjacency matrix on these labels.
example : List.ofFn (permuted.isHermitian_lapMatrix ℝ).eigenvalues₀ = [5, 4, 2, 1, 0] := by
  rw [spectrumList_correct order, show spectrumList mixed 5 = [5, 4, 2, 1, 0] by decide +kernel]
  norm_num
example : (permuted.lapMatrix ℝ) *ᵥ orderedBasis rev 2 = (4 : ℝ) • orderedBasis rev 2 := by
  rw [ordered_eigenpair order, show value mixed (2 : Fin 5) = 4 by decide +kernel]; norm_num
example : orderedBasis rev (2 : Fin 5) 2 = -2 := by
  rw [orderedBasis_apply]; change contrast (2 : Fin 5) 2 = -2; norm_num [contrast]

-- Repetitions in K₄, extra zeros from an isolated final vertex, and the singleton.
example : spectrumList (fun _ => true) 4 = [4, 4, 4, 0] := by decide +kernel
example : spectrumList (fun i => decide (i = 1)) 3 = [2, 0, 0] := by decide +kernel
example : spectrumList (fun _ => false) 1 = [0] := by decide +kernel
example : spectrumList mixed 0 = [] := by decide +kernel

-- C₄ is not a threshold graph. Its four equal degrees cannot supply a final
-- isolated or dominating vertex; degree counts alone are not a certificate.
example (b : ℕ → Bool) (e : Fin 4 ≃ Fin 4) : ¬CreationOrder (cycleGraph 4) b e := by
  intro h
  have d := last_degree (n := 3) h
  have two : ∀ i : Fin 4, (cycleGraph 4).degree i = 2 := by decide +kernel
  rw [two] at d; cases hbit : b 3 <;> simp [hbit] at d

end ThresholdLaplacianTest
