/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ShortestPathCountPolynomial
meta import MathlibExt.Probability.ShortestPathCountPolynomial

/-! Concrete checks of shortest-path multiplicities in realized simple graphs. -/

open SimpleGraph MathlibExt.Probability.ShortestPathCount

namespace MathlibExtTest.Probability.ShortestPathCount

private abbrev Vertex := Fin 5

private def graph (edges : Finset (Sym2 Vertex)) : SimpleGraph Vertex := fromEdgeSet edges

private instance (edges : Finset (Sym2 Vertex)) : DecidableRel (graph edges).Adj := fun a b =>
  inferInstanceAs (Decidable (s(a, b) ∈ edges ∧ a ≠ b))

private abbrev stem := graph {s(0,1), s(1,2), s(2,4), s(1,3), s(3,4)}

private abbrev switching := graph {s(0,4), s(0,1), s(1,2), s(2,4), s(1,3), s(3,4)}

private abbrev separated := graph {s(0,1), s(0,3), s(1,2), s(1,3), s(1,4), s(2,4)}

private def masksWith (G : SimpleGraph Vertex) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun ω : G.edgeSet → Bool => shortestCount (realized G ω) 0 4 = k)).card

-- All masks have mass 1/32 under fair independent edges. Shared paths are not independent.
#guard (masksWith stem 0, masksWith stem 1, masksWith stem 2) == (25, 6, 1)
#guard shortestCount (realized stem (fun _ => true)) 0 4 == 2
#guard shortestCount (realized stem (fun _ => false)) 0 4 == 0
#guard shortestCount (realized stem (fun _ => false)) 0 0 == 1

-- The direct path suppresses both longer paths until its own edge is removed.
#guard shortestCount switching 0 4 == 1
#guard shortestCount (realized switching (fun e => decide (e.val ≠ s(0,4)))) 0 4 == 2

-- The maximal ambient layer is not the maximal realizable shortest-path count.
#guard layerBound separated 0 4 == 2
#guard (Finset.univ : Finset (separated.edgeSet → Bool)).sup
  (fun ω => shortestCount (realized separated ω) 0 4) == 1

-- Check the actual real coefficients, not just an event enumeration, under fair edges.
private theorem fair_coeff (G : SimpleGraph Vertex) [DecidableRel G.Adj] (k : ℕ) :
    (countPGF G 0 4 (fun _ => 1 / 2)).coeff k =
      (masksWith G k : ℝ) * (1 / 2) ^ Fintype.card G.edgeSet := by
  classical
  rw [countPGF_expansion, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  have w (ω : G.edgeSet → Bool) :
      weight G (fun _ => 1 / 2) ω = (1 / 2) ^ Fintype.card G.edgeSet := by
    unfold weight
    have half : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    simp only [half, ite_self, Finset.prod_const, Finset.card_univ]
  simp only [w]
  rw [← Finset.sum_filter]
  simp [masksWith, nsmul_eq_mul, eq_comm]

-- The five independent bits have equal-weight masks; the result differs from multiplying
-- two marginal three-edge path probabilities, which would give 1/64 instead of 1/32.
private theorem stem_weight (k : ℕ) : (countPGF stem 0 4 (fun _ => 1 / 2)).coeff k =
    (masksWith stem k : ℝ) / 32 := by
  rw [fair_coeff, show Fintype.card stem.edgeSet = 5 by decide +kernel]
  ring

-- The equality above bridges the actual real coefficients to these executable rational masses.
#guard ((masksWith stem 0 : ℚ) / 32, (masksWith stem 1 : ℚ) / 32,
  (masksWith stem 2 : ℚ) / 32) == (25 / 32, 3 / 16, 1 / 32)

-- Two paths sharing a stem cannot be modeled by two independent path bits.
#guard (masksWith stem 2 : ℚ) / 32 != (1 / 8) * (1 / 8)

end MathlibExtTest.Probability.ShortestPathCount
