/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.FunctionalConnectivityPreservingRewiring

/-! # Tests for functional-connectivity-preserving rewiring

The four-node network on `Fin 4` with positive edges `(0, 1)`, `(2, 3)` rewired to
`(0, 3)`, `(2, 1)` and negative edges `(0, 2)`, `(1, 3)` rewired to `(0, 3)`, `(1, 2)`
exercises node-set preservation, the edge count, the changed edge set, endpoint
closure, and every signed in- and out-degree for both signs.

Source: F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and
J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving
functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542,
Methods, Preliminary notations and reduction proof, Proposition 1,
https://doi.org/10.1186/s12859-016-1402-1.
-/

namespace DomainsTest.Biology.FunctionalConnectivityPreservingRewiring

open WantedExt.Biology.FunctionalConnectivityPreservingRewiringWanted

private def nodes : Finset (Fin 4) := {0, 1, 2, 3}

private def edges : Finset (Fin 4 × Fin 4 × Bool) :=
  {(0, 1, true), (2, 3, true), (0, 2, false), (1, 3, false)}

private def positive : Finset (Fin 4 × Fin 4) := {(0, 3), (2, 1)}

private def negative : Finset (Fin 4 × Fin 4) := {(0, 3), (1, 2)}

private theorem h_endpoints : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2.1 ∈ nodes := by
  decide

private theorem h_no_isolated :
    ∀ v ∈ nodes, ∃ e ∈ edges, e.1 = v ∨ e.2.1 = v := by
  decide

private theorem h_positive :
    IsBipartiteRewiring (bipartiteComponent edges true) positive := by
  unfold IsBipartiteRewiring
  decide

private theorem h_negative :
    IsBipartiteRewiring (bipartiteComponent edges false) negative := by
  unfold IsBipartiteRewiring
  decide

private theorem main : reconstructedNodes positive negative = nodes ∧
    (∀ e ∈ reconstructedEdges positive negative,
      e.1 ∈ reconstructedNodes positive negative ∧
        e.2.1 ∈ reconstructedNodes positive negative) ∧
    (reconstructedEdges positive negative).card = edges.card ∧
    reconstructedEdges positive negative ≠ edges ∧
    (∀ v ∈ nodes, ∀ sign : Bool,
      signedInDegree (reconstructedEdges positive negative) v sign =
          signedInDegree edges v sign ∧
        signedOutDegree (reconstructedEdges positive negative) v sign =
          signedOutDegree edges v sign) :=
  reconstruction_isFRewiring nodes edges h_endpoints h_no_isolated positive
    negative h_positive h_negative

example : reconstructedNodes positive negative = nodes := main.1

example : reconstructedNodes positive negative = {0, 1, 2, 3} := by
  rw [main.1]
  rfl

example : (reconstructedEdges positive negative).card = 4 := by
  rw [main.2.2.1]
  decide

example : reconstructedEdges positive negative ≠ edges := main.2.2.2.1

example : (0, 3, true) ∈ reconstructedEdges positive negative ∧
    (0, 1, true) ∉ reconstructedEdges positive negative := by
  decide

example : (0, 3, true).1 ∈ nodes ∧ (0, 3, true).2.1 ∈ nodes := by
  have hmem : (0, 3, true) ∈ reconstructedEdges positive negative := by decide
  have hend := main.2.1 _ hmem
  rw [main.1] at hend
  exact hend

example : signedInDegree (reconstructedEdges positive negative) 1 true = 1 := by
  have h := (main.2.2.2.2 1 (by decide) true).1
  rw [h]
  decide

example : signedOutDegree (reconstructedEdges positive negative) 2 true = 1 := by
  have h := (main.2.2.2.2 2 (by decide) true).2
  rw [h]
  decide

example : signedInDegree (reconstructedEdges positive negative) 3 false = 1 := by
  have h := (main.2.2.2.2 3 (by decide) false).1
  rw [h]
  decide

example : signedOutDegree (reconstructedEdges positive negative) 1 false = 1 := by
  have h := (main.2.2.2.2 1 (by decide) false).2
  rw [h]
  decide

end DomainsTest.Biology.FunctionalConnectivityPreservingRewiring
