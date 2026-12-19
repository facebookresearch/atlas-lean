/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MultiplicativeCutStability
import Mathlib.Tactic

/-! # Robust weighted cuts

Source: [S. P. Vadhan, *Pseudorandomness* (§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31)][vadhan2012pseudorandomness]. Vadhan defines the unweighted cut objective and asks for a largest cut. Interval perturbations of edge weights and the stability certificate are derived here. -/

open MathlibExt.Combinatorics.MultiplicativeCutStability Finset
namespace MultiplicativeCutStabilityTest

-- The triangle has weights 2,3,6. Cutting the last two is robust up through factor 3/2,
-- when a competing cut ties; at factor 2 the same competitor strictly wins.
private def left : Fin 3 → Fin 3 := ![0,1,2]
private def right : Fin 3 → Fin 3 := ![1,2,0]
private def c : Fin 3 → Bool := ![false,false,true]
private def d : Fin 3 → Bool := ![false,true,true]
private noncomputable def S := EndpointMapMultigraph.cut (c ∘ left) (c ∘ right) {true}
private noncomputable def T := EndpointMapMultigraph.cut (d ∘ left) (d ∘ right) {true}
private def w : Fin 3 → ℝ := ![2,3,6]
private lemma cutS : S = {1,2} := by
  ext i; fin_cases i <;> simp [S, EndpointMapMultigraph.cut, left, right, c]
private lemma cutT : T = {0,2} := by
  ext i; fin_cases i <;> simp [T, EndpointMapMultigraph.cut, left, right, d]
example : S = {1,2} ∧ T = {0,2} := ⟨cutS,cutT⟩
example : (∑ i ∈ S, stress S w (3/2) i) = ∑ i ∈ T, stress S w (3/2) i := by
  have s := cutS
  have t := cutT
  norm_num [s,t,stress,w,Finset.sum_insert]
example : (∑ i ∈ S, stress S w 2 i) < ∑ i ∈ T, stress S w 2 i := by
  have s := cutS
  have t := cutT
  norm_num [s,t,stress,w,Finset.sum_insert]
end MultiplicativeCutStabilityTest
