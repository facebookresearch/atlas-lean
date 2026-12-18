/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleLengthAnchoredBridgeRecovery
import Mathlib.Tactic

open InformationTheory
open MathlibExt.Probability.ReturnBridgeNormalization (mass)

-- A horizon determined by the worst one-way route length suffices, without a proof of
-- reversibility, a known return probability, or any bridge from another start.
example {I : Type*} [Fintype I] (o : I) (P Q : I → I → ℝ) (f g : I → List I) (d : ℕ)
    (pn : ∀ i j,0 ≤ P i j) (qn : ∀ i j,0 ≤ Q i j) (ps : ∀ i,∑ j,P i j=1) (qs : ∀ i,∑ j,Q i j=1)
    (hp : 0 < P o o) (hq : 0 < Q o o) (ends : ∀ i,(f i).getLastD o=i ∧ (g i).getLastD i=o)
    (routes : ∀ i,0 < mass P o (f i) ∧ 0 < mass Q o (f i) ∧
      0 < mass P i (g i))
    (radius : ∀ i,(f i).length ≤ d ∧ (g i).length ≤ d) (neq : P≠Q) :
    ∀ c>0,∃ w : List I,w.length=2*d+1 ∧ w.getLastD o=o ∧ mass Q o w≠c*mass P o w := by
  intro c hc; by_contra! all'
  apply neq; apply (single_length_anchored_bridge_recovery o P Q pn qn ps qs hp hq f g ends routes
    (2*d+1) (fun i => by have := radius i; omega)
    (fun i j _ => by have := radius i; have := radius j; omega)).mp
  exact ⟨c,hc,all'⟩
