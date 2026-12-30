/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ContactProcess

/-!
# Tests for the contact process from its graphical representation

Small checks of `infected`, attractiveness and the clock laws.
-/

open scoped NNReal
open ProbabilityTheory ProbabilityTheory.ContactProcess

namespace MathlibExtTest.ContactProcess

variable {V : Type*} (G : SimpleGraph V)

/-- At time `0` every initially infected vertex is infected. -/
example (lam : ℝ≥0) (ω : Sample G) (A : Set V) : A ⊆ infected G lam ω A 0 :=
  fun x hx => ⟨x, hx, InfectionPath.stay le_rfl fun r _ => le_or_gt r 0⟩

/-- No vertex is ever infected from the empty set. -/
example (lam : ℝ≥0) (ω : Sample G) (t : ℝ≥0) : infected G lam ω ∅ t = ∅ := by
  simp [infected]

/-- Attractiveness: starting from the root alone gives a subset of starting from a larger set. -/
example (lam : ℝ≥0) (ω : Sample G) (ρ : V) (A : Set V) (hρ : ρ ∈ A) (t : ℝ≥0) :
    infected G lam ω {ρ} t ⊆ infected G lam ω A t :=
  infected_mono G lam ω (Set.singleton_subset_iff.2 hρ) t

/-- The clocks on the complete graph on two vertices: rate one at the vertices, rate two on the
oriented edges. -/
example (v : Fin 2) (e : {p : Fin 2 × Fin 2 // (⊤ : SimpleGraph (Fin 2)).Adj p.1 p.2}) :
    IsPoissonProcess (PoissonProcess.count fun i (ω : Sample (⊤ : SimpleGraph (Fin 2))) =>
        ω (Sum.inl v) i) 1 (clockLaw ⊤) ∧
      IsPoissonProcess (PoissonProcess.count fun i (ω : Sample (⊤ : SimpleGraph (Fin 2))) =>
        ω (Sum.inr e) i / (2 : ℝ≥0)) 2 (clockLaw ⊤) :=
  ⟨isPoissonProcess_recovery _ v, isPoissonProcess_transmission _ (by norm_num) e⟩

end MathlibExtTest.ContactProcess
