/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.SquareProxy
public import MathlibExt.Probability.Combinatorics.RandomSubset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! For independent activations of a finite set of labels at rate $q\in[0,1]$, the probability
that every label in a subset $T$ is activated in one round is $q^{|T|}$. -/

@[expose] public section

namespace FourFiveColouring

namespace OneRoundMarginal

open Finset FiniteNibble HistoryUnion MarkedTriangleIncidence AlternatingSquare
open MeasureTheory unitInterval MathlibExt.Probability.Combinatorics.RandomSubset

/-- **Mass of one activation vector.** For a finite label set, give a Boolean vector its singleton
probability under independent activations with common probability $q\in[0,1]$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def atom {E : Type*} [Fintype E] (q : I) (ω : E → Bool) :=
  (randomSubsetLaw (fun _ : E => q)).real {ω}

/-- **Raw flags in one round.** For the Boolean vector $\omega$, take precisely the finite set of
labels $e$ for which $\omega(e)$ is true.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def raw {E : Type*} [Fintype E] (ω : E → Bool) := univ.filter (fun e => ω e = true)

private theorem as_measure {E : Type*} [Fintype E] [DecidableEq E] (q : I) (P : (E → Bool) → Prop) :
    mass (atom q) P = (randomSubsetLaw (fun _ : E => q)).real {ω | P ω} := by
  classical
  unfold mass atom
  rw [← sum_filter, sum_measureReal_singleton]
  congr 1
  ext ω
  simp

private theorem joint {E : Type*} [Fintype E] [DecidableEq E] (q : I) (T : Finset E) :
    (∑ ω : E → Bool, if T ⊆ raw ω then atom q ω else 0) = (q : ℝ) ^ T.card := by
  classical
  have eq (ω : E → Bool) : T ⊆ raw ω ↔ ω ∈ containsEvent T := by simp [raw,containsEvent,subset_iff]
  calc
    _ = mass (atom q) (fun ω => ω ∈ containsEvent T) := by
      unfold mass
      apply sum_congr rfl
      intro ω _
      by_cases h : T ⊆ raw ω
      · simp [h,(eq ω).mp h]
      · simp [h,mt (eq ω).mpr h]
    _ = _ := by rw [as_measure]; simpa using randomSubsetLaw_real_containsEvent (fun _ => q) T

/-- **Product inclusion for the raw flags.** For a finite set $T$ of labels and independent
activations at rate $q\in[0,1]$, the mass of activation vectors containing $T$ is $q^{|T|}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem raw_law {E : Type*} [Fintype E] [DecidableEq E] (q : I) (T : Finset E) :
    (∑ ω : E → Bool, if T ⊆ raw ω then atom q ω else 0) = (q : ℝ) ^ T.card := joint q T

end OneRoundMarginal

attribute [inherit_doc OneRoundMarginal.raw] OneRoundMarginal.raw.eq_1

end FourFiveColouring
