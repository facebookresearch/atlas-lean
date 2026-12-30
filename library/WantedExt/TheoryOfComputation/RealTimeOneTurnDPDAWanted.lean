/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.PDA.RealTimeOneTurn
public import CSLibExt.Computability.Decidability.Basic

/-!
# Intersection emptiness and inclusion for real-time one-turn DPDAs are undecidable

The target statement that intersection emptiness and inclusion are undecidable for real-time
one-turn deterministic pushdown automata over the same input alphabet. The automata are given as
encodings `Cslib.Automata.RealTimeOneTurn.EncodedPDA`; since the inputs are promised to be
real-time one-turn deterministic pushdown automata, undecidability says that no predicate
decidable by a multi-stack machine agrees with the question on all such inputs.
-/

public section

namespace Cslib.Automata.RealTimeOneTurn

open Cslib.Decidability

open EncodedPDA in
/-- **Intersection emptiness and inclusion for real-time one-turn deterministic pushdown automata
are undecidable.** The automata are given as encodings, and undecidability is stated for the
promise problem: no predicate on pairs of encoded pushdown automata that is decidable by a
multi-stack machine agrees with intersection emptiness of their languages, and none agrees with
inclusion of the first language in the second, on every pair of encodings of real-time one-turn
deterministic pushdown automata with the same number of input letters.

[H. Fernau, P. Wolf and T. Yamakami, *Synchronizing deterministic push-down automata can be really
hard* (Theorem 11 and its proof, §5, pp. 33:8–33:9)][fernau2020synchronizing]
(not read; unverified) states that it is undecidable, given two real-time one-turn deterministic
pushdown automata $M_1$ and $M_2$ over the same input alphabet, whether
$L(M_1) \cap L(M_2) = \emptyset$, and that it is also undecidable whether
$L(M_1) \subseteq L(M_2)$. -/
public theorem_wanted not_tm2Decidable_inter_eq_empty_and_subset :
    (¬∃ p : EncodedPDA × EncodedPDA → Prop, TM2Decidable p ∧
      ∀ M₁ M₂ : EncodedPDA, M₁.IsRealTimeOneTurnDPDA → M₂.IsRealTimeOneTurnDPDA →
        M₁.numLetters = M₂.numLetters →
          (p (M₁, M₂) ↔ ¬∃ w, w ∈ M₁.language ∧ w ∈ M₂.language)) ∧
    ¬∃ p : EncodedPDA × EncodedPDA → Prop, TM2Decidable p ∧
      ∀ M₁ M₂ : EncodedPDA, M₁.IsRealTimeOneTurnDPDA → M₂.IsRealTimeOneTurnDPDA →
        M₁.numLetters = M₂.numLetters →
          (p (M₁, M₂) ↔ ∀ w, w ∈ M₁.language → w ∈ M₂.language)

end Cslib.Automata.RealTimeOneTurn
