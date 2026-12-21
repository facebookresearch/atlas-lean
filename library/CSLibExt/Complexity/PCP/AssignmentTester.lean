/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplificationDefs
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Computability.Partrec
public import Mathlib.InformationTheory.Hamming

/-!
# Assignment testers

A tester turns a Boolean circuit into a constraint graph before seeing the assignment to be
checked. Each edge checks just its two endpoint labels. The order of the endpoints in the
2CSP list fixes the order of arguments of the edge relation, not a direction of traversal.
-/

@[expose] public section

namespace Cslib.Complexity.PCP

open Cslib.Complexity.Classes
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

open Classical in
/-- **Assignment testers.** For `q ≥ 2` and real `ε > 0`, an assignment tester is a computable
map `P` with no time bound. Its input records the number `n` of Boolean variables and the
nonempty, well-formed gate list of a circuit with output at the last gate. Gates use
`acGateToPair` except that a mod gate retains its modulus and references as `(5, m :: refs)`.

The output is a well-formed 2CSP over `Fin q` with the first `n` vertices reserved for the
input bits (labels `0` and `1`). Each satisfying input has an extension satisfying every edge.
For a nonsatisfying input, let `δ` be the minimum fraction of bits that must change to satisfy
the circuit, or `1` if no input satisfies it. In every extension the fraction of violated edges
is at least `ε * δ`. Edges count with multiplicity; an empty list has violation fraction `0`.

Source: [I. Dinur, *The PCP theorem by gap amplification* (ECCC TR05-046, Definitions 1.2
and 2.2) (not read; unverified)][dinur2007gap]. -/
def IsAssignmentTester (q : ℕ) (ε : ℝ) (P : ℕ × List (ℕ × List ℕ) → CSPInstance) : Prop :=
  2 ≤ q ∧ 0 < ε ∧ Computable P ∧
    ∀ (n : ℕ) (C : List (ACGate n)), C ≠ [] → WellFormedCircuit C →
      let G := P (n, C.map fun g => match g with
        | .modGate m refs => (5, m :: refs)
        | _ => acGateToPair g)
      CSPWellFormed G ∧ G.2.1 = q ∧ ∃ h : n ≤ G.1,
        ∀ a : Fin n → Bool,
          let sat := {x : Fin n → Bool | (circuitEval C x).getLast? = some true}
          let extendsInput := fun σ : Fin G.1 → Fin G.2.1 =>
            ∀ i : Fin n, (σ (Fin.castLE h i)).val = (a i).toNat
          let δ : ℝ := if sat.Nonempty then ⨅ x : sat, (hammingDist a x.val : ℝ) / n else 1
          (a ∈ sat → ∃ σ, extendsInput σ ∧ cspVal G σ = 1) ∧
          (a ∉ sat → ∀ σ, extendsInput σ → ε * δ ≤ 1 - (cspVal G σ : ℝ))

end Cslib.Complexity.PCP
