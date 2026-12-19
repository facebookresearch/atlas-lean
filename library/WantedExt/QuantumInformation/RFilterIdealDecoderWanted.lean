/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.QuantumCodeParameters
public import CSLibExt.Coding.QuantumCodeDistance
public import CSLibExt.Coding.CSSCode
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Kraus
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public noncomputable section

open scoped Matrix BigOperators
open Matrix
open Cslib.CodingTheory.QuantumCode
open Cslib.CodingTheory.CSS

namespace WantedExt.QuantumInformation.RFilterIdealDecoderWanted

/-- **The $r$-filter and the ideal decoder.** Fix an $[[n,1,2t+1]]$ code $Q$, not necessarily a
stabilizer code, given by `IsNKDQuantumCode n 1 (2*t+1) Q`. For $r \ge 0$ (modelled by $r : ℕ$)
the $r$-filter is the orthogonal projector $P_r$ onto the span of all $U|\psi\rangle$ with
$|\psi\rangle \in Q$ a codeword and $U = X^a Z^b$ (`pauli a b`) a Pauli error of weight
`pauliWeight a b ≤ r`: $P_r^H = P_r$, $P_r P_r = P_r$ and
$\mathrm{range}(P_r) = \mathrm{span}\,\{U|\psi\rangle\}$. The ideal decoder is the fixed
error-correcting decoding circuit with no faulty locations, modelled here as a quantum channel
from the $n$-qubit block to one qubit: an isometric encoding $E$ with $E^H E = I$ and
$\mathrm{range}(E) = Q$, together with a finite Kraus family
$R : \mathrm{Fin}\,K \to M_{2 \times 2^n}$ satisfying the trace-preservation condition
$\sum_k R_k^H R_k = I$, whose channel $\rho \mapsto \sum_k R_k \rho R_k^H$
(`CompletelyPositiveMap.krausLinearMap R`, hence completely positive) sends every
Pauli-corrupted encoded operator $U E \rho E^H U^H$ with `pauliWeight a b ≤ t` back to $\rho$,
for every logical operator $\rho$ and hence every density matrix, so a global phase added by a
degenerate error does not matter. The syndrome measurement and discarded ancillas of the decoding
circuit are absorbed into the Kraus operators. Such a channel exists because distance $2t+1$
yields the Knill–Laflamme conditions (`isCorrectable_of_hasDistanceAtLeast`). Basis states of $n$
qubits are indexed by `Fin n → ZMod 2` (and `Fin 1 → ZMod 2` for one qubit).

Source: D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), arXiv:0904.2557,
Section 4.2, Definition 1 and the discussion after it. -/
public def_wanted rFilterIdealDecoder (n t r : ℕ)
    (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ))
    (hQ : IsNKDQuantumCode n 1 (2 * t + 1) Q) :
    { p : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ ×
        (Matrix (Fin n → ZMod 2) (Fin 1 → ZMod 2) ℂ ×
          (Σ K : ℕ, Fin K → Matrix (Fin 1 → ZMod 2) (Fin n → ZMod 2) ℂ)) //
      p.1ᴴ = p.1 ∧
      p.1 * p.1 = p.1 ∧
      LinearMap.range (Matrix.toLin' p.1) =
        Submodule.span ℂ
          { y : (Fin n → ZMod 2) → ℂ |
            ∃ ψ : (Fin n → ZMod 2) → ℂ, ψ ∈ Q ∧
              ∃ a b : Fin n → ZMod 2,
                pauliWeight a b ≤ r ∧ y = (pauli a b) *ᵥ ψ } ∧
      p.2.1ᴴ * p.2.1 = 1 ∧
      LinearMap.range (Matrix.toLin' p.2.1) = Q ∧
      (∑ k : Fin p.2.2.1, (p.2.2.2 k)ᴴ * p.2.2.2 k) = 1 ∧
      ∀ ρ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ,
        ∀ a b : Fin n → ZMod 2, pauliWeight a b ≤ t →
          CompletelyPositiveMap.krausLinearMap p.2.2.2
            ((pauli a b) * (p.2.1 * ρ * p.2.1ᴴ) * (pauli a b)ᴴ) = ρ }

end WantedExt.QuantumInformation.RFilterIdealDecoderWanted
