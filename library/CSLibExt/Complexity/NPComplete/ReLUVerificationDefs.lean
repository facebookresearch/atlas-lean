/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.TransformerRecognizers
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# ReLU-VERIFICATION: definitions

INSTANCE: a feedforward ReLU network `f : ℝ^{d₀} → ℝ^{d_L}` with rational weights and biases,
rational linear input constraints `A_in x ≤ b_in` and rational linear output constraints
`A_out f(x) ≤ b_out`. QUESTION: is there `x ∈ ℝ^{d₀}` satisfying both systems?

The network is main's `Cslib.MachineLearning.TransformerRecognizer.ReLUNet` over `ℝ`: hidden
layers `z ↦ max (W z + b) 0` (coordinatewise), followed by an affine output layer
`z ↦ W z + b`. A layer is given by the rows of its weight matrix and its bias vector, with
rational entries read as real numbers; a system `A z ≤ b` by the rows of `A` and the vector `b`,
compared coordinatewise. An instance is the input dimension `d₀`, the list of hidden layers (in
the order they are applied, possibly empty), the output layer, the input system and the output
system. It is well formed when every layer's rows have the width of its input, every bias has
one entry per row, the input system's rows have width `d₀`, the output system's rows have the
output width of the network, and each system's right side has one entry per row.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding` (rationals as numerator and denominator). Undecodable
bitstrings, and bitstrings decoding to malformed instances, are no-instances.

## References

* G. Katz, C. Barrett, D. L. Dill, K. Julian and M. J. Kochenderfer, "Reluplex: an efficient SMT
  solver for verifying deep neural networks", *Computer Aided Verification (CAV 2017)*, LNCS
  10426, Springer, 2017, 97–117, Appendix I, <https://doi.org/10.1007/978-3-319-63387-9_5>
  (not read; unverified).
-/

@[expose] public section

open Matrix Cslib.MachineLearning.TransformerRecognizer

namespace MetaMathlibExt.Complexity.NPComplete.ReLUVerification

/-- **A layer of a network.** The rows of its weight matrix and its bias vector, with rational
entries. -/
abbrev Layer := List (List ℚ) × List ℚ

/-- **A system of linear inequalities.** A system `A z ≤ b`, given by the rows of `A` and the
vector `b`, with rational entries. -/
abbrev LinearSystem := List (List ℚ) × List ℚ

/-- **An instance of ReLU-VERIFICATION.** The input dimension `d₀`, the hidden layers in the order
they are applied, the output layer, the input system `A_in x ≤ b_in` and the output system
`A_out f(x) ≤ b_out`. -/
abbrev ReLUVerificationInstance := ℕ × List Layer × Layer × LinearSystem × LinearSystem

/-- **Matrix of a list of rows.** The real matrix with `rows.length` rows and `m` columns whose
entry `(i, j)` is entry `j` of row `i` read as a real number, and `0` where the row is too short
(which `WellFormed` excludes). -/
noncomputable def matrixOf (rows : List (List ℚ)) (m : ℕ) : Matrix (Fin rows.length) (Fin m) ℝ :=
  fun i j => ((rows.get i).getD j 0 : ℝ)

/-- **Vector of a list.** The real vector of length `l` whose entry `i` is entry `i` of the list
read as a real number, and `0` where the list is too short (which `WellFormed` excludes). -/
noncomputable def vectorOf (b : List ℚ) (l : ℕ) : Fin l → ℝ :=
  fun i => (b.getD i 0 : ℝ)

/-- **The network of an instance.** For an input width `m`, hidden layers `L₁, …, L_r` and an
output layer `L`, the feedforward ReLU network over `ℝ` (main's `ReLUNet`) that applies
`z ↦ max (W z + b) 0` for each hidden layer in turn and then `z ↦ W z + b` for the output layer,
together with its output width, the number of rows of the output layer. -/
noncomputable def network : (m : ℕ) → List Layer → Layer → Σ k, ReLUNet ℝ m k
  | m, [], (W, b) => ⟨W.length, .affine (matrixOf W m) (vectorOf b W.length)⟩
  | m, (W, b) :: rest, last =>
    ⟨(network W.length rest last).1,
      .layer (matrixOf W m) (vectorOf b W.length) (network W.length rest last).2⟩

/-- **Well-formed layer.** A layer with input width `m` is well formed when every row of its
weight matrix has `m` entries and its bias has one entry per row. -/
def LayerWellFormed (m : ℕ) (L : Layer) : Prop :=
  (∀ r ∈ L.1, r.length = m) ∧ L.2.length = L.1.length

/-- **Well-formed layers.** Hidden layers and an output layer, with input width `m`, are well
formed when each layer is well formed for the width of its input: `m` for the first layer, and
the number of rows of the previous layer for each later one. -/
def LayersWellFormed : ℕ → List Layer → Layer → Prop
  | m, [], last => LayerWellFormed m last
  | m, L :: rest, last => LayerWellFormed m L ∧ LayersWellFormed L.1.length rest last

/-- **Well-formed system.** A system `A z ≤ b` on `ℝ^n` is well formed when every row of `A` has
`n` entries and `b` has one entry per row. -/
def SystemWellFormed (n : ℕ) (S : LinearSystem) : Prop :=
  (∀ r ∈ S.1, r.length = n) ∧ S.2.length = S.1.length

/-- **Well-formed instance.** The layers are well formed for the input dimension `d₀`, the input
system is well formed on `ℝ^{d₀}`, and the output system is well formed on the output space of
the network. -/
def WellFormed (i : ReLUVerificationInstance) : Prop :=
  LayersWellFormed i.1 i.2.1 i.2.2.1 ∧ SystemWellFormed i.1 i.2.2.2.1 ∧
    SystemWellFormed (network i.1 i.2.1 i.2.2.1).1 i.2.2.2.2

/-- **Feasibility.** Some `x ∈ ℝ^{d₀}` satisfies the input system `A_in x ≤ b_in` and the output
system `A_out f(x) ≤ b_out`, where `f` is the network of the instance and `≤` is coordinatewise. -/
def ReLUVerificationFeasible (i : ReLUVerificationInstance) : Prop :=
  ∃ x : Fin i.1 → ℝ,
    matrixOf i.2.2.2.1.1 i.1 *ᵥ x ≤ vectorOf i.2.2.2.1.2 i.2.2.2.1.1.length ∧
      matrixOf i.2.2.2.2.1 (network i.1 i.2.1 i.2.2.1).1 *ᵥ
          (network i.1 i.2.1 i.2.2.1).2.eval x ≤
        vectorOf i.2.2.2.2.2 i.2.2.2.2.1.length

open Classical in
/-- **ReLU-VERIFICATION as a decision problem over bitstrings.** A bitstring is accepted exactly
when it decodes to a well-formed feasible instance. -/
noncomputable def reluVerificationDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := ReLUVerificationInstance) x with
  | some i => decide (WellFormed i ∧ ReLUVerificationFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ReLUVerification
