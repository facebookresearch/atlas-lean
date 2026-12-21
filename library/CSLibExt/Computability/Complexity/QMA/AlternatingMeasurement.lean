/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.AcceptanceOperator

/-!
# Alternating measurements of two projectors

The ingredients of the Marriott–Watrous alternating-measurement estimator: the accepting
projector `V† (|1⟩⟨1|_out ⊗ I) V` of a verifier circuit `V`, the projector onto the fixed input
and the all-zero ancillas, the unnormalised branch vector of a sequence of alternating
measurement outcomes, its squared norm (the branch weight), and the number of agreements
between consecutive outcomes. The distribution of the agreements is deferred to
`WantedExt.TheoryOfComputation.AlternatingProjectionsWanted`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA

open Cslib.Complexity.Classes
open scoped Matrix

set_option autoImplicit false

/-- **Accepting projector of a fixed verifier.** For an input `x`, `m` witness qubits, `a`
ancilla qubits and a list of gates on the register of `N = |x| + m + a` qubits, with circuit
matrix `V`, this is the matrix `V† Π_out V`. Here `Π_out` is the projector onto the basis states
whose output qubit is `1`, the output qubit being qubit `0`, the least significant bit of the
basis index; the input occupies the `|x|` low-order qubits, so for a nonempty input this is
the first input qubit. For `N = 0` there is no output wire, and `Π_out` and this matrix are
zero. The gate list is arbitrary; the matrix is an orthogonal projector when `V` is unitary,
as it is for a verifier whose gates are all well-formed.

Marriott and Watrous fix the input `x` in the verifier circuit `A_x`, a unitary on the message
and work-space registers only, and measure `{Π₀, Π₁}` after applying it, where `Π₁` is the
projector onto the states whose output qubit is `1`. Pulled back through the unitary, their
acceptance test is the projector `A_x† Π₁ A_x` on the message and work-space registers. Here
the input has its own register, on which the circuit may act.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3,
equation (2). -/
noncomputable def altMeasProjAcc (x : List Bool) (m a : ℕ) (gs : List QGate) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  (circuitMatrix (x.length + m + a) gs)ᴴ * acceptProjector (x.length + m + a) *
    circuitMatrix (x.length + m + a) gs

/-- **Input and ancilla projector of a fixed verifier.** For an input `x`, `m` witness qubits
and `a` ancilla qubits, on the register of `|x| + m + a` qubits holding the input on the `|x|`
low-order qubits of the basis index, the witness on the next `m` and the ancillas on the `a`
high-order qubits, this is the projector `|x⟩⟨x| ⊗ I_W ⊗ |0^a⟩⟨0^a|` onto the states whose
input register is in `|x⟩` and whose ancillas are all zero. It is `E E†` for the isometry `E`
sending a witness `w` to `|x⟩|w⟩|0^a⟩`. For an empty input it is `I_W ⊗ |0^a⟩⟨0^a|`.

Marriott and Watrous fix the input in the verifier, so their register holds only the message
and the work space, and their projector `Δ₁ = I ⊗ |0^a⟩⟨0^a|` tests only that the work space
is in its all-zero state. This projector also tests that the input register is in `|x⟩`.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3,
equation (2). -/
noncomputable def altMeasProjAnc (x : List Bool) (m a : ℕ) :
    Matrix (Fin (2 ^ (x.length + m + a))) (Fin (2 ^ (x.length + m + a))) ℂ :=
  witnessEmbedding x m a * (witnessEmbedding x m a)ᴴ

/-- **Branch vector of alternating measurement outcomes.** For matrices `P` and `D` and a
vector `φ`, read the outcome list head-first: outcome `true` applies the current matrix and
outcome `false` its complement `1 - ·`, the current matrix being `P` for the first outcome
and alternating between `P` and `D` afterwards. The result is unnormalised. When `P` and `D`
are orthogonal projectors, it is the branch of the state `φ` on which the alternating
measurements of `{P, 1 - P}` and `{D, 1 - D}` give these outcomes.

Marriott and Watrous start from a unit message state with the work space in its all-zero
state and perform the two projective measurements in turn, renormalising the state after each
outcome. Their verifier `A_x` acts before `Π_b` is measured, while `P = altMeasProjAcc` is the
acceptance projector pulled back through it. So for a nonzero branch, the branch vector
divided by its norm is the pulled-back state on odd steps, and applying `A_x` to it recovers
their post-measurement state; on even steps the two coincide. The squared norms agree in
either frame. The definition here extends their physical case to arbitrary matrices `P` and
`D` and arbitrary starting vectors.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3. -/
def altMeasChain {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) :
    List Bool → (Fin N → ℂ) → (Fin N → ℂ)
  | [], φ => φ
  | true :: ys, φ => altMeasChain D P ys (P *ᵥ φ)
  | false :: ys, φ => altMeasChain D P ys ((1 - P) *ᵥ φ)

/-- **Branch weight of alternating measurement outcomes.** For matrices `P` and `D`, a vector
`φ₀` on `N` qubits and an outcome sequence `y` of length `n`, this is the squared norm of the
branch vector `altMeasChain P D y φ₀`, with `P` applied first: an unnormalised branch weight.
It is the Born-rule probability of observing `y` when alternately measuring `{P, 1 - P}` and
`{D, 1 - D}`, starting from `φ₀`, only when `φ₀` is a unit vector and `P` and `D` are
orthogonal projectors.

In Marriott and Watrous the starting state is a unit message state with the work space in its
all-zero state, and the measurements are projective; the probability of a sequence of outcomes
is then this weight. The definition here allows arbitrary matrices and starting vectors.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3. -/
noncomputable def altMeasProb {N : ℕ} (P D : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (φ₀ : Fin (2 ^ N) → ℂ) (n : ℕ) (y : Fin n → Bool) : ℝ :=
  sqNorm (altMeasChain P D (List.ofFn y) φ₀)

/-- **Number of agreements in an outcome sequence.** The number of indices `i` with
`y_i = y_{i+1}` in a list `y_0, y_1, …` of outcomes: a list of length `L ≥ 1` has `L - 1`
comparisons, and no outcome is compared with anything before the first one.

Marriott and Watrous prefix their measured outcomes `y_1, …, y_L` by the known bit `y_0 = 1`
and count the agreements `z_i = [y_i = y_{i-1}]` for `i = 1, …, L`, so that `y_1` is compared
with `y_0`. This counter compares only the entries of the list it is given: on the measured
history `[true]` it returns `0`, whereas their prefixed list `[true, true]` has one agreement.

Source: C. Marriott and J. Watrous, "Quantum Arthur-Merlin games", Computational
Complexity 14 (2005), 122-152 (arXiv:cs/0506068), Section 3, proof of Theorem 3.3. -/
def altMeasAgreements : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: ys => (if a == b then 1 else 0) + altMeasAgreements (b :: ys)

@[simp]
theorem altMeasChain_nil {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (φ : Fin N → ℂ) :
    altMeasChain P D [] φ = φ :=
  rfl

@[simp]
theorem altMeasChain_true_cons {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (ys : List Bool)
    (φ : Fin N → ℂ) : altMeasChain P D (true :: ys) φ = altMeasChain D P ys (P *ᵥ φ) :=
  rfl

@[simp]
theorem altMeasChain_false_cons {N : ℕ} (P D : Matrix (Fin N) (Fin N) ℂ) (ys : List Bool)
    (φ : Fin N → ℂ) :
    altMeasChain P D (false :: ys) φ = altMeasChain D P ys ((1 - P) *ᵥ φ) :=
  rfl

end Cslib.Complexity.Classes.QMA
