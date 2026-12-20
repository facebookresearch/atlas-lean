/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.BlockEigenbasis
public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QuantumGates.CircuitMatrix
public import CSLibExt.Computability.Complexity.QuantumGates.InputFraming
public import Mathlib.Algebra.BigOperators.Expect
public import QuantumInfo.Measurements.POVM

/-!
# The games quantum PCP conjecture

`GamesQuantumPCPConjecture` is a proposition, not an assertion of the conjecture. It uses
`QMA.QMAPromise` on total languages. The same one-round classical verifier scores both kinds
of strategy by the tensor-product Born rule. Only the honest strategy has to come from uniform
circuits: a joint preparation before the questions and then one local circuit per prover.

The circuit convention is that of `QMAPromise`: polynomial-time generation of polynomially
many rational-entry two-qubit unitaries. Work qubits, including any needed during play, are
allocated at setup. Each local register has the same width by padding. For unrestricted play
there is no bound on that width: a smaller finite space can occupy the first coordinates of a
qubit register, with zero state amplitudes outside it and the extra subspace assigned to one
outcome of each measurement.

## References

* [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
  (§§1.1, 1.4, Conjecture 2)][natarajanNirkhe2024games].
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory
open scoped BigOperators Matrix

namespace EntangledGame

/-- **Short-message classical verifier.** On an input of length $n$, a verifier for $k$ provers
uses a polynomial number of fair private bits. From the input and this tape it computes a
question per prover of length at most $C(1+\lfloor\log_2 n\rfloor)$ for a fixed natural
number $C$, taking the logarithm as zero at $n=0$. It grades the input, tape and list of
answers, each answer read as a fixed number `answerBits` of bits. The question maps and
grading predicate run in polynomial time.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§§1.1, 1.4, Conjecture 2)][natarajanNirkhe2024games]. -/
structure Verifier (k : ℕ) where
  coins : Polynomial ℕ
  questionFactor : ℕ
  answerBits : ℕ
  ask : Fin k → List Bool × List Bool → List Bool
  grade : List Bool × List Bool × List (List Bool) → Bool
  ask_poly : ∀ i, IsPolyTime (ask i)
  grade_poly : IsPolyTime grade
  short : ∀ i x r, r.length = coins.eval x.length →
    (ask i (x, r)).length ≤ questionFactor * (x.length.log2 + 1)

/-- **Acceptance in a one-round entangled game.** For an input `x` and a unit vector `φ` on
$k$ blocks of $w$ qubits, each prover chooses a POVM using just its own question. Average over
tapes the sum over accepting answer tuples of the real part of the quadratic form at `φ` of
the tensor product of the corresponding effects. Answers are sent in prover order, low bit
first. For unnormalized `φ` this is a weight rather than a probability.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§§1.1, 1.4)][natarajanNirkhe2024games], with the finite tensor-product convention. -/
noncomputable def Verifier.score {k w : ℕ} (V : Verifier k) (x : List Bool)
    (φ : Fin (2 ^ (k * w)) → ℂ)
    (M : Fin k → List Bool → POVM (Fin (2 ^ V.answerBits)) (Fin (2 ^ w))) : ℝ :=
  𝔼 r : Fin (V.coins.eval x.length) → Bool,
    ∑ b : Fin k → Fin (2 ^ V.answerBits),
      if V.grade (x, List.ofFn r, List.ofFn fun i => measuredBits V.answerBits (b i)) then
        let E := QMA.blockOp fun i => ((M i (V.ask i (x, List.ofFn r))).mats (b i)).mat
        (star φ ⬝ᵥ (E *ᵥ φ)).re
      else 0

/-- **Local readout.** Apply a unitary `U` on $w$ qubits and report the low $a$ bits of the
computational-basis outcome (zero-extended when $a>w$). For answer $b$ the effect is
$U^* D_b U$, where $D_b$ projects onto indices congruent to $b$ modulo $2^a$. -/
noncomputable def answerPOVM {w : ℕ} (a : ℕ) (U : Matrix.unitaryGroup (Fin (2 ^ w)) ℂ) :
    POVM (Fin (2 ^ a)) (Fin (2 ^ w)) where
  mats b := HermitianMat.conj (star U).val (HermitianMat.diagonal ℂ fun s =>
    if Fin.ofNat (2 ^ a) s.val = b then 1 else 0)
  nonneg := by
    intro b
    apply HermitianMat.conj_nonneg
    rw [HermitianMat.diagonal_nonneg]
    intro s
    simp only [Pi.zero_apply]
    split <;> simp
  normalized := by
    rw [← map_sum]
    refine Eq.trans (congrArg (HermitianMat.conj (star U).val) ?_)
      (HermitianMat.conj_one_unitary (star U))
    ext i j
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one]
    simp only [HermitianMat.diagonal_mat, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]

/-- **Efficient honest provers.** For $k$ provers returning $a$ bits apiece, the witness width,
positive copy count, local register width and circuit size bound are polynomials with natural
coefficients. The $k$ registers together fit the input and witness copies; each fits one answer.
A joint setup circuit is generated from the input alone, and each local circuit from the input
and that prover's question. The generators run in polynomial time. The gates are well formed
on the joint and local registers respectively, with the size bound evaluated at input length
for setup and input plus question length for play.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§1.4, pp. 4–5)][natarajanNirkhe2024games], using the circuit model of `QMA.QMAPromise`. -/
structure HonestProvers (k a : ℕ) where
  witness : Polynomial ℕ
  copies : Polynomial ℕ
  width : Polynomial ℕ
  size : Polynomial ℕ
  copies_pos : ∀ n, 0 < copies.eval n
  fits : ∀ n, n + copies.eval n * witness.eval n ≤ k * width.eval n
  output_fits : ∀ n, a ≤ width.eval n
  setup : List Bool → List QGate
  play : Fin k → List Bool × List Bool → List QGate
  setup_poly : IsPolyTime setup
  play_poly : ∀ i, IsPolyTime (play i)
  setup_size : ∀ x, (setup x).length ≤ size.eval x.length
  play_size : ∀ i x q, (play i (x, q)).length ≤ size.eval (x.length + q.length)
  setup_valid : ∀ x, ∀ g ∈ setup x, QGateWellFormed (k * width.eval x.length) g
  play_valid : ∀ i x q, ∀ g ∈ play i (x, q), QGateWellFormed (width.eval x.length) g

namespace HonestProvers

variable {k a : ℕ} (P : HonestProvers k a) (x : List Bool)

/-- **Joint preparation.** On input `x` run the setup circuit on the basis state of `x`, the
specified number of identical copies of `ψ` and zero workspace, in low-to-high order. Split the
result into $k$ equal blocks, one per prover. No question or verifier tape enters this step.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§1.4, Conjecture 2)][natarajanNirkhe2024games]. -/
noncomputable def sharedState (ψ : Fin (2 ^ P.witness.eval x.length) → ℂ) :
    Fin (2 ^ (k * P.width.eval x.length)) → ℂ :=
  let r := P.copies.eval x.length
  let m := P.witness.eval x.length
  let N := k * P.width.eval x.length
  let input := QMA.initState x (r * m) (N - (x.length + r * m))
    (QMA.blockProd fun _ : Fin r => ψ)
  let e := finCongr (congrArg (2 ^ ·) (Nat.add_sub_of_le (P.fits x.length)).symm)
  applyCircuit N (P.setup x) (input ∘ e)

/-- Joint preparation sends a unit witness to a unit shared state. -/
theorem sqNorm_sharedState (ψ : Fin (2 ^ P.witness.eval x.length) → ℂ) (hψ : sqNorm ψ = 1) :
    sqNorm (P.sharedState x ψ) = 1 := by
  unfold sharedState
  extract_lets r m N input e
  rw [sqNorm_applyCircuit (P.setup_valid x)]
  calc
    _ = sqNorm input := e.sum_comp (fun t => (starRingEnd ℂ (input t) * input t).re)
    _ = 1 := by
      unfold input
      rw [QMA.sqNorm_initState]
      exact QMA.sqNorm_blockProd_eq_one _ fun _ => hψ

/-- **Honest local measurements.** Prover `i` answers question `q` by running its circuit for
`(x,q)` on its own block and reporting the low $a$ output bits.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§1.4, pp. 4–5)][natarajanNirkhe2024games], with computational-basis readout. -/
noncomputable def measurement (i : Fin k) (q : List Bool) :
    POVM (Fin (2 ^ a)) (Fin (2 ^ P.width.eval x.length)) :=
  answerPOVM a ⟨circuitMatrix _ (P.play i (x, q)), circuitMatrix_mem_unitaryGroup
    (P.play_valid i x q)⟩

end HonestProvers
end EntangledGame

open EntangledGame

/-- **Games quantum PCP conjecture.** Every binary language $L$ in QMA, with no-instances
exactly the complement of $L$, admits a one-round game with a fixed positive number of provers.
The classical probabilistic polynomial-time verifier asks logarithmic-length questions and
receives constant-length answers. There is one uniform polynomial-time quantum strategy for
all yes-instances: for each $x\in L$ some unit witness on polynomially many qubits, supplied
in polynomially many identical copies, lets the joint setup on `x` followed by separate local
response circuits achieve acceptance at least $2/3$. For each $x\notin L$ acceptance is at most
$1/3$ for every shared unit vector on arbitrarily many qubits per prover and every family of
local question-dependent POVMs, without any efficiency requirement.

Source: [A. Natarajan and C. Nirkhe, *The status of the quantum PCP conjecture (games version)*
(§1.4, Conjecture 2, p. 5)][natarajanNirkhe2024games], with $2/3$ read as the completeness
threshold and the uniform gate model of `QMA.QMAPromise`. -/
def GamesQuantumPCPConjecture : Prop :=
  ∀ L : Set (List Bool), QMA.QMAPromise L Lᶜ →
    ∃ k : ℕ, 0 < k ∧ ∃ (V : Verifier k) (P : HonestProvers k V.answerBits),
      (∀ x ∈ L, ∃ ψ : Fin (2 ^ P.witness.eval x.length) → ℂ, sqNorm ψ = 1 ∧
        2 / 3 ≤ V.score x (P.sharedState x ψ) (P.measurement x)) ∧
      (∀ x ∉ L, ∀ (w : ℕ) (φ : Fin (2 ^ (k * w)) → ℂ), sqNorm φ = 1 →
        ∀ M : Fin k → List Bool → POVM (Fin (2 ^ V.answerBits)) (Fin (2 ^ w)),
          V.score x φ M ≤ 1 / 3)

end Cslib.Complexity.Classes
