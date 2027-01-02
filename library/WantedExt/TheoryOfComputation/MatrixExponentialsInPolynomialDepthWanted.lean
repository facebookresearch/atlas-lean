/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.NCPoly
public import MathlibExt.Computability.SemialgebraicInstance
public import MathlibExt.GameTheory.ExplicitGame
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix exponentials and spectral decompositions in polynomial depth

For admissible instances (dimension `D > 0`, rational accuracy `ε > 0`, the full Hermitian input
matrix with a valid norm bound, and the stated bounds on the bit lengths of its entries and of the
accuracy), log-space uniform bounded fan-in circuits approximate the exponential of the matrix, and
a spectral decomposition of it, in depth polylogarithmic in the dimension, the norm bound and the
reciprocal accuracy. For dimension `2 ^ poly(n)`, with `K` and `1/ε` also at most `2 ^ poly(n)`,
the depth is `poly(n)`.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM 58(6)
(2011), arXiv:0907.4737v2, Section 2.4, the two problems "Matrix exponentials" and "Spectral
decompositions" that it states are in NC, with the truncated-series and
characteristic-polynomial arguments it gives for them.
-/

@[expose] public section

namespace WantedExt.TheoryOfComputation.MatrixExponentialsInPolynomialDepthWanted

open Cslib.Complexity.Classes MetaMathlibExt.BitstringEncoding
open MathlibExt.GameTheory.ExplicitGame (ratBitLength)
open scoped Matrix.Norms.L2Operator

/-- **An instance of the matrix problems.** The dimension `dim`, a proposed norm bound `bound`, a
rational accuracy `accuracy`, and a list of entry pairs, read row by row as the rational real and
imaginary parts of a `dim × dim` complex matrix. `Admissible` requires positive accuracy, a valid
bound and the full matrix.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM 58(6)
(2011), arXiv:0907.4737v2, Section 2.4, p. 7, for the rational real and imaginary parts, each
encoded by binary integers (numerator and denominator), and p. 8 for the inputs of the two
problems: the matrix, the accuracy and a norm bound in unary for "Matrix exponentials", and the
matrix and the accuracy for "Spectral decompositions". Giving the norm bound to the second problem
too, and gathering the inputs into one structure, are choices made here. -/
structure Instance where
  /-- The dimension `D` of the matrix. -/
  dim : ℕ
  /-- The bound `K` on the operator norm of the matrix. -/
  bound : ℕ
  /-- The accuracy `ε` the output must achieve. -/
  accuracy : ℚ
  /-- The entries of the matrix, row by row, as pairs of real and imaginary parts. -/
  entries : List (ℚ × ℚ)

/-- The complex matrix that a list of rational pairs describes in dimension `D`, row by row;
positions the list does not reach are zero.

Source: reading a list of pairs as a matrix this way is derived here; R. Jain, Z. Ji,
S. Upadhyay and J. Watrous, "QIP = PSPACE", arXiv:0907.4737v2, Section 2.4, p. 7, fixes only
that the entries are rationals given in binary. -/
def matrixOfEntries (D : ℕ) (entries : List (ℚ × ℚ)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j =>
    match entries[(i : ℕ) * D + (j : ℕ)]? with
    | some (a, b) => Complex.mk (a : ℝ) (b : ℝ)
    | none => 0

/-- The matrix of an instance. -/
def Instance.matrix (I : Instance) : Matrix (Fin I.dim) (Fin I.dim) ℂ :=
  matrixOfEntries I.dim I.entries

/-- An instance as a bitstring, through this repository's canonical encodings of naturals,
rationals, pairs and lists. The dimension is in binary and the norm bound in unary, as the
string `List.replicate bound true`.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", arXiv:0907.4737v2,
Section 2.4, p. 8, whose "Matrix exponentials" problem takes the integer `k` in unary,
and p. 7 for the binary rationals. The particular encodings are
derived here. -/
def Instance.encode (I : Instance) : List Bool :=
  bitEncode (((I.dim, List.replicate I.bound true), (I.accuracy, I.entries)) :
    (ℕ × List Bool) × ℚ × List (ℚ × ℚ))

/-- The size parameter of an instance. For an admissible instance it is `D + K + ⌈1/ε⌉`, in which
the size bounds below are polynomial.

Source: derived here. R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE",
arXiv:0907.4737v2, Section 2.4, p. 8, states only that the problems are in NC. -/
noncomputable def Instance.sizeParam (I : Instance) : ℕ :=
  I.dim + I.bound + ⌈I.accuracy⁻¹⌉.toNat

/-- The depth parameter of an instance. For an admissible instance it is
`log D + log K + log ⌈1/ε⌉`, in which the depth bounds below are polynomial; a polynomial in it
bounds, and is bounded by, a polynomial in the three logarithms separately. All logarithms in the
parameter bounds are `Nat.log 2`: the floor for positive inputs, and `0` at `0`.

Source: derived here. R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE",
arXiv:0907.4737v2, Section 2.4, p. 8, states only that the problems are in NC. -/
noncomputable def Instance.depthParam (I : Instance) : ℕ :=
  Nat.log 2 I.dim + Nat.log 2 I.bound + Nat.log 2 ⌈I.accuracy⁻¹⌉.toNat

/-- **The output of a circuit with several output gates.** On input `x`, take the last
`min m C.length` gate values in order. For `m = 1` and a nonempty circuit this is the last
gate’s value, as in `NCPoly`; the matrix problems here use several output bits.

Source: derived here. R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE",
arXiv:0907.4737v2, Section 2.4, p. 7, treats NC and NC(poly) as classes of functions without
fixing how a circuit's output bits are read. -/
def circuitOutput {n : ℕ} (C : List (ACGate n)) (m : ℕ) (x : List Bool) : List Bool :=
  let vals := circuitEval C (fun i => x.getD (i : ℕ) false)
  vals.drop (vals.length - m)

/-- **A log-space uniform family computing a matrix-valued function within the stated bounds.**
There is a log-space uniform family `C` whose circuits are well formed, mod-free and of fan-in at
most two at admissible input lengths, and a log-space computable output length, such that on the
encoding of an admissible instance `I`, which the family takes at the length of `I.encode`, the
circuit has depth at most `depth(I.depthParam)` and at most `size(I.sizeParam)` gates, and its
output decodes to a list of rational pairs standing in the relation `R` with `I`. Nothing is asked
of the circuits at other lengths beyond log-space uniformity.

`Admissible` selects the instances the problem promises something about, and `R I out` is the
required relation between the instance and the list the circuit outputs.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", arXiv:0907.4737v2,
Section 2.4, p. 7, which defines NC using log-space uniform Boolean circuits of
polylogarithmic depth, and for the composition rule that applies such a
family to the output of an NC(poly) computation. The depth and size bounds in this form are
derived here. -/
def ComputesMatrixFunction (Admissible : Instance → Prop)
    (R : Instance → List (ℚ × ℚ) → Prop) : Prop :=
  ∃ depth size : Polynomial ℕ, ∃ C : (n : ℕ) → List (ACGate n), ∃ outLen : ℕ → ℕ,
    UniformCircuitFamily C ∧
    (∃ f : List Bool → List Bool, LogSpaceComputable f ∧
      ∀ n, bitDecode (f (List.replicate n true)) = some (outLen n)) ∧
    ∀ I : Instance, Admissible I →
      (WellFormedCircuit (C I.encode.length) ∧ IsModFree (C I.encode.length) ∧
        IsFanInLeTwo (C I.encode.length) ∧
        (C I.encode.length).length ≤ size.eval I.sizeParam ∧
        circuitDepth (C I.encode.length) ≤ depth.eval I.depthParam) ∧
      ∃ out : List (ℚ × ℚ),
        bitDecode (circuitOutput (C I.encode.length) (outLen I.encode.length) I.encode) =
            some out ∧
          R I out

/-- **Admissible instances, at precision `prec`.** The dimension is positive, the accuracy is
positive, the entries list the whole matrix, the matrix is Hermitian, its operator norm is at
most the bound, and the accuracy and every real and imaginary part of an entry are rationals of
at most `prec(log D + log K + log ⌈1/ε⌉)` bits, in the sense of
`MathlibExt.GameTheory.ExplicitGame.ratBitLength`, with the logarithms `Nat.log 2` of `depthParam`.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", arXiv:0907.4737v2,
Section 2.4, p. 8, for the promise `‖M‖ ≤ k` of the problem "Matrix exponentials" and for the
Hermitian input of "Spectral decompositions"; that paper's exponential problem takes any matrix
with `‖M‖ ≤ k`, so restricting it to Hermitian matrices comes from the page this statement
follows, as does the polynomial bit budget in `log(DK/ε)` for the entries.
Bounding the bit length of the accuracy by the same polynomial is
derived here; it is what keeps an admissible instance's encoding of length polynomial in the
dimension, the norm bound and the reciprocal accuracy. -/
def Admissible (prec : Polynomial ℕ) (I : Instance) : Prop :=
  0 < I.dim ∧ 0 < I.accuracy ∧ I.entries.length = I.dim * I.dim ∧
    I.matrix.IsHermitian ∧ ‖I.matrix‖ ≤ (I.bound : ℝ) ∧
    ratBitLength I.accuracy ≤ prec.eval I.depthParam ∧
    ∀ q ∈ I.entries, ratBitLength q.1 ≤ prec.eval I.depthParam ∧
      ratBitLength q.2 ≤ prec.eval I.depthParam

/-- **Matrix exponentials and spectral decompositions in polynomial depth.** Fix a polynomial
`prec` bounding the bit lengths of the accuracy and of the entries. For admissible instances
(`D > 0`, rational `ε > 0`, the full Hermitian input matrix, rational entries and accuracy of at
most `prec(log D + log K + log ⌈1/ε⌉)` bits, and operator norm at most `K`), log-space uniform
families of Boolean circuits that have fan-in at most two at admissible input lengths, of depth
polynomial in `log D + log K + log ⌈1/ε⌉` and of size polynomial in `D + K + ⌈1/ε⌉`, output

* a matrix `E` with `‖E - exp H‖ ≤ ε`, and
* a pair of matrices `U`, `Λ` with `U` unitary, `Λ` diagonal with real diagonal entries, and
  `‖H - U Λ Uᴴ‖ ≤ ε`.

The decomposition's output list gives the two matrices one after the other: its first `D ^ 2`
pairs are the entries of `U`, row by row, and its last `D ^ 2` those of `Λ`. The norm throughout
is the operator norm induced by the Euclidean norm (`Matrix.Norms.L2Operator`), and `exp` is
`NormedSpace.exp` for that norm. A circuit's output is the values of its designated last gates
(`circuitOutput`). The depth and size polynomials may depend on `prec`, which is what
quantifying over it outside the two assertions says. All logarithms here are `Nat.log 2`: the floor
for positive inputs, and `0` at `0`.

Since the depth bound is a polynomial in `log D + log K + log ⌈1/ε⌉`, a dimension `D = 2 ^ p(n)`
with `K` and `1/ε` at most `2 ^ p(n)` gives depth polynomial in `n`.

The decomposition asks for a `U` that is exactly unitary with Gaussian-rational entries, which
is more than the orthogonalisation the source's sketch describes, since that needs square
roots.

Source: R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM 58(6)
(2011), arXiv:0907.4737v2, Section 2.4, the problems "Matrix exponentials" and "Spectral
decompositions" and the paragraphs around them, p. 7 for NC and the composition rule and p. 8
for the two problems. The source states the problems over matrices with rational entries given
as pairs of integers in binary, says that both are in NC, and notes that the error parameter
needs as few as `O(log(1/η))` bits; it gives for the exponential the truncation of
`exp(M) = 1 + M + M²/2 + ⋯` after a number of terms linear in `k + log(1/η)`, and for the
decomposition the composition of characteristic polynomials, null spaces, orthogonalisation and
root approximation in NC. Its statement of the decomposition problem prints `‖M - U Λ U*‖ < η`
for an input named `H`; the matrix meant is the input, as here. Its problems ask for strict
inequalities, `‖exp(M) - X‖ < η` and `‖M - U Λ U*‖ < η`, where the page and this statement ask
for `≤ ε`; halving the accuracy carries either form into the other. The bounds above in the
dimension, the norm bound and the accuracy are the page's reading of "in NC" for these
problems; the source proves no bound in this form. -/
theorem_wanted matrixExponential_and_spectralDecomposition_in_polynomial_depth
    (prec : Polynomial ℕ) :
    ComputesMatrixFunction (Admissible prec)
        (fun I out =>
          ‖matrixOfEntries I.dim out - NormedSpace.exp I.matrix‖ ≤ (I.accuracy : ℝ)) ∧
      ComputesMatrixFunction (Admissible prec)
        (fun I out =>
          out.length = 2 * (I.dim * I.dim) ∧
            (matrixOfEntries I.dim (out.take (I.dim * I.dim)) ∈
                Matrix.unitaryGroup (Fin I.dim) ℂ ∧
              (∀ i j, i ≠ j → matrixOfEntries I.dim (out.drop (I.dim * I.dim)) i j = 0) ∧
              (∀ i, (matrixOfEntries I.dim (out.drop (I.dim * I.dim)) i i).im = 0) ∧
              ‖I.matrix - matrixOfEntries I.dim (out.take (I.dim * I.dim)) *
                  matrixOfEntries I.dim (out.drop (I.dim * I.dim)) *
                  (matrixOfEntries I.dim (out.take (I.dim * I.dim))).conjTranspose‖ ≤
                (I.accuracy : ℝ)))

end WantedExt.TheoryOfComputation.MatrixExponentialsInPolynomialDepthWanted
