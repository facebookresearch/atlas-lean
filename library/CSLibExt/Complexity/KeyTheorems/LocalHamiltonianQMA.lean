/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Local Hamiltonian problem is QMA-complete

Source:
A. Y. Kitaev, "Quantum NP", talk at AQIP 1999; A. Y. Kitaev, A. H. Shen, and M. N.
Vyalyi, Classical and Quantum Computation, American Mathematical Society, 2002, Section
14.4; J. Kempe, A. Y. Kitaev, and O. Regev, "The complexity of the local Hamiltonian
problem", SIAM Journal on Computing 35 (2006), 1070-1097 (the 2-local reduction,
reducing Kitaev's 5-local result to 3-local and then to 2-local); A. D. Bookatz,
"QMA-complete problems", arXiv:1212.6312 (2012), Section 2 (survey of the
QMA-completeness of the local Hamiltonian problem); S. Arora and B. Barak, Computational
Complexity: A Modern Approach, 2009, Chapter 10, for the QMA-completeness of 2-local
Hamiltonian.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.QMA.Definitions
public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Membership
public import CSLibExt.Computability.Complexity.QMA.Hardness.PolyTimeGlue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.LocalHamiltonianQMA

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open scoped ComplexOrder

/-!
# The Local Hamiltonian problem is QMA-complete

`QMA` is the quantum analogue of `NP`, stated here as a class of *promise problems*:
there is a uniform family of polynomial-size quantum verifier circuits (2-local unitary
gates with rational entries, generated in polynomial time) such that, on a yes-instance,
some poly-size quantum witness state makes the verifier accept with probability `≥ 2/3`,
while on a no-instance every witness makes it accept with probability `≤ 1/3`. States are
vectors `Fin (2 ^ N) → ℂ` indexed by computational basis states; bit `k` of index `i`
is `(i / 2 ^ k) % 2`; a gate applies its `4 × 4` unitary to the two addressed qubits.

The quantum-circuit API (`RatEnc`, `toRat`, `toComplex`, `qBit`, `qIdx2`,
`matrixOfEntries`, `setBits`, `QGate`, `QGateWellFormed`, `applyGate`,
`applyCircuit`, `qNumOf`, `basisState`, `tensorProd`, `zeroState`, `sqNorm`,
`acceptProb`) is the canonical one in `CSLibExt/Computability/Complexity/Classes.lean`,
shared with `BQP`. The QMA and local-Hamiltonian definitions the statement below uses
(`initState`, `QMAPromise`, `PromiseReduces`, `LocalTerm`,
`embedTerm`, `hamiltonian`, `groundEnergy`, `localTermValid`, `LocalHamYes`,
`LocalHamNo`) are in `CSLibExt/Computability/Complexity/QMA/Definitions.lean`,
where proved developments can import them.

The Local Hamiltonian problem: given `n` qubits, a list of 2-local terms (Hermitian
`4 × 4` matrices with rational entries, acting on pairs of qubits) and thresholds `a < b`,
is the ground energy of the sum at most `a`? It is `QMA`-complete as a promise problem:
the promise is that the ground energy is `≤ a` or `≥ b` with `b - a` inverse-polynomial
in the number of terms (both thresholds carried in the encoding); it is in `QMA` (the
verifier checks a witness's energy), and every `QMA` promise problem reduces to it
(Kitaev's circuit-to-Hamiltonian construction). An exact threshold comparison with the
second threshold discarded would not be the QMA promise problem, so the promise gap is
part of the yes/no instance sets. Instance validation is more than Hermiticity: every
term must have exactly 16 entries with nonzero denominators, be positive semidefinite
(so `0 ≤ H_i`, with Hermiticity implied), and have Frobenius norm at most `1` (hence
operator norm at most `1`); without a norm bound, exponentially large coefficients would
make the absolute inverse-polynomial gap exponentially small after normalization, and
the usual QMA verifier would not establish the promise pair.

The proof combines the two halves proved in
`CSLibExt/Computability/Complexity/QMA/LocalHamiltonianInQMA/Membership.lean` (a verifier
that measures a uniformly random Pauli term of the instance under index-register control,
amplified by parallel repetition) and `CSLibExt/Computability/Complexity/QMA/Hardness/`
(Kitaev's circuit-to-Hamiltonian construction, followed by perturbative gadgets that reduce
the locality from five to two).
-/

/-- **The 2-local Hamiltonian problem is QMA-complete.** The 2-local Hamiltonian promise
problem, given by its yes-instances and no-instances, is in QMA, and every promise problem in QMA
whose sets of yes-instances and no-instances are disjoint sets of bitstrings has a polynomial-time
reduction to it.

Here an instance encodes a number $n$ of qubits, a list of $m$ valid 2-local terms on $n$ qubits
and encoded rationals $a$ and $b$ with $b - a \ge 1/(m + 1)$; it is a yes-instance when the
Hamiltonian of the terms on $n$ qubits is Hermitian with ground energy at most $a$, and a
no-instance when it is Hermitian with ground energy at least $b$.

Source: A. Y. Kitaev, "Quantum
NP", talk at AQIP 1999; A. Y. Kitaev, A. H. Shen, and M. N. Vyalyi, Classical and Quantum
Computation, American Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev,
and O. Regev, "The complexity of the local Hamiltonian problem", SIAM Journal on
Computing 35 (2006), 1070-1097 (the 2-local reduction); A. D. Bookatz,
"QMA-complete problems", arXiv:1212.6312 (2012), Section 2 (survey of the
QMA-completeness of the local Hamiltonian problem); S. Arora and B. Barak, Computational
Complexity: A Modern Approach, 2009, Chapter 10, for the QMA-completeness of 2-local
Hamiltonian. -/
public theorem local_hamiltonian_qma_complete :
    QMAPromise LocalHamYes LocalHamNo ∧
    ∀ Yes No : Set (List Bool), Disjoint Yes No → QMAPromise Yes No →
      PromiseReduces Yes No LocalHamYes LocalHamNo :=
  ⟨LocalHamiltonian.localHam_qmaPromise,
    fun _ _ _ h => Hardness.localHam_promiseReduces h⟩

end MetaMathlibExt.Complexity.KeyTheorems.LocalHamiltonianQMA
