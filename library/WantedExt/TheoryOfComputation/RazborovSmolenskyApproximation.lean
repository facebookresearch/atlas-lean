/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

/-!
# Polynomial approximation of circuits with prime modulus gates

The error bound is written without division, so it also applies when the precision parameter
exceeds the number of input bits.
-/

namespace Cslib.Complexity.Classes

/-- **Razborov–Smolensky polynomial approximation of $\mathsf{AC}^0[p]$.** Let $p$ be prime
and $C$ a circuit on $n$ bits whose gates read only earlier gates. Its $s$ gates may be inputs,
constants, unary negations or unbounded fan-in AND, OR and modulus-$p$ gates. The latter test
whether the number of true arguments, with multiplicity, is divisible by $p$. The depth $d$ is
the maximum gate depth, counting inputs and constants at depth zero. The last gate gives the
output; an empty circuit has depth zero and outputs false.

The approximation claim is that for every integer $\ell \ge 1$ there is a polynomial over
$\mathbb F_p$ in $n$ variables of total degree at most $((p-1)\ell)^d$ that agrees with $C$
outside a set $E$ of Boolean inputs with $2^\ell |E| \le s 2^n$. Both inputs and output use
$0$ for false and $1$ for true. For $\ell = 2 + \lceil \log_2 s \rceil$ (taking the ceiling
term as zero for $s=0$), at most one quarter of the inputs lie in $E$.

Source: ATLAS roadmap, *Razborov–Smolensky polynomial approximation of AC0[p]*, opening
paragraph. It credits [R. Smolensky, *Algebraic methods in the theory of lower bounds for
Boolean circuit complexity* (STOC 1987, pp. 77–82)][smolensky1987algebraic] (not read; unverified)
and [R. Williams, *CS294 lecture notes: AC0 with parity gates and the polynomial method*
(2018, ac0-parity2.txt)][williams2018ac0parity] (not read; unverified). -/
public theorem_wanted exists_mvPolynomial_approx_of_modOnly {n p : ℕ} (hp : p.Prime)
    (C : List (ACGate n)) (hC : WellFormedCircuit C) (hm : ModOnly p C) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ (P : MvPolynomial (Fin n) (ZMod p)) (E : Finset (Fin n → Bool)),
      P.totalDegree ≤ ((p - 1) * ℓ) ^ circuitDepth C ∧
      2 ^ ℓ * E.card ≤ C.length * 2 ^ n ∧
      (ℓ = 2 + Nat.clog 2 C.length → 4 * E.card ≤ 2 ^ n) ∧
      ∀ x ∉ E, MvPolynomial.eval (fun i => if x i then 1 else 0) P =
        if (circuitEval C x).getLast? = some true then 1 else 0

end Cslib.Complexity.Classes
