/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-! # Normalizing the output length of a one-way function -/

public section

set_option autoImplicit false

namespace Cslib.OneWayFunctionOutputLengthWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- **Normalizing the output length of a one-way function.** A one-way function is a family of
maps $f_n$ from $n$-bit strings to bitstrings, for $n \in \mathbb N$, whose output length is
bounded by a polynomial in $n$, which is uniformly computable in polynomial time, and which every
polynomial-time probabilistic inverter inverts with probability negligible in $n$. A length
function $m : \mathbb N \to \mathbb N$ is polynomial-time computable in the unary sense: the map
sending each bitstring of length $n$ to $m(n)$ is polynomial-time computable.

The sources below state that if a one-way function $f$ exists, then there are a one-way function
$g$ and a polynomial-time computable length function $m$ such that $|g(x)| = m(|x|)$ for every
input $x$, and that there is moreover a one-way function $g'$ that is length preserving,
$|g'(x)| = |x|$ for every input $x$.

Source: O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University
Press, 2008 (not read; unverified).

Source: O. Goldreich, "Foundations of Cryptography, Volume 1: Basic Tools", Cambridge University
Press, 2001 (not read; unverified). -/
public theorem_wanted oneWayFunction_normalize_outputLength
    (hf : ∃ f : (n : ℕ) → (Fin n → Bool) → List Bool, IsOneWayFunction f) :
    (∃ (g : (n : ℕ) → (Fin n → Bool) → List Bool) (m : ℕ → ℕ),
        IsOneWayFunction g ∧ IsPolyTime (fun w : List Bool => m w.length) ∧
          ∀ (n : ℕ) (x : Fin n → Bool), (g n x).length = m n) ∧
      ∃ g' : (n : ℕ) → (Fin n → Bool) → List Bool,
        IsOneWayFunction g' ∧ ∀ (n : ℕ) (x : Fin n → Bool), (g' n x).length = n

end Cslib.OneWayFunctionOutputLengthWanted
