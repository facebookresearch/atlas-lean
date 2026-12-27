/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.CobhamAlgebra
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# Cobham's theorem (wanted)

A total function `f : ℕ^k → ℕ` with `k ≥ 1` is computable in deterministic time polynomial in the
binary lengths of its arguments exactly when it belongs to Cobham's class.
-/

@[expose] public section

namespace MathlibExt.Computability.CobhamWanted

open MathlibExt.Computability.Cobham MetaMathlibExt.ComplexityTheory

/-- **Cobham's theorem.** For `k ≥ 1`, a function `f : ℕ^k → ℕ` is polynomial-time computable,
with arguments and value written in binary (the canonical bitstring encodings of `Fin k → ℕ`, a
list of binary numerals, and of `ℕ`), if and only if `f` belongs to Cobham's class `CobhamClass k`.

Source: [S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the polytime
functions* (§3, the paragraph before Definition 3.1 and Definition 3.1, pp. 4–5)]
[bellantoni1992new]. -/
public theorem_wanted isPolyTime_iff_cobhamClass (k : ℕ) (hk : 1 ≤ k) (f : (Fin k → ℕ) → ℕ) :
    IsPolyTime f ↔ CobhamClass k f

end MathlibExt.Computability.CobhamWanted
