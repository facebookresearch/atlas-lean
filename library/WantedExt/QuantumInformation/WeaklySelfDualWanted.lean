/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace WantedExt.QuantumInformation.WeaklySelfDualWanted

/-- **Weakly self-dual binary code.** Let $n$ be a natural number and let $C$ be a
binary linear code of length $n$, that is, a linear subspace of $\mathbb{F}_2^n$ where
$\mathbb{F}_2$ is the field with two elements. Write $1_n = (1, \ldots, 1)$ for the all-ones
word of length $n$ and $C^\perp$ for the dual code of $C$ with respect to the coordinate dot
product over $\mathbb{F}_2$. Then $C$ is weakly self-dual when
$\langle 1_n\rangle \subseteq C \subseteq C^\perp$, where $\langle 1_n\rangle$ denotes the
linear span of the all-ones word.

Source: A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*,
Phys. Rev. A 54 (1996), 1098–1105, arXiv:quant-ph/9512032v2, Section V, equation (28). -/
public def_wanted IsWeaklySelfDual (n : ℕ)
    (C : Cslib.CodingTheory.LinearCode (ZMod 2) (Fin n)) :
    { p : Prop //
      p ↔ Submodule.span (ZMod 2) {(fun _ => 1 : Fin n → ZMod 2)} ≤ C ∧
        C ≤ Cslib.CodingTheory.LinearCode.dual C }

end WantedExt.QuantumInformation.WeaklySelfDualWanted
