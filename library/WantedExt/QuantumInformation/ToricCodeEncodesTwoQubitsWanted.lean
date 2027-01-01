/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.QuantumInformation.ToricCodeChecks
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace Cslib.CodingTheory

open ToricCode

/-- **The toric code encodes two qubits.** For `L ≥ 2`, a product of selected vertex
checks followed by selected face checks is the identity exactly when each selection is
empty or contains every check of its kind. Omitting any vertex and any face leaves
`2 * L ^ 2 - 2` generators of the same subgroup, with binary Pauli labels linearly
independent over `ZMod 2`. The complex dimension of `toricCode L hL` is
`2 ^ (2 * L ^ 2 - (2 * L ^ 2 - 2)) = 4`, so it encodes two qubits.

Vertices and faces are indexed by `ZMod L × ZMod L`; products use `Finset.toList`
order. The `NeZero L` instance records `L ≠ 0`, already implied by `L ≥ 2`.

Sources: A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*,
Annals of Physics 303 (2003), 2–30, arXiv:quant-ph/9707021, Section 2 of the
published article (Section 1 of the arXiv version); E. Dennis, A. Kitaev,
A. Landahl and J. Preskill, *Topological quantum memory*, Journal of Mathematical
Physics 43 (2002), 4452–4505, arXiv:quant-ph/0110143, Section III.A. -/
public theorem_wanted toricCode_encodes_two_qubits (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    let V := ZMod L × ZMod L
    let checks : V ⊕ V → PauliGroup (2 * L ^ 2) :=
      Sum.elim (fun s ↦ vertexCheck s.1 s.2) (fun p ↦ faceCheck p.1 p.2)
    (∀ S T : Finset V,
      (S.toList.map (fun s ↦ vertexCheck s.1 s.2)).prod *
          (T.toList.map (fun p ↦ faceCheck p.1 p.2)).prod = 1 ↔
        (S = ∅ ∨ S = Finset.univ) ∧ (T = ∅ ∨ T = Finset.univ)) ∧
    (∀ v p : V,
      let I := {s : V // s ≠ v} ⊕ {t : V // t ≠ p}
      let retained : I → PauliGroup (2 * L ^ 2) :=
        Sum.elim (fun s ↦ vertexCheck s.val.1 s.val.2)
          (fun t ↦ faceCheck t.val.1 t.val.2)
      Fintype.card {s : V // s ≠ v} = L ^ 2 - 1 ∧
      Fintype.card {t : V // t ≠ p} = L ^ 2 - 1 ∧
      Fintype.card I = 2 * L ^ 2 - 2 ∧
      LinearIndependent (ZMod 2) (fun i ↦ ((retained i).x, (retained i).z)) ∧
      Subgroup.closure (Set.range retained) = Subgroup.closure (Set.range checks)) ∧
    Module.finrank ℂ (toricCode L hL) = 2 ^ (2 * L ^ 2 - (2 * L ^ 2 - 2)) ∧
    (2 : ℕ) ^ (2 * L ^ 2 - (2 * L ^ 2 - 2)) = 4

end Cslib.CodingTheory
