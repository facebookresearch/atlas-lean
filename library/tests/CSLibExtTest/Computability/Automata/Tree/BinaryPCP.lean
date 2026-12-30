/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.BinaryPCP

/-! # Boundary cases for binary PCP tree certificates -/

namespace Cslib.Automata.BinaryPCP

open Internal

example (P : List (Decidability.Post.Domino Bool)) : ¬ IsCertificate P (node zero zero zero) :=
  fun h ↦ h.2.1 rfl

example (t : Tree) : ¬ IsCertificate [] t := by
  rintro ⟨chain, nonbase, _⟩
  cases chain with
  | base => exact nonbase rfl
  | step i _ => exact Fin.elim0 i

-- Two empty words leave the outer children unchanged but add a node in the middle.
example : IsCertificate [([], [])] (extend ([], []) zero zero zero) := by
  refine ⟨Chain.step ⟨0, by decide⟩ .base, ?_, zero, rfl, rfl⟩
  intro eq
  have h := congrArg (fun t ↦ lookup t [1, 0]) eq
  change some zero = none at h
  contradiction

-- One empty side: both step tests hold, but the root test fails.
example : ¬ IsCertificate [([], [true])] (extend ([], [true]) zero zero zero) := by
  rintro ⟨_, _, t, hx, hz⟩
  have h := congrArg (fun t ↦ lookup t [0]) (Option.some.inj (hx.trans hz.symm))
  change none = some zero at h
  contradiction

example (t : Tree) : lookup (node t t t) [3] = none := rfl

end Cslib.Automata.BinaryPCP
