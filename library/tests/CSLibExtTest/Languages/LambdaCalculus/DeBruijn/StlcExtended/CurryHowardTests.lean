/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.CurryHoward

/-!
# Tests for parcel substitution and the product–arrow fragment
-/

namespace Cslib.Languages.LambdaCalculus.StlcExtended.CurryHowardTests

open Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward

universe u

variable {Base : Type u} {Γ : List (Ty Base)} {A : Ty Base}

-- Substitution across a second discharge of the same formula must not capture the argument.
example (h : Simple A) :
    let d : Deduction [A, A] (.arr A A) := .impI h (.hyp (.succ .zero))
    let a : Deduction [A] A := .hyp .zero
    let r : Deduction [A] (.arr A A) := .impI h (.hyp (.succ .zero))
    Detour (.impE (.impI h d) a) r ∧ Contract (.app (.lam d.term) a.term) r.term ∧
      0 ∈ r.uses ∧ 0 ∈ free r.term := by
  exact ⟨Detour.imp h _ _, Contract.beta _ _, rfl, rfl⟩

-- A projection can discard a term whose binder domain is outside the fragment.
example (a : Tm Γ A) :
    ¬ InFragment (Tm.fst (.pair a (.lam (.var (.zero (A := .bool)))))) := fun h => h.2.1

end Cslib.Languages.LambdaCalculus.StlcExtended.CurryHowardTests
