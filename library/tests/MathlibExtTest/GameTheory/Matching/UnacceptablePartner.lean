/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Data.Fintype.Option

/-! One possible pair, but the program prefers the vacancy. A feasible nonblocking matching
can violate individual rationality; leaving both sides unmatched resolves the problem. -/
@[expose] public section

namespace MatchingMarketsOutside
open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)
abbrev accept := rankOrder (fun x : Option (Fin 1) => x.elim 1 (fun _ => 0)) (by decide)
abbrev reject := rankOrder (fun x : Option (Fin 1) => x.elim 0 (fun _ => 1)) (by decide)
abbrev matched : Fin 1 ≃. Fin 1 := (Equiv.refl _).toPEquiv
abbrev vacant : Fin 1 ≃. Fin 1 := ⟨fun _ => none,fun _ => none,by decide⟩
abbrev sp : MPrefsSingle (Fin 1) (Fin 1) := fun _ => accept
abbrev cp : WPrefsSingle (Fin 1) (Fin 1) := fun _ => reject

theorem empty_stable : IsStableSingle sp cp vacant := by unfold IsStableSingle; decide

theorem feasible_without_blocks_not_ir :
    (∀ a h, ¬ ((sp a).lt (some h) (matched a) ∧ (cp h).lt (some a) (matched.symm h))) ∧
    ¬ IsStableSingle sp cp matched :=
  ⟨by decide,fun h => (h.2.1 0) (by decide)⟩

#print axioms empty_stable
#print axioms feasible_without_blocks_not_ir
end MatchingMarketsOutside
