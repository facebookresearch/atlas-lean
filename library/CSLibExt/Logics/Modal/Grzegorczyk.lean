/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Hilbert

@[expose] public section

/-!
# Grzegorczyk's axiom

`Formula.axiomGrz` and `Axioms.Grz` give the ordinary modal axiom scheme used in the
extension of S4 by Grzegorczyk's axiom. They do not depend on quantified modal logic.
This module defines the scheme; it does not prove that the scheme alone entails S4.

## Reference

* W. A. Wołoszyn, *Grzegorczyk Logic Unlocked*,
  [arXiv:2505.09836v1](https://arxiv.org/abs/2505.09836v1), §1, p. 1 (the displayed axiom Grz).
-/

namespace Cslib.Modal

universe u

variable {Atom : Type u}

/-- Grzegorczyk's axiom `□(□(p → □p) → p) → p`. -/
def Formula.axiomGrz (p : Formula Atom) : Formula Atom :=
  .imp (.box (.imp (.box (.imp p (.box p))) p)) p

/-- The instances of Grzegorczyk's axiom, to be added to the axioms of `S4`. -/
def Axioms.Grz : Set (Formula Atom) := Set.range Formula.axiomGrz

/-- Each instance of Grzegorczyk's axiom belongs to the extra scheme. -/
theorem Axioms.axiomGrz_mem_Grz (p : Formula Atom) : p.axiomGrz ∈ (Grz : Set (Formula Atom)) :=
  ⟨p, rfl⟩

end Cslib.Modal
