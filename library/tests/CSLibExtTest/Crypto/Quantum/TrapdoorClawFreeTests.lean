/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Quantum.TrapdoorClawFree

/-!
# Tests for trapdoor claw-free function families

The realization sends each variant to its requirement. A family whose domain is empty meets none
of the three requirements, since each of them asks for a nonempty domain at every security
parameter.
-/

namespace Cslib.TrapdoorClawFreeWanted.Tests

open Cslib.TrapdoorClawFreeWanted

-- The realization sends each variant to its requirement.
example : trapdoorClawFreeFamily.1 .exact = Family.Exact := rfl
example : trapdoorClawFreeFamily.1 .adaptiveExact = Family.AdaptiveExact := rfl
example : trapdoorClawFreeFamily.1 .noisy = Family.Noisy := rfl

-- A family with an empty domain and codomain at every security parameter.
private noncomputable def emptyFamily : Family where
  keys := fun _ => PMF.pure ([], [])
  domain := fun _ => ∅
  codomain := fun _ => ∅
  width := fun _ => 0
  eval := fun _ => []
  invert := fun _ => []
  density := fun _ _ _ _ => PMF.pure []
  approximation := fun _ _ _ _ => PMF.pure []
  matching := fun _ _ => ∅
  injection := fun _ => []
  decodeInjection := fun _ => []
  good := fun _ _ _ _ => ∅

-- Its domain is empty, so it fails the requirements shared by all three variants.
private theorem not_common_emptyFamily : ¬ emptyFamily.Common := fun h =>
  Finset.not_nonempty_empty (h.2.2.1 1).1

-- So it meets none of the three requirements.
example (v : Variant) : ¬ trapdoorClawFreeFamily.1 v emptyFamily := by
  intro h
  have h' := (trapdoorClawFreeFamily.2 v emptyFamily).1 h
  cases v with
  | exact => exact not_common_emptyFamily h'.1
  | adaptiveExact => exact not_common_emptyFamily h'.1.1
  | noisy => exact not_common_emptyFamily h'.1

end Cslib.TrapdoorClawFreeWanted.Tests
