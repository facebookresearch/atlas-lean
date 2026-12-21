/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteInformationContinuity

open InformationTheory Filter
open scoped Topology

-- Positive reference masses do not require positive masses in the limiting joint law.
example {T : Type*} {l : Filter T} (p : T → PMF (Bool × Bool)) (q r : PMF (Bool × Bool))
    (hr : ∀ x, r x ≠ 0) (h : ∀ x, Tendsto (fun t => (p t x).toReal) l (𝓝 (q x).toReal)) :
    Tendsto (fun t => finiteMutualInformation (p t)) l (𝓝 (finiteMutualInformation q)) :=
  (finite_information_continuity p q r hr h).2.2
