/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.RingTheory.Ideal.Maps
import MathlibExt.RingTheory.CommonIdeal

variable {R T : Type*} [CommRing R] [CommRing T]

-- The idempotent (1, 0) can be a zero divisor, and W may extend outside the subring.
example (S : Subring (R × T)) (hS : ∀ r : R, (r, (0 : T)) ∈ S)
    (W : Submonoid (R × T)) (hW : (1, 0) ∈ W) :
    Nonempty (Localization (W.comap S.subtype) ≃+* Localization W) := by
  have hI : (RingHom.ker (RingHom.snd R T) : Set (R × T)) ⊆ Set.range S.subtype := by
    rintro ⟨r, t⟩ ht
    have ht0 : t = 0 := RingHom.mem_ker.mp ht
    exact ⟨⟨(r, t), ht0.symm ▸ hS r⟩, rfl⟩
  obtain ⟨e, _⟩ := CommonIdeal.equiv S.subtype S.subtype_injective _ hI W
    ⟨(1, 0), hW, RingHom.mem_ker.mpr rfl⟩
  exact ⟨e⟩

example (i : R →+* T) (hi : Function.Injective i) (W : Submonoid T) (hW : 0 ∈ W) :
    ∃ e : Localization (W.comap i) ≃+* Localization W, ∀ r : R,
      e (Localization.mk r 1) = Localization.mk (i r) 1 := by
  obtain ⟨e, he⟩ := CommonIdeal.equiv i hi ⊥
    (fun x hx => ⟨0, (map_zero i).trans (Ideal.mem_bot.mp hx).symm⟩) W ⟨0, hW, Ideal.zero_mem _⟩
  refine ⟨e, fun r => (he r 1).trans ?_⟩
  exact congrArg (Localization.mk (i r)) (Subtype.ext (map_one i))
