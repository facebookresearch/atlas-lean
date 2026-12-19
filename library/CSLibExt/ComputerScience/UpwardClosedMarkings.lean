/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Upward-closed sets of markings

Two upward-closed sets of markings of an ordinary place/transition net are equal
exactly when they have the same minimal markings. Markings are ordered placewise,
and upward closure and minimality are Mathlib's `IsUpperSet` and `Minimal`
predicates. The reverse direction uses that `P → ℕ` is well founded for finite
`P`, so every member lies above a minimal member, and upward closure then lifts
membership from the minimal element.

## Main results

* `Cslib.PlaceTransitionNet.upwardClosed_eq_iff_minimal`: two upward-closed sets
  of markings are equal if and only if they have the same minimal markings.

## References

* J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich,
  version of 18 June 2019, Definition 3.2.13 and the observation following it,
  p. 60, https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf.
-/

@[expose] public section

namespace Cslib.PlaceTransitionNet

/-- **Upward-closed sets of markings are determined by their minimal elements.**

Two upward-closed sets of markings on a finite set of places `P` are equal if and only if they
have the same minimal markings. Upward closure means that membership is preserved when token
counts increase placewise. A minimal marking belongs to the set and has no distinct member of the
set below it placewise; these are Mathlib's `IsUpperSet` and `Minimal` predicates.

Source: J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich,
version of 18 June 2019, Definition 3.2.13 and the observation following it, p. 60,
https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf.
The source states this in the context of an ordinary Petri net with finitely many places and
transitions; the order-theoretic statement depending only on a finite place set `P` is derived
here. -/
public theorem upwardClosed_eq_iff_minimal {P : Type*} [Fintype P]
    (S S' : Set (Marking P)) (hS : IsUpperSet S) (hS' : IsUpperSet S') :
    S = S' ↔ ∀ M : Marking P, Minimal (fun M' => M' ∈ S) M ↔ Minimal (fun M' => M' ∈ S') M := by
  constructor
  · intro h M
    rw [h]
  · intro h
    ext M
    constructor
    · intro hM
      obtain ⟨m, hm_le, hm_min⟩ :=
        exists_minimal_le_of_wellFoundedLT (fun M' => M' ∈ S) M hM
      have hm_mem' : m ∈ S' := ((h m).mp hm_min).1
      exact hS' hm_le hm_mem'
    · intro hM'
      obtain ⟨m, hm_le, hm_min⟩ :=
        exists_minimal_le_of_wellFoundedLT (fun M' => M' ∈ S') M hM'
      have hm_mem : m ∈ S := ((h m).mpr hm_min).1
      exact hS hm_le hm_mem

end Cslib.PlaceTransitionNet
