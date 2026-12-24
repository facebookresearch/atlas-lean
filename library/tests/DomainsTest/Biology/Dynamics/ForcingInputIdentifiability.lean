/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ForcingInputIdentifiability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Tests for `Domains.Biology.Dynamics.ForcingInputIdentifiability`.

* An injective coefficient map makes every coordinate globally identifiable, and so, through
  `LocallyIdentifiableValue.of_globally`, locally identifiable.
* A constant coefficient map with a non-constant value identifies nothing.
* The constant map on `ℤ` with `v θ = θ` separates the two local notions: it satisfies the
  source's Definition 2 in the discrete setting, since the only parameter within distance one of
  `θ` sharing its coefficients is `θ` itself, yet its single fibre carries every integer, so
  `LocallyIdentifiableValue` fails. That is why the module's docstring calls the finite-fibre
  form the stronger one.
* `Refines` relates maps with different codomains, and an injective map refines every map.
* The almost-everywhere forms follow from the plain ones and transport along refinement.
-/

namespace Domains.Biology.Dynamics.ForcingInputIdentifiability

open MeasureTheory

section Tests

/-- An injective coefficient map identifies every coordinate globally. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} (hc : Function.Injective c) (k : ι) :
    GloballyIdentifiableValue c v k :=
  fun _ _ h => by rw [hc h]

/-- Hence it identifies every coordinate locally too. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} (hc : Function.Injective c) (k : ι) :
    LocallyIdentifiableValue c v k :=
  LocallyIdentifiableValue.of_globally fun _ _ h => by rw [hc h]

/-- A constant coefficient map on `ℤ` whose value is the parameter identifies nothing globally. -/
example : ¬ GloballyIdentifiableValue (fun _ : ℤ => (0 : ℕ)) (fun (θ : ℤ) (_ : Unit) => θ) () := by
  intro h
  exact absurd (h 0 1 rfl) (by decide)

/-- The same map is not locally identifiable in the finite-fibre sense: its one fibre carries
every integer. -/
example : ¬ LocallyIdentifiableValue (fun _ : ℤ => (0 : ℕ)) (fun (θ : ℤ) (_ : Unit) => θ) () := by
  intro h
  have : (Set.univ : Set ℤ).Finite := by
    refine Set.Finite.subset (h 0) ?_
    intro w _
    exact ⟨w, rfl, rfl⟩
  exact absurd this Set.infinite_univ

/-- The other side of the same probe: that map *does* satisfy the source's Definition 2 read in
the discrete setting, since a parameter sharing its coefficients and lying within distance one of
`θ` equals `θ`. So the finite-fibre form is strictly stronger. -/
example (θ θ' : ℤ) (_ : (fun _ : ℤ => (0 : ℕ)) θ = (fun _ : ℤ => (0 : ℕ)) θ')
    (hnear : θ' ∈ Set.Ioo (θ - 1) (θ + 1)) : θ' = θ := by
  obtain ⟨h₁, h₂⟩ := hnear
  omega

/-- Refinement relates maps with different codomains: an injective map refines every map. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : GloballyIdentifiableValue c v k) : GloballyIdentifiableValue (id : Θ → Θ) v k :=
  hid.of_refines (refines_of_injective Function.injective_id c)

/-- Transport of the finite-fibre form along that same refinement. -/
example {Θ C V ι : Type*} {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : LocallyIdentifiableValue c v k) : LocallyIdentifiableValue (id : Θ → Θ) v k :=
  hid.of_refines (refines_of_injective Function.injective_id c)

/-- The almost-everywhere global form follows from the plain one, for any measure. -/
example {Θ C V ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {c : Θ → C} {v : Θ → ι → V} {k : ι}
    (hid : GloballyIdentifiableValue c v k) : GloballyIdentifiableValueAE μ c v k :=
  .of_globally hid

/-- And it transports along refinement, across codomains. -/
example {Θ C C' V ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {c : Θ → C} {c' : Θ → C'}
    {v : Θ → ι → V} {k : ι} (h : Refines c' c) (hid : GloballyIdentifiableValueAE μ c v k) :
    GloballyIdentifiableValueAE μ c' v k :=
  hid.of_refines h

/-- The almost-everywhere finite-fibre form transports too. -/
example {Θ C C' V ι : Type*} [MeasurableSpace Θ] {μ : Measure Θ} {c : Θ → C} {c' : Θ → C'}
    {v : Θ → ι → V} {k : ι} (h : Refines c' c) (hid : LocallyIdentifiableValueAE μ c v k) :
    LocallyIdentifiableValueAE μ c' v k :=
  hid.of_refines h

/-- The almost-everywhere form is not vacuous, and the measure decides it. With `c θ = |θ|` on
`ℤ` and the parameter as the value, identifiability holds almost everywhere for the Dirac
measure at `0`, whose one parameter is pinned down, and fails for the Dirac measure at `1`,
which shares its coefficients with `-1`. -/
example : GloballyIdentifiableValueAE (Measure.dirac (0 : ℤ)) (fun θ : ℤ => θ.natAbs)
    (fun (θ : ℤ) (_ : Unit) => θ) () := by
  rw [GloballyIdentifiableValueAE, ae_dirac_iff (by trivial)]
  intro θ' h
  simpa using (Int.natAbs_eq_zero.mp h.symm).symm

example : ¬ GloballyIdentifiableValueAE (Measure.dirac (1 : ℤ)) (fun θ : ℤ => θ.natAbs)
    (fun (θ : ℤ) (_ : Unit) => θ) () := by
  intro h
  rw [GloballyIdentifiableValueAE, ae_dirac_iff (by trivial)] at h
  exact absurd (h (-1) (by decide)) (by decide)

end Tests

end Domains.Biology.Dynamics.ForcingInputIdentifiability
