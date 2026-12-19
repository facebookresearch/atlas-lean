/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CosetNoiseDecompression

/-! # A decoder whose error really depends on the transmitted message -/

namespace Cslib.CodingTheory.CosetNoiseTests

open CosetNoise Finset
open scoped ENNReal

private abbrev F := ZMod 2
private abbrev M := Fin 1 → F
private abbrev V := Fin 2 → F

-- E(m)=(m,0), H(v)=v₁, and y(s)=(0,s). Decode correctly on the code but guess zero on
-- the entire other coset. Translating by a codeword does not translate that guess.
private def E : M →ₗ[F] V := (LinearMap.single F (fun _ : Fin 2 ↦ F) 0).comp (LinearMap.proj 0)
private def H : V →ₗ[F] M := LinearMap.pi fun _ ↦ LinearMap.proj 1
private def rep (s : M) : V := ![0, s 0]
private def D (v : V) : M := fun _ ↦ if v 1 = 0 then v 0 else 0
private def z : V := ![1, 1]

private lemma inj : Function.Injective E := by
  intro x y h
  funext i; fin_cases i
  simpa [E, LinearMap.single_apply] using congrFun h 0

private lemma ker_eq : H.ker = E.range := by
  ext v
  change (H v = 0) ↔ ∃ m, E m = v
  exact (show ∀ w : V, H w = 0 ↔ ∃ m, E m = w by decide +kernel) v

private lemma hr : ∀ w : V, H (rep (H w)) = H w := by decide +kernel

-- On noise 11, channel decoding succeeds for the zero message but not the one message.
-- Decompression has the opposite outcomes at the individual seeds: only seed one succeeds.
example : D (E 0 + z) = 0 ∧ D (E 1 + z) ≠ 1 ∧
    ditherEstimate E D rep (H z) 0 ≠ z ∧ ditherEstimate E D rep (H z) 1 = z := by decide +kernel

example : (PMF.uniformFintype M).map (ditherEstimate E D rep (H z)) z = 1 / 2 := by
  rw [fixed_noise_success E inj H ker_eq rep hr, PMF.toOuterMeasure_uniformFintype_apply,
    Fintype.card_subtype]
  change (↑(#{m : M | D (E m + z) = m}) : ℝ≥0∞) / Fintype.card M = _
  rw [show #{m : M | D (E m + z) = m} = 1 by decide, show Fintype.card M = 2 by decide]
  norm_num

-- Redundancy is one bit in this example, and zero for the full-rate identity encoder.
example : ∃ (K : V →ₗ[F] M) (y : M →ₗ[F] V), K.ker = E.range ∧ Function.RightInverse y K :=
  (exists_exact_syndrome E inj).2

example : ∃ (K : V →ₗ[F] (Fin 0 → F)) (y : (Fin 0 → F) →ₗ[F] V),
    K.ker = (LinearMap.id : V →ₗ[F] V).range ∧ Function.RightInverse y K :=
  (exists_exact_syndrome (LinearMap.id : V →ₗ[F] V) Function.injective_id).2

end Cslib.CodingTheory.CosetNoiseTests
