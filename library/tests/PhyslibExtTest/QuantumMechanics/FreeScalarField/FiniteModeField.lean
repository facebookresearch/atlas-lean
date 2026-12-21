/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FreeScalarField.FiniteModeField

/-!
# Checks for the finite-mode scalar field

On the vacuum, the annihilation maps vanish, so the regulated field creates the superposition
`∑_k conj(u_k(t,x)) |e_k⟩` of one-particle kets and its momentum creates
`i ∑_k ω_k conj(u_k(t,x)) |e_k⟩`. The momentum is the time derivative of the field on every ket.
-/

public section

open scoped ComplexConjugate
open WantedExt.Physics PhyslibExt.QuantumMechanics.FreeScalarField

namespace PhyslibExtTest.QuantumMechanics.FreeScalarField.FiniteModeField

variable (L m : ℝ) (hL : 0 < L) (hm : 0 < m) (J : Finset (Fin 3 → ℤ)) (hJ : J.Nonempty)
  (hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J)

-- On the vacuum, the creation map gives the one-particle ket and the annihilation map vanishes.
example (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] (k : ι) :
    (ladderMaps ι).1 k (Finsupp.single 0 1) = Finsupp.single (Pi.single k 1) 1 ∧
      (ladderMaps ι).2 k (Finsupp.single 0 1) = 0 := by
  refine ⟨?_, (ladderMaps_spec ι).2.2 k 0 rfl⟩
  rw [(ladderMaps_spec ι).1 k 0]
  simp

-- The field on the vacuum is the superposition `∑_k conj(u_k(t,x)) |e_k⟩`.
example (t : ℝ) (x : Fin 3 → AddCircle L) :
    letI : Fintype (retainedMomenta L J) := (J.finite_toSet.image (boxMomentum L)).fintype
    letI : DecidableEq (retainedMomenta L J) := Classical.decEq _
    (finiteModeScalarField L m hL hm J hJ hneg).1 t x (Finsupp.single 0 1) =
      ∑ k, conj ((periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.2.1 k t x) •
        Finsupp.single (Pi.single k 1) 1 := by
  let : Fintype (retainedMomenta L J) := (J.finite_toSet.image (boxMomentum L)).fintype
  let : DecidableEq (retainedMomenta L J) := Classical.decEq _
  have : Nonempty (retainedMomenta L J) :=
    ⟨⟨boxMomentum L hJ.choose, Set.mem_image_of_mem _ hJ.choose_spec⟩⟩
  simp only [finiteModeScalarField, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(ladderMaps_spec (retainedMomenta L J)).2.2 k 0 rfl,
    (ladderMaps_spec (retainedMomenta L J)).1 k 0]
  simp

-- The momentum on the vacuum is `i ∑_k ω_k conj(u_k(t,x)) |e_k⟩`.
example (t : ℝ) (x : Fin 3 → AddCircle L) :
    letI : Fintype (retainedMomenta L J) := (J.finite_toSet.image (boxMomentum L)).fintype
    letI : DecidableEq (retainedMomenta L J) := Classical.decEq _
    (finiteModeScalarField L m hL hm J hJ hneg).2 t x (Finsupp.single 0 1) =
      ∑ k, (Complex.I * ((periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.1 k : ℂ) *
        conj ((periodicBox_massiveScalarModes L m hL hm J hJ hneg).2.2.1 k t x)) •
          Finsupp.single (Pi.single k 1) 1 := by
  let : Fintype (retainedMomenta L J) := (J.finite_toSet.image (boxMomentum L)).fintype
  let : DecidableEq (retainedMomenta L J) := Classical.decEq _
  have : Nonempty (retainedMomenta L J) :=
    ⟨⟨boxMomentum L hJ.choose, Set.mem_image_of_mem _ hJ.choose_spec⟩⟩
  simp only [finiteModeScalarField, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(ladderMaps_spec (retainedMomenta L J)).2.2 k 0 rfl,
    (ladderMaps_spec (retainedMomenta L J)).1 k 0]
  simp only [smul_zero, zero_sub, smul_neg, smul_smul, zero_add, CharP.cast_eq_zero,
    Real.sqrt_one, Complex.ofReal_one, one_smul]
  rw [← neg_smul]
  congr 1
  ring

-- The momentum is the time derivative of the field on the vacuum, coefficientwise.
example (t : ℝ) (x : Fin 3 → AddCircle L) (n : retainedMomenta L J → ℕ) :
    HasDerivAt (fun s => (finiteModeScalarField L m hL hm J hJ hneg).1 s x (Finsupp.single 0 1) n)
      ((finiteModeScalarField L m hL hm J hJ hneg).2 t x (Finsupp.single 0 1) n) t :=
  hasDerivAt_finiteModeScalarField L m hL hm J hJ hneg x _ n t

end PhyslibExtTest.QuantumMechanics.FreeScalarField.FiniteModeField
