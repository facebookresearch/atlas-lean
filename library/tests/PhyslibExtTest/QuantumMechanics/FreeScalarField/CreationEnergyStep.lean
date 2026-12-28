/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.FreeScalarField.CreationEnergyStep

/-!
# Checks for the creation energy shift in a periodic box

Verifies `WantedExt.Physics.freeScalar_creationEnergyStep` on a single-mode truncation
`J = {0}` (checking nonvanishing and energy shift on the vacuum ket, plus `ω(0) = 2`)
and on a two-mode truncation `J = {e₀, -e₀}` (checking the commutator identity).
-/

public section

open WantedExt.Physics

namespace PhyslibExtTest.QuantumMechanics.FreeScalarField.CreationEnergyStep

-- Symmetric single-mode truncation `J = {0}` with `L = 1`, `m = 2`:
-- creation on the vacuum ket is nonzero and raises the energy from `0` to `ω(0) = 2`.
example :
    let J : Finset (Fin 3 → ℤ) := {0}
    let hJ : J.Nonempty := Finset.singleton_nonempty 0
    let hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J := by simp [J]
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / 1)
    let K := momentum '' (J : Set (Fin 3 → ℤ))
    letI : Fintype K := (J.finite_toSet.image momentum).fintype
    letI : Nonempty K := (hJ.to_set.image momentum).to_subtype
    let ω := (periodicBox_massiveScalarModes 1 2 (by norm_num) (by norm_num) J hJ hneg).2.1
    let ladders := MathlibExt.Physics.occupationKets_ladderMaps K
    let operators := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose
    let creation := operators.1
    let number := operators.2.2
    let H₀ := ∑ k : K, (ω k : ℂ) • number k
    ∀ q : K,
      creation q (Finsupp.single 0 1) ≠ 0 ∧
      H₀ (creation q (Finsupp.single 0 1)) =
        ((0 : ℂ) + ω q) • creation q (Finsupp.single 0 1) ∧
      ω q = 2 := by
  classical
  intro J hJ hneg momentum K ω ladders operators creation number H₀ q
  have hspec := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose_spec
  let annihilation := operators.2.1
  have hz : ∀ (k : K) (n : K → ℕ), n k = 0 →
      annihilation k (Finsupp.single n 1) = 0 := hspec.2.2.1
  have hnum : ∀ k : K, number k = (creation k).comp (annihilation k) := hspec.2.2.2
  have hH0_vac : H₀ (Finsupp.single 0 1) = (0 : ℂ) • Finsupp.single 0 1 := by
    simp only [H₀, LinearMap.sum_apply, LinearMap.smul_apply, zero_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hnum k, LinearMap.comp_apply, hz k 0 rfl, map_zero, smul_zero]
  have hvac_ne : (Finsupp.single (0 : K → ℕ) (1 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg (fun f : (K → ℕ) →₀ ℂ => f 0) h
    simp at this
  have hstep := (freeScalar_creationEnergyStep 1 2 (by norm_num) (by norm_num) J hJ hneg q).2
    (Finsupp.single 0 1) 0 hvac_ne hH0_vac
  have hω : ω q = 2 := by
    have hω_def :=
      (periodicBox_massiveScalarModes 1 2 (by norm_num) (by norm_num) J hJ hneg).2.2.2.2.2.2.1 q
    rcases q.2 with ⟨j, hj, hjm⟩
    have hj0 : j = 0 := Finset.mem_singleton.mp hj
    have hq0 : q.val = 0 := by
      rw [← hjm, hj0]
      ext i
      simp [momentum]
    dsimp only [ω]
    rw [hω_def, hq0, norm_zero, show (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨hstep.1, hstep.2, hω⟩

-- Commutator identity on a nontrivial two-mode truncation `J = {e₀, -e₀}`.
example :
    let e0 : Fin 3 → ℤ := Pi.single 0 1
    let J : Finset (Fin 3 → ℤ) := {e0, -e0}
    let hJ : J.Nonempty := ⟨e0, by simp [J]⟩
    let hneg : ∀ j : Fin 3 → ℤ, j ∈ J ↔ -j ∈ J := by
      intro j
      simp only [J, Finset.mem_insert, Finset.mem_singleton]
      constructor <;> intro h
      · rcases h with rfl | rfl <;> simp
      · rcases h with h | h
        · exact Or.inr (by rw [← neg_neg j, h])
        · exact Or.inl (by rw [← neg_neg j, h, neg_neg])
    let momentum : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) :=
      fun j => WithLp.toLp 2 (fun i => 2 * Real.pi * (j i : ℝ) / 1)
    let K := momentum '' (J : Set (Fin 3 → ℤ))
    letI : Fintype K := (J.finite_toSet.image momentum).fintype
    letI : Nonempty K := (hJ.to_set.image momentum).to_subtype
    let ω := (periodicBox_massiveScalarModes 1 1 (by norm_num) (by norm_num) J hJ hneg).2.1
    let ladders := MathlibExt.Physics.occupationKets_ladderMaps K
    let operators := ladders.choose_spec.2.choose_spec.2.2.2.2.exists.choose
    let creation := operators.1
    let number := operators.2.2
    let H₀ := ∑ k : K, (ω k : ℂ) • number k
    ∀ q : K, H₀.comp (creation q) - (creation q).comp H₀ = (ω q : ℂ) • creation q := by
  intro e0 J hJ hneg momentum K ω ladders operators creation number H₀ q
  exact (freeScalar_creationEnergyStep 1 1 (by norm_num) (by norm_num) J hJ hneg q).1

end PhyslibExtTest.QuantumMechanics.FreeScalarField.CreationEnergyStep
