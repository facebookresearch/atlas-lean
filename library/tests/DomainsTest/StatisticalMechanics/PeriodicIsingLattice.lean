/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.StatisticalMechanics.PeriodicIsingLattice
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests for periodic Ising lattices with a prescribed edge -/

open Filter Topology Domains.StatisticalMechanics.PeriodicIsingLattice

namespace DomainsTest.StatisticalMechanics.PeriodicIsingLattice

-- A copy is determined by the half-plane site at which it puts a given block site, when `K ≥ 2`.
lemma copySite_injective {K : ℕ} (hK : 2 ≤ K) (a : Fin K × Fin K) :
    Function.Injective fun q : ℤ × ℕ => copySite K q a := by
  intro q r h
  simp only [copySite, Prod.mk.injEq] at h
  have hpos : (0 : ℤ) < ((K - 1 : ℕ) : ℤ) := by omega
  have hpos' : 0 < K - 1 := by omega
  obtain ⟨h1, h2⟩ := h
  have e1 : q.1 = r.1 := by
    have := mul_left_cancel₀ hpos.ne' (by linarith : ((K - 1 : ℕ) : ℤ) * q.1 = _ * r.1)
    exact this
  have e2 : q.2 = r.2 := by
    have := Nat.eq_of_mul_eq_mul_left hpos' (by omega : (K - 1) * q.2 = (K - 1) * r.2)
    exact this
  exact Prod.ext e1 e2

-- Only finitely many copies contain a changed site, so the sum in the ground-state condition is
-- the finite sum over those copies.
lemma support_energy_change_finite {K : ℕ} (hK : 2 ≤ K) (c : Fin K × Fin K → Fin K × Fin K → ℤ)
    (M : Fin K × Fin K → ℤ) (s s' : ℤ × ℕ → Fin 2) (hfin : {x | s' x ≠ s x}.Finite) :
    (Function.support fun q : ℤ × ℕ => copyEnergy c M s' q - copyEnergy c M s q).Finite := by
  have hsub : (Function.support fun q : ℤ × ℕ => copyEnergy c M s' q - copyEnergy c M s q) ⊆
      ⋃ a : Fin K × Fin K, (fun q => copySite K q a) ⁻¹' {x | s' x ≠ s x} := by
    intro q hq
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    apply hq
    simp [copyEnergy, hnot]
  refine Set.Finite.subset (Set.finite_iUnion fun a => ?_) hsub
  exact hfin.preimage (copySite_injective hK a).injOn

-- A configuration agreeing with the edge whose restriction to every copy minimizes the block
-- Hamiltonian is a ground state.
example {K : ℕ} (c : Fin K × Fin K → Fin K × Fin K → ℤ) (M : Fin K × Fin K → ℤ)
    (e : ℤ → Fin 2) (s : ℤ × ℕ → Fin 2) (he : AgreesWithEdge e s)
    (hmin : ∀ q σ, copyEnergy c M s q ≤ blockEnergy c M σ) : IsGroundState c M e s :=
  ⟨he, fun _ _ _ => finsum_nonneg fun q => sub_nonneg.2 (hmin q _)⟩

-- With the zero Hamiltonian and the all-zero edge, the all-zero configuration is a ground state of
-- magnetization `0`.
example : IsGroundStateWithMagnetization 2 0 0 0 0 0 := by
  refine ⟨le_rfl, fun _ _ _ => rfl, ⟨1, one_pos, 0, fun _ _ => ⟨rfl, rfl⟩⟩,
    ⟨fun _ => rfl, fun s' _ _ => ?_⟩, ?_⟩
  · simp [copyEnergy, blockEnergy]
  · have : ∀ n, onesInBox (0 : ℤ × ℕ → Fin 2) n = 0 := fun n => by simp [onesInBox]
    simp only [HasMagnetization, this, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds

-- The configuration equal to `1` everywhere above the edge.
def onesAbove (x : ℤ × ℕ) : Fin 2 := if x.2 = 0 then 0 else 1

lemma onesInBox_onesAbove (n : ℕ) : onesInBox onesAbove n = (2 * n + 1) * n := by
  have : ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter fun x => onesAbove x = 1) =
      Finset.Icc (-(n : ℤ)) n ×ˢ (Finset.range (n + 1)).filter (fun j => j ≠ 0) := by
    ext ⟨i, j⟩
    simp [onesAbove, and_assoc]
  rw [onesInBox, this, Finset.card_product, Int.card_Icc]
  have hj : ((Finset.range (n + 1)).filter fun j => j ≠ 0) = Finset.Icc 1 n := by
    ext j; simp; omega
  rw [hj, Nat.card_Icc]
  congr 1
  omega

-- With the zero Hamiltonian and the all-zero edge, the configuration equal to `1` above the edge is
-- another ground state, of magnetization `1`.
example : IsGroundStateWithMagnetization 2 0 0 0 onesAbove 1 := by
  refine ⟨le_rfl, fun _ _ _ => rfl, ⟨1, one_pos, 0, fun _ _ => ⟨rfl, rfl⟩⟩,
    ⟨fun _ => by simp [onesAbove], fun s' _ _ => ?_⟩, ?_⟩
  · simp [copyEnergy, blockEnergy]
  · unfold HasMagnetization
    simp only [onesInBox_onesAbove, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have key : ∀ n : ℕ, ((2 * n + 1) * n : ℝ) / ((2 * n + 1) * (n + 1)) = n / (n + 1) := by
      intro n
      rw [mul_div_mul_left _ _ (by positivity)]
    simp only [key]
    have := tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa using this

end DomainsTest.StatisticalMechanics.PeriodicIsingLattice
