/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticIdealNormFormContent
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.quadratic_ideal_norm_form_content

open MathlibExt.NumberTheory NumberField QuadraticAlgebra

/-! ### Regression in `ℚ(√17)`

`K = QuadraticAlgebra ℚ 4 1` is `ℚ(ω)` with `ω ^ 2 = 4 + ω`, that is `ω = (1 + √17) / 2`. -/

private abbrev K17 := QuadraticAlgebra ℚ 4 1

private instance : Fact (∀ r : ℚ, r ^ 2 ≠ 4 + 1 * r) := ⟨fun r h => by
  have hsq : IsSquare (17 : ℚ) := ⟨2 * r - 1, by linear_combination (-4) * h⟩
  rw [Rat.isSquare_iff, show (17 : ℚ).num = 17 from rfl] at hsq
  obtain ⟨k, hk⟩ := hsq.1
  have h1 : k ≤ 4 := by nlinarith
  have h2 : -4 ≤ k := by nlinarith
  interval_cases k <;> omega⟩

private instance : NumberField K17 where
  to_finiteDimensional := (inferInstance : Module.Finite ℚ (QuadraticAlgebra ℚ 4 1))

example : IsGalois ℚ K17 := inferInstance
example : Algebra.IsQuadraticExtension ℚ K17 := inferInstance

private noncomputable def σ17 : K17 ≃ₐ[ℚ] K17 := starAlgEquiv

private theorem σ17_ne : σ17 ≠ 1 := fun h => by
  have e := congrArg (fun τ : K17 ≃ₐ[ℚ] K17 => (τ ω).im) h
  norm_num [σ17, starAlgEquiv_apply] at e

open Classical in
private theorem univ17 : (Finset.univ : Finset (K17 ≃ₐ[ℚ] K17)) = {1, σ17} := by
  have card : Fintype.card (K17 ≃ₐ[ℚ] K17) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact (IsGalois.card_aut_eq_finrank ℚ K17).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K17)
  symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [card, σ17_ne.symm]

private theorem norm17 (y : K17) : Algebra.norm ℚ y = QuadraticAlgebra.norm y := by
  classical
  apply (algebraMap ℚ K17).injective
  rw [Algebra.norm_eq_prod_automorphisms, univ17, Finset.prod_pair σ17_ne.symm,
    algebraMap_norm_eq_mul_star]
  rfl

private theorem trace17 (y : K17) : Algebra.trace ℚ K17 y = QuadraticAlgebra.trace y := by
  classical
  apply (algebraMap ℚ K17).injective
  rw [trace_eq_sum_automorphisms, univ17, Finset.sum_pair σ17_ne.symm,
    algebraMap_trace_eq_add_star]
  rfl

private theorem norm17_int (y : 𝓞 K17) :
    (Algebra.norm ℤ y : ℚ) = QuadraticAlgebra.norm (y : K17) := by
  rw [Algebra.coe_norm_int, norm17]

private theorem trace17_int (y : 𝓞 K17) :
    (Algebra.trace ℤ (𝓞 K17) y : ℚ) = QuadraticAlgebra.trace (y : K17) := by
  rw [Algebra.coe_trace_int, trace17]

private noncomputable def ω17 : 𝓞 K17 :=
  ⟨ω, isIntegral_omega ⟨4, by norm_num⟩ ⟨1, by norm_num⟩⟩

-- The generators `2ω` and `2(ω - 1)`; their difference is `2`, so they generate `(2)`.
private noncomputable def gen17 : Fin 2 → 𝓞 K17 := ![2 * ω17, 2 * (ω17 - 1)]

private theorem coe_gen17_zero : ((gen17 0 : 𝓞 K17) : K17) = 2 * ω := by
  rw [show ((gen17 0 : 𝓞 K17) : K17) = algebraMap (𝓞 K17) K17 (2 * ω17) from rfl, map_mul,
    map_ofNat]
  rfl

private theorem coe_gen17_one : ((gen17 1 : 𝓞 K17) : K17) = 2 * (ω - 1) := by
  rw [show ((gen17 1 : 𝓞 K17) : K17) = algebraMap (𝓞 K17) K17 (2 * (ω17 - 1)) from rfl, map_mul,
    map_ofNat, map_sub, map_one]
  rfl

-- Both generators have norm `-16`.
private theorem norm_gen17 (i : Fin 2) : Algebra.norm ℤ (gen17 i) = -16 := by
  have h := norm17_int (gen17 i)
  fin_cases i
  · rw [Fin.zero_eta, coe_gen17_zero] at h
    norm_num [norm_def] at h
    exact_mod_cast h
  · rw [Fin.mk_one, coe_gen17_one] at h
    norm_num [norm_def] at h
    exact_mod_cast h

-- The mixed trace `Tr(x₀ · conj x₁)` is `-36`.
private theorem trace_gen17 :
    Algebra.trace ℤ (𝓞 K17) (gen17 0 * RingOfIntegers.mapRingHom σ17.toRingHom (gen17 1)) = -36 := by
  have h := trace17_int (gen17 0 * RingOfIntegers.mapRingHom σ17.toRingHom (gen17 1))
  rw [show ((gen17 0 * RingOfIntegers.mapRingHom σ17.toRingHom (gen17 1) : 𝓞 K17) : K17) =
    (gen17 0 : K17) * star (gen17 1 : K17) from rfl, coe_gen17_zero, coe_gen17_one] at h
  norm_num [trace_def] at h
  exact_mod_cast h

-- The coefficients `-16, -36, -16` have content `4`, so `I · conj I = (4)`. Dropping the mixed
-- coefficient would give `(16)`, and doubling it would give `(8)`.
example :
    let I := Ideal.span {gen17 0, gen17 1}
    I * I.map (RingOfIntegers.mapRingHom σ17.toRingHom) = Ideal.span {4} := by
  intro I
  have h := quadratic_ideal_norm_form_content K17 σ17 σ17_ne gen17
  have hS : (Set.range fun i => Algebra.norm ℤ (gen17 i)) ∪
      {a | ∃ i j, i < j ∧ a = Algebra.trace ℤ (𝓞 K17)
        (gen17 i * RingOfIntegers.mapRingHom σ17.toRingHom (gen17 j))} = {-16, -36} := by
    ext a
    simp [norm_gen17, Fin.exists_fin_two]
    rw [show Algebra.trace ℤ (𝓞 K17) (gen17 0 * RingOfIntegers.mapRingHom (σ17 : K17 →+* K17)
      (gen17 1)) = -36 from trace_gen17]
    tauto
  have hJ : Ideal.span ({-16, -36} : Set ℤ) = Ideal.span {4} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro a (rfl | rfl) <;> exact Ideal.mem_span_singleton.mpr (by norm_num)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_pair.mpr ⟨2, -1, by norm_num⟩
  have hI : Ideal.span (Set.range gen17) = I := by
    simp [I, gen17, Matrix.range_cons, Matrix.range_empty, Set.union_singleton]
    rw [Set.pair_comm]
  dsimp only at h
  rw [hS, hJ, Ideal.map_span (Int.castRingHom (𝓞 K17)), Set.image_singleton, map_ofNat, hI] at h
  exact h

/-! ### Degenerate families -/

-- The empty family generates the zero ideal, and so do its (absent) coefficients.
example (x : Fin 0 → 𝓞 K17) :
    let s := RingOfIntegers.mapRingHom σ17.toRingHom
    let I := Ideal.span (Set.range x)
    I * I.map s = ⊥ ∧
      (Ideal.span (Set.range (fun i => Algebra.norm ℤ (x i)) ∪
        {a | ∃ i j, i < j ∧ a = Algebra.trace ℤ (𝓞 K17) (x i * s (x j))})).map
          (Int.castRingHom (𝓞 K17)) = ⊥ := by
  intro s I
  have h := quadratic_ideal_norm_form_content K17 σ17 σ17_ne x
  have hI : I = ⊥ := by simp [I, Set.range_eq_empty]
  have hbot : I * I.map s = ⊥ := by rw [hI]; simp
  exact ⟨hbot, h.symm.trans hbot⟩

-- An all-zero family generates the zero ideal, and all its coefficients vanish.
example :
    let x : Fin 2 → 𝓞 K17 := fun _ => 0
    let s := RingOfIntegers.mapRingHom σ17.toRingHom
    let I := Ideal.span (Set.range x)
    I * I.map s = ⊥ ∧
      (Ideal.span (Set.range (fun i => Algebra.norm ℤ (x i)) ∪
        {a | ∃ i j, i < j ∧ a = Algebra.trace ℤ (𝓞 K17) (x i * s (x j))})).map
          (Int.castRingHom (𝓞 K17)) = ⊥ := by
  intro x s I
  have h := quadratic_ideal_norm_form_content K17 σ17 σ17_ne x
  have hI : I = ⊥ := by simp [I, x]
  have hbot : I * I.map s = ⊥ := by rw [hI]; simp
  exact ⟨hbot, h.symm.trans hbot⟩
