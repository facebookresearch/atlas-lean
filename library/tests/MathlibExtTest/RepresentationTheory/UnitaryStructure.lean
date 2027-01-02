/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.UnitaryStructure
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Tests for unitary finite-dimensional representations

The form of a unitary structure is antilinear in its second argument. Unitary structures are the
invariant, conjugate symmetric and positive definite sesquilinear maps `V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`; with
the arguments exchanged, their forms are inner products in Mathlib's sense that the group
preserves, and every representation by isometries of a finite-dimensional inner product space gives
one. The zero form is a unitary structure on the zero space only, and the representation
of `ℂˣ` on `ℂ` by multiplication has no unitary structure.
-/

namespace MathlibExtTest.RepresentationTheory.UnitaryStructure

open Representation
open scoped ComplexConjugate ComplexOrder

section

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

-- The form is antilinear in its second argument.
theorem apply_smul_add {B : V → V → ℂ} (h : ρ.IsUnitaryStructure B) (c : ℂ) (v w w' : V) :
    B v (c • w + w') = conj c * B v w + B v w' := by
  rw [← h.conj_symm v (c • w + w'), (h.isLinearMap_left v).map_add, (h.isLinearMap_left v).map_smul,
    smul_eq_mul, map_add, map_mul, h.conj_symm, h.conj_symm]

-- The form of a unitary structure is given by a sesquilinear map.
example {B : V → V → ℂ} (h : ρ.IsUnitaryStructure B) :
    ∃ B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∀ v w, B' v w = B v w :=
  ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) B
    (fun v v' w => (h.isLinearMap_left w).map_add v v')
    (fun c v w => (h.isLinearMap_left w).map_smul c v)
    (fun v w w' => by simpa using apply_smul_add h 1 v w w')
    (fun c v w => by
      have h0 : B v 0 = 0 := by simpa using apply_smul_add h (-1) v 0 0
      simpa [h0] using apply_smul_add h c v w 0), fun _ _ => rfl⟩

-- Conversely, an invariant, conjugate symmetric and positive definite sesquilinear map on a
-- finite-dimensional space gives a unitary structure.
example [FiniteDimensional ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hsymm : ∀ v w, conj (B w v) = B v w)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (hinv : ∀ g v w, B (ρ g v) (ρ g w) = B v w) :
    ρ.IsUnitaryStructure fun v w => B v w where
  finiteDimensional := inferInstance
  isLinearMap_left w := (B.flip w).isLinear
  conj_symm := hsymm
  pos_of_ne_zero := hpos
  invariant := hinv

-- With its arguments exchanged, the form is an inner product in Mathlib's sense, and the group
-- preserves it.
example {B : V → V → ℂ} (h : ρ.IsUnitaryStructure B) :
    ∃ c : InnerProductSpace.Core ℂ V, (∀ v w, c.inner v w = B w v) ∧
      ∀ g v w, c.inner (ρ g v) (ρ g w) = c.inner v w :=
  ⟨{  inner v w := B w v
      conj_inner_symm v w := h.conj_symm w v
      re_inner_nonneg v := by
        by_cases hv : v = 0
        · simp [hv, (h.isLinearMap_left 0).map_zero]
        · exact (Complex.pos_iff.1 (h.pos_of_ne_zero v hv)).1.le
      add_left v v' w := by simpa using apply_smul_add h 1 w v v'
      smul_left v w c := by
        have h0 : B w 0 = 0 := by simpa using apply_smul_add h (-1) w 0 0
        simpa [h0] using apply_smul_add h c w v 0
      definite v hv := by
        by_contra hne
        exact (h.pos_of_ne_zero v hne).ne' hv }, fun _ _ => rfl, fun g v w => h.invariant g w v⟩

-- A representation by isometries of a finite-dimensional inner product space is unitary.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (σ : Representation ℂ G E) (hσ : ∀ g v, ‖σ g v‖ = ‖v‖) :
    σ.IsUnitaryStructure fun v w => inner ℂ w v where
  finiteDimensional := inferInstance
  isLinearMap_left w := ⟨fun v v' => inner_add_right w v v', fun c v => inner_smul_right w v c⟩
  conj_symm v w := inner_conj_symm w v
  pos_of_ne_zero v hv := Complex.pos_iff.2
    ⟨(re_inner_self_pos (𝕜 := ℂ)).2 hv, (inner_self_im (𝕜 := ℂ) v).symm⟩
  invariant g v w := (LinearMap.norm_map_iff_inner_map_map (σ g)).1 (hσ g) w v

-- The zero form is a unitary structure on the zero space, and only there.
example [Subsingleton V] : ρ.IsUnitaryStructure fun _ _ => 0 where
  finiteDimensional := inferInstance
  isLinearMap_left _ := ⟨by simp, by simp⟩
  conj_symm := by simp
  pos_of_ne_zero v hv := (hv (Subsingleton.elim v 0)).elim
  invariant := by simp

example (h : ρ.IsUnitaryStructure fun _ _ => 0) : Subsingleton V :=
  subsingleton_of_forall_eq 0 fun v => by
    by_contra hv
    exact (h.pos_of_ne_zero v hv).ne rfl

-- On an infinite-dimensional space there is no unitary structure in the sense of the definition.
example (hV : ¬ FiniteDimensional ℂ V) (B : V → V → ℂ) : ¬ ρ.IsUnitaryStructure B :=
  fun h => hV h.finiteDimensional

end

-- The representation of `ℂˣ` on `ℂ` by multiplication has no unitary structure: `2` would multiply
-- the positive number `B 1 1` by `4` and leave it unchanged.
example (B : ℂ → ℂ → ℂ) : ¬ (ofDistribMulAction ℂ ℂˣ ℂ).IsUnitaryStructure B := by
  intro h
  have h1 : B 2 2 = B 1 1 := by
    simpa [Units.smul_def] using h.invariant (Units.mk0 2 two_ne_zero) 1 1
  have h2 : B 2 0 = 0 := by simpa using apply_smul_add h (-1) 2 0 0
  have hc : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h3 : B 2 2 = 2 * B 2 1 := by simpa [h2, hc] using apply_smul_add h 2 2 1 0
  have h4 : B 2 1 = 2 * B 1 1 := by simpa using (h.isLinearMap_left 1).map_smul 2 1
  exact (h.pos_of_ne_zero 1 one_ne_zero).ne' (by linear_combination (h1 - h3 - 2 * h4) / 3)

end MathlibExtTest.RepresentationTheory.UnitaryStructure
