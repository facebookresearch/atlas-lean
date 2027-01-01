/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.GradedFiniteness

open MathlibExt.OrbitSeries

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

-- The identity map delays the input series by the specified number of places.
example (P : ℕ → Submodule k M) (h : ∀ m, FiniteDimensional k (P m)) (d : ℕ) :
    hilbert (shiftMap LinearMap.id d P) = PowerSeries.X ^ d * hilbert P := by
  have hz : hilbert (⊥ : ℕ → Submodule k M) = 0 := by ext; simp [hilbert]
  have he : preimagePiece (LinearMap.id : M →ₗ[k] M) d P ⊥ = ⊥ := by
    funext m
    simp [preimagePiece]
  simpa only [bot_sup_eq, he, hz, sub_zero] using
    hilbert_sup_shiftMap (T := ⊥) (LinearMap.id : M →ₗ[k] M) d h (fun _ => by
      simp only [Pi.bot_apply]; infer_instance)

-- With no generators, independent pieces in a finite-dimensional space give pole bound zero.
example [FiniteDimensional k M] (P : ℕ → Submodule k M) (h : iSupIndep P) :
    PoleBound (hilbert P) 0 := by
  have hz : hilbert (⊥ : ℕ → Submodule k M) = 0 := by ext; simp [hilbert]
  have gen : Algebra.adjoin k (Set.range (fun _ : Fin 0 => (0 : k))) = ⊤ := by
    exact top_unique fun a _ => (Algebra.adjoin k _).algebraMap_mem a
  simpa only [hz, sub_zero, Fintype.card_fin] using
    poleBound_sub (Q := ⊥) (w := fun _ => 1) gen (by simp) h (fun _ => inferInstance)
      bot_le (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

-- At exponent one a majorant with both terms zero forces both terms to vanish.
example {F G : PowerSeries ℚ} (h : PoleBound F 2) (hp : ∀ j, 0 ≤ PowerSeries.coeff j F)
    (hle : ∀ j, PowerSeries.coeff j F ≤ PowerSeries.coeff j G) (hg : PoleJet G 1 0 0) :
    PoleJet F 1 0 0 := by
  obtain ⟨c, hc, h₁, h₂⟩ := hg.dominate h hp hle
  rwa [le_antisymm h₂ h₁] at hc
