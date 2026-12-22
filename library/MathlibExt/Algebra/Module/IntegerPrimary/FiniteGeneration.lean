/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.StageKernels
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Uniform original power bounds on finitely generated primary submodules

Native compactness of finitely generated submodules reduces the actual
primary-kernel supremum to finitely many stages. The largest original exponent
then bounds the whole submodule. This derives a uniform power bound from native
finite generation and intrinsic primary membership, without supplying stability,
projectivity, flatness or a decomposition conclusion.
-/

@[expose] public noncomputable section

namespace Submodule

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- A finitely generated primary submodule lies in one actual original power kernel. -/
theorem integerPrimary_fg_exists_stage (p : ℤ) (S : Submodule R M) (hS : S.FG)
    (hP : S ≤ integerPrimaryOverRing R M p) :
    ∃ r : ℕ, S ≤ (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker := by
  classical
  have hc : IsCompactElement S := (fg_iff_compact S).1 hS
  rw [integerPrimaryOverRing_eq_iSup_kernel R M p] at hP
  obtain ⟨t, ht⟩ := hc.exists_finset_of_le_iSup
    (fun r : ℕ => (p ^ r • (LinearMap.id : M →ₗ[R] M)).ker) hP
  refine ⟨t.sup id, ht.trans ?_⟩
  refine iSup_le fun r => iSup_le fun hr => ?_
  exact integerPrimaryStage_mono R M p (Finset.le_sup (f := id) hr)

/-- The derived finite-stage bound retains the original annihilation of every element. -/
theorem integerPrimary_fg_exists_annihilation (p : ℤ) (S : Submodule R M) (hS : S.FG)
    (hP : S ≤ integerPrimaryOverRing R M p) :
    ∃ r : ℕ, ∀ x ∈ S, p ^ r • x = 0 := by
  obtain ⟨r, hr⟩ := integerPrimary_fg_exists_stage R M p S hS hP
  exact ⟨r, fun x hx => hr hx⟩

/-- Native finite generation and intrinsic primary torsion earn a whole-module power bound. -/
theorem integerPrimary_finite_exists_power [Module.Finite R M] (p : ℤ)
    (h : ∀ x : M, ∃ r : ℕ, p ^ r • x = 0) :
    ∃ r : ℕ, p ^ r • (LinearMap.id : M →ₗ[R] M) = 0 := by
  have hP : (⊤ : Submodule R M) ≤ integerPrimaryOverRing R M p := by
    intro x hx
    exact (integerPrimaryOverRing_mem_iff R M p x).2 (h x)
  obtain ⟨r, hr⟩ := integerPrimary_fg_exists_annihilation R M p ⊤
    Module.Finite.fg_top hP
  refine ⟨r, ?_⟩
  ext x
  exact hr x (mem_top x)

/-- A finitely generated original source image in primary support has a uniform bound. -/
theorem integerPrimary_fg_image_exists_power {N : Type w} [AddCommGroup N] [Module R N]
    (p : ℤ) (S : Submodule R M) (hS : S.FG) (u : M →ₗ[R] N)
    (h : ∀ x ∈ S, u x ∈ integerPrimaryOverRing R N p) :
    ∃ r : ℕ, ∀ x ∈ S, p ^ r • u x = 0 := by
  have hp : S.map u ≤ integerPrimaryOverRing R N p := by
    rintro y ⟨x, hx, rfl⟩
    exact h x hx
  obtain ⟨r, hr⟩ := integerPrimary_fg_exists_annihilation R N p (S.map u) (hS.map u) hp
  exact ⟨r, fun x hx => hr (u x) ⟨x, hx, rfl⟩⟩

end Submodule
