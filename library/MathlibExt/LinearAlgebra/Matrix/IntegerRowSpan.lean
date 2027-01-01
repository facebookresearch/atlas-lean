/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
# The real row space of an integer matrix with infinitely many rows and columns

Let `M` be an integer matrix whose sets of rows and columns may be infinite. If, over some field of
characteristic zero, any `n` columns of `M` are linearly dependent, then the real span of the rows
of `M` is finite-dimensional.

## Main results

* `Matrix.finiteDimensional_span_range_intCast`: the finiteness of the real row space.
-/

public section

open Module

namespace Matrix

/-- If `n` rows of a matrix with a possibly infinite set of columns are linearly independent, then
some `n` of its columns give a square matrix with nonzero determinant. -/
private theorem exists_det_ne_zero {F L : Type*} [Field F] {n : ℕ} {u : Fin n → L → F}
    (hu : LinearIndependent F u) :
    ∃ l : Fin n → L, (of fun i j ↦ u i (l j)).det ≠ 0 := by
  let col : L → Fin n → F := fun l i ↦ u i l
  have hspan : Submodule.span F (Set.range col) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    refine hφ (LinearMap.pi_ext' fun i ↦ LinearMap.ext_ring ?_)
    have h0 : ∑ i, φ (Pi.single i 1) • u i = 0 := by
      funext l
      have : φ (col l) = 0 := hle (Submodule.subset_span ⟨l, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ φ (col l)] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    simpa using Fintype.linearIndependent_iff.mp hu _ h0 i
  obtain ⟨b, hb, hbs, hbi⟩ := exists_linearIndependent F (Set.range col)
  let B : Basis b F (Fin n → F) := Basis.mk hbi (by rw [Subtype.range_coe, hbs, hspan])
  have : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose l hl using fun j ↦ hb (e j).2
  refine ⟨l, ?_⟩
  have hli : LinearIndependent F fun j ↦ col (l j) := by
    have : (fun j ↦ col (l j)) = (fun x : b ↦ (x : Fin n → F)) ∘ e := funext hl
    rw [this]
    exact hbi.comp _ e.injective
  rw [← det_transpose, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_row_iff_isUnit]
  exact hli

/-- Let `M` be an integer matrix, with possibly infinite sets of rows and columns. If, over a field
of characteristic zero, any `n` columns of `M` are linearly dependent, then the real span of its
rows is finite-dimensional. -/
theorem finiteDimensional_span_range_intCast {k C L : Type*} [Field k] [CharZero k] (M : C → L → ℤ)
    {n : ℕ} (h : ∀ l : Fin n → L, ∃ c : Fin n → k, c ≠ 0 ∧ ∀ x, ∑ j, c j * (M x (l j) : k) = 0) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun x l ↦ (M x l : ℝ))) := by
  have key : ∀ x : Fin n → C, ¬ LinearIndependent ℝ fun i l ↦ (M (x i) l : ℝ) := by
    intro x hx
    obtain ⟨l, hl⟩ := exists_det_ne_zero hx
    obtain ⟨c, hc, hcM⟩ := h l
    let N : Matrix (Fin n) (Fin n) ℤ := of fun i j ↦ M (x i) (l j)
    have hN : N.det ≠ 0 := by
      intro h0
      refine hl ?_
      have : (of fun i j ↦ (M (x i) (l j) : ℝ)) = N.map (Int.castRingHom ℝ) := rfl
      rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have hNk : (N.map (Int.castRingHom k)).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simpa using hN
    refine hc (eq_zero_of_mulVec_eq_zero hNk (funext fun i ↦ ?_))
    refine Eq.trans ?_ (hcM (x i))
    simp [mulVec, dotProduct, N, mul_comm]
  obtain ⟨b, hb, hbs, hbi⟩ := exists_linearIndependent ℝ (Set.range fun x l ↦ (M x l : ℝ))
  have hfin : b.Finite := by
    by_contra hinf
    have : Infinite b := Set.infinite_coe_iff.mpr hinf
    let e : Fin n ↪ b := (Fin.valEmbedding).trans (Infinite.natEmbedding b)
    choose x hx using fun j ↦ hb (e j).2
    refine key x ?_
    have : (fun i l ↦ (M (x i) l : ℝ)) = (fun y : b ↦ (y : L → ℝ)) ∘ e := funext hx
    rw [this]
    exact hbi.comp _ e.injective
  rw [← hbs]
  exact FiniteDimensional.span_of_finite ℝ hfin

end Matrix
