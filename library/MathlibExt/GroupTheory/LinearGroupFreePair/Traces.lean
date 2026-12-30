/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LinearGroupFreePair.Limits
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

/-!
# Traces as coordinates

Fix a basis of the matrix space. The traces of the products of a
matrix with the basis elements determine the matrix. If all pairwise
products of basis elements have trace in a subfield, every matrix with
trace coordinates in that subfield is a linear combination of the basis
over the subfield. To keep all word trace coordinates in the subfield, it
suffices to check finitely many traces per generator in addition to
the traces of the basis elements and their pairwise products.
-/

open Matrix Module

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {K : Type} [Field K] {n : ℕ} {ι : Type} (B : Basis ι K (Mat n K))

/-- Traces against a basis of the full matrix space determine a matrix. -/
public theorem trace_injective :
    Function.Injective (fun X : Mat n K ↦ fun i ↦ (X * B i).trace) := by
  intro X Y he
  let T := traceLinearMap (Fin n) K K
  have h : T.comp (LinearMap.mulLeft K X) = T.comp (LinearMap.mulLeft K Y) :=
    B.ext fun i ↦ congrFun he i
  ext i j
  have ht : (X * single j i (1 : K)).trace = (Y * single j i (1 : K)).trace :=
    LinearMap.congr_fun h (single j i 1)
  simpa [trace_mul_single] using ht

variable (L : Subfield K)

private theorem trace_coordinates [Fintype ι] (h : ∀ i j, (B i * B j).trace ∈ L)
    (X : Mat n K) (hx : ∀ j, (X * B j).trace ∈ L) :
    ∃ c : ι → L, ∑ i, (c i : K) • B i = X := by
  let v : ι → ι → L := fun i j ↦ ⟨_, h i j⟩
  have he (c : ι → L) (j : ι) :
      ((∑ i, c i • v i) j : L).val = ((∑ i, (c i : K) • B i) * B j).trace := by
    simp [Finset.sum_apply, Finset.sum_mul, trace_sum, v]
  have hv : LinearIndependent L v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hz : ∑ i, (c i : K) • B i = 0 := by
      apply trace_injective B
      funext j
      dsimp only
      rw [← he, hc]
      simp
    exact Subtype.ext (Fintype.linearIndependent_iff.mp B.linearIndependent _ hz i)
  have ht := hv.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L
    (v := v) (x := fun j ↦ ⟨_, hx j⟩)).mp (by rw [ht]; exact Submodule.mem_top)
  refine ⟨c, trace_injective B ?_⟩
  funext j
  dsimp only
  rw [← he, hc]

/-- If a subfield contains the traces of basis elements, their pairwise
products, and products with a generator between two basis elements, it
contains every trace of a word in the generators times a basis element. -/
public theorem trace_mem_of_generators {s : Set (Mat n K)}
    (h₁ : ∀ i, (B i).trace ∈ L) (h₂ : ∀ i j, (B i * B j).trace ∈ L)
    (h₃ : ∀ i, ∀ A ∈ s, ∀ j, (B i * A * B j).trace ∈ L)
    {X : Mat n K} (hx : X ∈ Submonoid.closure s) : ∀ j, (X * B j).trace ∈ L := by
  have := B.linearIndependent.finite
  let := Fintype.ofFinite ι
  induction hx using Submonoid.closure_induction_right with
  | one => simpa
  | mul_right X _ A ha ih =>
    obtain ⟨c, hc⟩ := trace_coordinates B L h₂ X ih
    intro j
    rw [← hc, Finset.sum_mul, Finset.sum_mul, trace_sum]
    apply L.sum_mem
    intro i _
    rw [smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]
    exact L.mul_mem (c i).property (h₃ i A ha j)

end MathlibExt.GroupTheory.LinearGroupFreePair
