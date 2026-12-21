/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.BinaryGoppaCode
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

/-! # Tests for binary Goppa codes -/

open Polynomial Cslib.CodingTheory

namespace CSLibExtTest.Coding.BinaryGoppaCode

/-- A word of the binary Goppa code is exactly a word whose rational syndrome vanishes modulo
`g`. -/
example (m t n : ℕ) (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (hm : 1 ≤ m)
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) (hcard : Fintype.card K = 2 ^ m)
    (L : Fin n → K) (hL : Function.Injective L) (g : K[X]) (hmonic : g.Monic)
    (hdegree : g.natDegree = t) (hroot : ∀ i, g.eval (L i) ≠ 0) (c : Fin n → ZMod 2) :
    c ∈ (binaryGoppaCode m t n K hm ht hn hnm hcard L hL g hmonic hdegree hroot).1 ↔
      ∑ i : Fin n, algebraMap (ZMod 2) (AdjoinRoot g) (c i) *
        Ring.inverse (AdjoinRoot.mk g (X - C (L i))) = 0 :=
  (binaryGoppaCode m t n K hm ht hn hnm hcard L hL g hmonic hdegree hroot).2.1 c

/-- When the length exceeds `m * t`, the binary Goppa code has a nonzero word. -/
example (m t n : ℕ) (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (hm : 1 ≤ m)
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) (hcard : Fintype.card K = 2 ^ m)
    (L : Fin n → K) (hL : Function.Injective L) (g : K[X]) (hmonic : g.Monic)
    (hdegree : g.natDegree = t) (hroot : ∀ i, g.eval (L i) ≠ 0) (hlen : m * t < n) :
    ∃ c ∈ (binaryGoppaCode m t n K hm ht hn hnm hcard L hL g hmonic hdegree hroot).1, c ≠ 0 := by
  have hdim := (binaryGoppaCode m t n K hm ht hn hnm hcard L hL g hmonic hdegree hroot).2.2.2
  obtain ⟨⟨c, hc⟩, hne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt hlen) hdim)
  exact ⟨c, hc, fun h => hne (Subtype.ext h)⟩

/-- `X ^ 2 + X + 1` over `𝔽₂`, of degree `2`, has no root. -/
private noncomputable abbrev g₂ : (ZMod 2)[X] := X ^ 2 + X + 1

private theorem g₂_monic : g₂.Monic := by
  unfold g₂
  monicity!

private theorem g₂_natDegree : g₂.natDegree = 2 := by
  unfold g₂
  compute_degree!

private theorem g₂_eval (i : Fin 2) : g₂.eval (![(0 : ZMod 2), 1] i) ≠ 0 := by
  fin_cases i
  · simp [g₂]
  · simp [g₂]
    decide

/-- Over `𝔽₂`, with support `(0, 1)` and the Goppa polynomial `X ^ 2 + X + 1`, every hypothesis
holds, and the code is the zero code: its two parity checks are `c₀ + c₁ = 0` and `c₁ = 0`. -/
example : (binaryGoppaCode 1 2 2 (ZMod 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by simp) ![0, 1] (by decide) g₂ g₂_monic g₂_natDegree g₂_eval).1 = ⊥ := by
  rw [(binaryGoppaCode 1 2 2 (ZMod 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by simp) ![0, 1] (by decide) g₂ g₂_monic g₂_natDegree g₂_eval).2.2.1
    (Module.Basis.singleton (Fin 1) (ZMod 2))]
  ext c
  rw [Submodule.mem_bot]
  change Matrix.mulVec (fun (p : Fin 2 × Fin 1) (i : Fin 2) =>
    (Module.Basis.singleton (Fin 1) (ZMod 2)).repr
      ((![(0 : ZMod 2), 1] i) ^ (p.1 : ℕ) * (g₂.eval (![(0 : ZMod 2), 1] i))⁻¹) p.2) c = 0 ↔ c = 0
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Prod.forall,
    Fin.forall_fin_two, Fin.forall_fin_one, Module.Basis.singleton_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.zero_apply, pow_zero, pow_one, Fin.val_zero, Fin.val_one]
  have h0 : g₂.eval 0 = 1 := by simp [g₂]
  have h1 : g₂.eval 1 = 1 := by
    simp [g₂]
    decide
  rw [h0, h1]
  simp only [inv_one, mul_one, one_mul, zero_mul, zero_add]
  generalize c 0 = x
  generalize c 1 = y
  revert x y
  decide

end CSLibExtTest.Coding.BinaryGoppaCode
