/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AffineCartierTestIdeal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the least nonzero ideal compatible with Cartier-linear maps

On `(ZMod p)[X]` the map `∑ aₙ Xⁿ ↦ ∑ aₙₚ Xⁿ` is nonzero and `p⁻¹`-linear, and the ideal `(X)` is
compatible with it: the infimum of its nonzero compatible ideals is neither the zero ideal nor the
unit ideal. The theorem needs a nonzero map of positive degree: every ideal is compatible with the
zero map and with the identity, of degree `0`, and for both of them the infimum is the zero ideal.
-/

open Polynomial MathlibExt.AlgebraicGeometry.AffineCartierTraceIdeals

variable (p : ℕ) [Fact p.Prime]

/-- The `p⁻¹`-linear map `∑ aₙ Xⁿ ↦ ∑ aₙₚ Xⁿ` of `(ZMod p)[X]`. -/
noncomputable def contractTrace : CartierTrace (ZMod p)[X] p 1 where
  toFun := contract p
  map_zero' := by simpa using contract_C (p := p) (0 : ZMod p)
  map_add' := contract_add (Fact.out : p.Prime).ne_zero
  scalar a b := by
    change contract p (a ^ p ^ 1 * b) = a * contract p b
    rw [pow_one, ← ZMod.expand_card, mul_comm, contract_mul_expand (Fact.out : p.Prime).ne_zero,
      mul_comm]

/-- The Frobenius of `(ZMod p)[X]` is finite. -/
theorem finite_iterateFrobenius_polynomial : (iterateFrobenius (ZMod p)[X] p 1).Finite := by
  refine RingHom.IsIntegral.to_finite (fun f ↦ ⟨X ^ p ^ 1 - C f, ?_, ?_⟩) ?_
  · exact monic_X_pow_sub_C f (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · simp [frobenius_def]
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap (ZMod p) (ZMod p)[X]) ?_
    rw [Subsingleton.elim ((iterateFrobenius (ZMod p)[X] p 1).comp _) (algebraMap _ _),
      RingHom.finiteType_algebraMap]
    infer_instance

example : indexedCompatibleIdealInfimum (fun _ : Unit ↦ 1) (fun _ ↦ contractTrace p) ≠ ⊥ := by
  refine indexedCompatibleIdealInfimum_ne_bot _ _ () one_ne_zero
    (finite_iterateFrobenius_polynomial p) fun h ↦ one_ne_zero (α := (ZMod p)[X]) ?_
  have h1 : contract p (1 : (ZMod p)[X]) = 0 := DFunLike.congr_fun h 1
  rwa [← C_1, contract_C, C_1] at h1

example : indexedCompatibleIdealInfimum (fun _ : Unit ↦ 1) (fun _ ↦ contractTrace p) ≤
    Ideal.span {X} := by
  refine sInf_le ⟨by simp, fun _ f hf ↦ ?_⟩
  rw [Ideal.mem_span_singleton, X_dvd_iff] at hf ⊢
  change (contract p f).coeff 0 = 0
  rw [coeff_contract (Fact.out : p.Prime).ne_zero, zero_mul, hf]

/-- If every ideal of `(ZMod p)[X]` is compatible with `φ`, the infimum of the nonzero ones is the
zero ideal. -/
theorem infimum_eq_bot {e : ℕ} (φ : CartierTrace (ZMod p)[X] p e) (h : ∀ I, IsCompatible φ I) :
    indexedCompatibleIdealInfimum (fun _ : Unit ↦ e) (fun _ ↦ φ) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun t ht ↦ by_contra fun ht0 ↦ ?_
  have hX : t ∈ Ideal.span {X * t} :=
    Submodule.mem_sInf.mp ht _ ⟨by simp [X_ne_zero, ht0], fun _ ↦ h _⟩
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hX
  refine not_isUnit_X (IsUnit.of_mul_eq_one g (mul_left_cancel₀ ht0 ?_))
  linear_combination -hg

example : indexedCompatibleIdealInfimum (R := (ZMod p)[X]) (p := p) (fun _ : Unit ↦ 1)
    (fun _ ↦ { toAddMonoidHom := 0, scalar := by simp }) = ⊥ :=
  infimum_eq_bot p _ fun I _ _ ↦ I.zero_mem

example : indexedCompatibleIdealInfimum (R := (ZMod p)[X]) (p := p) (fun _ : Unit ↦ 0)
    (fun _ ↦ { toAddMonoidHom := .id _, scalar := by simp }) = ⊥ :=
  infimum_eq_bot p _ fun _ _ ha ↦ ha
