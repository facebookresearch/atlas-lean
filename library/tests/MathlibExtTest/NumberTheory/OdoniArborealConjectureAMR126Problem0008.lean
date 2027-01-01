/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Tests for the Hilbertian and arboreal predicates

`ZMod 2` fails the Hilbertian condition, and `X²` at zero fails separability. Specializing `X² − T`
at `a` gives `X² − a`. For `X² − 2` over `ℚ` with no exclusions, the field returned by
`kill_quadratic` lowers the first splitting-field degree from two to one.
-/

open Polynomial
open MathlibExt.NumberTheory.OdoniArborealConjectureAMR126Problem0008Wanted

example : ¬ IsHilbertian (ZMod 2) := by
  intro h
  obtain ⟨a, ha, _⟩ := h ∅ (by simp) Finset.univ
  exact ha (Finset.mem_univ a)

example : ¬ OdoniIndexOne ((X : ℚ[X]) ^ 2) 0 := by
  intro h
  have hs := (h 1).1
  simp only [Function.iterate_one, comp_X, C_0, sub_zero] at hs
  exact not_isUnit_X (hs.squarefree X (by rw [pow_two]))

example (a : ℚ) :
    MathlibExt.NumberTheory.Arboreal.specialize a
        ((X ^ 2 - C X) : Polynomial (Polynomial (⊥ : IntermediateField ℚ ℚ))) = X ^ 2 - C a := by
  simp [MathlibExt.NumberTheory.Arboreal.specialize, Polynomial.map_pow]

open MathlibExt.NumberTheory.Arboreal in
example : ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ),
    Module.finrank ℚ (X ^ 2 - C (2 : ℚ)).SplittingField = 2 ∧
    Module.finrank E (X ^ 2 - C (2 : E)).SplittingField = 1 := by
  let f : ℚ[X] := X ^ 2 - C 2
  have hm : f.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : f.natDegree = 2 := natDegree_X_pow_sub_C _
  have hir : Irreducible f := irreducible_X_pow_sub_C_of_prime Nat.prime_two (fun x hx ↦ by
    have hn : ¬ IsSquare (2 : ℚ) := by norm_num
    exact hn ⟨x, by simpa only [pow_two] using hx.symm⟩)
  have hζ : (primitiveRoots 2 ℚ).Nonempty :=
    ⟨-1, (mem_primitiveRoots (by decide : 0 < 2)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩
  obtain ⟨E, _, _, _, hkill⟩ := kill_quadratic (Ω := AlgebraicClosure ℚ) ∅ (by simp) f hm hd
  refine ⟨E, finrank_of_isSplittingField_X_pow_sub_C hζ hir f.SplittingField, ?_⟩
  let q : E[X] := X ^ 2 - C 2
  have he : ((f.comp)^[(∅ : Finset (AlgebraicClosure ℚ)).card + 1] X).map
      (algebraMap ℚ E) = q := by simp [f, q, Polynomial.map_pow]
  have hs : q.Separable := separable_X_pow_sub_C 2 (by norm_num) (by norm_num)
  have hne := hkill E (AlgHom.id ℚ E)
  dsimp only at hne
  rw [he] at hne
  simp only [Finset.card_empty, zero_add, Finset.sum_range_one, pow_zero, pow_one] at hne
  have hlt : Module.finrank E q.SplittingField < 2 := by
    have hle := iterate_bound q (monic_X_pow_sub_C _ (by decide)) (natDegree_X_pow_sub_C _) 1
      (by simpa only [Function.iterate_one, comp_X] using hs)
    rw [show (q.comp)^[1] X = q by simp] at hle
    simp only [Finset.sum_range_one, pow_zero, pow_one] at hle
    exact lt_of_le_of_ne hle (fun heq ↦ hne ⟨hs, heq⟩)
  have hpos := Module.finrank_pos (R := E) (M := q.SplittingField)
  change Module.finrank E q.SplittingField = 1
  omega

example : ¬ odoniConjecture := odoniConjecture_refuted
