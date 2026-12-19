/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.LevinReduction
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Composition

/-! Levin reductions: the canonical SAT relation, Levin and Karp reductions, NP-hardness under
Levin reductions, honest maps, promise problems given by relations, and randomized Levin
reductions. -/

open Cslib.Complexity Cslib.SearchProblemsWanted Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

namespace Cslib.Complexity.LevinReductionTests

/-! ### The canonical SAT relation -/

-- `x₀ ∨ ¬x₁`: the witness lists values for the variables in order of occurrence.
example : satRel (encodeCNF [[(0, true), (1, false)]]) [false, false] = true := by decide

example : satRel (encodeCNF [[(0, true), (1, false)]]) [false, true] = false := by decide

-- A missing bit reads as false, and bits past the occurrence list are ignored.
example : satRel (encodeCNF [[(1, false)]]) [] = true := by decide

example : satRel (encodeCNF [[(0, true)]]) [true, false, false] = true := by decide

-- A later occurrence of a variable reads the bit of its first occurrence.
example : satRel (encodeCNF [[(0, true)], [(0, false)]]) [true, false] = false := by decide

-- Positions count literals, repetitions included: in `¬x₀ ∨ ¬x₀ ∨ x₁` the variable `x₁` reads the
-- third bit, not the second.
example : satRel (encodeCNF [[(0, false), (0, false), (1, true)]]) [true, false, true] = true := by
  decide

example : satRel (encodeCNF [[(0, false), (0, false), (1, true)]]) [true, true, false] = false := by
  decide

-- This is not the one-bit-per-variable reading: the assignment `x₀ = x₁ = 1`, written one bit per
-- variable as `[true, true]`, is rejected, as `x₁` reads the missing third bit; written one bit per
-- literal occurrence, `[true, true, true]`, it is accepted.
example : satRel (encodeCNF [[(0, false), (0, false), (1, true)]]) [true, true] = false := by
  decide

example : satRel (encodeCNF [[(0, false), (0, false), (1, true)]]) [true, true, true] = true := by
  decide

-- A bitstring that codes no formula has no witness.
example : satRel [true] [true] = false := by decide

-- The language of the relation is SAT.
example : satRel.language = satDec := language_satRel

example : satRel.language (encodeCNF [[(0, true), (1, false)]]) = true :=
  SearchRel.language_eq_true_iff.mpr ⟨[false, false], by decide⟩

-- A formula with an empty clause has no witness, however long.
example : satRel.language (encodeCNF [[]]) = false := by
  rw [Bool.eq_false_iff, Ne, SearchRel.language_eq_true_iff]
  rintro ⟨v, hv⟩
  change (satVerifier (encodeCNF [[]], v)).ret = true at hv
  rw [satVerifier_some (decodeCNF_encodeCNF _), checkCNF_ret] at hv
  simp at hv

/-! ### Levin and Karp reductions -/

theorem isPolyTime_snd' : IsPolyTime (Prod.snd : List Bool × List Bool → List Bool) :=
  isPolyTime_swap.comp isPolyTime_fst

-- The identity on instances and on witnesses is a Levin reduction from a relation to itself.
theorem isLevinReduction_id (R : SearchRel) : IsLevinReduction R R id Prod.snd Prod.snd :=
  ⟨isPolyTime_id, isPolyTime_snd', isPolyTime_snd', fun _ _ h => h, fun _ _ h => h⟩

-- SAT, with its canonical relation, is NP-hard under Levin reductions.
theorem levinNPHard_satRel : LevinNPHard satRel :=
  ⟨id, Prod.snd, Prod.snd, isLevinReduction_id satRel⟩

-- NP-hardness under Levin reductions gives NP-hardness, here that of SAT.
example : NPHard satDec := language_satRel ▸ levinNPHard_satRel.npHard

-- The instance map of a Levin reduction is a Karp reduction between the languages.
example : PolyManyOneRed satRel.language satDec :=
  language_satRel ▸ LevinRed.polyManyOneRed ⟨id, Prod.snd, Prod.snd, isLevinReduction_id satRel⟩

-- The witness maps matter: forgetting witnesses breaks the forward condition, although the
-- instance map alone is a Karp reduction.
example : ¬ IsLevinReduction satRel satRel id (fun _ => []) (fun _ => []) := by
  rintro ⟨-, -, -, hg, -⟩
  have h := hg (encodeCNF [[(0, true)]]) [true] (by decide)
  revert h
  decide

/-! ### Honest maps -/

example : IsHonest id := ⟨1, one_pos, 0, fun x _ => by simp⟩

-- A constant map is not honest.
example : ¬ IsHonest (fun _ => []) := by
  rintro ⟨δ, hδ, N, hN⟩
  have h := hN (List.replicate (N + 1) true) (by simp)
  have hpos : (0 : ℝ) < ((List.replicate (N + 1) true).length : ℝ) ^ δ :=
    Real.rpow_pos_of_pos (by simp; positivity) δ
  simp only [List.length_nil, CharP.cast_eq_zero] at h
  linarith

/-! ### Promise problems given by relations -/

/-- A relation as a promise problem, with `R_Y = R_N`. -/
def ofRel (R : SearchRel) : PromiseRelations := ⟨R, R, fun _ _ h => h⟩

example (R : SearchRel) : (ofRel R).yes = R.language := rfl

example (R : SearchRel) : (ofRel R).nonNo = R.language := rfl

-- With `R_Y = R_N`, Levin reductions between promise problems are Levin reductions.
example (R₁ R₂ : SearchRel) (f : List Bool → List Bool) (g h : List Bool × List Bool → List Bool) :
    IsPromiseLevinReduction (ofRel R₁) (ofRel R₂) f g h ↔ IsLevinReduction R₁ R₂ f g h :=
  Iff.rfl

/-- Satisfying assignments of at most one bit as yes-witnesses, all of them as non-no witnesses. -/
def shortSat : PromiseRelations where
  yesRel x v := satRel x v && decide (v.length ≤ 1)
  nonNoRel := satRel
  yesRel_subset x v h := by simp_all

-- `x₀ ∧ x₁` has a satisfying assignment but none of one bit: it is a non-no instance that is not
-- a yes-instance.
example : shortSat.yes (encodeCNF [[(0, true)], [(1, true)]]) = false := by
  rw [Bool.eq_false_iff, Ne, PromiseRelations.yes, SearchRel.language_eq_true_iff]
  rintro ⟨v, hv⟩
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · revert hv; decide
  · revert hv; cases b <;> decide
  · simp [shortSat] at hv

example : shortSat.nonNo (encodeCNF [[(0, true)], [(1, true)]]) = true :=
  SearchRel.language_eq_true_iff.mpr ⟨[true, true], by decide⟩

example (P : PromiseRelations) : IsPromiseLevinReduction P P id Prod.snd Prod.snd :=
  ⟨isPolyTime_id, isPolyTime_snd', isPolyTime_snd', fun _ _ h => h, fun _ _ h => h⟩

/-! ### Randomized Levin reductions -/

-- The second of three components, the third of any encoded type, is polynomial-time.
theorem isPolyTime_second {β : Type} [MetaMathlibExt.BitstringEncoding β] :
    IsPolyTime (fun p : List Bool × List Bool × β => p.2.1) := by
  apply polyEncoded ((polyField false true).comp (polyField true false))
  rintro ⟨x, w, r⟩
  change field true false (field false true
    (delimit (bitEncode x) ++ (delimit (bitEncode w) ++ bitEncode r))) = bitEncode w
  simp [field_delimit]

-- The identity, using no randomness, is a randomized Levin reduction with error `0` from any
-- promise problem given by relations to itself.
example (P : PromiseRelations) :
    IsRandomizedLevinReduction P P 0 0 0 Prod.fst (fun p => p.2.1) (fun p => p.2.1) := by
  refine ⟨isPolyTime_fst, isPolyTime_second, isPolyTime_second, fun x w hxw => ?_, fun x hx => ?_⟩
  · simp +contextual [hxw]
  · simp [hx]

theorem ncard_le_two_pow {n : ℕ} (S : Set (Fin n → Bool)) : (S.ncard : ℝ) ≤ 2 ^ n := by
  have h := Set.ncard_le_ncard (Set.subset_univ S)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h
  exact_mod_cast h

-- A negative error cannot be met on a yes-instance: no randomized Levin reduction has error `-1`
-- from a promise problem with a yes-instance.
example (P₂ : PromiseRelations) (ℓ m : Polynomial ℕ) (f : List Bool × List Bool → List Bool)
    (g : List Bool × List Bool × List Bool → List Bool)
    (h : List Bool × List Bool × List Bool × List Bool → List Bool) :
    ¬ IsRandomizedLevinReduction (ofRel satRel) P₂ (-1) ℓ m f g h := by
  rintro ⟨-, -, -, hyes, -⟩
  have hx := (hyes (encodeCNF []) [] (by decide)).trans (ncard_le_two_pow _)
  have hpos : (0 : ℝ) < 2 ^ ℓ.eval (encodeCNF []).length := by positivity
  linarith

end Cslib.Complexity.LevinReductionTests
