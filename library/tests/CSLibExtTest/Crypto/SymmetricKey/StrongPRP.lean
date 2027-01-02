/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.SymmetricKey.StrongPRP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode

/-!
# Tests for strong pseudorandom permutations

The two-sided oracle answers forward queries with the permutation and inverse queries with its
inverse, queries decode by their direction bit, a distinguisher that checks an inverse query
against a forward one, or makes no query, has advantage zero, the class of efficient two-sided
distinguishers is not empty, and a strong pseudorandom permutation is a block cipher.
-/

namespace Cslib.Crypto.BlockCipher.StrongPRPTest

open Cslib.Crypto.BlockCipher Cslib.Crypto.Framework
open Cslib.Crypto.PRF (OracleComp)
open MetaMathlibExt.ComplexityTheory

/-- Forward queries are answered by the permutation and inverse queries by its inverse. -/
example {X : Type} (π : Equiv.Perm X) (x y : X) :
    twoSidedOracle π (.inl x) = π x ∧ twoSidedOracle π (.inr y) = π.symm y :=
  ⟨rfl, rfl⟩

/-- The first bit of a query gives its direction; the empty string is a forward query. -/
example : decodeTwoSidedQuery 2 [true, true, false] = .inr ![true, false] ∧
    decodeTwoSidedQuery 2 [false, true] = .inl ![true, false] ∧
    decodeTwoSidedQuery 1 [] = .inl ![false] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [decodeTwoSidedQuery] <;> simp <;> funext i <;>
    fin_cases i <;> rfl

/-- Querying the inverse oracle at a forward answer returns the forward query. -/
example {X : Type} [DecidableEq X] (π : Equiv.Perm X) (x : X) :
    (OracleComp.query (.inl x) fun y => OracleComp.query (.inr y) fun x' =>
      OracleComp.done (decide (x' = x)) : OracleComp (X ⊕ X) X Bool).run (twoSidedOracle π) =
        true := by
  simp [OracleComp.run, twoSidedOracle]

/-- A distinguisher that makes no query has advantage zero. -/
example {K X : Type} [Fintype K] [Nonempty K] [Fintype X] [DecidableEq X]
    (F : K → Equiv.Perm X) (c : Bool) :
    sprpAdvantage (S := Unit) F (fun _ => OracleComp.done c) = 0 := by
  simp only [sprpAdvantage, sprpReal, sprpRand, advantage, OracleComp.run]
  erw [PMF.map_const, PMF.map_const, sub_self, abs_zero]

/-- The distinguisher that makes no query and accepts is efficient, so the class of efficient
two-sided distinguishers is not empty. -/
example (b : ℕ → ℕ) (coins : Polynomial ℕ) :
    PPTTwoSided b coins fun _ _ => OracleComp.done true :=
  ⟨0, fun _ => [], fun _ => true, Cslib.Complexity.PolynomialEncoding.isPolyTime_fun_const _,
    Cslib.Complexity.PolynomialEncoding.isPolyTime_fun_const _, fun _ _ _ => by
      simp [OracleComp.run, Cslib.Complexity.Classes.evalOracle]⟩

/-- A strong pseudorandom permutation is a block cipher. -/
example (κ b : ℕ → ℕ) (F : CipherFamily κ b) (h : IsStrongPRP κ b F) :
    IsUniformBlockCipher κ b F :=
  h.1

end Cslib.Crypto.BlockCipher.StrongPRPTest
