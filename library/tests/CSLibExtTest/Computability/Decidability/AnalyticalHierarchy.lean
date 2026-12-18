/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.AnalyticalHierarchy

/-! # Tests for the analytical hierarchy -/

namespace CSLibExtTest.Computability.AnalyticalHierarchy

open Cslib.Decidability

/-- A paired query selects the indicated oracle, not the first oracle or the query index. -/
example : tupleOracle (fun (i : Fin 2) n => 100 * i.val + n) (Nat.pair 1 7) = some 107 := by
  exact tupleOracle_pair _ ⟨1, by decide⟩ 7

private def mixed (c : OracleMatrix 3 2) : AnalyticalFormula 0 1 :=
  .existsFun (.forallNat (.existsFun (.forallFun (.atom c true))))

/-- An intervening number quantifier does not split an existential function block. -/
example (c : OracleMatrix 3 2) :
    (mixed c).functionPrefix = [.existsQ, .existsQ, .forallQ] ∧
    FunctionQuantifier.alternations (mixed c).functionPrefix = 1 :=
  ⟨rfl, rfl⟩

/-- The reduced prefix in the preceding test witnesses membership at level Σ¹₂. -/
example (c : OracleMatrix 3 2) :
    IsAnalyticalSigma 2 (fun x => (mixed c).Realize Fin.elim0 (fun _ => x)) :=
  ⟨mixed c, rfl, rfl, fun _ => Iff.rfl⟩

/-- Neither quantifier is erased in the semantics, and the number binder extends the
number tuple independently of the function tuple. -/
example (c : OracleMatrix 1 2) (x : ℕ) :
    (AnalyticalFormula.existsFun (.forallNat (.atom c true))).Realize Fin.elim0 (fun _ => x) ↔
      ∃ f : ℕ → ℕ, ∀ n : ℕ, 1 ∈ oracleEval (tupleOracle (Fin.cons f Fin.elim0)) c.code
        (Encodable.encode (List.ofFn (Fin.cons n (fun _ : Fin 1 => x)))) :=
  Iff.rfl

/-- A matrix must give a Boolean answer even with an arbitrary function argument. -/
example (c : OracleMatrix 1 1) (f : ℕ → ℕ) (x : ℕ) :
    (AnalyticalFormula.atom c false).Realize (fun _ => f) (fun _ => x) ∨
    (AnalyticalFormula.atom c true).Realize (fun _ => f) (fun _ => x) := by
  obtain ⟨b, hb⟩ := c.total (fun _ => f) (fun _ => x)
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

/-- A universal block is counted separately from an existential block, even with a
number existential placed between the universal function binders. -/
example (c : OracleMatrix 3 2) :
    IsAnalyticalPi 2 (fun x =>
      (AnalyticalFormula.forallFun (.existsNat (.forallFun (.existsFun (.atom c false))))).Realize
        Fin.elim0 (fun _ => x)) :=
  ⟨.forallFun (.existsNat (.forallFun (.existsFun (.atom c false)))), rfl, rfl, fun _ => Iff.rfl⟩

/-- An arithmetical universal predicate already belongs at analytical level zero. -/
example {P : ℕ → Prop} (h : IsPi 1 P) : IsAnalyticalSigma 0 P :=
  (isAnalyticalSigma_zero_iff_pi P).mpr ⟨1, h⟩

/-- With a total Boolean matrix, a function universal over a number existential that accepts
on output `0` holds exactly when the dual formula, a function existential over a number
universal that accepts on output `1`, fails. -/
example (c : OracleMatrix 1 2) (x : ℕ) :
    (AnalyticalFormula.forallFun (.existsNat (.atom c false))).Realize Fin.elim0 (fun _ => x) ↔
      ¬ (AnalyticalFormula.existsFun (.forallNat (.atom c true))).Realize Fin.elim0
        (fun _ => x) := by
  have key : ∀ f a, (AnalyticalFormula.atom c false).Realize f a ↔
      ¬ (AnalyticalFormula.atom c true).Realize f a := by
    intro f a
    obtain ⟨b, hb⟩ := c.total f a
    cases b
    · exact ⟨fun h0 h1 => absurd (Part.mem_unique h0 h1) (by decide), fun _ => hb⟩
    · exact ⟨fun h0 => absurd (Part.mem_unique hb h0) (by decide), fun h1 => absurd hb h1⟩
  constructor
  · rintro h ⟨g, hg⟩
    obtain ⟨n, hn⟩ := h g
    exact (key _ _).mp hn (hg n)
  · intro h g
    by_contra hne
    exact h ⟨g, fun n => by_contra fun h1 => hne ⟨n, (key _ _).mpr h1⟩⟩

/-- A query for a missing function receives the designated zero answer. -/
example : tupleOracle (fun (_ : Fin 1) n => n) (Nat.pair 1 5) = some 0 := by
  simp [tupleOracle, Nat.unpair_pair]

/-- A Σ-complete target belongs to the class and receives an injective reduction from
another same-level predicate. The target need not be a particular known complete set. -/
example {n : ℕ} {P Q : ℕ → Prop} (hP : IsAnalyticalSigmaComplete n P)
    (hQ : IsAnalyticalSigma n Q) : IsAnalyticalSigma n P ∧ OneOneReducible Q P :=
  ⟨hP.1, hP.2 Q hQ⟩

/-- A Π-complete target likewise belongs to the class and receives the reduction. -/
example {n : ℕ} {P Q : ℕ → Prop} (hP : IsAnalyticalPiComplete n P)
    (hQ : IsAnalyticalPi n Q) : IsAnalyticalPi n P ∧ OneOneReducible Q P :=
  ⟨hP.1, hP.2 Q hQ⟩

end CSLibExtTest.Computability.AnalyticalHierarchy
