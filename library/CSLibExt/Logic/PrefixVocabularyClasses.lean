/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.PrefixVocabulary

/-!
# Prefix decomposition and coded satisfiability

`FirstOrder.Language.PrenexFormula.quantifyPrefix` applies an outermost-to-innermost quantifier
word to a matrix.

## Main results

- `FirstOrder.Language.prefixVocabularyClass_characterization` characterizes class membership
  by quantifier-free matrices and expresses decidable satisfiability on their structural codes.

## References

- Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997,
  pp. 6–8, Definition 1.3.1, doi:10.1007/978-3-642-59207-2; Grädel, *Decidable fragments of
  first-order and fixed-point logic*, slide “Prefix-vocabulary classes”.
-/

public section

namespace FirstOrder.Language

/-- Apply a quantifier word, in outermost-to-innermost order, to a matrix. -/
@[expose] def PrenexFormula.quantifyPrefix {L : Language} {α : Type*} :
    (qs : List PrenexQuantifier) → {n : ℕ} →
      PrenexFormula L α (qs.length + n) → PrenexFormula L α n
  | [], _, φ => by simpa only [List.length_nil, Nat.zero_add] using φ
  | q :: qs, n, φ =>
      .quant q (quantifyPrefix qs (n := n + 1)
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using φ))

private theorem quantifierFree_outerPrefix {L : Language} {α : Type*} {n : ℕ}
    (φ : PrenexFormula L α n) (h : φ.IsQuantifierFree) : φ.outerPrefix = [] := by
  cases φ <;> simp_all [PrenexFormula.IsQuantifierFree, PrenexFormula.outerPrefix]

private theorem formula_cast_property {L : Language} {α : Type*} {β : Sort*}
    (P : ∀ {k : ℕ}, PrenexFormula L α k → β) {m n : ℕ} (e : m = n)
    (φ : PrenexFormula L α m) (h : PrenexFormula L α m = PrenexFormula L α n) :
    P (cast h φ) = P φ := by
  subst n
  rfl

private theorem quantifyPrefix_properties {L : Language} {α : Type*}
    (qs : List PrenexQuantifier) {n : ℕ} (φ : PrenexFormula L α (qs.length + n))
    (h : φ.IsQuantifierFree) :
    (φ.quantifyPrefix qs).IsPrenex ∧ (φ.quantifyPrefix qs).outerPrefix = qs ∧
      (φ.quantifyPrefix qs).UsesEquality = φ.UsesEquality ∧
      Cslib.Logic.FOL.formulaSymbols (φ.quantifyPrefix qs).toBoundedFormula =
        Cslib.Logic.FOL.formulaSymbols φ.toBoundedFormula := by
  induction qs generalizing n with
  | nil =>
      simp only [PrenexFormula.quantifyPrefix, eq_mp_eq_cast,
        formula_cast_property _ (Nat.zero_add n),
        formula_cast_property (fun φ => Cslib.Logic.FOL.formulaSymbols φ.toBoundedFormula)
          (Nat.zero_add n)]
      exact ⟨PrenexFormula.IsPrenex.matrix h, quantifierFree_outerPrefix φ h,
        trivial, trivial⟩
  | cons q qs ih =>
      have e : (q :: qs).length + n = qs.length + (n + 1) := by
        simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      have hi := ih (n := n + 1)
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using φ)
        (by simpa only [eq_mp_eq_cast, eq_mpr_eq_cast, formula_cast_property _ e] using h)
      refine ⟨PrenexFormula.IsPrenex.quant hi.1, ?_, ?_, ?_⟩
      · simpa only [PrenexFormula.quantifyPrefix, PrenexFormula.outerPrefix] using
          congrArg (List.cons q) hi.2.1
      · simpa only [PrenexFormula.quantifyPrefix, PrenexFormula.UsesEquality,
          eq_mp_eq_cast, eq_mpr_eq_cast, formula_cast_property _ e] using hi.2.2.1
      · cases q <;>
          simpa only [PrenexFormula.quantifyPrefix, PrenexFormula.toBoundedFormula,
            BoundedFormula.ex, BoundedFormula.not, Cslib.Logic.FOL.formulaSymbols,
            Set.union_empty, eq_mp_eq_cast,
            formula_cast_property (fun φ => Cslib.Logic.FOL.formulaSymbols φ.toBoundedFormula) e]
            using hi.2.2.2

private theorem prenex_decomposition {L : Language} {α : Type*} {n : ℕ}
    (φ : PrenexFormula L α n) (h : φ.IsPrenex) :
    ∃ (qs : List PrenexQuantifier) (matrix : PrenexFormula L α (qs.length + n)),
      φ = matrix.quantifyPrefix qs ∧ matrix.IsQuantifierFree := by
  induction h with
  | @matrix n φ h =>
      refine ⟨[], by simpa only [List.length_nil, Nat.zero_add] using φ, ?_, ?_⟩
      · simp only [PrenexFormula.quantifyPrefix, eq_mp_eq_cast, eq_mpr_eq_cast,
          cast_cast, cast_eq]
      · simpa only [eq_mpr_eq_cast,
          formula_cast_property PrenexFormula.IsQuantifierFree (Nat.zero_add n).symm] using h
  | @quant n q φ h ih =>
      obtain ⟨qs, matrix, rfl, hm⟩ := ih
      have e : qs.length + (n + 1) = (q :: qs).length + n := by
        simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
      refine ⟨q :: qs,
        by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using matrix, ?_, ?_⟩
      · simp only [PrenexFormula.quantifyPrefix, eq_mp_eq_cast, eq_mpr_eq_cast,
          cast_cast, cast_eq]
      · simpa only [eq_mp_eq_cast, eq_mpr_eq_cast, formula_cast_property _ e] using hm

/-- **Prefix decomposition and coded satisfiability.**
A sentence belongs to a class precisely when it is an allowed finite quantifier prefix applied to a
quantifier-free matrix, whose distinct relation and function symbols satisfy the bounds at every
arity and whose equality atoms are permitted. Over `prefixVocabularyLanguage`, with natural-numbered
relation and function symbols at each arity, satisfiability in the class is decidable exactly when a
multi-stack machine decides a predicate on natural numbers that accepts each class member's
structural code exactly when that sentence is satisfiable. No correctness condition is imposed on
other inputs. Starred blocks may be empty, an unrestricted prefix accepts every word, and an
infinite vocabulary bound imposes no restriction. Arity zero is specified separately from the
conventional lists indexed by positive arities.

Sources: Börger, Grädel and Gurevich, *The Classical Decision Problem*, Springer, 1997,
pp. 6–8, Definition 1.3.1, doi:10.1007/978-3-642-59207-2; Grädel, *Decidable fragments of
first-order and fixed-point logic*, slide “Prefix-vocabulary classes”. -/
public theorem prefixVocabularyClass_characterization (C : PrefixVocabularyClass) :
    (∀ (L : Language) (φ : PrenexFormula L Empty 0),
      C.Contains φ ↔
        ∃ (qs : List PrenexQuantifier) (matrix : PrenexFormula L Empty qs.length),
          φ = matrix.quantifyPrefix qs (n := 0) ∧
          matrix.IsQuantifierFree ∧
          C.AllowsPrefix qs ∧
          (matrix.UsesEquality → C.allowsEquality = true) ∧
          (∀ n, {r : Σ k, L.Relations k |
            Sum.inr r ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ r.1 = n}.encard
              ≤ C.relationBound n) ∧
          (∀ n, {f : Σ k, L.Functions k |
            Sum.inl f ∈ Cslib.Logic.FOL.formulaSymbols matrix.toBoundedFormula ∧ f.1 = n}.encard
              ≤ C.functionBound n)) ∧
    (C.HasDecidableSatisfiability ↔
      ∃ accepts : ℕ → Prop,
        Cslib.Decidability.TM2Decidable accepts ∧
        ∀ (qs : List PrenexQuantifier)
          (matrix : PrenexFormula prefixVocabularyLanguage Empty qs.length),
          matrix.IsQuantifierFree → C.Contains (matrix.quantifyPrefix qs (n := 0)) →
            (accepts (matrix.quantifyPrefix qs (n := 0)).prefixVocabularyCode ↔
              ({(matrix.quantifyPrefix qs (n := 0)).toBoundedFormula} :
                prefixVocabularyLanguage.Theory).IsSatisfiable))
    := by
  constructor
  · intro L φ
    constructor
    · rintro ⟨hp, hqs, he, hr, hf⟩
      obtain ⟨qs, matrix, rfl, hm⟩ := prenex_decomposition φ hp
      obtain ⟨_, hprefix, hequality, hsymbols⟩ := quantifyPrefix_properties qs (n := 0) matrix hm
      exact ⟨qs, matrix, rfl, hm, hprefix ▸ hqs, hequality ▸ he,
        hsymbols ▸ hr, hsymbols ▸ hf⟩
    · rintro ⟨qs, matrix, rfl, hm, hqs, he, hr, hf⟩
      obtain ⟨hp, hprefix, hequality, hsymbols⟩ := quantifyPrefix_properties qs (n := 0) matrix hm
      exact ⟨hp, hprefix.symm ▸ hqs, hequality.symm ▸ he,
        hsymbols.symm ▸ hr, hsymbols.symm ▸ hf⟩
  · constructor
    · rintro ⟨accepts, hdec, hcorrect⟩
      exact ⟨accepts, hdec, fun qs matrix _ hmem => hcorrect _ hmem⟩
    · rintro ⟨accepts, hdec, hcorrect⟩
      refine ⟨accepts, hdec, fun φ hmem => ?_⟩
      obtain ⟨qs, matrix, rfl, hm⟩ := prenex_decomposition φ hmem.1
      exact hcorrect qs matrix hm hmem


end FirstOrder.Language
