/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.AckermannReduction

/-!
# Tests of Ackermann's reduction

Examples in `CSLibExtTest.TheoryOfComputation.AckermannReduction` apply
`Cslib.Logic.AckermannWanted.ackermann_reduction` to functional congruence, an inconsistent
combination of equal arguments and unequal results, and nested applications with distinct
results in a two-element structure. They check validity, unsatisfiability, and satisfiability
of the corresponding constrained equality formulas.

## Main results

* `CSLibExtTest.TheoryOfComputation.AckermannReduction.functional_congruence`: the
  constrained flattening of unary functional congruence is valid.

## References

* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016, Chapter 4 (Equality Logic and Uninterpreted Functions).
* R. E. Bryant, S. German and M. N. Velev, "Processor verification using efficient reductions
  of the logic of uninterpreted functions to propositional logic", ACM Transactions on
  Computational Logic 2(1):93-134, 2001, Section 4.3.1, `https://arxiv.org/abs/cs/9910014`.
-/

namespace CSLibExtTest.TheoryOfComputation.AckermannReduction

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cslib.Logic.Ackermann
open Cslib.Logic.AckermannWanted

private abbrev language : Language := ⟨fun _ => Unit, fun _ => Empty⟩

private noncomputable instance : ∀ n, DecidableEq (language.Functions n) :=
  fun _ => inferInstanceAs (DecidableEq Unit)

private def app (t : language.Term (Fin 2)) : language.Term (Fin 2) :=
  .func () (fun _ : Fin 1 => t)

private def x : language.Term (Fin 2) := .var 0

private def y : language.Term (Fin 2) := .var 1

private def congruence : UFFormula language (Fin 2) :=
  .imp (.equal x y) (.equal (app x) (app y))

private theorem congruence_valid : UFValid congruence := by
  intro D _ _ v
  change v 0 = v 1 →
    funMap (L := language) () (fun _ : Fin 1 => v 0) =
      funMap (L := language) () (fun _ : Fin 1 => v 1)
  intro h
  rw [h]

/-- `CSLibExtTest.TheoryOfComputation.AckermannReduction.functional_congruence` checks
validity of constrained unary functional congruence for any language with decidable equality
of function symbols at each arity and any two variables. -/
public theorem functional_congruence {L : Language} [∀ n, DecidableEq (L.Functions n)]
    {α : Type} (f : L.Functions 1) (a b : α) :
    let φ : UFFormula L α := .imp (.equal (.var a) (.var b))
      (.equal (.func f (fun _ => .var a)) (.func f (fun _ => .var b)))
    EqValid (.imp (EqFormula.conj φ.ackermannConstraints) φ.flat) := by
  apply (ackermann_reduction _).1.mp
  intro D _ _ v h
  change v a = v b at h
  change funMap f (fun _ : Fin 1 => v a) = funMap f (fun _ : Fin 1 => v b)
  rw [h]

example : EqValid (.imp (EqFormula.conj congruence.ackermannConstraints) congruence.flat) :=
  (ackermann_reduction congruence).1.mp congruence_valid

private def inconsistent : UFFormula language (Fin 2) :=
  .imp (.imp (.equal x y) (.imp (.imp (.equal (app x) (app y)) .falsum) .falsum)) .falsum

private theorem inconsistent_unsat : ¬ UFSat inconsistent := by
  rintro ⟨D, hD, str, v, hv⟩
  let := hD
  let := str
  change ¬ (v 0 = v 1 → ¬ (funMap (L := language) () (fun _ : Fin 1 => v 0) =
    funMap (L := language) () (fun _ : Fin 1 => v 1)) → False) at hv
  apply hv
  intro h hn
  apply hn
  rw [h]

example : ¬ EqSat (.and inconsistent.flat (EqFormula.conj inconsistent.ackermannConstraints)) :=
  fun h => inconsistent_unsat ((ackermann_reduction inconsistent).2.mpr h)

private def nested : UFFormula language (Fin 2) :=
  .imp (.equal (app (app x)) (app (app y))) .falsum

@[instance_reducible]
private noncomputable def boolStructure : language.Structure Bool where
  funMap := fun {n} _ xs => if h : 0 < n then xs ⟨0, h⟩ else false
  RelMap := fun r => nomatch r

private theorem nested_sat : UFSat nested := by
  let : language.Structure Bool := boolStructure
  refine ⟨Bool, inferInstance, boolStructure, fun i => decide (i = 1), ?_⟩
  change false ≠ true
  decide

example : EqSat (.and nested.flat (EqFormula.conj nested.ackermannConstraints)) :=
  (ackermann_reduction nested).2.mp nested_sat

private def nestedCongruence : UFFormula language (Fin 2) :=
  .imp (.equal x y) (.equal (app (app x)) (app (app y)))

private theorem nestedCongruence_valid : UFValid nestedCongruence := by
  intro D _ _ v
  change x.realize v = y.realize v → (app (app x)).realize v = (app (app y)).realize v
  intro h
  change v 0 = v 1 at h
  simp only [app, Term.realize, x, y, h]

example : EqValid (.imp (EqFormula.conj nestedCongruence.ackermannConstraints)
    nestedCongruence.flat) :=
  (ackermann_reduction nestedCongruence).1.mp nestedCongruence_valid

end CSLibExtTest.TheoryOfComputation.AckermannReduction
