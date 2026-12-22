/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MarkovLogicNetwork
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for finite relational Markov logic networks

A concrete non-degenerate instance over a two-element domain with two unary predicates
and two formulas of opposite weight signs, checking cardinalities, both indicator and
potential branches, both weight-sign implications, normalization and the Gibbs-to-Markov
corollary.

A second instance pairs a two-atom implication with a closed universal formula,
checking supports through `imp` and `all`, the empty supports of `falsum` and `equal`,
one concrete adjacency and one non-adjacency in the resulting graph with edges, a
two-atom clique, the unique grounding of the closed formula and the Gibbs-to-Markov
corollary on that graph.
-/

namespace CSLibExtTest.ComputerScience.MarkovLogicNetwork

open Cslib.MachineLearning.GraphicalModels.MarkovLogicNetwork

/-- Two unary predicates. -/
private def arity0 : Fin 2 → ℕ := fun _ => 1

/-- The atomic formula `P₀(x₀)`. -/
private def atomP0 : ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1) :=
  FirstOrder.Language.BoundedFormula.rel (Sum.inl ⟨0, rfl⟩)
    (fun _ => FirstOrder.Language.Term.var (Sum.inl 0))

/-- The atomic formula `P₁(x₀)`. -/
private def atomP1 : ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1) :=
  FirstOrder.Language.BoundedFormula.rel (Sum.inl ⟨1, rfl⟩)
    (fun _ => FirstOrder.Language.Term.var (Sum.inl 0))

/-- One atomic formula per predicate. -/
private def F0 : (i : Fin 2) →
    ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1) :=
  fun i => if i = 0 then atomP0 else atomP1

/-- Opposite-sign weights. -/
private def w0 : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

/-- The world where exactly the `P₀` atoms hold. -/
private def x1 : Atom (Fin 2) (Fin 2) arity0 → Bool := fun a => a.1 == 0

/-- Both formulas use exactly their free variable. -/
private theorem hfree0 : ∀ i : Fin 2, (F0 i).freeVarFinset = Finset.univ := by decide

open scoped Classical in
/-- The `P₀` grounding holds in `x1`. -/
private theorem ind_P0 : indicator arity0 atomP0 (fun _ => (0 : Fin 2)) x1 = 1 := by
  have e : indicator arity0 atomP0 (fun _ => (0 : Fin 2)) x1 =
      (if (letI := namedStructure arity0 x1; atomP0.Realize (fun _ => (0 : Fin 2))) then (1 : ℕ)
        else 0) := rfl
  have hR : (letI := namedStructure arity0 x1; atomP0.Realize (fun _ => (0 : Fin 2))) := rfl
  rw [e, ite_eq_left hR]

open scoped Classical in
/-- The `P₁` grounding fails in `x1`. -/
private theorem ind_P1 : indicator arity0 atomP1 (fun _ => (0 : Fin 2)) x1 = 0 := by
  have e : indicator arity0 atomP1 (fun _ => (0 : Fin 2)) x1 =
      (if (letI := namedStructure arity0 x1; atomP1.Realize (fun _ => (0 : Fin 2))) then (1 : ℕ)
        else 0) := rfl
  have hnR : ¬(letI := namedStructure arity0 x1; atomP1.Realize (fun _ => (0 : Fin 2))) :=
    fun h => Bool.noConfusion h
  rw [e, ite_eq_right hnR]

/-- The two-atom implication `P₀(x₀) → P₁(x₀)`. -/
private def impForm : ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1) :=
  FirstOrder.Language.BoundedFormula.imp atomP0 atomP1

/-- The body of the closed formula: `P₀(x)` with `x` bound. -/
private def allBody :
    ((relationalLanguage arity0).withConstants (Fin 2)).BoundedFormula (Fin 0) (0 + 1) :=
  FirstOrder.Language.BoundedFormula.rel (Sum.inl ⟨0, rfl⟩)
    (fun _ => FirstOrder.Language.Term.var (Sum.inr 0))

/-- The closed formula `∀ x, P₀(x)`. -/
private def closedForm :
    ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 0) :=
  FirstOrder.Language.BoundedFormula.all allBody

/-- One free variable for the implication, none for the closed formula. -/
private def k1 : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0

/-- The implication and the closed formula. -/
private def F1 : (i : Fin 2) →
    ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin (k1 i))
  | 0 => impForm
  | 1 => closedForm

/-- Opposite-sign weights. -/
private def w1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

/-- Both formulas use exactly their free variables. -/
private theorem hfree1 : ∀ i : Fin 2, (F1 i).freeVarFinset = Finset.univ := by decide

/-- The ground atom `P₀(0)`. -/
private def a00 : Atom (Fin 2) (Fin 2) arity0 := ⟨0, fun _ => 0⟩

/-- The ground atom `P₀(1)`. -/
private def a01 : Atom (Fin 2) (Fin 2) arity0 := ⟨0, fun _ => 1⟩

/-- The ground atom `P₁(0)`. -/
private def a10 : Atom (Fin 2) (Fin 2) arity0 := ⟨1, fun _ => 0⟩

/-- The ground atom `P₁(1)`. -/
private def a11 : Atom (Fin 2) (Fin 2) arity0 := ⟨1, fun _ => 1⟩

/-- Four ground atoms: two predicates over a two-element domain. -/
example : Fintype.card (Atom (Fin 2) (Fin 2) arity0) = 4 := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  have hcard := H.1
  have hRHS : (∑ r : Fin 2, Fintype.card (Fin 2) ^ arity0 r) = 4 := by decide
  rw [hRHS] at hcard
  exact hcard

/-- Sixteen Boolean worlds over four atoms. -/
example : Fintype.card (Atom (Fin 2) (Fin 2) arity0 → Bool) = 16 := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  have hcard := H.2.1
  have h4 : Fintype.card (Atom (Fin 2) (Fin 2) arity0) = 4 := by
    have hcard1 := H.1
    have hRHS : (∑ r : Fin 2, Fintype.card (Fin 2) ^ arity0 r) = 4 := by decide
    rw [hRHS] at hcard1
    exact hcard1
  have hpow : ((2 : ℕ) ^ 4 = 16) := rfl
  rw [h4, hpow] at hcard
  exact hcard

/-- Two groundings per formula over a two-element domain. -/
example : Fintype.card (Fin 1 → Fin 2) = 2 := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  have h := H.2.2.1 0
  have hRHS : Fintype.card (Fin 2) ^ (fun _ => 1) (0 : Fin 2) = 2 := by decide
  rw [hRHS] at h
  exact h

/-- Potential case split at a true grounding. -/
example : Real.exp (w0 0 * indicator arity0 atomP0 (fun _ => (0 : Fin 2)) x1)
    = (if indicator arity0 atomP0 (fun _ => (0 : Fin 2)) x1 = 1 then Real.exp (w0 0) else 1) := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  set j : Σ i : Fin 2, Fin ((fun _ => 1) i) → Fin 2 := ⟨0, fun _ => 0⟩
  have h := H.2.2.2.2.2.1 j x1
  dsimp only at h
  have hw : w0 j.1 = w0 0 := rfl
  have hF : F0 j.1 = atomP0 := rfl
  have hv : j.2 = (fun _ => (0 : Fin 2)) := rfl
  simp only [hw, hF, hv] at h
  exact h

/-- A true grounding contributes the exponential weight. -/
example : Real.exp (w0 0 * indicator arity0 atomP0 (fun _ => (0 : Fin 2)) x1)
    = Real.exp (w0 0) := by
  rw [ind_P0]
  simp

/-- Potential case split at a false grounding. -/
example : Real.exp (w0 1 * indicator arity0 atomP1 (fun _ => (0 : Fin 2)) x1)
    = (if indicator arity0 atomP1 (fun _ => (0 : Fin 2)) x1 = 1 then Real.exp (w0 1) else 1) := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  set j : Σ i : Fin 2, Fin ((fun _ => 1) i) → Fin 2 := ⟨1, fun _ => 0⟩
  have h := H.2.2.2.2.2.1 j x1
  dsimp only at h
  have hw : w0 j.1 = w0 1 := rfl
  have hF : F0 j.1 = atomP1 := rfl
  have hv : j.2 = (fun _ => (0 : Fin 2)) := rfl
  simp only [hw, hF, hv] at h
  exact h

/-- A false grounding contributes the neutral potential. -/
example : Real.exp (w0 1 * indicator arity0 atomP1 (fun _ => (0 : Fin 2)) x1) = 1 := by
  rw [ind_P1]
  simp

/-- Both weight-sign implications on `1` and `-1`. -/
example : 1 < Real.exp 1 ∧ Real.exp (-1) < 1 := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  have h := H.2.2.2.2.2.2.1
  have hw0 : w0 0 = 1 := rfl
  have hw1 : w0 1 = -1 := rfl
  have hpos : (0 : ℝ) < w0 0 := by
    rw [hw0]
    exact zero_lt_one
  have hneg : w0 (1 : Fin 2) < 0 := by
    rw [hw1]
    exact neg_lt_zero.mpr zero_lt_one
  constructor
  · have e := (h 0).1 hpos
    rw [hw0] at e
    exact e
  · have e := (h 1).2 hneg
    rw [hw1] at e
    exact e

/-- The concrete distribution is normalized. -/
example : (∑ x : Atom (Fin 2) (Fin 2) arity0 → Bool,
    Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
      indicator arity0 (F0 i) v x)
      / ∑ y : Atom (Fin 2) (Fin 2) arity0 → Bool,
        Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
          indicator arity0 (F0 i) v y)) = 1 := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  exact H.2.2.2.2.2.2.2.2.2.2.1

/-- The concrete distribution is strictly positive. -/
example : ∀ x : Atom (Fin 2) (Fin 2) arity0 → Bool, 0 <
    (Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
        indicator arity0 (F0 i) v x)
      / ∑ y : Atom (Fin 2) (Fin 2) arity0 → Bool,
        Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
          indicator arity0 (F0 i) v y)) := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  exact H.2.2.2.2.2.2.2.2.2.1

/-- Gibbs factorization yields the global Markov property on the instance. -/
example : Cslib.MachineLearning.GraphicalModels.GlobalMarkov
    (groundGraph fun j : Σ i : Fin 2, Fin ((fun _ => 1) i) → Fin 2 =>
      atomSupport arity0 (F0 j.1) j.2 Fin.elim0)
    (fun x : Atom (Fin 2) (Fin 2) arity0 → Bool =>
      Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
        indicator arity0 (F0 i) v x)
        / ∑ y : Atom (Fin 2) (Fin 2) arity0 → Bool,
          Real.exp (∑ i : Fin 2, w0 i * ∑ v : Fin ((fun _ => 1) i) → Fin 2,
            indicator arity0 (F0 i) v y)) := by
  have H := gibbsFactorization_probability arity0 (fun _ => 1) F0 hfree0 w0
  exact Cslib.MachineLearning.GraphicalModels.globalMarkov_of_gibbsFactorization
    H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Support through `imp`: the implication grounding mentions both atoms. -/
example : atomSupport arity0 impForm (fun _ => (0 : Fin 2)) Fin.elim0 = {a00, a10} := by
  decide

/-- Support through `all`: the closed grounding mentions every `P₀` instance. -/
example : atomSupport arity0 closedForm Fin.elim0 Fin.elim0 = {a00, a01} := by
  decide

/-- `falsum` has empty support. -/
example : atomSupport arity0
    (FirstOrder.Language.BoundedFormula.falsum :
      ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1))
    (fun _ => (0 : Fin 2)) Fin.elim0 = ∅ := rfl

/-- `equal` has empty support. -/
example : atomSupport arity0
    (FirstOrder.Language.BoundedFormula.equal
      (FirstOrder.Language.Term.var (Sum.inl (0 : Fin 1)))
      (FirstOrder.Language.Term.var (Sum.inl (0 : Fin 1))) :
      ((relationalLanguage arity0).withConstants (Fin 2)).Formula (Fin 1))
    (fun _ => (0 : Fin 2)) Fin.elim0 = ∅ := rfl

/-- Co-occurring atoms are adjacent. -/
example : (groundGraph fun j : Σ i : Fin 2, Fin (k1 i) → Fin 2 =>
    atomSupport arity0 (F1 j.1) j.2 Fin.elim0).Adj a00 a10 := by
  change a00 ≠ a10 ∧ ∃ j : Σ i : Fin 2, Fin (k1 i) → Fin 2,
    a00 ∈ atomSupport arity0 (F1 j.1) j.2 Fin.elim0 ∧
    a10 ∈ atomSupport arity0 (F1 j.1) j.2 Fin.elim0
  decide

/-- Atoms that never share a support are non-adjacent. -/
example : ¬ (groundGraph fun j : Σ i : Fin 2, Fin (k1 i) → Fin 2 =>
    atomSupport arity0 (F1 j.1) j.2 Fin.elim0).Adj a10 a11 := by
  change ¬ (a10 ≠ a11 ∧ ∃ j : Σ i : Fin 2, Fin (k1 i) → Fin 2,
    a10 ∈ atomSupport arity0 (F1 j.1) j.2 Fin.elim0 ∧
    a11 ∈ atomSupport arity0 (F1 j.1) j.2 Fin.elim0)
  decide

/-- The two-atom implication support is a clique. -/
example : (groundGraph fun j : Σ i : Fin 2, Fin (k1 i) → Fin 2 =>
    atomSupport arity0 (F1 j.1) j.2 Fin.elim0).IsClique
    ↑(atomSupport arity0 (F1 (0 : Fin 2)) (fun _ => (0 : Fin 2)) Fin.elim0) := by
  have H := gibbsFactorization_probability arity0 k1 F1 hfree1 w1
  exact H.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨0, fun _ => 0⟩

/-- The closed formula has exactly one grounding: the empty tuple. -/
example : Fintype.card (Fin (k1 1) → Fin 2) = 1 := by
  have H := gibbsFactorization_probability arity0 k1 F1 hfree1 w1
  have h := H.2.2.1 1
  have hRHS : Fintype.card (Fin 2) ^ k1 (1 : Fin 2) = 1 := by decide
  rw [hRHS] at h
  exact h

/-- Gibbs factorization yields the global Markov property on the graph with edges. -/
example : Cslib.MachineLearning.GraphicalModels.GlobalMarkov
    (groundGraph fun j : Σ i : Fin 2, Fin (k1 i) → Fin 2 =>
      atomSupport arity0 (F1 j.1) j.2 Fin.elim0)
    (fun x : Atom (Fin 2) (Fin 2) arity0 → Bool =>
      Real.exp (∑ i : Fin 2, w1 i * ∑ v : Fin (k1 i) → Fin 2,
        indicator arity0 (F1 i) v x)
        / ∑ y : Atom (Fin 2) (Fin 2) arity0 → Bool,
          Real.exp (∑ i : Fin 2, w1 i * ∑ v : Fin (k1 i) → Fin 2,
            indicator arity0 (F1 i) v y)) := by
  have H := gibbsFactorization_probability arity0 k1 F1 hfree1 w1
  exact Cslib.MachineLearning.GraphicalModels.globalMarkov_of_gibbsFactorization
    H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- In the world where exactly `P₀` holds, the implication fails twice but the closed universal
formula contributes its negative weight exactly once. -/
example :
    let L : Cslib.MachineLearning.GraphicalModels.MarkovLogicNetwork (Fin 2) (Fin 2) arity0 :=
      ⟨k1, F1, hfree1, w1⟩
    L.probability x1 = Real.exp (-1) / L.partitionFunction := by
  intro L
  have h0 : L.trueGroundings 0 x1 = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hn : ¬ (letI := namedStructure arity0 x1; impForm.Realize v) :=
      fun h => Bool.noConfusion (h rfl)
    change indicator arity0 impForm v x1 = 0
    exact ite_eq_right hn
  have h1 : L.trueGroundings 1 x1 = 1 := by
    change (∑ v : Fin 0 → Fin 2, indicator arity0 closedForm v x1) = 1
    rw [Fintype.sum_unique]
    have ht : (letI := namedStructure arity0 x1; closedForm.Realize (default : Fin 0 → Fin 2)) := by
      intro c
      rfl
    exact ite_eq_left ht
  rw [probability, worldWeight, Fin.sum_univ_two, h0, h1]
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
  rfl

/-- The bundled ground graph and distribution satisfy the Gibbs factorization directly. -/
example :
    let L : Cslib.MachineLearning.GraphicalModels.MarkovLogicNetwork (Fin 2) (Fin 2) arity0 :=
      ⟨k1, F1, hfree1, w1⟩
    0 < L.partitionFunction ∧
      Cslib.MachineLearning.GraphicalModels.GibbsFactorization L.graph L.probability := by
  intro L
  obtain ⟨_, _, _, _, _, _, _, _, hZ, _, _, _, _, _, _, _, hG⟩ :=
    gibbsFactorization_probability arity0 L.numVars L.formula L.freeVars L.weight
  exact ⟨hZ, hG⟩

end CSLibExtTest.ComputerScience.MarkovLogicNetwork
