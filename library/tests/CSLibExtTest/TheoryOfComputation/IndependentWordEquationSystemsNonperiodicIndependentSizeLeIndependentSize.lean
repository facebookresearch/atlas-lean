/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.IndependentWordEquationSystemsNonperiodicIndependentSizeLeIndependentSize

/-!
# Tests for dropping the nonperiodic solution requirement

The commutation equations `x yᵢ = yᵢ x` between one unknown and `k + 2` others form an
independent system over the letters `true` and `false`, solved by the nonperiodic substitution
that erases `x`. This bounds the primed size on `k + 3` unknowns from below, and the theorem
carries the bound over to the unrestricted size. Further examples cover the three kinds of
value of a size limit (finite, unbounded finite sizes, an infinite system) and the parameters
for which the primed size is undefined.
-/

namespace CSLibExtTest.TheoryOfComputation.IndependentWordEquationSystemsNonperiodicIndependentSizeLeIndependentSize

open Cslib.AutomatedReasoning.ConstantFreeWordEquations

/-- The equation `x yᵢ = yᵢ x`, where `x` is the unknown `0` and `yᵢ` is the unknown `i + 1`. -/
private def commute {k : ℕ} (i : Fin (k + 2)) : Equation (Fin (k + 3)) :=
  .ofWords [0, i.succ] [i.succ, 0]

private theorem commute_satisfiedBy {k : ℕ} (i : Fin (k + 2)) (σ : Fin (k + 3) → List Bool) :
    (commute i).SatisfiedBy σ ↔ σ 0 ++ σ i.succ = σ i.succ ++ σ 0 := by
  simp [commute]

private theorem commute_injective (k : ℕ) : Function.Injective (commute (k := k)) := by
  intro i j h
  have h' := congrArg Cslib.AutomatedReasoning.StringConstraints.WordEq.lhs h
  simpa [commute, Equation.ofWords] using h'

/-- Each commutation equation fails for a substitution that solves all the others: it sends
`x` to `true`, the unknown of that equation to `false`, and erases the other unknowns. -/
private theorem commute_independent (k : ℕ) :
    Independent Bool (Set.range (commute (k := k))) := by
  refine (independent_iff_witness Bool _).2 ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨Fin.cons [true] fun j => if j = i then [false] else [], ?_, ?_⟩
  · rintro _ ⟨⟨j, rfl⟩, hj⟩
    have hji : j ≠ i := fun h => hj (by simp [h])
    simp [commute_satisfiedBy, hji]
  · simp [commute_satisfiedBy]

/-- Erasing `x` solves every commutation equation and leaves two unknowns with distinct
letters as their images. -/
private theorem commute_hasNonperiodicSolution (k : ℕ) :
    HasNonperiodicSolution Bool (Set.range (commute (k := k))) := by
  refine ⟨Fin.cons [] fun j => [decide (j = 0)], ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    simp [commute_satisfiedBy]
  · rintro ⟨w, hw⟩
    obtain ⟨m, hm⟩ := hw (Fin.succ 0)
    obtain ⟨n, hn⟩ := hw (Fin.succ 1)
    rw [Fin.cons_succ] at hm hn
    have hm' : [true] = (List.replicate m w).flatten := by simpa using hm
    have hn' : [false] = (List.replicate n w).flatten := by simpa using hn
    have h : [true] ++ [false] = [false] ++ [true] := by
      rw [hm', hn', ← List.flatten_append, ← List.flatten_append, ← List.replicate_add,
        ← List.replicate_add, Nat.add_comm]
    exact absurd h (by decide)

private theorem le_sizeLimit {s : Set ℕ} {P : Prop} {n : ℕ} (hn : n ∈ s) :
    ((n : ℕ∞) : SizeLimit) ≤ sizeLimit s P := by
  by_cases hP : P
  · simp [(sizeLimit_eq_top_iff s P).2 hP]
  · simp only [sizeLimit, hP, ite_false, WithTop.coe_le_coe]
    exact le_iSup_of_le (⟨n, hn⟩ : s) le_rfl

private theorem le_primed (k : ℕ) :
    (((k + 2 : ℕ) : ℕ∞) : SizeLimit) ≤ independentSize Bool (Fin (k + 3)) true := by
  refine le_sizeLimit ⟨_, ⟨commute_independent k, fun _ => commute_hasNonperiodicSolution k⟩, ?_⟩
  rw [(commute_injective k).encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- The value of the primed size where it is defined. -/
private theorem primed_eq {A : Type*} [Nontrivial A] {n : ℕ} (hn : 2 ≤ n) :
    nonperiodicIndependentSize A n = some (independentSize A (Fin n) true) := by
  rw [nonperiodicIndependentSize_def, ite_eq_left ⟨hn, inferInstance⟩]

/-- On `k + 3` unknowns the theorem turns the lower bound `k + 2` for the primed size into the
same bound for the unrestricted size. -/
private theorem le_unrestricted (k : ℕ) :
    (((k + 2 : ℕ) : ℕ∞) : SizeLimit) ≤ independentSize Bool (Fin (k + 3)) false :=
  (le_primed k).trans (nonperiodicIndependentSize_le_independentSize (primed_eq (by omega)))

-- Three unknowns: `x y = y x` and `x z = z x`.
example : (((2 : ℕ) : ℕ∞) : SizeLimit) ≤ independentSize Bool (Fin 3) false :=
  le_unrestricted 0

example : (((9 : ℕ) : ℕ∞) : SizeLimit) ≤ independentSize Bool (Fin 10) false :=
  le_unrestricted 7

-- A finite value of the unrestricted size bounds the primed value, which is then finite too.
example {A : Type*} {n b : ℕ} {m : SizeLimit} (hm : nonperiodicIndependentSize A n = some m)
    (hb : independentSize A (Fin n) false = ((b : ℕ∞) : SizeLimit)) :
    ∃ c : ℕ, c ≤ b ∧ m = ((c : ℕ∞) : SizeLimit) := by
  have h := nonperiodicIndependentSize_le_independentSize hm
  rw [hb] at h
  obtain ⟨c, rfl, hc⟩ := WithTop.le_coe_iff.1 h
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top b) hc)
  exact ⟨d, by exact_mod_cast hc, rfl⟩

-- Unbounded finite sizes of the primed kind exclude every finite unrestricted value.
example {A : Type*} {n : ℕ} (b : ℕ)
    (hm : nonperiodicIndependentSize A n = some ((⊤ : ℕ∞) : SizeLimit)) :
    independentSize A (Fin n) false ≠ ((b : ℕ∞) : SizeLimit) := by
  intro hb
  have h := nonperiodicIndependentSize_le_independentSize hm
  rw [hb, WithTop.coe_le_coe, top_le_iff] at h
  exact ENat.natCast_ne_top b h

-- An infinite system of the primed kind is reported by the unrestricted size as well.
example {A : Type*} {n : ℕ} (hm : nonperiodicIndependentSize A n = some ⊤) :
    ∃ S : System (Fin n), Independent A S ∧ S.Infinite := by
  have h := top_le_iff.1 (nonperiodicIndependentSize_le_independentSize hm)
  obtain ⟨S, hS, hinf⟩ := (sizeLimit_eq_top_iff _ _).1 h
  exact ⟨S, hS.1, hinf⟩

-- Compactness makes independent systems finite, so the primed value is not the outer top.
example {n : ℕ} (hc : HasCompactness Bool (Fin n)) :
    nonperiodicIndependentSize Bool n ≠ some ⊤ := by
  intro hm
  have h := top_le_iff.1 (nonperiodicIndependentSize_le_independentSize hm)
  obtain ⟨S, hS, hinf⟩ := (sizeLimit_eq_top_iff _ _).1 h
  exact hinf (hS.1.finite_of_compactness hc)

-- One unknown, or one letter: the primed size is undefined, so no `m` meets the hypothesis.
example (m : SizeLimit) : nonperiodicIndependentSize Bool 1 ≠ some m := by
  simp [nonperiodicIndependentSize_def]

example (m : SizeLimit) : nonperiodicIndependentSize Unit 3 ≠ some m := by
  simp [nonperiodicIndependentSize_def, not_nontrivial]

end CSLibExtTest.TheoryOfComputation.IndependentWordEquationSystemsNonperiodicIndependentSizeLeIndependentSize
