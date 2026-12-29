/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic

/-! # Entire functions bounded on complex lines through the origin -/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.ComplexLines

-- Lines are submodules, so changing a nonzero generator does not change a line.
@[nolint docBlame] def IsOriginLine {n : ℕ} (L : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ L = Submodule.span ℂ {v}

-- The bound is quantified separately for each restriction, over the whole complex line.
@[nolint docBlame] def BoundedOnLine {n : ℕ} (f : (Fin n → ℂ) → ℂ)
    (L : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ C : ℝ, ∀ x ∈ L, ‖f x‖ ≤ C

/-- **Boundedness on finitely many complex lines.** For $n\ge 2$ and any finite collection of
complex lines through the origin in $\mathbb C^n$, there is a nonconstant entire function
$f:\mathbb C^n\to\mathbb C$ that is bounded on each of them. A line is the complex span of a
nonzero vector; the collection may be empty. The construction is proved here.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §1.2, Exercise 1.2.14(a), p. 26, posed as an exercise)][lebl2026scv]. -/
theorem exists_nonconstant_entire_bounded_on_finite_lines {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Submodule ℂ (Fin n → ℂ))) (hS : ∀ L ∈ S, IsOriginLine L) :
    ∃ f : (Fin n → ℂ) → ℂ, Differentiable ℂ f ∧ (∃ w, f w ≠ f 0) ∧
      ∀ L ∈ S, BoundedOnLine f L := by
  classical
  let a : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let b : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    exact Nat.zero_ne_one hval
  let v (L : ↥S) : Fin n → ℂ := Classical.choose (hS L.1 L.2)
  let slope (L : ↥S) : ℂ := v L b / v L a
  obtain ⟨t, ht⟩ := (Set.finite_range slope).exists_notMem
  let w : Fin n → ℂ := fun k ↦ if k = a then 1 else if k = b then t else 0
  have hwa : w a = 1 := by simp [w]
  have hwb : w b = t := by simp [w, Ne.symm hab]
  let factor (L : ↥S) (x : Fin n → ℂ) : ℂ :=
    if v L a = 0 then x a else x b - slope L * x a
  have diffCoord (k : Fin n) : Differentiable ℂ (fun x : Fin n → ℂ ↦ x k) :=
    differentiable_apply k
  have diffFactor (L : ↥S) : Differentiable ℂ (factor L) := by
    by_cases ha : v L a = 0
    · simpa [factor, ha] using diffCoord a
    · simpa only [factor, ha, ite_false, Pi.sub_def] using
        (diffCoord b).sub ((diffCoord a).const_mul (slope L))
  have diffProd (s : Finset ↥S) : Differentiable ℂ (fun x ↦ ∏ L ∈ s, factor L x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1 : ℂ))
    | @insert L s hL ih =>
      simpa only [Finset.prod_insert hL] using (diffFactor L).fun_mul ih
  let f (x : Fin n → ℂ) : ℂ := x a * ∏ L : ↥S, factor L x
  have hf0 : f 0 = 0 := by simp [f]
  have hfw : f w ≠ 0 := by
    apply mul_ne_zero (hwa ▸ one_ne_zero)
    apply Finset.prod_ne_zero_iff.mpr
    intro L _
    by_cases ha : v L a = 0
    · simp [factor, ha, hwa]
    · simp only [factor, ha, ite_false, hwa, hwb, mul_one]
      exact sub_ne_zero.mpr fun h ↦ ht ⟨L, h.symm⟩
  refine ⟨f, (diffCoord a).fun_mul (diffProd Finset.univ), ⟨w, hf0 ▸ hfw⟩, ?_⟩
  intro L hL
  let i : ↥S := ⟨L, hL⟩
  have hspan : L = Submodule.span ℂ {v i} := (Classical.choose_spec (hS L hL)).2
  refine ⟨0, fun x hx ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hx)
  have hi : factor i (c • v i) = 0 := by
    by_cases ha : v i a = 0
    · simp [factor, ha]
    · have hs : slope i * v i a = v i b := div_mul_cancel₀ _ ha
      simp only [factor, ha, ite_false, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm (slope i), hs, sub_self]
  have hprod : (∏ j : ↥S, factor j (c • v i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  change ‖(c • v i) a * (∏ j : ↥S, factor j (c • v i))‖ ≤ 0
  rw [hprod, mul_zero, norm_zero]

/-- **Boundedness on infinitely many complex lines in three variables.** There is a nonconstant
entire function $f:\mathbb C^3\to\mathbb C$ bounded on infinitely many distinct complex lines
through the origin. The lines are complex spans of nonzero vectors, and each has its own bound.
The example is proved here.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §1.2, Exercise 1.2.14(c), p. 26, posed as an exercise)][lebl2026scv]. -/
theorem exists_nonconstant_entire_bounded_on_infinitely_many_lines_three :
    ∃ f : (Fin 3 → ℂ) → ℂ, Differentiable ℂ f ∧ (∃ w, f w ≠ f 0) ∧
      {L : Submodule ℂ (Fin 3 → ℂ) | IsOriginLine L ∧ BoundedOnLine f L}.Infinite := by
  let v (t : ℂ) : Fin 3 → ℂ := ![1, t, 0]
  let L (t : ℂ) := Submodule.span ℂ {v t}
  have hinj : Function.Injective L := by
    intro s t h
    have hmem : v s ∈ L s := Submodule.subset_span (Set.mem_singleton _)
    rw [h] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hzero := congrFun hc (0 : Fin 3)
    have hc1 : c = 1 := by simpa [v] using hzero
    have hone := congrFun hc (1 : Fin 3)
    simpa [v, hc1] using hone.symm
  let f (x : Fin 3 → ℂ) : ℂ := x 2
  refine ⟨f, differentiable_apply 2, ⟨![0, 0, 1], by simp [f]⟩, ?_⟩
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨v t, ?_, rfl⟩, ⟨0, fun x hx ↦ ?_⟩⟩
  · intro h
    have hzero := congrFun h (0 : Fin 3)
    simp [v] at hzero
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [f, v]

end MathlibExt.Analysis.ComplexLines
