/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace InformationTheory

open Finset

/-- **Decoder side information cannot rescue collisions when all errors must be detected.**
Let a finite source and a finite side alphabet have positive joint mass at every pair, and
fix an encoder into an arbitrary set of bins. A decoder takes a bin and side symbol and either
produces a source symbol or declares an erasure. If its total probability of a wrong
non-erased answer is zero, it can accept only singleton encoder fibers. A decoder ignoring
the side symbol and accepting exactly those fibers weakly improves its success. The best
success probability equals the total marginal mass of the singleton fibers. The identities
also hold for strictly positive unnormalized masses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.5, Remark 11.5, p. 224, gives the collision and singleton argument for
decoding without undetected errors. In the finite full-support case this formalization proves
the exact maximum success mass, also for unnormalized weights.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem detectable_side_information {X Y B : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq B] (enc : X → B) (p : X → Y → ℝ) (hp : ∀ x y, 0 < p x y) :
    let good := fun x => ∀ z, enc z = enc x → z = x
    let fail := fun (dec : B → Y → Option X) =>
      ∑ x, ∑ y, if dec (enc x) y ≠ none ∧ dec (enc x) y ≠ some x then p x y else 0
    let success := fun (dec : B → Y → Option X) =>
      ∑ x, ∑ y, if dec (enc x) y = some x then p x y else 0
    ∃ d : B → Option X, (∀ x, d (enc x) = if good x then some x else none) ∧
      fail (fun b _ => d b) = 0 ∧ IsGreatest {v | ∃ dec, fail dec = 0 ∧ v = success dec}
        (∑ x, if good x then ∑ y, p x y else 0) := by
  classical
  intro good fail success
  let d := fun b => if h : ∃ x, enc x=b ∧ good x then some h.choose else none
  have form x : d (enc x) = if good x then some x else none := by
    dsimp only [d]; split <;> rename_i h
    · obtain ⟨eq,g⟩ := h.choose_spec; have same := g x eq.symm
      have gx : good x := same.symm ▸ g; rw [ite_eq_left gx]; exact congrArg some same.symm
    · have ng : ¬ good x := fun g => h ⟨x,rfl,g⟩; simp [ng]
  have no : fail (fun b _ => d b)=0 := by
    apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
    by_cases g : good x <;> simp [form,g]
  have val : success (fun b _ => d b) = ∑ x, if good x then ∑ y, p x y else 0 := by
    apply sum_congr rfl; intro x _; simp_rw [form]; by_cases g : good x <;> simp [g]
  refine ⟨d,form,no,⟨⟨(fun b _ => d b),no,val.symm⟩,?_⟩⟩; rintro _ ⟨dec,h,rfl⟩
  let bad := fun x y => dec (enc x) y ≠ none ∧ dec (enc x) y ≠ some x
  have nn x y : 0 ≤ (if bad x y then p x y else 0) := by
    split <;> first | exact (hp x y).le | exact le_rfl
  have all x y : ¬ bad x y := by
    have row := (sum_eq_zero_iff_of_nonneg (fun z _ => sum_nonneg fun w _ => nn z w)).mp
      h x (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun w _ => nn x w)).mp row y (mem_univ _)
    intro badxy; rw [ite_eq_left badxy] at cell; exact (hp x y).ne' cell
  apply sum_le_sum; intro x _; by_cases g : good x
  · simp only [ite_eq_left g]; apply sum_le_sum; intro y _
    split <;> first | exact le_rfl | exact (hp x y).le
  · simp only [ite_eq_right g]; apply sum_nonpos; intro y _; split <;> rename_i hh
    · exfalso; apply g; intro z eq; by_contra ne; apply all z y; simp [bad,eq,hh,Ne.symm ne]
    · rfl

end InformationTheory
