/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.PartrecToURM

/-!
# Tests for compiling partial recursive functions to URM programs

Three instances of `Cslib.PartrecToURMWanted.partrec_to_urm`, read as statements about a single
program run on one input: squaring, a total function, is computed by a program with the right
value on every input; the nowhere-defined function is computed by a program that halts on no
input; and halving, defined by unbounded search for `k` with `k + k = n`, is computed by a program
that halts with `3` on `6` and does not halt on `3`, so both the values and the domain of a
genuinely partial function are respected.
-/

namespace CSLibExtTest.TheoryOfComputation.PartrecToURM

open Cslib.PartrecToURMWanted Cslib.URM

/-- A URM-computable unary function is computed by one program on every single input. -/
private theorem eval_of_computable {f : ℕ →. ℕ}
    (h : Cslib.URM.Computable 1 (fun inputs ↦ f (inputs 0))) :
    ∃ p : Program, ∀ n, eval p [n] = f n := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun n ↦ ?_⟩
  have := hp fun _ ↦ n
  simpa using this

/-- Squaring is computed by a URM program, which halts with `n * n` on every input `n`. -/
example : ∃ p : Program, ∀ n, eval p [n] = Part.some (n * n) := by
  have hf : Partrec (PFun.lift fun n : ℕ ↦ n * n) :=
    (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp.partrec
  obtain ⟨p, hp⟩ := eval_of_computable (partrec_to_urm hf)
  exact ⟨p, fun n ↦ by rw [hp]; rfl⟩

/-- The nowhere-defined function is computed by a URM program that halts on no input. -/
example : ∃ p : Program, ∀ n, ¬Halts p [n] := by
  obtain ⟨p, hp⟩ := eval_of_computable (partrec_to_urm (Partrec.none (α := ℕ) (σ := ℕ)))
  refine ⟨p, fun n h ↦ ?_⟩
  have hd : (eval p [n]).Dom := h
  rw [hp] at hd
  exact Part.not_none_dom hd

/-- Halving by unbounded search is partial recursive. -/
private theorem half_partrec :
    Partrec fun n : ℕ ↦ Nat.rfind fun k ↦ Part.some (decide (k + k = n)) :=
  Partrec.rfind (Computable₂.partrec₂ (Primrec.to_comp
    (PrimrecRel.comp Primrec.eq (Primrec.nat_add.comp Primrec.snd Primrec.snd)
      Primrec.fst).decide))

/-- Halving by unbounded search is computed by a URM program, which halts with `3` on `6` and
does not halt on the odd input `3`. -/
example : ∃ p : Program, eval p [6] = Part.some 3 ∧ ¬Halts p [3] := by
  obtain ⟨p, hp⟩ := eval_of_computable (partrec_to_urm half_partrec)
  refine ⟨p, ?_, fun h ↦ ?_⟩
  · rw [hp]
    refine Part.eq_some_iff.mpr (Nat.mem_rfind.mpr
      ⟨by rw [Part.mem_some_iff, eq_comm, decide_eq_true_iff], fun {m} hm ↦ ?_⟩)
    rw [Part.mem_some_iff, eq_comm, decide_eq_false_iff_not]
    omega
  · have hd : (eval p [3]).Dom := h
    rw [hp] at hd
    obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hd
    have h3 := (Nat.mem_rfind.mp ha).1
    rw [Part.mem_some_iff, eq_comm, decide_eq_true_iff] at h3
    omega

end CSLibExtTest.TheoryOfComputation.PartrecToURM
