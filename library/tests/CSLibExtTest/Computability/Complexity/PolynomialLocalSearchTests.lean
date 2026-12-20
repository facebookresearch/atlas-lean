/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialLocalSearch
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-! A one-step local search with multiple optima and a proper instance domain. -/

namespace Cslib.SearchProblemsWanted.PolynomialLocalSearchTests

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt BitstringEncoding ComplexityTheory Complexity.KeyTheorems.PHCollapse

-- A scan starting in state `true` remembers whether its input was empty, then writes one
-- of two fixed outputs. This implements the domain, cost and step algorithms below.
private theorem polyByEmpty {α : Type} [BitstringEncoding α] (f : Bool → α) :
    IsPolyTime (fun s : List Bool => f s.isEmpty) := by
  apply polyDecode
  let step := fun (_ _ : Bool) => (false, ([] : List Bool))
  have aux (s : List Bool) (b : Bool) :
      scan step (fun q => bitEncode (f q)) b s = bitEncode (f (b && s.isEmpty)) := by
    induction s generalizing b with
    | nil => simp [scan]
    | cons a s ih => simp [scan, step, ih]
  convert polyScan step (fun q => bitEncode (f q)) true using 1
  funext s
  simp [aux]

-- A nonempty instance allows any string no longer than itself. Starting at the
-- empty string, jump to `[true]`; every nonempty feasible string is a local optimum.
private noncomputable def oneStep (maximize : Bool) : PLSProblem where
  bound := Polynomial.X
  valid x := !x.isEmpty
  feasible x s := decide (s.length ≤ x.length)
  maximize := maximize
  initial _ := []
  cost q := if q.2.isEmpty then 0 else if maximize then 1 else -1
  improve q := if q.2.isEmpty then some [true] else none
  valid_poly := polyByEmpty Bool.not
  feasible_poly := polyLengthLe
  initial_poly := polyConst []
  cost_poly := (isPolyTime_swap.comp isPolyTime_fst).comp
    (polyByEmpty (fun b => if b then (0 : ℤ) else if maximize then 1 else -1))
  improve_poly := (isPolyTime_swap.comp isPolyTime_fst).comp
    (polyByEmpty (fun b => if b then some [true] else none))
  bounded := by simp
  initial_feasible := by simp
  improves := by
    rintro (_ | ⟨a, x⟩) (_ | ⟨b, s⟩) t hx _ h
    · contradiction
    · contradiction
    · obtain rfl : [true] = t := Option.some.inj h
      cases maximize <;> simp
    · contradiction

-- An improving move precludes acceptance. The other optimum need not be on the search path.
example : (oneStep false).solutions [false] [] = false := rfl
example : (oneStep false).solutions [false] [true] = true := rfl
example : (oneStep true).solutions [false] [false] = true := rfl

-- Stopping alone cannot certify an infeasible point.
example : (oneStep true).solutions [false] [true, false] = false := rfl

-- On a malformed input the sole answer is empty, regardless of the step algorithm.
example : (oneStep false).solutions [] [] = true := rfl
example : (oneStep true).solutions [] [true] = false := rfl

example (maximize : Bool) : (oneStep maximize).solutions ∈ TFNP :=
  pls_subset_tfnp ⟨oneStep maximize, rfl⟩

-- The identity reduction sends every target optimum back unchanged.
example (P : PLSProblem) : PLSRed P P :=
  ⟨id, Prod.snd, isPolyTime_dup.comp isPolyTime_fst, isPolyTime_swap.comp isPolyTime_fst,
    fun _ hx => ⟨hx, fun _ hs => hs⟩⟩

-- The empty answer on invalid inputs cannot substitute for mapping instances to instances.
example (Q : PLSProblem) (hQ : ∀ x, Q.valid x = false) : ¬ PLSRed (oneStep true) Q := by
  rintro ⟨f, _, _, _, h⟩
  exact Bool.false_ne_true ((hQ (f [true])).symm.trans (h [true] rfl).1)

end Cslib.SearchProblemsWanted.PolynomialLocalSearchTests
