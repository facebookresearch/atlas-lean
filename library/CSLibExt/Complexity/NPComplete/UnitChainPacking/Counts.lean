/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Counts
public import MathlibExt.Computability.TuringMachine.Composition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Order.Interval.Finset.Nat

/-!
# Polynomial unary counts for chain construction

Given a polynomial unary bound and summands computable in polynomial time in unary
from the framed index and remaining input, the sum is the length of the concatenated
unary words. Fixed natural powers and selection by a polynomial-time decidable
predicate also preserve polynomial unary counts.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.PolyCount

open MetaMathlibExt ComplexityTheory FrameLoop Finset

variable {a b : List Bool → ℕ}

/-- Raising a polynomial unary count to a fixed natural power preserves polynomial time.
Apply `IsPolyTime.comp` with `PHCollapse.polySize` for the monomial `X ^ k`. -/
theorem pow (ha : PolyCount a) (k : ℕ) : PolyCount (fun w => a w ^ k) := by
  unfold PolyCount at ha ⊢
  simpa only [Function.comp_def, List.length_replicate, Polynomial.eval_pow, Polynomial.eval_X]
    using ha.comp (Complexity.KeyTheorems.PHCollapse.polySize (Polynomial.X ^ k))

/-- Given a decidable predicate whose decision is polynomial-time, selecting between
two polynomial unary counts preserves polynomial time. -/
theorem branch {p : List Bool → Prop} [DecidablePred p]
    (hp : IsPolyTime (fun s => decide (p s))) (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun s => if p s then a s else b s) := by
  simpa only [decide_eq_true_eq] using PolyCount.ite hp ha hb

/-- Sum up to a polynomial unary bound. Each summand must be polynomial in
the framed unary index and the remaining input, as in `polyFlatMapRange`. -/
theorem sum {f : List Bool → ℕ → ℕ} (ha : PolyCount a)
    (hf : PolyCount (fun s => f (afterFrame s) (firstFrame s).length)) :
    PolyCount (fun s => ∑ i ∈ range (a s), f s i) := by
  have h := PolyCount.length
    (polyFlatMapRange (f := fun s i => List.replicate (f s i) false) ha hf)
  convert h using 2 with s
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  simp only [List.length_flatMap, List.length_replicate]

end Cslib.Complexity.PolynomialEncoding.PolyCount
