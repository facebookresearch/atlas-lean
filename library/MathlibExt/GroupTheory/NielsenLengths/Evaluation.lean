/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Verified
public import MathlibExt.GroupTheory.NielsenLengths.Witness
import Mathlib.Tactic.Linarith

/-!
# Incompatibility of the limiting length constraints

Suppose a cost bounded in absolute value by sixteen is invariant under
inversion and signed changes of basis on both sides. Assume it gives a
symmetric kernel on triples nonnegative on finite integer combinations,
vanishes at the identity and assigns unit cost to the initial move.
With the two star equations and the disjoint suffix identity, the nine
contractions give a sum of at least four times ten to the eighteenth. Recover candidate coefficients
from the sum of the packed integers by centered division. Check the
result by re-encoding and bounding the combined mass. The identity costs
zero and the remaining coefficients have too small an absolute sum to
reach this lower bound.
-/

@[expose] public noncomputable section

namespace MathlibExt.NielsenLengths.Evaluator

private def centered : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, z =>
    let c := (z + 2^95) % 2^96 - 2^95
    c :: centered n ((z - c) / 2^96)

private def total := Verified.expected + Witness.expected

private def residual := (centered 2185 total.1).tail.zipIdx 1

private def identityCoeff : ℤ := -88195004383507067680

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
-- Verify all 2,185 keys in the combined integer evaluation.
private theorem equal_code :
    total.1 = (Packing.summary ((identityCoeff,0) :: residual)).1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
-- Bound the mass on both sides before using the base expansion.
private theorem small : total.2 + Packing.mass ((identityCoeff,0) :: residual) < 2 ^ 96 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
-- Check the absolute sum after removing the constant term.
private theorem remaining : Packing.mass residual = 74219981258792 := by decide +kernel

private theorem upper (D : Cost) (zero : cost D [] = 0) (b : ∀ g, |D g| ≤ 16) :
    value (cost D ∘ representative reference) (Verified.terms ++ Witness.terms) ≤
      1187519700140672 := by
  have eq : Packing.summary (Verified.terms ++ Witness.terms) = total := by
    rw [Packing.summary_append, Verified.computed, Witness.computed]
    rfl
  have e : representative reference 0 = [] := by decide +kernel
  have h := Packing.residual_bound (cost D ∘ representative reference)
    (by rw [Function.comp_apply, e, zero]) (fun _ => b _) _ _ _ _ eq equal_code small
  rw [remaining] at h
  exact h.trans (by norm_num)

/-- No cost bounded in absolute value by sixteen and invariant under
inversion and signed changes of basis on both sides can simultaneously
vanish on the identity, equal one on the initial move, satisfy the two
star equations and disjoint suffix rule, and give a symmetric kernel on
signed triples nonnegative on all finite integer combinations. -/
theorem incompatible (D : Cost) (inv : Odd.Invariant D) (b : ∀ g, |D g| ≤ 16)
    (zero : cost D [] = 0) (one : cost D [initial] = 1)
    (eq : Sequence.Equations D) (h : Form (triples (Alignments.family D))) : False := by
  have lo := add_le_add (Verified.lower D inv h eq one) (Witness.lower D inv h)
  have hi := upper D zero b
  have plus (f : ℕ → ℝ) (s t : List (ℤ × ℕ)) :
      value f (s ++ t) = value f s + value f t := by simp [value]
  rw [plus] at hi
  exact (by norm_num : ¬ (4000000000000000000 : ℝ) + 0 ≤ 1187519700140672) (lo.trans hi)

end MathlibExt.NielsenLengths.Evaluator
