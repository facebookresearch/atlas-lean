/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Convexity

open scoped Classical in
/-- **Conditioning on a transcript preserves input independence.** Draw Alice's and Bob's
inputs independently from finite distributions and run a deterministic protocol. Given any
positive-probability transcript, the conditional probability of each pair is the product of
its two conditional marginal probabilities.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
M. M. Prabhakaran and V. M. Prabhakaran,
[*Tension Bounds for Information Complexity*](https://arxiv.org/abs/1408.6285v1), §1, p. 2,
notes the conditional independence given the transcript for independent inputs and a common
output. The pointwise finite factorization at every positive-mass deterministic transcript is
proved here. -/
theorem independent_given_transcript {X Y : Type*} [Fintype X] [Fintype Y] (p : Protocol X Y)
    (μ : StdSimplex ℝ X) (ν : StdSimplex ℝ Y) (t : List Bool) :
    let joint := fun x y => if p.transcript x y = t then μ.weights x * ν.weights y else 0
    let mass := ∑ x, ∑ y, joint x y
    0 < mass → ∀ x y, joint x y / mass = ((∑ v, joint x v) / mass) * ((∑ u, joint u y) / mass) := by
  classical
  intro joint mass hm
  let a (x : X) := if ∃ y, p.transcript x y = t then μ.weights x else 0
  let b (y : Y) := if ∃ x, p.transcript x y = t then ν.weights y else 0
  have factor (x y) : joint x y = a x * b y := by
    simp only [joint, p.transcript_eq_iff t x y, a, b]; split_ifs <;> simp_all
  have row (x) : ∑ y, joint x y = a x * ∑ y, b y := by simp_rw [factor, mul_sum]
  have col (y) : ∑ x, joint x y = (∑ x, a x) * b y := by simp_rw [factor, sum_mul]
  have total : mass = (∑ x, a x) * ∑ y, b y := by simp only [mass, row, sum_mul]
  intro x y
  rw [factor, row, col]
  field_simp [hm.ne']
  rw [total]; ring

end MathlibExt.Computability.CommunicationComplexity
