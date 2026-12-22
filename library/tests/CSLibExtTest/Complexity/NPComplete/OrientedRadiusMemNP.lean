/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OrientedRadiusMemNP
import Mathlib.Tactic.FinCases

/-!
# ORIENTED RADIUS NP membership tests

The tests take two instances. One vertex and no edge with `K = 1` is a yes-instance: its vertex
is a centre. The path `0 - 1 - 2` with `K = 1` is a no-instance: a centre would need an arc to and
an arc from each other vertex, and an orientation has at most one of them. A polynomial-time
verifier that NP membership provides accepts a short certificate of the first instance, and every
verifier that decides the problem with certificates of polynomial length rejects all short
certificates of the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.OrientedRadiusMemNP

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.OrientedRadius
open MetaMathlibExt.Complexity.NPComplete.OrientedDiameter (OrientedDiameterInstance)

private theorem oneVertex_accepted :
    orientedRadiusDec (bitEncode ((1, [], 1) : OrientedDiameterInstance)) = true := by
  simp only [orientedRadiusDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨List.nodup_nil, by simp⟩, Nat.one_pos, le_rfl⟩, ⟨fun _ _ => False⟩,
    ⟨fun _ _ h => h.elim, fun u v h => ?_⟩, 0, fun v => ?_⟩
  · obtain rfl : u = v := Subsingleton.elim u v
    exact absurd h (SimpleGraph.irrefl _)
  · obtain rfl : v = 0 := Subsingleton.elim v 0
    exact ⟨⟨fun _ => 0, rfl, rfl, fun _ => Or.inl rfl⟩, ⟨fun _ => 0, rfl, rfl, fun _ => Or.inl rfl⟩⟩

-- With `K = 1`, a centre `c` reaches each other vertex `v` along an arc `c → v` and is reached
-- along an arc `v → c`, and an orientation does not have both.
private theorem path3_infeasible :
    ¬ OrientedRadiusFeasible ((3, [(0, 1), (1, 2)], 1) : OrientedDiameterInstance) := by
  rintro ⟨D, hD, c, hreach⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, v ≠ c := ⟨c + 1, by fin_cases c <;> decide⟩
  obtain ⟨⟨p, hp0, hp1, hp⟩, ⟨q, hq0, hq1, hq⟩⟩ := hreach v
  have hp' : p 0 = p 1 ∨ D.Adj (p 0) (p 1) := hp 0
  have hq' : q 0 = q 1 ∨ D.Adj (q 0) (q 1) := hq 0
  change p 1 = v at hp1
  change q 1 = c at hq1
  rw [hp0, hp1] at hp'
  rw [hq0, hq1] at hq'
  have hcv : D.Adj c v := hp'.resolve_left fun h => hv h.symm
  have hvc : D.Adj v c := hq'.resolve_left hv
  rcases hD.2 c v (hD.1 c v hcv) with ⟨-, h⟩ | ⟨-, h⟩
  · exact h hvc
  · exact h hcv

private theorem path3_rejected :
    orientedRadiusDec (bitEncode ((3, [(0, 1), (1, 2)], 1) : OrientedDiameterInstance)) =
      false := by
  simp only [orientedRadiusDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => path3_infeasible h.2

/-- NP membership provides a polynomial-time verifier that accepts some certificate of polynomial
length of the one-vertex instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w, w.length ≤ p.eval (bitEncode ((1, [], 1) : OrientedDiameterInstance)).length ∧
        R (bitEncode ((1, [], 1) : OrientedDiameterInstance), w) = true := by
  obtain ⟨p, R, hR, h⟩ := orientedRadius_mem_NP
  exact ⟨p, R, hR, (h _).mp oneVertex_accepted⟩

/-- A verifier that decides ORIENTED RADIUS with certificates of length at most `p` rejects every
such certificate of the path instance. -/
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (h : ∀ x, orientedRadiusDec x = true ↔ ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true)
    (w : List Bool) (hw : w.length ≤
      p.eval (bitEncode ((3, [(0, 1), (1, 2)], 1) : OrientedDiameterInstance)).length) :
    R (bitEncode ((3, [(0, 1), (1, 2)], 1) : OrientedDiameterInstance), w) = false := by
  cases hr : R (bitEncode ((3, [(0, 1), (1, 2)], 1) : OrientedDiameterInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [path3_rejected] at ha
    exact absurd ha Bool.false_ne_true

end CSLibExtTest.Complexity.NPComplete.OrientedRadiusMemNP
