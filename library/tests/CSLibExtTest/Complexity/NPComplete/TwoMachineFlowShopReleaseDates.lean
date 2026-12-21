/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

/-!
# TWO-MACHINE FLOW SHOP WITH RELEASE DATES belongs to NP: consumer shapes

The membership theorem in the form stated for the problem, and how a verifier that witnesses
membership, such as the one the theorem provides, behaves: it accepts some certificate within its
length bound for a yes-instance, with a positive bound or with the bound `0`, and no certificate
within its length bound for a no-instance or an undecodable bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopReleaseDates

-- The theorem, in the form stated for the problem.
example : twoMachineFlowShopReleaseDatesDec ∈ Cslib.Complexity.NP :=
  twoMachineFlowShopReleaseDates_mem_NP

/-- The verifier property that membership in NP provides, for a polynomial `p` and a verifier
`R`. -/
private abbrev Witnesses (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) : Prop :=
  ∀ x, twoMachineFlowShopReleaseDatesDec x = true ↔
    ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true

-- The theorem provides such a verifier.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), Witnesses p R := by
  obtain ⟨p, R, -, h⟩ := twoMachineFlowShopReleaseDates_mem_NP
  exact ⟨p, R, h⟩

/-- Job `0` has tasks of lengths `2, 1` and release date `1`, job `1` tasks of lengths `1, 2` and
release date `0`; the bound is `4`. -/
private abbrev staggered : TwoMachineFlowShopReleaseDatesInstance :=
  ((2, [[2, 1], [1, 2]], 4), [1, 0])

/-- Job `1` runs on the first processor from `0` to `1` and on the second from `1` to `3`; job `0`
runs on the first processor from `1` to `3` and on the second from `3` to `4`. -/
private theorem staggered_yes :
    twoMachineFlowShopReleaseDatesDec (bitEncode staggered) = true := by
  have hw : WellFormed staggered := by unfold WellFormed; decide
  have hf : TwoMachineFlowShopReleaseDatesFeasible staggered :=
    ⟨fun p j => if p.1 = 0 then (if j.1 = 0 then 1 else 0) else (if j.1 = 0 then 3 else 1),
      by decide, by decide, by decide, by decide⟩
  simp [twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `0`, two jobs of tasks of length `0` released at `0` all run at time `0`. -/
private abbrev idle : TwoMachineFlowShopReleaseDatesInstance := ((2, [[0, 0], [0, 0]], 0), [0, 0])

private theorem idle_yes : twoMachineFlowShopReleaseDatesDec (bitEncode idle) = true := by
  have hw : WellFormed idle := by unfold WellFormed; decide
  have hf : TwoMachineFlowShopReleaseDatesFeasible idle :=
    ⟨fun _ _ => 0, by decide, by decide, by decide, by decide⟩
  simp [twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `0`, a task of length `1` cannot end in time. -/
private abbrev late : TwoMachineFlowShopReleaseDatesInstance := ((2, [[0, 1]], 0), [0])

private theorem late_no : twoMachineFlowShopReleaseDatesDec (bitEncode late) = false := by
  have hf : ¬ TwoMachineFlowShopReleaseDatesFeasible late := by
    rintro ⟨σ, hend, -, -, -⟩
    have e := hend ⟨1, by decide⟩ ⟨0, by decide⟩
    change σ ⟨1, _⟩ ⟨0, _⟩ + 1 ≤ 0 at e
    omega
  simp [twoMachineFlowShopReleaseDatesDec, bitDecode_bitEncode, hf]

-- A verifier that witnesses membership accepts some certificate for each yes-instance.
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (h : Witnesses p R) :
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode staggered).length ∧
      R (bitEncode staggered, w) = true :=
  (h _).1 staggered_yes

example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (h : Witnesses p R) :
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode idle).length ∧ R (bitEncode idle, w) = true :=
  (h _).1 idle_yes

-- It accepts no certificate within its length bound for the no-instance.
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (h : Witnesses p R)
    (w : List Bool) (hw : w.length ≤ p.eval (bitEncode late).length) :
    R (bitEncode late, w) = false := by
  by_contra hR
  have := (h _).2 ⟨w, hw, by simpa using hR⟩
  simp [late_no] at this

-- The bit string `[false]` decodes to no instance, so it accepts no certificate within its
-- length bound for it.
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (h : Witnesses p R)
    (w : List Bool) (hw : w.length ≤ p.eval 1) : R ([false], w) = false := by
  have hd : bitDecode (α := TwoMachineFlowShopReleaseDatesInstance) [false] = none := rfl
  have hn : twoMachineFlowShopReleaseDatesDec [false] = false := by
    simp [twoMachineFlowShopReleaseDatesDec, hd]
  by_contra hR
  have := (h [false]).2 ⟨w, hw, by simpa using hR⟩
  simp [hn] at this

end CSLibExtTest.Complexity.NPComplete.TwoMachineFlowShopReleaseDates
