/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.NandBitCode
meta import CSLibExt.Computability.Circuit.NandBitCode

open Cslib.Circuits NandCode

-- One available input needs no address bits, even when selected many times.
example (m : ℕ) (select : Fin m → Fin 1) : encode (Circuit.wiring signature select) = [] := by
  apply List.eq_nil_iff_length_eq_zero.mpr
  rw [length_encode, Circuit.size_wiring]
  simp

-- Equal payloads identify not just circuit sizes but every output on every input, given the shape.
example {n m : ℕ} {a b : Circuit signature n m} (hs : a.size = b.size) (h : encode a = encode b) :
    a.eval interpretation = b.eval interpretation := by
  have eq : a = b := congrArg Subtype.val
    (encode_injective n b.size m (a₁ := ⟨a, hs⟩) (a₂ := ⟨b, rfl⟩) h)
  rw [eq]

-- Syntax fixture: input 1 then input 0 feed a gate; select that gate, input 1, then the gate again.
private def fixture : Circuit signature 2 3 where
  program := .gate .empty ⟨(), fun i ↦ if i = 0 then .input 1 else .input 0⟩
  outputs i := if i = 1 then .input 1 else .gate 0

private def payload := [false, true, false, false, true, false, false, true, true, false]

/-- info: true -/
#guard_msgs in
#eval encode fixture == payload

-- Check decoded selectors independently of encode: on all-true inputs only the middle bit is true.
/-- info: some [false, true, false] -/
#guard_msgs in
#eval (decode 2 1 3 payload).map fun c ↦ List.ofFn (c.eval interpretation (fun _ ↦ true))

-- A later gate may read an earlier gate twice. With one input and two gates the five
-- addresses here are 0,0; 1,1; 2. The two negations recover the original input bit.
/-- info: some (false, true) -/
#guard_msgs in
#eval (decode 1 2 1 [false, false, false, false, false, true, false, true, true, false]).map
  fun c ↦ (c.eval interpretation (fun _ ↦ false) 0, c.eval interpretation (fun _ ↦ true) 0)

-- Self-reference at gate zero, unused output code, truncated field and trailing digit.
/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [(decode 2 1 0 [true, false, false, false]).isNone,
  (decode 3 0 1 [true, true]).isNone, (decode 3 0 1 [true]).isNone,
  (decode 2 1 3 (payload ++ [false])).isNone]
