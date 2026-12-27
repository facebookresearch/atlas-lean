/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler

namespace CSLibExtTest.BinaryStackCompiler

open Turing Cslib.Turing.MultiTapeTM.BinaryStackCompiler

-- One compiled machine covers the empty word and both one-bit words. Even on the empty word
-- its time bound includes the six steps of input/output overhead.
example {f : List Bool → Bool}
    (m : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b]) f)
    (hne : m.tm.k₁ ≠ m.tm.k₀) :
    ∃ (k n c : ℕ) (T : MultiTapeTM k Bool (Fin n)),
      T.Computes [] [f []] ∧ T.RunsInTime [] (c * m.time.eval 0 + 6) ∧
      ∀ b : Bool, T.Computes [b] [f [b]] := by
  obtain ⟨k, n, c, T, h⟩ := compileBitDecider m hne
  exact ⟨k, n, c, T, (h []).1, by simpa [Nat.add_assoc] using (h []).2, fun b => (h [b]).1⟩

end CSLibExtTest.BinaryStackCompiler
