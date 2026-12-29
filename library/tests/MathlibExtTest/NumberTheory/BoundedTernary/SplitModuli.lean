/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.SplitModuli
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- For n = 2 the prime 7 is an allowed modulus.
example : 7 ∈ moduli 2 20 := by
  classical
  have h : Nat.Prime 7 := by decide
  refine Finset.mem_filter.mpr ⟨by decide, h.squarefree, by decide, fun p hp hd => ?_⟩
  have he := (Nat.dvd_prime h).mp hd
  rcases he with he | rfl
  · exact (hp.ne_one he).elim
  · exact ⟨3, by decide⟩
