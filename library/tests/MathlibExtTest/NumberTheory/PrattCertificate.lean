/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrattCertificate

-- Construct the certificates directly, without invoking the completeness theorem.
example : Nonempty (Nat.PrattCertificate 3) := by
  let base : Nat.PrattCertificate 2 := .node 2 (by decide) 1 [] rfl (by decide)
    (by simp) (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨.node 3 (by decide) 2 [2] rfl (by decide) ?_ ?_⟩
  · intro q h; simp only [List.mem_singleton] at h; subst q; decide
  · intro q h; simp only [List.mem_singleton] at h; subst q; exact base

example : ¬Nonempty (Nat.PrattCertificate 9) := by
  rw [← Nat.prime_iff_nonempty_prattCertificate]; decide
