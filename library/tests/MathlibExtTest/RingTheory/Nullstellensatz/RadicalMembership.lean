/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.RingTheory.Nullstellensatz.RadicalMembership

open MvPolynomial

variable {k : Type*} [Field k] [IsAlgClosed k]

-- A square in the ideal suffices, without assuming the ideal is radical.
example {n : ℕ} (h : MvPolynomial (Fin n) k) :
    1 ∈ Ideal.span (insert (1 - X none * rename some h)
      (rename some '' (Ideal.span {h ^ 2} : Set _))) :=
  (mem_radical_iff_one_mem_span_insert _ h).mp ⟨2, Ideal.mem_span_singleton_self _⟩

-- With no original variables, adjoining Y to the zero ideal and imposing Y = 1 is consistent.
example : (1 : MvPolynomial (Option (Fin 0)) k) ∉ Ideal.span {1 - X none} := by
  have h := (mem_radical_iff_one_mem_span_insert (⊥ : Ideal (MvPolynomial (Fin 0) k)) 1).not.mp
  simpa using h (by simp)
