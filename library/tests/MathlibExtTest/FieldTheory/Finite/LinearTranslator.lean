/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic
import MathlibExt.FieldTheory.Finite.LinearTranslator

/-!
# Tests for linear translators

Zero is never a linear translator; every nonzero element `γ` is a linear translator with
parameter `0` of a constant function, and one with parameter `f γ` of a `K`-linear map
`f : E → K`; in particular, for a prime `p` and any `n`, every nonzero element `γ` of
`GaloisField p n` (the field with `p ^ n` elements when `n ≠ 0`) is a linear translator of the
trace to `ZMod p`, with parameter the trace of `γ`.
-/

open MathlibExt.FieldTheory

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- Zero is not a linear translator of any function with any parameter. -/
example (f : E → K) (b : K) : ¬ IsLinearTranslator f b (0 : E) := fun h =>
  ((isLinearTranslator_iff f b 0).1 h).1 rfl

/-- Every nonzero element is a linear translator with parameter `0` of a constant function. -/
example (c : K) (γ : E) (hγ : γ ≠ 0) : IsLinearTranslator (fun _ : E => c) 0 γ :=
  (isLinearTranslator_iff _ _ _).2 ⟨hγ, fun _ _ => by simp⟩

/-- Every nonzero element `γ` is a linear translator with parameter `f γ` of a `K`-linear map
`f : E → K`. -/
example (f : E →ₗ[K] K) (γ : E) (hγ : γ ≠ 0) : IsLinearTranslator f (f γ) γ :=
  (isLinearTranslator_iff _ _ _).2 ⟨hγ, fun x u => by simp [map_add, map_smul, smul_eq_mul]⟩

/-- For a prime `p` and any `n`, every nonzero element `γ` of `GaloisField p n` (the field with
`p ^ n` elements when `n ≠ 0`) is a linear translator of the trace to `ZMod p`, with parameter the
trace of `γ`. -/
example (p n : ℕ) [Fact p.Prime] (γ : GaloisField p n) (hγ : γ ≠ 0) :
    IsLinearTranslator (Algebra.trace (ZMod p) (GaloisField p n))
      (Algebra.trace (ZMod p) (GaloisField p n) γ) γ :=
  (isLinearTranslator_iff _ _ _).2 ⟨hγ, fun x u => by simp [map_add, map_smul, smul_eq_mul]⟩
