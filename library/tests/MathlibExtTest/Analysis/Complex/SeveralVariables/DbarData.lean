/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.DbarData
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Complex
open scoped ContDiff

variable {n : ℕ}

-- A finite family of compact coefficient supports gives a compact support for the form.
example {g : Fin n → (Fin n → ℂ) → ℂ} (hg : IsCompactlySupportedDbarData g) :
    IsCompact (dbarDataSupport g) :=
  isCompact_iUnion fun j => (hg.2.1 j).isCompact

-- In one coordinate compatibility imposes no extra condition.
example {g : Fin 1 → (Fin 1 → ℂ) → ℂ} (h : ContDiff ℝ ∞ (g 0)) (hc : HasCompactSupport (g 0)) :
    IsCompactlySupportedDbarData g := by
  refine ⟨fun j => ?_, fun j => ?_, fun k l z => ?_⟩
  · rwa [Subsingleton.elim j 0]
  · rwa [Subsingleton.elim j 0]
  · rw [Subsingleton.elim k l]

-- A primitive need not be compactly supported: every constant solves the zero equation.
example (c : ℂ) : IsSmoothDbarPrimitive (n := n) (fun _ _ => 0) (fun _ => c) :=
  ⟨contDiff_const, fun _ _ => barDerivAlong_const _ _ _⟩

example (g : Fin 0 → (Fin 0 → ℂ) → ℂ) : dbarDataSupport g = ∅ := by
  simp [dbarDataSupport]
