/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.MvPolynomial.Stable.UpperLine

/-! # Tests for stability on lines of strictly positive direction -/

open MvPolynomial

-- The converse applies to non-real coefficients.
example : (C Complex.I : MvPolynomial (Fin 1) ℂ).IsStable := by
  apply (UpperLine.test (by decide : 1 ≤ 1) _).mpr
  intro a v _
  simp [Polynomial.algebraMap_eq]

-- A nonzero polynomial can vanish identically on the positive diagonal.
example : let p : MvPolynomial (Fin 2) ℂ := X 0 - X 1
    p ≠ 0 ∧ ¬p.IsStable := by
  intro p
  refine ⟨sub_ne_zero.mpr (X_injective.ne (by decide)), fun hp => ?_⟩
  have h := ((UpperLine.test (by decide) p).mp hp 0 1 (by simp)).1
  simp [p] at h

-- The restriction X - i is nonzero but has the upper-half-plane root i.
example : ¬(X 0 - C Complex.I : MvPolynomial (Fin 1) ℂ).IsStable := by
  intro hp
  have h := ((UpperLine.test (by decide : 1 ≤ 1) _).mp hp 0 1 (by simp)).2 Complex.I (by simp)
  simp [Polynomial.algebraMap_eq] at h

-- Zero direction would reject the stable polynomial X at the origin, a boundary point.
example : let p : MvPolynomial (Fin 1) ℂ := X 0
    p.IsStable ∧ aeval (fun _ => (0 : Polynomial ℂ)) p = 0 ∧
      (aeval (fun _ => (Polynomial.X : Polynomial ℂ)) p).eval 0 = 0 := by
  intro p
  refine ⟨?_, by simp [p], by simp [p]⟩
  intro z hz h
  have hpos := hz 0
  rw [show z 0 = 0 by simpa [p] using h] at hpos
  simp at hpos
