/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.SignedTriangleCovers

open ComplexityTheory.SignedTriangle Finset Equiv

private def exterior : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ 7
private def links : Matrix (Fin 1) (Fin 3) ℤ := fun _ j ↦ (j.val : ℤ) + 1
private def full := Matrix.fromBlocks exterior links 0 triangle
private def weights (s : Perm (Fin 1 ⊕ Fin 3)) := ∏ i, full i (s i)

#guard triangle 0 1 = 1 && triangle 1 0 = -1 && triangle 2 2 = 0
#guard weights ((Equiv.refl (Fin 1)).sumCongr (finRotate 3)) = -7
#guard weights ((Equiv.refl (Fin 1)).sumCongr (finRotate 3).symm) = 7
#guard weights (Equiv.swap (.inl 0) (.inr 0)) = 0
#guard (univ.filter (fun s ↦ weights s ≠ 0)).card = 2
#guard full.permanent = 0

example (A : Matrix Bool Bool ℤ) : (Matrix.fromBlocks A 0 0 triangle).permanent = 0 :=
  permanent_zero A 0

example (e : Perm (Fin 1)) : (∏ i, full i ((e.sumCongr (finRotate 3)) i)) =
    -(∏ i, exterior i (e i)) :=
  ((extensions exterior links (Equiv.refl _)).2 e).2.1
