/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.TorusCount

/-!
# Wall count in dimension two
-/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E G : Type*} [Field E] [IsAlgClosed E] [Group G] [Fintype G]
    (φ : G →* GL (Fin 2) E) (faithful : Function.Injective φ) (det : ∀ a, (φ a).val.det = 1)
    (hit : Detects paired (torusDegree 2) (fun g : GL (Fin 2) E => g.val.det = 1) φ)
    (B : Finset G) (diag : ∀ x ∈ B, InTorus 1 (φ x))
    (same : ∀ x ∈ B, spectrumIn 1 (φ x) 1 = spectrumIn 1 (φ x) 0) :
    B.card ^ 4 ≤ (Fintype.card G ^ 4 * Fintype.card G) * torusLimit 2 := by
  simpa using torus_count φ faithful det id (d := torusDegree 2) hit (by simp) 1 0 1
    (by decide) true B Finset.univ diag (fun _ => same) (by simp)
