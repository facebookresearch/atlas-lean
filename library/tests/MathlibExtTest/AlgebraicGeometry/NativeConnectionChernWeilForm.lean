/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeConnectionChernWeilForm

open MathlibExt.AlgebraicGeometry KahlerClassGeometry SmoothHarmonicBundleGeometry
open ManifoldDifferentialForms HarmonicChernWeilFormulas
open scoped ContDiff Manifold

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]
  (B : SmoothComplexBundle n M r) (C : SmoothConnection B) (q : ℕ)

-- No singular theory or complex manifold instance is needed.
noncomputable example : ChernWeilFormSource B C q := native_connection_chernWeil_form B C q

example (i : Fin B.count) (x : M) (hx : x ∈ B.core.baseSet i)
    (v : Fin ((2 * q + 1) + 1) → Coordinates n) :
    (native_connection_chernWeil_form B C q).form.val.val ⟨x, trivial⟩ v =
      (chernWeilPolynomial r (q + 1) (curvatureValue B C.value i x) (evenVectors q v)).re :=
  (native_connection_chernWeil_form B C q).normalized i x hx v

example : exteriorDerivative ℝ (Coordinates n) M
    (native_connection_chernWeil_form B C q).form.val.val = 0 :=
  congrArg Subtype.val (LinearMap.mem_ker.mp (native_connection_chernWeil_form B C q).form.property)

example (h : IsFlat B C) : (native_connection_chernWeil_form B C q).form = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hx := B.core.mem_baseSet_at x.val
  have he := (native_connection_chernWeil_form B C q).normalized _ _ hx v
  rw [chernWeilValue_of_flat B C (q + 1) (Nat.succ_pos q) _ _ (h _ _ hx)] at he
  exact he
