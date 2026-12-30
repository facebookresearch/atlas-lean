/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.SmoothNumberGaps.RadicalDescent

open MathlibExt.NumberTheory.SmoothNumberGaps

-- Adjoining a root at one exponent leaves the corresponding difference a nonpower.
example {K : Type} [Field K] [NumberField K] {n d q : ℕ} (hn : n.Prime)
    (hz : ∃ z : K, IsPrimitiveRoot z n) (hd : NoPowerMultiple K d n) (hq : d.Coprime q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      (∃ x : L, x ^ n = (q : L)) ∧ ∀ y : L, y ^ n ≠ (d : L) := by
  obtain ⟨L, _, _, _, hx, hy⟩ := adjoin_test_root (d := fun _ : Unit => d)
    (n := fun _ => n) (fun _ => hn) (Function.injective_of_subsingleton _)
    (fun _ => hz) (fun _ => hd) () hq
  exact ⟨L, inferInstance, inferInstance, inferInstance, hx, by simpa using hy () 1 (by simp)⟩
