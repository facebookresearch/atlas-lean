/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.DualMatrix

open TrivSqZeroExt MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

-- Every vector in the kernel, with any first variation of the cyclic vector,
-- determines a unique commuting dual-number triple.
example {k : Type*} [Field k] {n : ℕ} (t : MatrixTriple k n) (ht : Commute t.X t.Y)
    (d : t.variation.ker) (v : Fin n → k) :
    ∃! w : MatrixTriple (DualNumber k) n,
      w.map (fstHom k k k).toRingHom = t ∧ w.direction = (d.val, v) ∧ Commute w.X w.Y := by
  obtain ⟨w, hw, hd⟩ := t.exists_direction (d.val, v)
  refine ⟨w, ⟨hw, hd, (t.commute_iff_direction ht w hw).mpr ?_⟩, ?_⟩
  · rw [hd]
    exact d.property
  · exact fun z hz ↦ MatrixTriple.ext_direction (hz.1.trans hw.symm) (hz.2.1.trans hd.symm)
