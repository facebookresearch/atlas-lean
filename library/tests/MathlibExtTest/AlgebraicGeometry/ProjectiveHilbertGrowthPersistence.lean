/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProjectiveHilbertGrowthPersistence
import MathlibExt.RingTheory.MvPolynomial.MacaulayGrowth
import Mathlib.Algebra.Field.ZMod

/-! For a homogeneous ideal in a standard graded polynomial ring over a field, generation through
`d > 0` and `H(d + 1) = E.successor` for a Macaulay expansion `E` of `H(d)` imply
`H(t + 1) = F.successor` for every `t ≥ d` and expansion `F` of `H(t)`; over `ZMod 2`, generation
through degree one with `H(1) = 2` and `H(2) = 3` gives `H(3) = 4`. -/

open MvPolynomial MathlibExt.RingTheory.ProjectiveHilbertGrowth
open WantedExt.AlgebraicGeometry.ProjectiveHilbertGrowthWanted

attribute [local instance] MvPolynomial.gradedAlgebra

example {k : Type*} [Field k] {n d t : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k)) (hd : 0 < d)
    (hg : GeneratedThrough I d) (E : MacaulayExpansion d (hilbertFunction I d))
    (hm : hilbertFunction I (d + 1) = E.successor) (ht : d ≤ t)
    (F : MacaulayExpansion t (hilbertFunction I t)) : hilbertFunction I (t + 1) = F.successor :=
  gotzmann_persistence (I := I) (d := d) (hd := hd) (hgen := hg) (E := E) (heq := hm) t ht F

example {n : ℕ} (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) (ZMod 2)))
    (hg : GeneratedThrough I 1) (h₁ : hilbertFunction I 1 = 2) (h₂ : hilbertFunction I 2 = 3) :
    hilbertFunction I 3 = 4 := by
  obtain ⟨E⟩ := MacaulayExpansion.nonempty Nat.one_pos (hilbertFunction I 1)
  obtain ⟨F⟩ := MacaulayExpansion.nonempty (by decide : 0 < 2) (hilbertFunction I 2)
  have hmax : hilbertFunction I 2 = E.successor := by
    rw [E.successor_eq_macaulayPow, h₁, h₂, Nat.macaulayPow_one]
    decide
  have h := gotzmann_persistence I 1 Nat.one_pos hg E hmax 2 (by decide) F
  rw [F.successor_eq_macaulayPow, h₂, Nat.macaulayPow_succ_eq 1 3 3 (by decide) (by decide)] at h
  exact h
