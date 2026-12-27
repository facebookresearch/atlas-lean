/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.IrrationalSlope.Product
import MathlibExt.Topology.Algebra.IrrationalSlope.Examples
import MathlibExt.Topology.Algebra.IrrationalSlope.Types
import Mathlib.Tactic

/-!
# Algebraic and topological tests in the marked integer bases
-/

noncomputable section
open Set Function Topology Matrix Topology.IrrationalSlope
namespace IrrationalSlopeTest

example {a : ℝ} (ha : Irrational a) : ¬ DiscreteTopology (groupAt a) := nondiscrete ha
example {a : ℝ} (ha : Irrational a) : (leg a 1).IsComplement' (leg a a) := complementary ha
example {a : ℝ} (ha : Irrational a) : IsClosed (leg a a : Set (groupAt a)) ∧
    Nonempty (ContinuousAddEquiv ℤ (leg a a)) := ⟨closed_leg _ _,(cyclic_legs ha).2⟩
example {a : ℝ} (ha : Irrational a) : ¬ Continuous (coordinates ha).symm := by
  intro h; apply (discontinuous_coefficients ha).1; exact continuous_fst.comp h
example {a : ℝ} (ha : Irrational a) (i j : ℤ) : second ha (coordinates ha (i,j)) = j :=
  second_read ha i j
example {a b : ℝ} (ha : Irrational a) (hb : Irrational b) :
    Continuous (send ha hb (0 : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [matrix_test]; simp
example {a : ℝ} (ha : Irrational a) : Continuous (send ha ha 1) := by rw [matrix_test]; simp
example {a : ℝ} (ha : Irrational a) : ¬ Continuous (send ha ha !![1,0;0,-1]) := by
  rw [matrix_test]; simp; intro h; exact ha.ne_zero (by linarith)
example {a : ℝ} (ha : Irrational a) : Surjective (send ha ha !![1,0;0,-1]) := by
  rw [send_onto]; norm_num [det_fin_two]
example {a : ℝ} (ha : Irrational a) : ¬ Surjective (send ha ha !![2,0;0,2]) := by
  rw [send_onto]; norm_num [det_fin_two,Int.isUnit_iff]
example {a : ℝ} (ha : Irrational a) : Continuous (send ha ha !![2,0;0,2]) := by
  rw [matrix_test]; simp
example {a b : ℝ} (ha : Irrational a) (hb : Irrational b) : Nonempty (groupAt a ≃+ groupAt b) :=
  (countable_class hb).2 a ha
example {b : ℝ} (hb : Irrational b) : (isomorphs b).Countable := (countable_class hb).1
example {a : ℝ} (ha : Irrational a) :
    Nonempty (ContinuousAddEquiv (groupAt (a+1)) (groupAt a)) := by
  have h : Irrational (a+1) := by simpa using ha.add_intCast 1
  apply (slope_iff h ha).mpr; exact ⟨1,0,1,1,by decide,by simp [add_comm]⟩

example : groupAt (2*Real.sqrt 2) < groupAt (Real.sqrt 2) := doubled_root.1
example : IsEmpty (ContinuousAddEquiv (groupAt (2*Real.sqrt 2)) (groupAt (Real.sqrt 2))) :=
  doubled_root.2.2.2

end IrrationalSlopeTest
