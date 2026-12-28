/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.NormConvergence

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Polynomial averages of a cyclic rotation, as a finitely additive system. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.NormConvergence

open MathlibExt.Dynamics.PolynomialAverages

/-- The rotation of the cyclic group of order three, with the sum over the group. -/
noncomputable def rotation : MeanSystem ℤ (ZMod 3) where
  act k x := (k : ZMod 3) + x
  alg := ⊤
  mean f := ∑ x, f x
  act_zero x := by simp
  act_add g h x := by push_cast; ring
  bounded f _ := ⟨∑ x, |f x|, fun x =>
    Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)⟩
  comp_mem _ _ _ := Algebra.mem_top
  mean_add f _ g _ := Finset.sum_add_distrib
  mean_smul c f _ := by simp [Finset.mul_sum]
  mean_nonneg f _ h := Finset.sum_nonneg fun x _ => h x
  mean_comp f _ g := Fintype.sum_equiv (Equiv.addLeft (g : ZMod 3)) _ _ fun _ => rfl

-- The averages of products along `n` and `n ^ 2` are Cauchy in mean square.
example (f : Fin 2 → ZMod 3 → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀, ∀ K ≥ K₀, ∀ K' ≥ K₀, rotation.mean (fun x =>
      (rotation.avg ![fun n => (n : ℤ), fun n => (n : ℤ) ^ 2] f K x -
        rotation.avg ![fun n => (n : ℤ), fun n => (n : ℤ) ^ 2] f K' x) ^ 2) ≤ ε := by
  refine normConverges_of_isPolySeq 2 ℤ {fun n : ℕ => (n : ℤ), fun n : ℕ => (n : ℤ) ^ 2}
    (Set.toFinite _) ?_ (ZMod 3) rotation (Fin 2) _ f (fun i => by fin_cases i <;> simp)
    (fun _ => Algebra.mem_top) ε hε
  rintro q (rfl | rfl)
  · intro h k n
    simp only [fwdDiff]
    push_cast
    ring
  · intro h k n
    simp only [fwdDiff]
    push_cast
    ring

-- On the ultraproduct of the averages a function that does not depend on the parameters keeps its
-- mean.
example (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.atTop) (f : ZMod 3 → ℝ) :
    (rotation.ultra U).mean (fun y => f y.2.2) = rotation.mean f := by
  have hf : (fun y : ℕ × ℕ × ZMod 3 => f y.2.2) ∈ rotation.ultraAlg :=
    ⟨fun _ _ => Algebra.mem_top, (rotation.bounded f Algebra.mem_top).imp fun C hC y => hC _⟩
  refine tendsto_nhds_unique (rotation.tendsto_fibreMean U hf) ?_
  refine tendsto_const_nhds.congr' (hU (Filter.eventually_atTop.2 ⟨1, fun N hN => ?_⟩))
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hN
  simp [MeanSystem.fibreMean, hN']

end MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.NormConvergence
