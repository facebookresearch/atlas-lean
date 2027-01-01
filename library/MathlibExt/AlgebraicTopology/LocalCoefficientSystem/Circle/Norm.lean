/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Line
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Transport along a block of lifted edges
-/

public noncomputable section
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A)

abbrev stepMap := T.toLinearMap - LinearMap.id
abbrev quotient := A ⧸ (stepMap T).range
abbrev residue := (stepMap T).range.mkQ
abbrev normMap (d : ℕ) : Module.End ℤ A := ∑ i ∈ Finset.range d, (T ^ i).toLinearMap

lemma step_apply (a : A) : stepMap T a = T a - a := rfl
lemma mem_fixed_iff (a : A) : a ∈ T.toLinearMap.fixedSubmodule ↔ stepMap T a = 0 :=
  LinearMap.mem_fixedSubmodule_iff.trans (sub_eq_zero (a := T a)).symm
lemma norm_apply (d : ℕ) (a : A) : normMap T d a = ∑ i ∈ Finset.range d, (T ^ i) a := by
  simp [normMap, LinearMap.sum_apply]

lemma norm_succ (d : ℕ) (a : A) : normMap T (d + 1) a = normMap T d a + (T ^ d) a := by
  rw [norm_apply, Finset.sum_range_succ, norm_apply]

private lemma forget_pow (i : ℕ) : (T ^ i).toLinearMap = T.toLinearMap ^ i :=
  map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := ℤ) (M := A)) T i

lemma telescope (d : ℕ) (a : A) : normMap T d (stepMap T a) = stepMap (T ^ d) a := by
  have h := geom_sum_mul T.toLinearMap d
  simp only [← forget_pow] at h
  exact DFunLike.congr_fun h a

lemma telescope' (d : ℕ) (a : A) : stepMap T (normMap T d a) = stepMap (T ^ d) a := by
  have h := mul_geom_sum T.toLinearMap d
  simp only [← forget_pow] at h
  exact DFunLike.congr_fun h a

abbrev evalAtZero : (ℤ →₀ A) →+ A :=
  Finsupp.liftAddHom fun i => (T ^ i).toLinearMap.toAddMonoidHom

lemma eval_single (i : ℤ) (a : A) : evalAtZero T (Finsupp.single i a) = (T ^ i) a :=
  Finsupp.liftAddHom_apply_single ..

/-- **A block of lifted circle edges reads as the sum of successive transports.**
For a fibre $A$ and forward transport $T$, the oriented path of $d$ consecutive positive
edges starting at vertex zero, each carrying $a$ in the lifted trivialization, reads as
$N_d(a)=a+Ta+\cdots+T^{d-1}a$. Its boundary reads as $T^da-a$, including the empty path.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the nontrivial integral line. The transport sum and
its boundary for arbitrary fibres and covering degrees are derived here. -/
lemma block_read (d : ℕ) (a : A) : evalAtZero T (segment (d : ℤ) a) = normMap T d a ∧
    evalAtZero T (boundary (segment (d : ℤ) a)) = stepMap (T ^ d) a := by
  constructor
  · induction d with
    | zero => simp [segment, norm_apply]
    | succ d ih => rw [Nat.cast_succ, segment_succ, AddMonoidHom.add_apply, map_add, ih, norm_succ]
                   simp [evalAtZero]
  · rw [boundary_segment, map_sub, eval_single, eval_single, zpow_zero]; rfl

end CellularTopology.CircleMonodromy
