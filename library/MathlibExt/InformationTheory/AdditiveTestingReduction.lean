/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace InformationTheory

open Finset

/-- **Testing an additive channel reduces exactly to testing its noise.**
In a finite additive commutative group, observe an input $X$ of known law and the output
$X+Z$. Under the two hypotheses, the noise is independent of the input and has laws $p$ and
$q$ respectively. The set of pairs of acceptance probabilities for all randomized tests of
$(X,X+Z)$ is exactly that for tests of $Z$ alone, regardless of the input law. In particular
for independent binary symmetric flips versus uniform reference noise, knowledge of the
transmitted word does not change the attainable testing region after subtracting it. The
sum identity also holds when the noise weights are not probability laws.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §22.1, (22.4), p. 425, for the binary symmetric channel versus a fair
reference. The statement extends the reduction to arbitrary finite group noise laws.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem additive_testing_reduction {G : Type*} [AddCommGroup G] [Fintype G]
    (w p q : G → ℝ) (hw : ∀ x, 0 ≤ w x) (wn : ∑ x, w x = 1) :
    let pairs := fun (r : G → ℝ) (h : G → G → ℝ) => ∑ x, ∑ y, w x*r (y-x)*h x y
    let noise := fun (r h : G → ℝ) => ∑ z, r z*h z
    {v : ℝ × ℝ | ∃ h : G → G → ℝ, (∀ x y, h x y ∈ Set.Icc 0 1) ∧ v=(pairs p h,pairs q h)} =
      {v : ℝ × ℝ | ∃ k : G → ℝ, (∀ z, k z ∈ Set.Icc 0 1) ∧ v=(noise p k,noise q k)} := by
  intro pairs noise
  let avg := fun (h : G → G → ℝ) z => ∑ x, w x*h x (z+x)
  have eval (r : G → ℝ) h : pairs r h=noise r (avg h) := by
    have shift x : (∑ y, w x*r (y-x)*h x y) = ∑ z, w x*r z*h x (z+x) := by
      simpa [Equiv.addRight] using
        (Equiv.sum_comp (Equiv.addRight x) (fun y => w x*r (y-x)*h x y)).symm
    dsimp only [pairs,noise,avg]; simp_rw [shift,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro z _; apply sum_congr rfl; intro x _; ring
  ext v; constructor
  · rintro ⟨h,ok,rfl⟩
    refine ⟨avg h,fun z => ⟨sum_nonneg fun x _ => mul_nonneg (hw x) (ok x _).1,?_⟩,
      Prod.ext (eval p h) (eval q h)⟩
    exact (sum_le_sum fun x (_ : x∈univ) => mul_le_of_le_one_right (hw x) (ok x _).2).trans_eq wn
  · rintro ⟨k,ok,rfl⟩; let h := fun x y => k (y-x)
    have back z : avg h z = k z := by
      dsimp only [h,avg]; simp only [add_sub_cancel_right,← sum_mul,wn,one_mul]
    refine ⟨h,fun x y => ok _,?_⟩; rw [eval p h,eval q h,funext back]

end InformationTheory
