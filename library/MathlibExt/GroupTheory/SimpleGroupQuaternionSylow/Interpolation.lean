/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.NonUnitalSubring.Basic

/-!
# Exact separation of a finite set of central characters

Subtracting a coordinate value and dividing by a unit difference separates one pair.
Products and complements combine the pairwise separators into the characteristic function.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

/-- **Separator with unit differences.** Let $S$ be an $R$-subalgebra of $R^X$, for a finite set
$X$ and a commutative ring $R$. Let $B\subseteq X$. If for each $j\in B$ and $i\notin B$ some
$f\in S$ has $f(j)-f(i)$ invertible in $R$, then the indicator of $B$ belongs to $S$. This also
holds if $B$ or its complement is empty. The interpolation argument is derived here to separate
central characters over a local coefficient ring.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central congruences)][breuerCTBlocks]. -/
public theorem indicator_mem_of_unit_differences {R X : Type*} [CommRing R] [Finite X]
    [DecidableEq X] (S : Subalgebra R (X → R)) (B : Finset X)
    (h : ∀ j ∈ B, ∀ i ∉ B, ∃ f ∈ S, IsUnit (f j - f i)) :
    (fun x ↦ if x ∈ B then (1 : R) else 0) ∈ S := by
  classical
  let enum : Fintype X := Fintype.ofFinite X
  let C := Finset.univ \ B
  have hp (j : B) (i : C) : ∃ f ∈ S, f j = 1 ∧ f i = 0 := by
    obtain ⟨w, hw, u, hu⟩ := h j j.property i (Finset.mem_sdiff.mp i.property).2
    let a := algebraMap R (X → R)
    refine ⟨a (↑u⁻¹) * (w - a (w i)), S.mul_mem (S.algebraMap_mem _) (S.sub_mem hw
      (S.algebraMap_mem _)), ?_, ?_⟩
    · change ↑u⁻¹ * (w j - w i) = 1
      rw [← hu, Units.inv_mul]
    · change ↑u⁻¹ * (w i - w i) = 0
      rw [sub_self, mul_zero]
  choose f hf hj hi using hp
  let p (j : B) := ∏ i : C, f j i
  have hpS (j : B) : p j ∈ S := S.prod_mem fun i _ ↦ hf j i
  let v := 1 - ∏ j : B, (1 - p j)
  have hv : v ∈ S := S.sub_mem S.one_mem (S.prod_mem fun j _ ↦ S.sub_mem S.one_mem (hpS j))
  convert hv using 1
  funext x
  by_cases hx : x ∈ B
  · let j : B := ⟨x, hx⟩
    have hp1 : p j x = 1 := by simp [p, Finset.prod_apply, show x = j.val from rfl, hj]
    have hprod : (∏ b : B, (1 - p b x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hp1, sub_self])
    simp only [ite_eq_left hx, v, Pi.sub_apply, Pi.one_apply, Finset.prod_apply, hprod, sub_zero]
  · let i : C := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩
    have hp0 (j : B) : p j x = 0 := by
      simpa only [p, Finset.prod_apply] using
        (Finset.prod_eq_zero (Finset.mem_univ i) (hi j i) : (∏ b : C, f j b i) = 0)
    simp [v, Finset.prod_apply, hp0, hx]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
