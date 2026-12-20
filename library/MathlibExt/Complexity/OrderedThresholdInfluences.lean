/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma face_order (c a b : ℝ) (order : |b| ≤ |a|) :
    let f := fun r : ℝ => decide (0 ≤ r)
    let edge := fun u v : Bool => if u ≠ v then (1:ℝ) else 0
    edge (f (c+a+b)) (f (c+a-b)) + edge (f (c-a+b)) (f (c-a-b)) ≤
      edge (f (c+a+b)) (f (c-a+b)) + edge (f (c+a-b)) (f (c-a-b)) := by
  dsimp only
  by_cases A : 0 ≤ c+a+b <;> by_cases B : 0 ≤ c+a-b <;>
    by_cases C : 0 ≤ c-a+b <;> by_cases D : 0 ≤ c-a-b <;> norm_num [A,B,C,D] <;>
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    simp_all only [abs_of_nonneg,abs_of_nonpos] <;> linarith

/-- **Threshold weights order feature pivotality under uniform inputs.**
For a threshold gate with real offset and real weights on $n$ independent fair signs,
output true when the affine score is nonnegative and false otherwise. If one weight has
magnitude at least that of another, flipping its bit changes the prediction at least as
often. In particular, sorting inputs by decreasing absolute weight sorts their uniform
pivotal probabilities in the same weak order. Zero weights and threshold ties are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 5.3, p. 134, asks for monotone ordering of coordinate influences
when the threshold weights are sorted by magnitude. With the sign convention of §5.1, p. 113,
the pairwise pivotality comparison is proved here. -/
theorem ordered_threshold_influences {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i j : Fin n)
    (weights : |a j| ≤ |a i|) :
    let f := fun x : BoolCube n => decide (0 ≤ t + ∑ l, a l*cubeVal (x l))
    let inf := fun k => 𝔼 x, if f x ≠ f (flipCoord x k) then (1:ℝ) else 0
    inf j ≤ inf i := by
  classical
  intro f inf; by_cases eq : i=j
  · simp [eq]
  let u (x : BoolCube n) k := a k*cubeVal (x k)
  let v x := t+∑ k, u x k
  have flip x k : v (flipCoord x k) = v x - 2*u x k := by
    have out l (hl : l ∈ univ.erase k) : u (flipCoord x k) l = u x l := by
      simp [u,(mem_erase.mp hl).1]
    dsimp only [v]; rw [← add_sum_erase univ _ (mem_univ k),sum_congr rfl out,
      ← add_sum_erase univ (u x) (mem_univ k)]; cases b : x k <;> simp [u,b] <;> ring
  let E (k) (x : BoolCube n) := if f x ≠ f (flipCoord x k) then (1:ℝ) else 0
  have per x : E j x + E j (flipCoord x i) ≤ E i x + E i (flipCoord x j) := by
    let A := u x i; let B := u x j; let c := v x-A-B
    have wa : |B| ≤ |A| := by simpa [B,A,u,abs_mul,abs_cubeVal] using weights
    have v0 : v x = c+A+B := by dsimp [c]; ring
    have vi : v (flipCoord x i) = c-A+B := by rw [flip,v0]; dsimp [A]; ring
    have vj : v (flipCoord x j) = c+A-B := by rw [flip,v0]; dsimp [B]; ring
    have vij : v (flipCoord (flipCoord x i) j) = c-A-B := by
      rw [flip,vi]; simp [u,B,Ne.symm eq]; ring
    have vji : v (flipCoord (flipCoord x j) i) = c-A-B := by
      rw [flip,vj]; simp [u,A,eq]; ring
    have label z : f z = decide (0 ≤ v z) := rfl
    dsimp only [E]; simp_rw [label]
    rw [vij,vji,vi,vj,v0]; exact face_order c A B wa
  have av := expect_le_expect (s := univ) fun x _ => per x
  rw [expect_add_distrib,expect_add_distrib,expect_comp_flipCoord,expect_comp_flipCoord] at av
  change (𝔼 x, E j x) ≤ 𝔼 x, E i x; linarith

end BooleanCube
