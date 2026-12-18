/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

namespace InformationTheory

open Finset

/-- **A posterior draw costs at most twice the optimal classification error.**
For a finite observation law and a nonempty finite label alphabet, let the truth and the
randomized guess be independent conditional on the observation, both with its posterior law.
The draw's error is the mean of $1-\sum_j p_j^2$, where $p$ is the observed posterior. A
posterior mode minimizes error among all deterministic guesses; its error $e$ bounds the
posterior-draw error between $e$ and $2e$. No factor smaller than two suffices, even for a
single binary posterior. The weighted comparison also holds for unnormalized nonnegative
observation masses.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
Learning*, author edition of August 16, 2024, §17.3, (17.4), p. 347, states the optimality of
MAP decoding for equiprobable messages under a given encoder. The finite-label posterior-draw
error identity, factor of two and sharpness, including the comparison for unnormalized
observation weights, are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> The statement and proof here
are this formalization’s own. -/
public theorem posterior_sampling_error {Y J : Type*} [Fintype Y] [Fintype J] [Nonempty J]
    [DecidableEq J] (q : Y → ℝ) (p : Y → J → ℝ) (hq : ∀ y, 0 ≤ q y)
    (hp : ∀ y j, 0 ≤ p y j) (pn : ∀ y, ∑ j, p y j = 1) :
    let det := fun g : Y → J => ∑ y, q y*(1-p y (g y))
    let draws := ∑ y, q y*∑ i, ∑ j, if i=j then 0 else p y i*p y j
    (∃ g, (∀ f, det g ≤ det f) ∧ draws = ∑ y, q y*(1-∑ j, (p y j)^2) ∧
      det g ≤ draws ∧ draws ≤ 2*det g) ∧
      ∀ c : ℝ, c < 2 → ∃ r ∈ Set.Ioo (0:ℝ) (1/2), c*min r (1-r) < 2*r*(1-r) := by
  classical
  intro det draws
  constructor
  · choose g _ hg using fun y => exists_max_image univ (p y) univ_nonempty
    have best y j := hg y j (mem_univ _)
    have risk y : (∑ i, ∑ j, if i=j then 0 else p y i*p y j) = 1-∑ i, (p y i)^2 := by
      have e i j : (if i=j then 0 else p y i*p y j) = p y i*p y j-
          (if i=j then (p y i)^2 else 0) := by split <;> simp_all [sq]
      simp_rw [e,sum_sub_distrib,← mul_sum,pn,mul_one]; simp [pn]
    have lo y : (∑ i, (p y i)^2) ≤ p y (g y) := by
      calc _ ≤ ∑ i, p y i*p y (g y) := sum_le_sum fun i _ => by
             rw [sq]; exact mul_le_mul_of_nonneg_left (best y i) (hp _ _)
           _ = _ := by rw [← sum_mul,pn,one_mul]
    have hi y : (p y (g y))^2 ≤ ∑ i, (p y i)^2 :=
      single_le_sum (fun i _ => sq_nonneg (p y i)) (mem_univ _)
    refine ⟨g,fun f => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (by linarith [best y (f y)]) (hq y),?_,?_,?_⟩
    · dsimp only [draws]; simp_rw [risk]
    · dsimp only [det,draws]; simp_rw [risk]
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by linarith [lo y]) (hq y)
    · dsimp only [det,draws]; rw [mul_sum]; simp_rw [risk]; apply sum_le_sum; intro y _
      rw [← mul_left_comm]; apply mul_le_mul_of_nonneg_left _ (hq y)
      nlinarith [hi y,sq_nonneg (1-p y (g y))]
  · intro c hc; let r := min (1/4:ℝ) ((2-c)/4)
    have a : 0 < r := lt_min (by norm_num) (by linarith)
    have b : r ≤ 1/4 := min_le_left ..; have k : r ≤ (2-c)/4 := min_le_right ..
    refine ⟨r,⟨a,by linarith⟩,?_⟩; rw [min_eq_left (by linarith : r ≤ 1-r)]
    nlinarith [mul_pos a (show 0<2*(1-r)-c by linarith)]

end InformationTheory
