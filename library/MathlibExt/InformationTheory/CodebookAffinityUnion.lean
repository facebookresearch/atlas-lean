/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Pairwise output affinities bound decoding error for a fixed codebook.**
Transmit one of finitely many messages through $n$ independent uses of a finite-output
channel $W$, with arbitrary input alphabet and codewords $c_i$. If decoding selects any
message of largest likelihood, the error probability given $i$ is at most
$\sum_{j\ne i}\prod_k\sum_y\sqrt{W(y\mid c_{ik})W(y\mid c_{jk})}$. Consequently the
uniform-message error for a nonempty message set is bounded by the mean of these row sums.
Repeated codewords, likelihood ties and zero transition probabilities are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.31(a), displayed code bound and additive Bhattacharyya
distance, p. 469. The exercise asks for an average error bound using base-two Bhattacharyya
distances for a code. The conditional bounds for each message, expressed as products of
affinities with ties and repeated words permitted, and their average are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem codebook_affinity_union {I X Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] (n : ℕ) (c : I → Fin n → X) (W : X → Y → ℝ) (wp : ∀ x y, 0 ≤ W x y)
    (wn : ∀ x, ∑ y, W x y = 1) (dec : (Fin n → Y) → I) :
    let p := fun i (y : Fin n → Y) => ∏ k, W (c i k) (y k)
    let err := fun i => ∑ y, if dec y = i then 0 else p i y
    let bd := fun i => ∑ j, if j = i then 0 else ∏ k, ∑ y, √(W (c i k) y * W (c j k) y)
    (∀ i y, p i y ≤ p (dec y) y) → (∀ i, (∑ y, p i y) = 1 ∧ err i ≤ bd i) ∧
      (∑ i, err i) / Fintype.card I ≤ (∑ i, bd i) / Fintype.card I := by
  classical
  intro p err bd ml
  have nz i y : 0 ≤ p i y := prod_nonneg fun _ _ => wp _ _
  let aff := fun i j y => √(p i y*p j y)
  have collapse i j : (∑ y, aff i j y) = ∏ k, ∑ y, √(W (c i k) y * W (c j k) y) := by
    have atom y : aff i j y = ∏ k, √(W (c i k) (y k)*W (c j k) (y k)) := by
      dsimp only [aff,p]
      rw [← prod_mul_distrib,Real.sqrt_prod _ (fun _ _ => mul_nonneg (wp _ _) (wp _ _))]
    simp_rw [atom]; exact (Fintype.prod_sum (fun k y => √(W (c i k) y*W (c j k) y))).symm
  have each i : err i ≤ bd i := by
    have point y : (if dec y=i then 0 else p i y) ≤ ∑ j, if j=i then 0 else aff i j y := by
      have nn j : 0 ≤ (if j=i then 0 else aff i j y) := by
        split <;> first | rfl | exact sqrt_nonneg _
      by_cases h : dec y=i
      · simpa [h] using sum_nonneg (s := univ) (fun j _ => nn j)
      · have t : p i y ≤ aff i (dec y) y :=
          le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left (ml i y) (nz i y)])
        have s := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ (dec y))
        simpa [h] using t.trans (by simpa [h] using s)
    have h := sum_le_sum (s := univ) fun y _ => point y
    rw [sum_comm] at h; have e j : (∑ y, if j=i then 0 else aff i j y)=
        if j=i then 0 else ∏ k,∑ y,√(W (c i k) y*W (c j k) y) := by
          by_cases h : j=i <;> simp [h,collapse]
    simpa only [e] using h
  refine ⟨fun i => ⟨?_,each i⟩,
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => each i) (Nat.cast_nonneg _)⟩
  dsimp only [p]; rw [← Fintype.prod_sum (fun k y => W (c i k) y)]; simp [wn]

end InformationTheory
