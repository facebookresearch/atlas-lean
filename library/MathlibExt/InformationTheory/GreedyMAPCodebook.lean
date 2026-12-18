/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Lattice.Fold

namespace InformationTheory

open Finset Real
open scoped NNReal

/-- **Greedy codebook guarantee for maximum-likelihood decoding.** For a channel $W$ with
a finite output alphabet and a finite set $C$ of distinct inputs, define its total success
$S(C)$ by summing
the largest likelihood $W(y\mid x)$ in $C$ at each output $y$, and set $S(\varnothing)=0$.
For equiprobable codewords this is code size times optimal success probability. Start with the
empty codebook and at each step add a word maximizing the new total success. After $k$ steps
its score is at least $(1-e^{-k/t})S(T)$ for every competing codebook $T$ of size $t>0$.
Adding an already chosen word is allowed in ties, including after all inputs have been used.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §18.7, Theorem 18.14 and its codebook application, pp. 367–368, for greedy
insertion of new words and the factor $1-e^{-k/t}$. The version proved here compares with each
finite competitor and permits repeated maximizing choices, without assuming a finite input
alphabet.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem greedy_map_codebook {X Y : Type*} [DecidableEq X] [Fintype Y]
    (W : X → PMF Y) (C : ℕ → Finset X) (x : ℕ → X) (h0 : C 0 = ∅)
    (hn : ∀ i, C (i + 1) = insert (x i) (C i)) :
    let S := fun A : Finset X => ∑ y, (↑(A.sup fun a => (W a y).toNNReal) : ℝ)
    (∀ i a, S (insert a (C i)) ≤ S (insert (x i) (C i))) → ∀ (k : ℕ) (T : Finset X), T.Nonempty →
      (1-exp (-(k:ℝ)/T.card))*S T ≤ S (C k) := by
  classical
  intro S greedy k T ht
  let peak := fun (A : Finset X) y => A.sup (fun a => (W a y).toNNReal)
  have cost (A : Finset X) : 0 ≤ S A := sum_nonneg fun y _ => NNReal.coe_nonneg _
  have bound (A : Finset X) : S T - S A ≤ ∑ a ∈ T, (S (insert a A)-S A) := by
    dsimp only [S]; simp_rw [← sum_sub_distrib]; rw [sum_comm]
    apply sum_le_sum; intro y _
    let v := fun a : X => (W a y).toNNReal
    let z := peak A y
    have inc (i : X) : (0 : ℝ) ≤ ((v i ⊔ z : ℝ≥0) : ℝ) - z :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr le_sup_right)
    obtain ⟨j,hj,e⟩ := exists_mem_eq_sup T ht v
    simp only [sup_insert]; change (↑(T.sup v) : ℝ) - z ≤ ∑ j ∈ T, (((v j ⊔ z : ℝ≥0):ℝ) - z)
    rw [e]; exact (sub_le_sub_right (NNReal.coe_le_coe.mpr le_sup_left) _).trans
      (single_le_sum (fun i _ => inc i) hj)
  let t := (T.card : ℝ)
  have pos : 0 < t := by dsimp [t]; exact_mod_cast ht.card_pos
  have one : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ T.card from ht.card_pos)
  let a := 1-1/t
  have a0 : 0 ≤ a := sub_nonneg.mpr ((div_le_one pos).mpr one)
  have gap (i : ℕ) : S T - S (C (i+1)) ≤ a*(S T-S (C i)) := by
    have h := (bound (C i)).trans (sum_le_sum (s := T) fun j _ =>
      sub_le_sub_right (greedy i j) (S (C i)))
    rw [← hn, sum_const,nsmul_eq_mul] at h; dsimp only [a]; field_simp; linarith
  have H (i : ℕ) : S T-S (C i) ≤ a^i*S T := by
    induction i with
    | zero => simp [h0,S]
    | succ i ih => exact (gap i).trans ((mul_le_mul_of_nonneg_left ih a0).trans_eq (by ring))
  have ha : a^k ≤ exp (-(k:ℝ)/t) := by
    rw [show -(k:ℝ)/t = (k:ℝ)*(-(1/t)) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ a0 (one_sub_le_exp_neg _) _
  linarith [H k,mul_le_mul_of_nonneg_right ha (cost T)]

end InformationTheory
