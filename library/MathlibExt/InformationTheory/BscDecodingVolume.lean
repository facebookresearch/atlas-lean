/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **Decoding volume converse for the binary symmetric channel.**
Fix a binary block of length $n$, crossover probability $0<d<1/2$, and a deterministic code
with a finite message alphabet. Suppose every message is decoded correctly with probability
at least the noise mass of the radius-$L$ Hamming ball about its codeword. Then each decoding
region contains at least $V=\sum_{j=0}^L\binom nj$ words and the code size times $V$ is at most
$2^n$. Here a word at distance $h$ has probability $(1-d)^n[d/(1-d)]^h$. The claim only
bounds the sizes: the actual regions need not contain the balls. Codewords may repeat.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.32(a), p. 469. The exercise asks for the decoding
region size using a binomial quantile for a binary symmetric channel with crossover strictly
between zero and one half. The formulation for any qualifying radius, directly in terms of ball
mass, and the summed code-size bound are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bsc_decoding_volume {M : Type*} [Fintype M] [DecidableEq M] (n L : ℕ)
    {d : ℝ} (hd : 0 < d) (hh : d < 1 / 2) (f : M → Fin n → Bool)
    (g : (Fin n → Bool) → M) :
    let W := fun m y => (1 - d) ^ n * (d / (1 - d)) ^ hammingDist (f m) y
    let D := fun m => univ.filter (fun y => g y = m)
    let B := fun m => Hamming.ball (f m) L
    let V := ∑ j ∈ range (L + 1), n.choose j
    (∀ m, (∑ y ∈ B m, W m y) ≤ ∑ y ∈ D m, W m y) →
      (∀ m, V ≤ (D m).card) ∧ Fintype.card M * V ≤ 2 ^ n := by
  classical
  intro W D B V ok
  let t := d / (1-d)
  let c := (1-d)^n*t^L
  have dp : 0 < 1-d := by linarith
  have tp := div_pos hd dp
  have tl : t ≤ 1 := (div_le_one dp).2 (by linarith)
  have cp : 0<c := mul_pos (pow_pos dp _) (pow_pos tp _)
  have bound m : V ≤ (D m).card := by
    have cardB : (B m).card = V := by simp [B,V]
    have inside y (hy : y ∈ B m) : c ≤ W m y :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one tp.le tl (Hamming.mem_ball.mp hy))
        (pow_nonneg dp.le _)
    have outside y (hy : y ∉ B m) : W m y ≤ c := by
      have z : L < hammingDist (f m) y := lt_of_not_ge (fun z => hy (Hamming.mem_ball.mpr z))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one tp.le tl z.le) (pow_nonneg dp.le _)
    let diff := fun (s : Finset (Fin n → Bool)) => ∑ y ∈ s, (W m y - c)
    have le : diff (D m) ≤ diff (B m) := by
      have point y : (if y ∈ D m then W m y-c else 0) ≤ (if y ∈ B m then W m y-c else 0) := by
        by_cases hb : y ∈ B m <;> by_cases hD : y ∈ D m
        · simp [hb,hD]
        · simpa only [ite_eq_right hD,ite_eq_left hb,sub_nonneg] using inside y hb
        · simpa only [ite_eq_left hD,ite_eq_right hb,sub_nonpos] using outside y hb
        · simp [hb,hD]
      simpa [diff,sum_ite_mem] using sum_le_sum (s := univ) fun y _ => point y
    have eq s : diff s = (∑ y ∈ s, W m y) - (s.card : ℝ)*c := by simp [diff,sum_sub_distrib]
    rw [eq,eq] at le; have cs : ((B m).card : ℝ)*c ≤ ((D m).card : ℝ)*c := by linarith [ok m]
    have cs' : (B m).card ≤ (D m).card := by exact_mod_cast (le_of_mul_le_mul_right cs cp)
    rwa [cardB] at cs'
  refine ⟨bound,?_⟩
  have eq : (∑ m, (D m).card) = 2^n := by
    dsimp only [D]; rw [sum_card_fiberwise_eq_card_filter]; simp
  simpa using (sum_le_sum (s := univ) fun m _ => bound m).trans eq.le

end InformationTheory
