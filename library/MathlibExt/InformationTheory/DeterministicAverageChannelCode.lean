/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Finset
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

/-- **Derandomization for average channel error.** Let $W$ be a channel between finite input and
output alphabets.
Send one of $M\ge1$ equally probable messages. A randomized encoder draws an input from the
message's row $E_i$, and a randomized decoder draws a message from $D_y$ after seeing output
$y$. Some deterministic encoder $c$ and maximum-likelihood decoder $d$ succeed at least as
often. Their success probability is $M^{-1}\sum_y\max_i W(c_i,y)$, with any likelihood tie
resolved by choosing a maximizer. This comparison concerns average, not maximal, error.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §17.3, (17.4)–(17.5) and the derandomization argument, p. 347.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem deterministic_average_channel_code {X Y : Type*} [Fintype X] [Fintype Y]
    {M : ℕ} (hM : 0 < M) (W : X → PMF Y) (E : Fin M → PMF X) (D : Y → PMF (Fin M)) :
    ∃ (c : Fin M → X) (d : Y → Fin M), (∀ y i, W (c i) y ≤ W (c (d y)) y) ∧
      (∑ i, ∑ x, (E i x).toReal * ∑ y, (W x y).toReal * (D y i).toReal) / M ≤
        (∑ y, (W (c (d y)) y).toReal) / M ∧
      (∑ i, ∑ y, if d y = i then (W (c i) y).toReal else 0) / M =
        (∑ y, (W (c (d y)) y).toReal) / M := by
  classical
  have hm : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hx : Nonempty X := (E (⟨0,hM⟩)).support_nonempty.to_type
  let s := fun i x => ∑ y, (W x y).toReal * (D y i).toReal
  have opt (i : Fin M) := exists_max_image (univ : Finset X) (s i) univ_nonempty
  choose c _ best using opt
  have ml (y : Y) := exists_max_image (univ : Finset (Fin M)) (fun i => W (c i) y) univ_nonempty
  choose d _ hd using ml
  refine ⟨c,d,fun y i => hd y i (mem_univ _), div_le_div_of_nonneg_right ?_ (by positivity), ?_⟩
  · calc _ ≤ ∑ i, s i (c i) := by
           apply sum_le_sum; intro i _
           calc _ ≤ ∑ x, (E i x).toReal * s i (c i) := sum_le_sum fun x h =>
                  mul_le_mul_of_nonneg_left (best i x h) ENNReal.toReal_nonneg
                _ = _ := by rw [← sum_mul,sum_toReal_eq_one,one_mul]
         _ = ∑ y, ∑ i, (W (c i) y).toReal * (D y i).toReal := sum_comm
         _ ≤ _ := by
           apply sum_le_sum; intro y _
           calc _ ≤ ∑ i, (W (c (d y)) y).toReal * (D y i).toReal := sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_right
                    (ENNReal.toReal_mono ((W _).apply_ne_top y) (hd y i hi))
                    ENNReal.toReal_nonneg
                _ = _ := by rw [← mul_sum,sum_toReal_eq_one,mul_one]
  · rw [sum_comm]; simp

end InformationTheory
