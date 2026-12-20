/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.RandomCodingBound

namespace InformationTheory

open Finset
open MathlibExt.InformationTheory.RandomCodingBound (sum_prod_mul_apply)
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private lemma rivals {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) (B : X → Prop) [DecidablePred B] :
    (∑ c : J → X, (∏ i, p (c i))*(if ∃ i, B (c i) then 1 else 0)) ≤
      min 1 (Fintype.card J * ∑ x, if B x then p x else 0) := by
  classical
  have norm : (∑ c : J → X, ∏ i, p (c i)) = 1 := by rw [← Fintype.prod_sum]; simp [hs]
  refine le_min ?_ ?_
  · apply le_trans _ norm.le; apply sum_le_sum; intro c _
    split <;> simp [prod_nonneg fun i _ => hp (c i)]
  · calc _ ≤ ∑ c : J → X, (∏ i, p (c i))*∑ j, (if B (c j) then 1 else 0 : ℝ) := by
           apply sum_le_sum; intro c _
           apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => hp _)
           split_ifs with h
           · obtain ⟨i,hi⟩ := h; have := single_le_sum (f := fun j => if B (c j) then 1 else (0:ℝ))
               (fun j _ => by split <;> norm_num) (mem_univ i); simpa [hi] using this
           · exact sum_nonneg fun j _ => by split <;> norm_num
         _ = _ := by
           simp only [mul_sum]; rw [sum_comm]
           simp_rw [sum_prod_mul_apply p hs _ (fun x => if B x then (1:ℝ) else 0)]
           simp only [sum_const,card_univ,nsmul_eq_mul,mul_ite,mul_one,mul_zero]
           rw [mul_sum]; simp only [mul_ite,mul_zero]

/-- **Random-coding union bound.** For a finite channel, an input law, and $M\ge1$ equiprobable
messages, a deterministic code exists whose mean error is at most the expected clipped union
bound. Given the transmitted input and received output, count a fresh independent input as a
rival if its likelihood is at least that of the transmitted input; multiply this probability
by $M-1$ and clip at one before taking the expectation.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §18.5, Theorem 18.8, (18.14), pp. 359–360. Likelihood ordering agrees with
information-density ordering on outputs of positive marginal mass.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_coding_union_bound {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF X)
    (W : X → PMF Y) (M : ℕ) (hM : 0 < M) :
    ∃ (c : Fin M → X) (d : Y → Fin M),
      (∑ i, ∑ y, if d y ≠ i then ((W (c i)) y).toReal else 0) / M ≤
        ∑ x, (P x).toReal * ∑ y, (W x y).toReal * min 1 (((M:ℝ)-1) *
          ∑ a, if W x y ≤ W a y then (P a).toReal else 0) := by
  classical
  let p := fun x => (P x).toReal
  let w := fun x y => (W x y).toReal
  have hp (x) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hs : ∑ x, p x = 1 := sum_toReal_eq_one P
  let wt := fun c : Fin M → X => ∏ i, p (c i)
  let hit := fun (c : Fin M → X) i y => ∃ j : {j // j ≠ i}, W (c i) y ≤ W (c j) y
  let bad := fun (c : Fin M → X) i y => w (c i) y * (if hit c i y then 1 else 0 : ℝ)
  let rv := fun x y => min 1 (((M:ℝ)-1)*∑ a, if W x y ≤ W a y then p a else 0)
  let cost := fun c => ∑ i, ∑ y, bad c i y
  have hx : Nonempty X := P.support_nonempty.to_type
  have hm : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  obtain ⟨c,_,hmin⟩ := exists_min_image (univ : Finset (Fin M → X)) cost univ_nonempty
  have hd (y : Y) := exists_max_image (univ : Finset (Fin M)) (fun i => W (c i) y) univ_nonempty
  choose d _ hd using hd
  refine ⟨c,d, (div_le_iff₀ (by exact_mod_cast hM : (0:ℝ) < M)).mpr ?_⟩
  have point (i : Fin M) (y : Y) : (∑ C, wt C*bad C i y) ≤ ∑ x, p x*w x y*rv x y := by
    let J := {j : Fin M // j ≠ i}
    let F := fun (x : X) (v : J → X) => (p x*w x y) *
      ((∏ j, p (v j)) * if ∃ j, W x y ≤ W (v j) y then (1:ℝ) else 0)
    let e := Equiv.piSplitAt i (fun _ : Fin M => X)
    have he (C : Fin M → X) : wt C*bad C i y = Function.uncurry F (e C) := by
      simp only [wt,bad,e,F,hit,Equiv.piSplitAt_apply,Function.uncurry]
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => p (C j)) i]; ring
    simp_rw [he]; rw [e.sum_comp, Fintype.sum_prod_type]; apply sum_le_sum; intro x _
    change (∑ v, F x v) ≤ _; dsimp only [F]; rw [← mul_sum]
    have hc : (Fintype.card J : ℝ) = M-1 := by
      simp only [J,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
      exact Nat.cast_sub (show 1 ≤ M from hM) |>.trans (by simp)
    have hh := rivals (J := J) p hp hs (fun a => W x y ≤ W a y)
    rw [hc] at hh; exact mul_le_mul_of_nonneg_left hh (mul_nonneg (hp _) ENNReal.toReal_nonneg)
  have hdist : ∑ C, wt C = 1 := by dsimp [wt]; rw [← Fintype.prod_sum]; simp [hs]
  calc _ ≤ cost c := by
         apply sum_le_sum; intro i _; apply sum_le_sum; intro y _; by_cases h : d y = i
         · simp [h,bad]; split <;> simp [w]
         · have hh : hit c i y := ⟨⟨d y,h⟩,hd y i (mem_univ _)⟩; simp [h,bad,hh,w]
       _ = ∑ C, wt C*cost c := by rw [← sum_mul,hdist,one_mul]
       _ ≤ ∑ C, wt C*cost C := sum_le_sum fun C hC => mul_le_mul_of_nonneg_left (hmin C hC)
           (prod_nonneg fun j _ => hp _)
       _ = ∑ i, ∑ y, ∑ C, wt C*bad C i y := by
         simp only [cost,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
       _ ≤ ∑ _i : Fin M, ∑ y, ∑ x, p x*w x y*rv x y := sum_le_sum fun i _ =>
         sum_le_sum fun y _ => point i y
       _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm];
                   simp only [mul_assoc,← mul_sum,rv,w,p]; ring

end InformationTheory
