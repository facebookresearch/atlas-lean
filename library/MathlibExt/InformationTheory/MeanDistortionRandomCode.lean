/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private lemma no_hit (M : ℕ) {s γ : ℝ} (hs : s ∈ Set.Icc 0 1) (hg : 0 < γ) (hsg : s ≤ γ) :
    (1-s/γ)^M ≤ 1-s+exp (-(M:ℝ)/γ) := by
  have e := convexOn_exp.2 (x := 0) (y := -(M:ℝ)/γ) (Set.mem_univ _) (Set.mem_univ _)
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at e
  have p := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hg).mpr hsg)) (one_sub_le_exp_neg (s/γ)) M
  rw [← exp_nat_mul,show (M:ℝ)*(-(s/γ)) = s*(-(M:ℝ)/γ) by ring] at p
  linarith [p.trans e,mul_le_of_le_one_left (exp_pos (-(M:ℝ)/γ)).le hs.2]

/-- **One-shot mean-distortion coding with a fallback.** Let $p$ be a finite source law, $W$
a test channel to a finite reconstruction alphabet, $q$ its output law, and $d$ a nonnegative
distortion. Given a fallback $y_0$ and an integer $M\ge0$, one deterministic reconstruction
map uses at most $M+1$ words and never costs more than $d(X,y_0)$. For every $\gamma>0$ its
expected distortion is at most the test-channel mean plus
$e^{-M/\gamma}\mathbb E[d(X,y_0)]+\mathbb E[d(X,y_0)1_{W(Y\mid X)>\gamma q(Y)}]$,
where the pair $(X,Y)$ has law $pW$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.1.2, Theorem 25.2, pp. 493–495, for finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mean_distortion_random_code {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → ℝ) (W d : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) (hd : ∀ x y, 0 ≤ d x y)
    (y₀ : Y) (M : ℕ) : let q := fun y => ∑ x, p x * W x y
    ∃ g : X → Y, (univ.image g).card ≤ M + 1 ∧ (∀ x, d x (g x) ≤ d x y₀) ∧
      ∀ γ : ℝ, 0 < γ → (∑ x, p x * d x (g x)) ≤ ∑ x, p x *
        ((∑ y, W x y * d x y) + d x y₀ * (exp (-(M:ℝ)/γ) +
        ∑ y, if γ*q y < W x y then W x y else 0)) := by
  classical
  intro q
  let cost := fun g : X → Y => ∑ x, p x*d x (g x)
  let ok := fun g : X → Y => (univ.image g).card ≤ M+1 ∧ ∀ x, d x (g x) ≤ d x y₀
  have init : ok (fun _ => y₀) := ⟨(card_le_one.mpr (by simp_all)).trans (by omega),fun _ => le_rfl⟩
  obtain ⟨g,hg,best⟩ := exists_min_image (univ.filter ok) cost ⟨_,mem_filter.mpr ⟨mem_univ _,init⟩⟩
  refine ⟨g,(mem_filter.mp hg).2.1,(mem_filter.mp hg).2.2,?_⟩
  intro γ hγ
  let r := fun x y => if γ*q y < W x y then 0 else W x y
  let s := fun x => ∑ y, r x y
  let U := fun x => ∑ y, r x y * min (d x y₀) (d x y)
  let A := fun x => 1-s x/γ
  let R := fun x => U x/s x
  have q0 y : 0 ≤ q y := sum_nonneg fun x _ => mul_nonneg (hp _) (hw _ _)
  have qn : ∑ y, q y = 1 := by dsimp [q]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,pn]
  have r0 x y : 0 ≤ r x y := by dsimp [r]; split <;> simp [hw]
  have rw' x y : r x y ≤ W x y := by dsimp [r]; split <;> simp [hw]
  have rq x y : r x y ≤ γ*q y := by
    dsimp [r]; split <;> rename_i h
    · exact mul_nonneg hγ.le (q0 y)
    · exact le_of_not_gt h
  have s0 x : 0 ≤ s x := sum_nonneg fun y _ => r0 x y
  have s1 x : s x ≤ 1 := (sum_le_sum fun y _ => rw' x y).trans_eq (wn x)
  have sg x : s x ≤ γ := (sum_le_sum fun y _ => rq x y).trans_eq (by rw [← mul_sum,qn,mul_one])
  have a0 x : 0 ≤ A x := sub_nonneg.mpr ((div_le_one hγ).mpr (sg x))
  have u0 x : 0 ≤ U x := sum_nonneg fun y _ => mul_nonneg (r0 _ _) (le_min (hd _ _) (hd _ _))
  have ub x : U x ≤ d x y₀*s x := (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (min_le_left _ (d x y)) (r0 x y)).trans_eq
      (by rw [← sum_mul,mul_comm])
  have R0 x : 0 ≤ R x := div_nonneg (u0 x) (s0 x)
  have Rb x : R x ≤ d x y₀ := by
    rcases (s0 x).eq_or_lt with h | h
    · simp [R,← h,hd]
    · exact (div_le_iff₀ h).mpr (ub x)
  have mass x : s x*R x = U x := by
    by_cases h : s x = 0
    · have z := ub x; rw [h,mul_zero] at z; simp [h,z.antisymm (u0 x)]
    · exact mul_div_cancel₀ _ h
  let next := fun (f : X → Y) y x => if d x y < d x (f x) then y else f x
  have changeCost f y x : d x (next f y x) = min (d x (f x)) (d x y) := by
    dsimp [next]; split <;> rename_i h
    · exact (min_eq_right h.le).symm
    · exact (min_eq_left (le_of_not_gt h)).symm
  have step f (bounded : ∀ x, d x (f x) ≤ d x y₀) x :
      (∑ y, q y*d x (next f y x)) ≤ A x*d x (f x)+U x/γ := by
    have term (y) : q y*d x (next f y x) ≤ (q y-r x y/γ)*d x (f x) +
        r x y/γ*min (d x y₀) (d x y) := by
      rw [changeCost]
      have t : 0 ≤ q y-r x y/γ := sub_nonneg.mpr
        ((div_le_iff₀ hγ).mpr (by rw [mul_comm]; exact rq x y))
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (d x (f x)) (d x y)) t
      have h2 := mul_le_mul_of_nonneg_left (min_le_min_right (d x y) (bounded x))
        (div_nonneg (r0 x y) hγ.le)
      linarith
    apply (sum_le_sum fun y _ => term y).trans_eq
    dsimp only [A,s,U]; simp only [sum_add_distrib,← sum_mul,sum_sub_distrib,← sum_div,qn]
    congr 1; rw [sum_div]; apply sum_congr rfl; intro y _; ring
  have construct (n : ℕ) (weight : X → ℝ) (wp : ∀ x, 0 ≤ weight x) :
      ∃ (C : Finset Y) (f : X → Y), C.card ≤ n+1 ∧ (∀ x, f x ∈ C) ∧
        (∀ x, d x (f x) ≤ d x y₀) ∧ (∑ x, weight x*d x (f x)) ≤
        ∑ x, weight x*(R x+A x^n*(d x y₀-R x)) := by
    induction n generalizing weight with
    | zero => exact ⟨{y₀},fun _ => y₀,by simp,by simp,fun _ => le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨C,f,hC,mem,bounded,hf⟩ := ih (fun x => weight x*A x) fun x => mul_nonneg (wp _) (a0 _)
      let L := fun y => ∑ x, weight x*d x (next f y x)
      have yn : Nonempty Y := ⟨y₀⟩
      obtain ⟨y,_,hy⟩ := exists_min_image (univ : Finset Y) L univ_nonempty
      refine ⟨insert y C,next f y,(card_insert_le _ _).trans (by omega),?_,?_,?_⟩
      · intro x; dsimp [next]; split <;> simp [mem]
      · intro x; rw [changeCost]; exact (min_le_left _ _).trans (bounded x)
      have av := sum_le_sum (s := univ) fun j hj => mul_le_mul_of_nonneg_left (hy j hj) (q0 j)
      rw [← sum_mul,qn,one_mul] at av
      have swap : ∑ j, q j*L j = ∑ x, weight x*∑ j, q j*d x (next f j x) := by
        dsimp [L]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro x _
        apply sum_congr rfl; intro j _; ring
      rw [swap] at av
      have hstep := sum_le_sum (s := univ) fun x _ =>
        mul_le_mul_of_nonneg_left (step f bounded x) (wp x)
      apply (av.trans hstep).trans
      calc _ = (∑ x, weight x*A x*d x (f x)) + ∑ x, weight x*(U x/γ) := by
              rw [← sum_add_distrib]; apply sum_congr rfl; intro x _; ring
           _ ≤ _ := (add_le_add_left (a := ∑ x, weight x*(U x/γ)) hf).trans_eq (by
             rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
             rw [pow_succ,← mass]; dsimp only [A]; ring)
  obtain ⟨C,f,hC,mem,hf,bd⟩ := construct M p hp
  have valid : ok f := ⟨(card_le_card (image_subset_iff.mpr (fun x _ => mem x))).trans hC,hf⟩
  apply ((best f (mem_filter.mpr ⟨mem_univ _,valid⟩)).trans bd).trans
  apply sum_le_sum; intro x _; apply mul_le_mul_of_nonneg_left _ (hp x)
  have hpow := no_hit M ⟨s0 x,s1 x⟩ hγ (sg x)
  have tail : 1-s x = ∑ y, if γ*q y < W x y then W x y else 0 := by
    rw [← wn x]; dsimp only [s]; rw [← sum_sub_distrib]; apply sum_congr rfl
    intro y _; dsimp only [r]; split <;> simp
  have cmp : U x ≤ ∑ y, W x y*d x y := sum_le_sum fun y _ =>
    mul_le_mul (rw' x y) (min_le_right _ _) (le_min (hd _ _) (hd _ _)) (hw _ _)
  rw [← tail]; have pos := exp_pos (-(M:ℝ)/γ)
  nlinarith [mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr (Rb x)),mass x,
    mul_nonneg pos.le (R0 x)]

end InformationTheory
