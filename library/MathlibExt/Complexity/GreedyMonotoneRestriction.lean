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
public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open BooleanCube

private lemma rise {n} (g : BoolCube n → ℝ) (sg : ∀ x, g x = 1 ∨ g x = -1) (mono : Monotone g)
    (i : Fin n) : (𝔼 x, g (Function.update x i true)) = (𝔼 x,g x)+boolInfluence g i := by
  rw [boolInfluence_eq_boolFourierCoeff_of_monotone sg mono,boolFourierCoeff_eq_expect,
    ← expect_add_distrib]; let Q x := g x+g x*cubeChi n {i} x
  have pair x : (Q x+Q (flipCoord x i))/2 = g (Function.update x i true) := by
    have same : Function.update x i (x i)=x := Function.update_eq_self ..
    cases h : x i
    · have eq : flipCoord x i = Function.update x i true := by simp [flipCoord,h]
      simp [Q,h,eq]
    · rw [h] at same; simp [Q,h,same]
  simp_rw [← pair, ← expect_div,expect_add_distrib,expect_comp_flipCoord]
  dsimp [Q]; rw [expect_add_distrib]; ring

private lemma big {n k : ℕ} (hk : 0 < k) (fits : k ^ 3 * 9 ^ k ≤ n) (g : BoolCube n → ℝ)
    (sg : ∀ x, g x = 1 ∨ g x = -1) {v : ℝ} (vp : 0 < v) (v1 : v ≤ 1) (hv : v ≤ boolVariance g) :
    ∃ i, v*k/(4*n) ≤ boolInfluence g i := by
  classical
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have npos : 0<n := lt_of_lt_of_le (by positivity) fits
  have np : (0:ℝ)<n := by exact_mod_cast npos
  let I := boolTotalInfluence g
  have ip : 0<I := vp.trans_le (hv.trans (boolVariance_le_boolTotalInfluence g))
  have : NeZero n := ⟨npos.ne'⟩
  by_contra! no
  have total : I < v*k/4 := by
    have s := sum_lt_sum_of_nonempty (s := univ) (univ_nonempty (α := Fin n)) (fun i _ => no i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    change I < (n:ℝ)*(v*k/(4*n)) at s
    calc I < _ := s
         _ = _ := by field_simp
  have denom : v*k/(4*n) ≤ (v/4)^2/(I^2*9^k) := by
    have fits' : (k:ℝ)^3*9^k ≤ n := by exact_mod_cast fits
    have sqle := pow_le_pow_left₀ ip.le total.le 2
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc (v*k)*(I^2*9^k) ≤ (v*k)*((v*k/4)^2*9^k) := by gcongr
         _ = (v/4)^2*4*(v*((k:ℝ)^3*9^k))/4 := by ring
         _ ≤ (v/4)^2*(4*n) := by
           have l := (mul_le_mul_of_nonneg_right v1 (by positivity : 0≤(k:ℝ)^3*9^k))
           nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (v/4)),
             mul_le_mul_of_nonneg_left fits' (sq_nonneg (v/4)),
             mul_nonneg (sq_nonneg (v/4)) np.le]
  have empty : univ.filter (fun i => (v/4)^2/(I^2*9^k) ≤ boolInfluence g i) = ∅ := by
    apply filter_eq_empty_iff.mpr; intro i _; exact not_le.mpr ((no i).trans_le denom)
  have low := sum_sq_not_subset_le_of_influence sg ip (show 0<v/4 by positivity) k
  change ∑ S with S.card≤k ∧ ¬ S ⊆ univ.filter (fun i => (v/4)^2/(I^2*9^k) ≤ boolInfluence g i),
      boolFourierCoeff n g S^2 ≤ v/4 at low
  rw [empty] at low
  have high := sum_sq_card_gt_le g kp
  have split : boolVariance g = (∑ S : Finset (Fin n) with S.card≤k ∧ ¬ S ⊆ ∅,
      boolFourierCoeff n g S^2) + ∑ S with (k:ℝ)<S.card,boolFourierCoeff n g S^2 := by
    rw [boolVariance_eq_sum_sq,sum_filter,sum_filter,sum_filter, ← sum_add_distrib]
    apply sum_congr rfl; intro S _; by_cases e : S=∅
    · simp [e,kp.le]
    · have pos := nonempty_iff_ne_empty.mpr e; by_cases sm : S.card ≤ k
      · simp [pos,e,sm,show ¬(k:ℝ)<S.card by exact_mod_cast not_lt.mpr sm]
      · simp [pos,e,sm,show (k:ℝ)<S.card by exact_mod_cast lt_of_not_ge sm]
  have small : I/(k:ℝ)<v/4 := (div_lt_iff₀ kp).mpr (by linarith only [total])
  change _ ≤ I/(k:ℝ) at high; linarith

/-- **Fixing a small group of inputs biases a monotone Boolean decision rule.**
Let a monotone sign table on $n$ fair bits have mean at least $-a$, where $0<a<1$.
Choose positive $k$ with $k^3 9^k\le n$. After fixing at most $t$ coordinates to the
positive sign, the mean can be made at least $a$ whenever
$t(1-a^2)k\ge 8n$. The other bits remain independent and fair. Thus one can take a
logarithmic $k$ for large $n$, giving a sublinear coalition for each fixed $a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 9.27, pp. 265–266, gives an asymptotic $O(n/\log n)$ positive
restriction moving the mean from at least $-.99$ to at least $.99$. The criterion with an
arbitrary target level and explicit finite budget is proved here. -/
theorem greedy_monotone_restriction {n k t : ℕ} (hk : 0 < k) (fits : k ^ 3 * 9 ^ k ≤ n)
    (f : BoolCube n → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1) (mono : Monotone f) (a : ℝ)
    (ha : a ∈ Set.Ioo 0 1) (start : -a ≤ 𝔼 x, f x) (budget : 8 * (n : ℝ) ≤ t * (1 - a ^ 2) * k) :
    ∃ J : Finset (Fin n), J.card ≤ t ∧
      a ≤ 𝔼 x : BoolCube n, f (fun i => if i ∈ J then true else x i) := by
  classical
  let g (J : Finset (Fin n)) (x : BoolCube n) := f (fun i => if i ∈ J then true else x i)
  let M J := 𝔼 x,g J x; let h := (1-a^2)*k/(4*n)
  have npos : 0<n := lt_of_lt_of_le (by positivity) fits
  have np : (0:ℝ)<n := by exact_mod_cast npos
  have av : 0 < 1-a^2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0<1+a by linarith [ha.1])]
  have grow (s : ℕ) : ∃ J : Finset (Fin n), J.card ≤ s ∧ (a ≤ M J ∨ M ∅+s*h ≤ M J) := by
    induction s with
    | zero => exact ⟨∅,by simp,Or.inr (by simp)⟩
    | succ s ih =>
      obtain ⟨J,sz,done⟩ := ih; by_cases reached : a ≤ M J
      · exact ⟨J,by omega,Or.inl reached⟩
      have gain := done.resolve_left reached
      have gs (x : BoolCube n) : g J x=1 ∨ g J x= -1 := sg (fun i => if i ∈ J then true else x i)
      have gm : Monotone (g J) := fun x y xy => mono fun i => by
        by_cases hi : i ∈ J <;> simp [hi,xy i]
      have var : 1-a^2 ≤ boolVariance (g J) := by
        rw [boolVariance_eq_expect_sq_sub_sq]; have sq x : g J x^2=1 := by
          rcases gs x with z|z <;> simp [z]
        simp_rw [sq,Fintype.expect_const]; change _ ≤ 1-(M J)^2
        have init : M ∅ = 𝔼 x, f x := by simp [M,g]
        have hn : 0≤h := by
          dsimp [h]; apply div_nonneg _ (by positivity)
          exact mul_nonneg av.le (by positivity)
        have lower : -a ≤ M J := by rw [init] at gain; nlinarith [mul_nonneg (Nat.cast_nonneg s) hn]
        nlinarith [mul_nonneg (by linarith : 0≤a-M J) (by linarith : 0≤a+M J)]
      obtain ⟨i,hi⟩ := big hk fits (g J) gs av
        (by nlinarith [sq_nonneg a]) var
      have eq : M (insert i J)=M J+boolInfluence (g J) i := by
        rw [← rise (g J) gs gm]; apply expect_congr rfl; intro x _; apply congrArg f; funext j
        by_cases same : j=i <;> simp [same,Function.update_of_ne]
      exact ⟨insert i J,(card_insert_le ..).trans (by omega),Or.inr (by
        rw [eq]; push_cast; linarith)⟩
  obtain ⟨J,sz,yes|gain⟩ := grow t
  · exact ⟨J,sz,yes⟩
  · refine ⟨J,sz,?_⟩; change a ≤ M J
    have b : 2 ≤ (t:ℝ)*h := by
      dsimp [h]; rw [← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith only [budget]
    have init : M ∅ = 𝔼 x, f x := by simp [M,g]
    rw [init] at gain; linarith [ha.2]

end MathlibExt.Complexity
