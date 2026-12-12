/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def extend (h : ℕ → ℝ) (r k : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (r.choose j : ℝ)*h (k+j)

private lemma extend_step (h : ℕ → ℝ) (r k : ℕ) :
    extend h (r+1) k = extend h r k + extend h r (k+1) := by
  dsimp only [extend]
  rw [sum_range_succ' (fun j => (((r+1).choose j:ℝ))*h (k+j)) (r+1)]
  simp_rw [Nat.choose_succ_succ',Nat.cast_add,add_mul,sum_add_distrib]
  have e := sum_range_succ' (fun j => (r.choose j:ℝ)*h (k+j)) (r+1)
  rw [sum_range_succ] at e
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r),Nat.cast_zero,zero_mul,add_zero,
    Nat.choose_zero_right,Nat.cast_one,one_mul] at e ⊢
  simp only [Nat.add_assoc,Nat.add_comm 1] at e ⊢; linarith only [e]

/-- **Positive finite coin forecasts satisfying the adjacent swap law are determined by their
terminal count histogram.**
A head at time $s$ with $k$ heads so far has probability $q(s,k)$ strictly between zero
and one. Head-tail and tail-head must have equal probability at each adjacent square for
prefix probabilities to depend only on time and count. This is also sufficient. If $h_k$
is the terminal probability of one particular word with $k$ heads, the common weight of a
prefix with $k$ heads and $r$ positions left is $\sum_j\binom rj h_{k+j}$. The next-head
probability is the head successor weight divided by the current weight. Conversely every
positive array of terminal word weights, normalized with binomial multiplicities, gives
such a rule. Predictions outside the time-count triangle are immaterial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a–b), pp. 239–240, discusses mixtures of uniform count
layers and restrictions. The finite-horizon characterization of positive predictive rules is
proved here. -/
theorem finite_coin_bridge_reconstruction (N : ℕ) (q : ℕ → ℕ → ℝ)
    (interior : ∀ s < N, ∀ k ≤ s, q s k ∈ Set.Ioo (0 : ℝ) 1) :
    let W := fun (h : ℕ → ℝ) s k => ∑ j∈range (N-s+1),((N-s).choose j:ℝ)*h (k+j)
    let good := fun h : ℕ → ℝ => (∀ k≤N,0<h k) ∧ W h 0 0=1
    let fit := fun (h : ℕ → ℝ) (p : ℕ → ℕ → ℝ) => ∀ s<N,∀ k≤s,
      p s k=W h (s+1) (k+1)/W h s k
    let swaps := fun (p : ℕ → ℕ → ℝ) => ∀ s,s+1<N → ∀ k≤s,
      p s k*(1-p (s+1) (k+1))=(1-p s k)*p (s+1) k
    (swaps q ↔ ∃ h,good h ∧ fit h q) ∧
      (∀ h v,good h → good v → fit h q → fit v q → ∀ k≤N,h k=v k) ∧
      ∀ h,good h → let p := fun s k => W h (s+1) (k+1)/W h s k
        swaps p ∧ ∀ s<N,∀ k≤s,p s k∈Set.Ioo (0:ℝ) 1 := by
  classical
  intro W good fit swaps
  have endW h k : W h N k=h k := by simp [W]
  have step h s (sN : s<N) k : W h s k=W h (s+1) k+W h (s+1) (k+1) := by
    change extend h (N-s) k=extend h (N-(s+1)) k+extend h (N-(s+1)) (k+1)
    rw [show N-s=N-(s+1)+1 by omega,extend_step]
  have pos h (g : good h) s (sN : s≤N) k (ks : k≤s) : 0<W h s k := by
    apply sum_pos' (fun j hj => mul_nonneg (Nat.cast_nonneg _)
      (g.1 _ (by have := mem_range.mp hj; omega)).le)
    exact ⟨0,mem_range.mpr (by omega),by simpa using g.1 k (ks.trans sN)⟩
  have edges h (g : good h) (p : ℕ → ℕ → ℝ) (f : fit h p) s (sN : s<N) k (ks : k≤s) :
      W h (s+1) (k+1)=W h s k*p s k ∧ W h (s+1) k=W h s k*(1-p s k) := by
    have e := (eq_div_iff (pos h g s sN.le k ks).ne').mp (f s sN k ks)
    exact ⟨by linarith only [e],by linarith only [e,step h s sN k]⟩
  have reverse h (g : good h) (p : ℕ → ℕ → ℝ) (f : fit h p) : swaps p := by
    intro s sN k ks; have e := (edges h g p f s (by omega) k ks)
    have l := (edges h g p f (s+1) sN (k+1) (by omega)).2
    have r := (edges h g p f (s+1) sN k (by omega)).1
    rw [e.1] at l; rw [e.2] at r
    apply mul_left_cancel₀ (pos h g s (by omega) k ks).ne'; linarith only [l,r]
  refine ⟨⟨?_,fun ⟨h,g,f⟩ => reverse h g q f⟩,?_,?_⟩
  · intro swap
    let u : ℕ → ℕ → ℝ := Nat.rec (fun _ => 1) (fun s a k => Nat.casesOn k
      (a 0*(1-q s 0)) (fun j => a j*q s j))
    have head s k : u (s+1) (k+1)=u s k*q s k := rfl
    have tail s (sN : s<N) k (ks : k≤s) : u (s+1) k=u s k*(1-q s k) := by
      induction s generalizing k with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero ks; rfl
      | succ s ih =>
        cases k with
        | zero => rfl
        | succ k =>
          rw [head (s+1) k,head s k,ih (by omega) k (by omega)]
          have e := swap s sN k (by omega); linear_combination -(u s k)*e
    have uz s (sN : s≤N) k (ks : k≤s) : 0<u s k := by
      induction s generalizing k with
      | zero => change 0<(1:ℝ); norm_num
      | succ s ih =>
        cases k with
        | zero =>
          rw [tail s (by omega) 0 (Nat.zero_le _)]
          exact mul_pos (ih (by omega) _ (by omega))
            (sub_pos.mpr (interior s (by omega) 0 (by omega)).2)
        | succ j =>
          rw [head]
          exact mul_pos (ih (by omega) _ (by omega)) (interior s (by omega) j (by omega)).1
    have back (r : ℕ) : ∀ s,s+r=N → ∀ k≤s,W (u N) s k=u s k := by
      induction r with
      | zero =>
        intro s eq k _; have e : s=N := by omega
        rw [e,endW]
      | succ r ih =>
        intro s eq k ks
        rw [step _ _ (by omega),ih (s+1) (by omega) k (by omega),
          ih (s+1) (by omega) (k+1) (by omega),tail s (by omega) k ks,head]; ring
    have id s (sN : s≤N) k (ks : k≤s) := back (N-s) s (by omega) k ks
    refine ⟨u N,⟨uz N le_rfl,by rw [id 0 (Nat.zero_le _) 0 le_rfl]; rfl⟩,?_⟩
    intro s sN k ks; rw [id _ (by omega) _ (by omega),id s sN.le k ks,head]
    field_simp [(uz s sN.le k ks).ne']
  · intro h v gh gv fh fv; have agree s (sN : s≤N) k (ks : k≤s) : W h s k=W v s k := by
      induction s generalizing k with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero ks; exact gh.2.trans gv.2.symm
      | succ s ih =>
        cases k with
        | zero =>
          rw [(edges h gh q fh s (by omega) 0 (by omega)).2,
            (edges v gv q fv s (by omega) 0 (by omega)).2,ih (by omega) 0 (by omega)]
        | succ k =>
          rw [(edges h gh q fh s (by omega) k (by omega)).1,
            (edges v gv q fv s (by omega) k (by omega)).1,ih (by omega) k (by omega)]
    intro k ks; simpa only [endW] using agree N le_rfl k ks
  · intro h g p; have f : fit h p := fun _ _ _ _ => rfl
    refine ⟨reverse h g p f,?_⟩; intro s sN k ks
    dsimp only [p]; refine ⟨div_pos (pos h g _ (by omega) _ (by omega)) (pos h g s sN.le k ks),?_⟩
    apply (div_lt_one (pos h g s sN.le k ks)).mpr
    linarith only [step h s sN k,pos h g (s+1) (by omega) k (by omega)]

end MathlibExt.Probability
