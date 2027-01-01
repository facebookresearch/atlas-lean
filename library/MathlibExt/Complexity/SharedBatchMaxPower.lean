/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem batchPowBound (u v c : ℝ) (hv : 0 ≤ v) (hc : 0 < c)
    (h : ∀ k : ℕ, c*u^(2^k)≤v^(2^k)) : u≤v := by
  by_contra! lt; have pu := hv.trans_lt lt
  have r : v/u<1 := (div_lt_one pu).mpr lt
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hc r
  have kk (i : ℕ) : i<2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have small := pow_le_pow_of_le_one (div_nonneg hv pu.le) r.le (kk k).le
  have ge : c≤(v/u)^(2^k) := by rw [div_pow]; exact (le_div_iff₀ (pow_pos pu _)).mpr (h k)
  linarith only [ge,small,hk]

/-- **Paired maxima with an unobserved shared batch size determine a power ambiguity.**
Two panels share a positive, finitely supported random size. Conditional on the shared size,
the panels are independent and each consists of iid draws from the same parent CDF, which does
not depend on that size. Compare two models with minimum sizes $d,e$ carrying positive mass.
Suppose the first proposed parent CDF spans the full unit interval.
The marginal maximum CDF and the probability both maxima fall below the same threshold
coincide exactly when the parent powers $F^d,G^e$ agree and the size PGFs satisfy
$P(x^e)=Q(x^d)$ on the unit interval. In particular equal minimum sizes leave no alias.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, asks about evaluating a cube function under
independent coordinate biases. The power-ambiguity classification for conditionally independent
panels sharing an unobserved positive batch size is proved here. -/
theorem shared_batch_max_power {T : Type*} (F G : T → ℝ) (N M d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (a : Fin (N + 1) → ℝ) (b : Fin (M + 1) → ℝ) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (a0 : 0 < a 0) (b0 : 0 < b 0) (a1 : ∑ i, a i = 1) (b1 : ∑ i, b i = 1)
    (fbox : ∀ t, F t ∈ Icc (0 : ℝ) 1) (gbox : ∀ t, G t ∈ Icc (0 : ℝ) 1)
    (onto : ∀ x ∈ Icc (0 : ℝ) 1, ∃ t, F t = x) :
    let P := fun x : ℝ => x^d*(∑ i,a i*x^(i:ℕ)); let Q := fun x : ℝ => x^e*(∑ i,b i*x^(i:ℕ))
    (∀ t,P (F t)=Q (G t) ∧ P ((F t)^2)=Q ((G t)^2)) ↔
      (∀ t,(F t)^d=(G t)^e) ∧ ∀ x∈Icc (0:ℝ) 1,P (x^e)=Q (x^d) := by
  classical
  intro P Q
  have bounds {n : ℕ} (w : Fin (n+1) → ℝ) (nn : ∀ i,0≤w i) (sum : ∑ i,w i=1) x
      (hx : x∈Icc (0:ℝ) 1) : (w 0≤∑ i,w i*x^(i:ℕ)) ∧ (∑ i,w i*x^(i:ℕ))≤1 := by
    constructor
    · simpa using single_le_sum (f := fun i : Fin (n+1) => w i*x^(i:ℕ))
        (fun i _ => mul_nonneg (nn i) (pow_nonneg hx.1 _)) (mem_univ 0)
    · rw [←sum]; apply sum_le_sum; intro i _
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2 (n := (i:ℕ))) (nn i)
  have qi : StrictMonoOn Q (Icc (0:ℝ) 1) := by
    intro x hx y hy xy; dsimp only [Q]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ xy hx.1 he.ne')
      (b0.trans_le (bounds b nb b1 x hx).1))
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 xy.le _) (nb i))) (pow_nonneg hy.1 _)
  have box x (hx : x∈Icc (0:ℝ) 1) (k : ℕ) : x^k∈Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
  have cancel (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (q : x^e=y^e) : x=y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact False.elim ((pow_lt_pow_left₀ lt hx he.ne').ne q)
    · exact eq
    · exact False.elim ((pow_lt_pow_left₀ gt hy he.ne').ne q.symm)
  constructor
  · intro obs
    have step t : ∃ s,F s=(F t)^2 ∧ G s=(G t)^2 := by
      obtain ⟨s,h⟩ := onto _ (box _ (fbox t) 2)
      refine ⟨s,h,qi.injOn (gbox s) (box _ (gbox t) 2) ?_⟩
      rw [←(obs s).1,h,(obs t).2]
    have rep t (k : ℕ) : ∃ s,F s=(F t)^(2^k) ∧ G s=(G t)^(2^k) := by
      induction k with
      | zero => exact ⟨t,by simp,by simp⟩
      | succ k ih => obtain ⟨s,h,g⟩ := ih; obtain ⟨v,l,r⟩ := step s
                     exact ⟨v,by rw [l,h,←pow_mul,pow_succ 2 k],by rw [r,g,←pow_mul,pow_succ 2 k]⟩
    have low s : a 0*(F s)^d≤(G s)^e ∧ b 0*(G s)^e≤(F s)^d := by
      have u := bounds a na a1 _ (fbox s); have v := bounds b nb b1 _ (gbox s); have z := (obs s).1
      dsimp only [P,Q] at z; constructor <;> linarith only [z,
        mul_le_mul_of_nonneg_left u.1 (pow_nonneg (fbox s).1 d),
        mul_le_mul_of_nonneg_left u.2 (pow_nonneg (fbox s).1 d),
        mul_le_mul_of_nonneg_left v.1 (pow_nonneg (gbox s).1 e),
        mul_le_mul_of_nonneg_left v.2 (pow_nonneg (gbox s).1 e)]
    have equal t : (F t)^d=(G t)^e := by
      by_cases atzero : F t=0
      · have v := (low t).2; rw [atzero,zero_pow hd.ne'] at v ⊢
        exact le_antisymm (pow_nonneg (gbox t).1 _) (nonpos_of_mul_nonpos_right v b0)
      apply le_antisymm
      · apply batchPowBound _ _ (a 0) (pow_nonneg (gbox t).1 _) a0
        intro k; obtain ⟨s,h,g⟩ := rep t k; have v := (low s).1
        rwa [h,g,←pow_mul,←pow_mul,Nat.mul_comm (2^k) d,Nat.mul_comm (2^k) e,pow_mul,pow_mul] at v
      · apply batchPowBound _ _ (b 0) (pow_nonneg (fbox t).1 _) b0
        intro k; obtain ⟨s,h,g⟩ := rep t k; have v := (low s).2
        rwa [h,g,←pow_mul,←pow_mul,Nat.mul_comm (2^k) d,Nat.mul_comm (2^k) e,pow_mul,pow_mul] at v
    refine ⟨equal,fun x hx => ?_⟩; obtain ⟨s,fs⟩ := onto _ (box _ hx e)
    have gs : G s=x^d := cancel _ _ (gbox s).1 (pow_nonneg hx.1 _) (by
      rw [←equal,fs,←pow_mul,←pow_mul,Nat.mul_comm e d])
    simpa only [fs,gs] using (obs s).1
  · rintro ⟨eq,rule⟩ t
    obtain ⟨x,hx,z⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
      (f := fun y : ℝ => y^e) (by fun_prop) (by simpa [zero_pow he.ne'] using fbox t)
    change x^e=F t at z
    have g : x^d=G t := cancel _ _ (pow_nonneg hx.1 _) (gbox t).1 (by
      rw [←eq,←z,←pow_mul,←pow_mul,Nat.mul_comm d e])
    refine ⟨by simpa only [z,g] using rule x hx,?_⟩
    have v := rule (x^2) (box x hx 2)
    rwa [←pow_mul,←pow_mul,Nat.mul_comm 2 e,Nat.mul_comm 2 d,pow_mul,pow_mul,z,g] at v

end MathlibExt.Probability
