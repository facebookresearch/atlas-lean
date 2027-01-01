/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem samePair (a b c d : ℝ)
    (s : a + b = c + d) (sq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have p : (a-c)*(a-d)=0 := by linear_combination (sq+(a-b-c-d)*s)/2
  rcases mul_eq_zero.mp p with z|z
  · exact Or.inl ⟨sub_eq_zero.mp z,by linarith only [s,z]⟩
  · exact Or.inr ⟨sub_eq_zero.mp z,by linarith only [s,z]⟩

/-- **Three thresholds per gap length reconstruct every neighboring pair on a hidden ring.**
The positive gap lengths on a ring are distinct integers bounded by $N$. Choose a boundary
uniformly; for its two adjacent gaps, score the squared product of their positive excess
lengths above a common threshold. Use the unnormalized sum of scores over boundaries.
Read this sum one quarter,
one half and three quarters below each possible positive length. These readings identify
which larger lengths neighbor each smaller length, hence every unordered adjacency without
requiring a marked origin or a direction. Each comparison below permits arbitrary arrays
of up to two larger neighbors per length, not necessarily a single ring; zero pads unused
neighbor positions and a missing length contributes a zero row. Nonzero entries in row $i$
may even be arbitrary real values strictly above its candidate length $i+1$. The regression
shows that weighting by only the first power of the product can lose adjacencies even on
a ring of six different positive lengths.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product experiments. The
neighboring-gap reconstruction is derived here. -/
theorem squared_boundary_slack_recovers_neighbors (n : ℕ) (a b c d : Fin n → ℝ)
    (ok : ∀ i, (a i = 0 ∨ (i.val : ℝ) + 1 < a i) ∧ (b i = 0 ∨ (i.val : ℝ) + 1 < b i) ∧
      (c i = 0 ∨ (i.val : ℝ) + 1 < c i) ∧ (d i = 0 ∨ (i.val : ℝ) + 1 < d i)) :
    let f := fun (p q : Fin n → ℝ) (x : ℝ) => ∑ i, (max 0 ((i.val:ℝ)+1-x))^2*
      ((max 0 (p i-x))^2+(max 0 (q i-x))^2)
    (∀ i : Fin n,∀ j : Fin 3, let x : ℝ := (i.val:ℝ)+1-((j.val:ℝ)+1)/4
      f a b x=f c d x) ↔ ∀ i,(a i=c i ∧ b i=d i) ∨ (a i=d i ∧ b i=c i) := by
  classical
  intro f; let same := fun i => (a i=c i ∧ b i=d i) ∨ (a i=d i ∧ b i=c i)
  have perm i x (h : same i) : (max 0 (a i-x))^2+(max 0 (b i-x))^2=
      (max 0 (c i-x))^2+(max 0 (d i-x))^2 := by rcases h with ⟨z,y⟩|⟨z,y⟩ <;> rw [z,y]; ring
  constructor
  · intro all; change ∀ i,same i; intro i
    have solve (i : Fin n) (later : ∀ l : Fin n,i<l → same l) : same i := by
      let y : ℝ := i.val+1
      let count := fun (p : ℝ) => if p=0 then (0:ℝ) else 1
      have obs (j : Fin 3) : let x := y-((j.val:ℝ)+1)/4
          (max 0 (a i-x))^2+(max 0 (b i-x))^2=(max 0 (c i-x))^2+(max 0 (d i-x))^2 := by
        intro x; have ej := all i j; change f a b x=f c d x at ej
        have jj : (j.val:ℝ)<3 := by exact_mod_cast j.isLt
        have lo : (i.val:ℝ)<x := by dsimp only [x,y]; linarith only [jj]
        have high : 0<y-x := by dsimp only [x]; linarith only [show (0:ℝ) ≤ (j.val:ℝ) by positivity]
        dsimp only [f] at ej; rw [←sub_eq_zero,←sum_sub_distrib] at ej
        rw [sum_eq_single i] at ej
        · have nz : max 0 (y-x)≠0 := by rw [max_eq_right high.le]; exact high.ne'
          apply mul_left_cancel₀ (pow_ne_zero 2 nz)
          exact sub_eq_zero.mp ej
        · intro l _ ne; rcases lt_or_gt_of_ne ne with lt|gt
          · have less : l.val + 1 ≤ i.val := lt
            have le : (l.val:ℝ)+1-x≤0 := by
              have h : (l.val:ℝ) + 1 ≤ (i.val:ℝ) := by exact_mod_cast less
              exact sub_nonpos.mpr (h.trans lo.le)
            rw [max_eq_left le]; ring
          · rw [perm l x (later _ gt),sub_self]
        · simp
      have term (p x : ℝ) (bound : p=0 ∨ y<p) (pos : 0<x) (upper : x<y) :
          (max 0 (p-x))^2=p^2-2*p*x+count p*x^2 := by
        rcases bound with rfl|big
        · rw [max_eq_left (by linarith only [pos] : (0:ℝ)-x≤0)]; simp [count]
        · have py : 0<y := pos.trans upper; have nz := (py.trans big).ne'
          rw [max_eq_right (sub_nonneg.mpr (upper.trans big).le)]
          simp only [count,ite_eq_right nz]; ring
      let s := a i+b i-c i-d i; let t := a i^2+b i^2-c i^2-d i^2
      let h := count (a i)+count (b i)-count (c i)-count (d i)
      have polynomial (j : Fin 3) : let x := y-((j.val:ℝ)+1)/4; t-2*s*x+h*x^2=0 := by
        intro x; have jj : (j.val:ℝ)<3 := by exact_mod_cast j.isLt
        have lo : 0<x := by
          dsimp only [x,y]; linarith only [jj,show (0:ℝ) ≤ (i.val:ℝ) by positivity]
        have hi : x<y := by dsimp only [x]; linarith only [show (0:ℝ) ≤ (j.val:ℝ) by positivity]
        have z := obs j; change (max 0 (a i-x))^2+_= _ at z
        rw [term _ _ (ok i).1 lo hi,term _ _ (ok i).2.1 lo hi,
          term _ _ (ok i).2.2.1 lo hi,term _ _ (ok i).2.2.2 lo hi] at z
        dsimp only [t,s,h]; linear_combination z
      have p := polynomial 0; have q := polynomial 1; have r := polynomial 2
      simp only [show (0:Fin 3).val=0 from rfl,Nat.cast_zero,show (1:Fin 3).val=1 from rfl,
        Nat.cast_one,show (2:Fin 3).val=2 from rfl,Nat.cast_ofNat] at p q r
      have hh : h=0 := by linear_combination 8*(p-2*q+r)
      rw [hh,zero_mul,add_zero] at p q
      have ss : s=0 := by linear_combination 2*(q-p)
      rw [ss] at p; have tt : t=0 := by linarith only [p]
      apply samePair <;> dsimp only [s,t] at ss tt <;> linarith only [ss,tt]
    have inductionStep N : ∀ l : Fin n,n-l.val=N → same l := by
      induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro l eq; apply solve; intro k big
        have z : l.val<k.val := big
        exact ih (n-k.val) (by omega) k rfl
    exact inductionStep _ i rfl
  · intro hs i j; dsimp only [f]; apply sum_congr rfl; intro l _; rw [perm l _ (hs l)]

end MathlibExt.Probability
