/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

/-- **Separate minimum and maximum CDFs retain exactly the allowable marginal switches.**
Two independent ordered observations have marginal cumulative probabilities $F_i,G_i$ at
cut $i$, both equal to one from some finite cut onward. The maximum CDF is $F_iG_i$ and
the minimum CDF is $F_i+G_i-F_iG_i$. At each cut these observations identify the unordered
pair of marginal probabilities. Let $l_i,u_i$ be its sorted roots. All compatible ordered
marginal CDFs arise by choosing their order anew at each cut, with a change of orientation
allowed precisely at a boundary satisfying $u_i\le l_{i+1}$. If a boundary of this kind
has distinct roots somewhere on each side, there are solutions other than a global swap
of the two sorted-root CDFs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite product laws. Reconstruction from
the separate minimum and maximum distributions is proved here. -/
theorem extreme_cdf_switching (N : ℕ) (F G : ℕ → ℝ) (f : Monotone F) (g : Monotone G)
    (hf : ∀ i, F i ∈ Icc (0 : ℝ) 1) (hg : ∀ i, G i ∈ Icc (0 : ℝ) 1)
    (endp : ∀ i ≥ N, F i = 1 ∧ G i = 1) :
    let lo := fun i => min (F i) (G i); let hi := fun i => max (F i) (G i)
    let left := fun (s : ℕ → Bool) i => if s i then hi i else lo i
    let right := fun (s : ℕ → Bool) i => if s i then lo i else hi i
    let valid := fun (a : ℕ → ℝ) => Monotone a ∧ (∀ i,a i∈Icc (0:ℝ) 1) ∧ ∀ i≥N,a i=1
    let fits := fun a b => valid a ∧ valid b ∧ ∀ i,a i*b i=F i*G i ∧
      a i+b i-a i*b i=F i+G i-F i*G i
    (∀ a b,fits a b ↔ ∃ s : ℕ → Bool,a=left s ∧ b=right s ∧
      ∀ i,s i≠s (i+1) → hi i≤lo (i+1)) ∧
      ∀ k,hi k≤lo (k+1) → (∃ i≤k,lo i<hi i) → (∃ j>k,lo j<hi j) →
        ∃ a b,fits a b ∧ (a,b)≠(lo,hi) ∧ (a,b)≠(hi,lo) := by
  classical
  intro lo hi left right valid fits
  have loM : Monotone lo := f.min g; have hiM : Monotone hi := f.max g
  have ro i : (lo i=F i ∧ hi i=G i) ∨ (lo i=G i ∧ hi i=F i) := by
    rcases le_total (F i) (G i) with h|h
    · exact Or.inl ⟨min_eq_left h,max_eq_right h⟩
    · exact Or.inr ⟨min_eq_right h,max_eq_left h⟩
  have loV : valid lo := ⟨loM,fun i => by
      rcases ro i with h|h <;> rw [h.1] <;> first | exact hf i | exact hg i,
    fun i h => by dsimp only [lo]; simp [(endp i h).1,(endp i h).2]⟩
  have hiV : valid hi := ⟨hiM,fun i => by
      rcases ro i with h|h <;> rw [h.2] <;> first | exact hf i | exact hg i,
    fun i h => by dsimp only [hi]; simp [(endp i h).1,(endp i h).2]⟩
  have law s : fits (left s) (right s) ↔ ∀ i,s i≠s (i+1) → hi i≤lo (i+1) := by
    constructor
    · intro h i ne; have a := h.1.1 (Nat.le_succ i); have b := h.2.1.1 (Nat.le_succ i)
      cases e : s i <;> cases v : s (i+1) <;> simp [e,v,left,right] at a b ne <;> assumption
    · intro switch
      have step i : left s i≤left s (i+1) ∧ right s i≤right s (i+1) := by
        have a := loM (Nat.le_succ i); have b := hiM (Nat.le_succ i)
        have l : lo i≤hi (i+1) := (min_le_left ..).trans
          ((f (Nat.le_succ i)).trans (le_max_left ..))
        cases e : s i <;> cases v : s (i+1) <;>
          simp only [left,right,e,v,Bool.false_eq_true,ite_false,ite_true]
        · exact ⟨a,b⟩
        · exact ⟨l,switch i (by simp [e,v])⟩
        · exact ⟨switch i (by simp [e,v]),l⟩
        · exact ⟨b,a⟩
      refine ⟨⟨monotone_nat_of_le_succ (fun i => (step i).1),?_,?_⟩,
        ⟨monotone_nat_of_le_succ (fun i => (step i).2),?_,?_⟩,?_⟩
      · intro i; dsimp only [left]; split <;> first | exact hiV.2.1 i | exact loV.2.1 i
      · intro i h; dsimp only [left]; split <;> first | exact hiV.2.2 i h | exact loV.2.2 i h
      · intro i; dsimp only [right]; split <;> first | exact hiV.2.1 i | exact loV.2.1 i
      · intro i h; dsimp only [right]; split <;> first | exact hiV.2.2 i h | exact loV.2.2 i h
      · intro i; rcases ro i with h|h <;> cases e : s i <;>
          simp [left,right,e,h.1,h.2] <;> ring_nf <;> trivial
  constructor
  · intro a b; constructor
    · intro h; have roots i : (a i=lo i ∧ b i=hi i) ∨ (a i=hi i ∧ b i=lo i) := by
        have e := h.2.2 i; have sum : a i+b i=F i+G i := by linarith only [e.1,e.2]
        have z : (a i-F i)*(a i-G i)=0 := by linear_combination a i*sum-e.1
        rcases mul_eq_zero.mp z with l|l <;> have A := sub_eq_zero.mp l <;> rcases ro i with v|v <;>
          rw [v.1,v.2] <;> first
          | exact Or.inl ⟨A,by linarith only [sum,A]⟩
          | exact Or.inr ⟨A,by linarith only [sum,A]⟩
      let s := fun i => decide (a i≠lo i)
      have pair i : a i=left s i ∧ b i=right s i := by
        rcases roots i with v|v
        · simp [left,right,s,v.1,v.2]
        · by_cases e : a i=lo i
          · have eq := v.1.symm.trans e; simp [left,right,s,v.1,v.2,eq]
          · simp [left,right,s,v.1,v.2,show hi i≠lo i by rwa [←v.1]]
      have A := funext (fun i => (pair i).1); have B := funext (fun i => (pair i).2)
      exact ⟨s,A,B,(law s).mp (A ▸ B ▸ h)⟩
    · rintro ⟨s,rfl,rfl,h⟩; exact (law s).mpr h
  · rintro k cap ⟨i,ik,neq⟩ ⟨j,jk,ne⟩; let s := fun t : ℕ => decide (k<t)
    refine ⟨left s,right s,(law s).mpr (fun t h => ?_),?_,?_⟩
    · have eq : t=k := by
        by_contra e; have same : (k<t) ↔ k<t+1 := by omega
        exact h (by simp [s,same])
      simpa [eq] using cap
    · intro eq; have atj := congrFun (congrArg Prod.fst eq) j
      exact ne.ne' (by simpa [left,s,jk] using atj)
    · intro eq; have ati := congrFun (congrArg Prod.fst eq) i
      exact neq.ne (by simpa [left,s,not_lt.mpr ik] using ati)

end MathlibExt.Probability
