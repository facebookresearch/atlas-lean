/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

private theorem tailSum (n h : ℕ) (f : ℕ → ℝ) :
    (∑ j∈range n,if h≤j then f j else 0)=∑ j∈Ico h n,f j := by
  rw [←sum_filter]; congr 1; ext x; simp [and_comm]

private theorem priorSum (n h : ℕ) (hn : h ≤ n) (f : ℕ → ℝ) :
    (∑ j∈range n,if j<h then f j else 0)=∑ j∈range h,f j := by
  rw [←sum_filter]; congr 1; ext x; simp only [mem_filter,mem_range]; omega

/-- **A pipeline that tolerates one warning optimally keeps its second job class together.**
Two fixed job inventories, of sizes $m$ and $n\ge2$, may be interleaved. To describe a
schedule, $h_i$ counts earlier B jobs at A job $i$ and $l_j$ counts earlier A jobs at B job
$j$, with both indices from zero. With $p,q,r,s>0$ and
$\mathrm{alive}(i,j)=p^iq^j(1+ir+js)$, the value of a schedule for fees $A,B$ is
$\sum_iA\,\mathrm{alive}(i,h_i)+\sum_jB\,\mathrm{alive}(l_j,j)$. If $B(1-p)>A(1-q)$, there
is a schedule of largest value with all jobs of class B consecutive, and a schedule that
splits B into separate blocks has strictly smaller value. After $i$ A jobs, putting the
next A before rather than after the whole B block gains $p^i F_i$. An optimal cutoff puts
all positive gains before the block, all negative ones after; a zero gain allows either
endpoint.

Read probabilistically, each attempt earns the fee of its class and finishes cleanly (with
probability $p$ or $q$), issues a warning (with probability $pr$ or $qs$) or stops the run;
the first warning is tolerated, the second stops the run, and outcomes are independent.
Then $\mathrm{alive}(i,j)$ is the chance that the run survives $i$ A attempts and $j$ B
attempts, and the value is the expected fee. The theorem proves the statement about the
value above, not this model.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite job outcomes. The
block optimum, cutoff and strict penalty for splitting the block are proved here. -/
theorem one_warning_block_schedule (m n : ℕ) (hn : 2 ≤ n) (p q r s A B : ℝ)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 < r) (ps : 0 < s) (cross : A * (1 - q) < B * (1 - p)) :
    let alive := fun (i j : ℕ) => p^i*q^j*(1+(i:ℝ)*r+(j:ℝ)*s)
    let value := fun (h l : ℕ → ℕ) => (∑ i∈range m,A*alive i (h i))+(∑ j∈range n,B*alive (l j) j)
    let ok := fun (h l : ℕ → ℕ) => (∀ i<m,h i≤n) ∧ (∀ j<n,l j≤m) ∧
      ∀ i<m,∀ j<n,(i<l j ↔ h i≤j)
    let delta := B*(1-p)-A*(1-q)
    let F := fun (i : ℕ) => ∑ j∈range n,q^j*(B*p*r-A*q*s-delta*(1+(i:ℝ)*r+(j:ℝ)*s))
    ∃ k≤m, (∀ i<m,i<k ↔ 0<F i) ∧
      ∀ h l,ok h l → let before := fun i => if i<k then 0 else n
        value h l≤value before (fun _ => k) ∧ (value h l=value before (fun _ => k) ↔
          ∀ i<m,(h i=0 ∧ 0≤F i) ∨ (h i=n ∧ F i≤0)) := by
  classical
  intro alive value ok delta F
  let costA := fun i j => A*alive i j; let costB := fun i j => B*alive i j
  let g := fun (i j : ℕ) => B*p*r-A*q*s-delta*(1+(i:ℝ)*r+(j:ℝ)*s)
  have de : 0<delta := sub_pos.mpr cross
  have decI i k (lt : i<k) j : g k j<g i j := by
    have v : (i:ℝ)<k := by exact_mod_cast lt
    dsimp only [g]; nlinarith only [mul_pos de (mul_pos (sub_pos.mpr v) pr)]
  have decJ i j k (lt : j<k) : g i k<g i j := by
    have v : (j:ℝ)<k := by exact_mod_cast lt
    dsimp only [g]; nlinarith only [mul_pos de (mul_pos (sub_pos.mpr v) ps)]
  have mono i k (lt : i<k) : F k<F i := sum_lt_sum_of_nonempty
    (show (range n).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
    (fun j _ => mul_lt_mul_of_pos_left (decI i k lt j) (pow_pos pq _))
  let tail := fun i h => ∑ j∈Ico h n,q^j*g i j
  have end0 i : tail i 0=F i := by dsimp only [tail,F,g]; rw [Nat.Ico_zero_eq_range]
  have endN i : tail i n=0 := by simp [tail]
  have middle i h (ph : 0<h) (lh : h<n) : tail i h<max (F i) 0 := by
    by_cases sign : g i h<0
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      have l := sum_lt_sum_of_nonempty (nonempty_Ico.mpr lh) (fun j hj =>
        mul_neg_of_pos_of_neg (pow_pos pq j) (lt_of_le_of_lt
          ((lt_or_eq_of_le (mem_Ico.mp hj).1).elim (fun l => (decJ i h j l).le)
            (fun e => e ▸ le_rfl)) sign))
      simpa only [sum_const_zero] using l
    · have v := sum_lt_sum_of_nonempty (show (range h).Nonempty from ⟨0,mem_range.mpr ph⟩)
        (fun j hj => mul_pos (pow_pos pq j) (lt_of_le_of_lt (le_of_not_gt sign)
          (decJ i j h (mem_range.mp hj))))
      have e := sum_range_add_sum_Ico (fun j => q^j*g i j) (h:=lh.le)
      change _+tail i h=F i at e; simp only [sum_const_zero] at v
      apply lt_of_lt_of_le _ (le_max_left _ _); linarith only [v,e]
  have lim i h (le : h≤n) : tail i h≤max (F i) 0 ∧ (tail i h=max (F i) 0 ↔
      (h=0 ∧ 0≤F i) ∨ (h=n ∧ F i≤0)) := by
    by_cases l : h=0
    · subst h; rw [end0]; simp [show 0≠n by omega]
    · by_cases u : h=n
      · subst h; rw [endN]; simp [show n≠0 by omega]
      · have v := middle i h (by omega) (by omega); simp [v.le,v.ne,l,u]
  let base := (∑ i∈range m,costA i n)+(∑ j∈range n,costB 0 j)
  have form h l (hL : ok h l) : value h l=base+∑ i∈range m,p^i*tail i (h i) := by
    let a := fun i j => costA i j-costA i (j+1)
    let b := fun i j => costB (i+1) j-costB i j
    have square i j : a i j+b i j=p^i*(q^j*g i j) := by
      dsimp only [a,b,costA,costB,alive,g,delta]; push_cast; rw [pow_succ,pow_succ]; ring
    have ascore i (hi : i<m) : costA i (h i)-costA i n=∑ j∈range n,if h i≤j then a i j else 0 := by
      rw [tailSum,sum_Ico_eq_sub _ (hL.1 i hi)]
      dsimp only [a]; rw [sum_range_sub',sum_range_sub']; ring
    have bscore j (hj : j<n) : costB (l j) j-costB 0 j=∑ i∈range m,if h i≤j then b i j else 0 := by
      calc _ = ∑ i∈range m,if i<l j then b i j else 0 := by
              rw [priorSum _ _ (hL.2.1 j hj)]; exact (sum_range_sub (fun i => costB i j) _).symm
           _ = _ := by apply sum_congr rfl; intro i hi; simp only [hL.2.2 i (mem_range.mp hi) j hj]
    have aa := sum_congr (s₁:=range m) rfl (fun i hi => ascore i (mem_range.mp hi))
    have bb := sum_congr (s₁:=range n) rfl (fun j hj => bscore j (mem_range.mp hj))
    rw [sum_sub_distrib] at aa bb; rw [sum_comm] at bb
    have row i (hi : i∈range m) :
        (∑ j∈range n,if h i≤j then a i j else 0)+(∑ j∈range n,if h i≤j then b i j else 0)=
        p^i*tail i (h i) := by
      rw [←sum_add_distrib]; dsimp only [tail]; rw [mul_sum,←tailSum]
      apply sum_congr rfl; intro j _; split_ifs <;> simp_all only [add_zero]
    have t := sum_congr rfl row; rw [sum_add_distrib] at t
    dsimp only [value,base,costA,costB] at aa bb ⊢; linarith only [aa,bb,t]
  have has : ∃ k : ℕ,k=m ∨ F k≤0 := ⟨m,Or.inl rfl⟩
  let k := Nat.find has
  have le : k≤m := Nat.find_min' has (Or.inl rfl)
  have char i (hi : i<m) : i<k ↔ 0<F i := by
    constructor
    · intro h; exact lt_of_not_ge (fun z => Nat.find_min has h (Or.inr z))
    · intro h; by_contra! bad; rcases Nat.find_spec has with eq|z
      · change k=m at eq; omega
      · change F k≤0 at z; rcases lt_or_eq_of_le bad with lt|eq
        · linarith only [h,z,mono k i lt]
        · linarith only [h,eq ▸ z]
  refine ⟨k,le,char,?_⟩; intro h l fit before
  have good : ok before (fun _ => k) := by
    refine ⟨fun i _ => ?_,fun _ _ => le,?_⟩
    · dsimp only [before]; split <;> omega
    · intro i hi j hj; dsimp only [before]; split <;> omega
  have top i (hi : i<m) : tail i (before i)=max (F i) 0 := by
    dsimp only [before]; split_ifs with e
    · rw [end0,max_eq_left ((char i hi).mp e).le]
    · rw [endN,max_eq_right (le_of_not_gt (fun z => e ((char i hi).mpr z)))]
  rw [form _ _ fit,form _ _ good,add_le_add_iff_left,add_right_inj]
  have bound i (hi : i∈range m) : p^i*tail i (h i)≤p^i*tail i (before i) := by
    rw [top i (mem_range.mp hi)]
    exact mul_le_mul_of_nonneg_left (lim _ _ (fit.1 i (mem_range.mp hi))).1 (pow_nonneg pp.le _)
  refine ⟨sum_le_sum bound,?_⟩; rw [sum_eq_sum_iff_of_le bound]; constructor
  · intro eq i hi; have v := (mul_left_cancel₀ (pow_pos pp i).ne' (eq i (mem_range.mpr hi)))
    rw [top i hi] at v; exact (lim _ _ (fit.1 i hi)).2.mp v
  · intro eq i hi; have ii := mem_range.mp hi
    rw [top i ii,(lim _ _ (fit.1 i ii)).2.mpr (eq i ii)]

end MathlibExt.Probability
