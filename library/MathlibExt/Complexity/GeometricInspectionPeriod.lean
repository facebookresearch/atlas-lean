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

/-- **Exact inspection-fee intervals for detecting a geometric first success.**
Independent trials fail with probability $r\in(0,1)$. Inspect only after every $k$
trials, with a real fee $c$ per inspection and one per trial of delay after the first success.
The expected number of checks is $1/(1-r^k)$, so expected cost is
$(k+c)/(1-r^k)-1/(1-r)$. Compare periods $k$ and $k+1$ using the fee threshold
$T_k=(r^{-k}-1)/(1-r)-k$. These thresholds increase strictly and without bound.
The best positive integer period is uniquely the first $k$ with $c\le T_k$, except
that $k+1$ is also best when $c=T_k$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes iid bits at a common bias. The
fee-dependent optimal integer spacing for checking the resulting first-success clock is proved
here. -/
theorem geometric_inspection_period (r c : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    let k := fun j : ℕ => (j:ℝ)+1
    let checks := fun j : ℕ => ∑' i : ℕ,(r^(j+1))^i
    let cost := fun j => (k j+c)*checks j-1/(1-r)
    let T := fun j : ℕ => (1/r^(j+1)-1)/(1-r)-k j
    (∀ j,checks j=1/(1-r^(j+1))) ∧ StrictMono T ∧ (∀ z : ℝ,∃ j,z<T j) ∧
      ∃ m,(∀ j,j<m ↔ T j<c) ∧ c≤T m ∧ ∀ j,(∀ i,cost j≤cost i) ↔ j=m ∨ (c=T m ∧ j=m+1) := by
  intro k checks cost T
  have den := sub_pos.mpr hr.2
  have d j : 0<1-r^(j+1) := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by omega))
  have num j : checks j=1/(1-r^(j+1)) := by
    dsimp only [checks]
    rw [tsum_geometric_of_lt_one (pow_pos hr.1 _).le (by linarith only [d j]),one_div]
  have dt j : T (j+1)-T j=1/r^(j+2)-1 := by
    dsimp only [T,k]; push_cast; rw [pow_succ r (j+1)]; field_simp [hr.1.ne',den.ne']; ring
  have inc : StrictMono T := strictMono_nat_of_lt_succ (fun j => by
    have z := dt j; have h := (one_lt_div (pow_pos hr.1 _)).mpr (sub_pos.mp (d (j+1)))
    linarith only [z,h])
  have unbdd (z : ℝ) : ∃ j,z<T j := by
    let e := 1/r-1; have pe : 0<e := sub_pos.mpr ((one_lt_div hr.1).mpr hr.2)
    have low (j : ℕ) : T 0+(j:ℝ)*e≤T j := by
      induction j with
      | zero => simp
      | succ j ih =>
        have le : r^(j+2)≤r := by
          rw [pow_succ]; exact mul_le_of_le_one_left hr.1.le (pow_le_one₀ hr.1.le hr.2.le)
        have h := one_div_le_one_div_of_le (pow_pos hr.1 _) le
        push_cast; dsimp only [e] at *; linarith only [dt j,ih,h]
    obtain ⟨j,lt⟩ := exists_nat_gt ((z-T 0)/e)
    exact ⟨j,by linarith only [(div_lt_iff₀ pe).mp lt,low j]⟩
  have sign j : cost (j+1)-cost j=(T j-c)*(1-r)*r^(j+1)/((1-r^(j+1))*(1-r^(j+2))) := by
    dsimp only [cost]; rw [num,num]; dsimp only [T,k]; push_cast
    have dp := d (j+1); change 0<1-r^(j+2) at dp
    field_simp [den.ne',(d j).ne',dp.ne',(pow_pos hr.1 (j+1)).ne']; rw [pow_succ r (j+1)]; ring
  have factor j : 0<(1-r)*r^(j+1)/((1-r^(j+1))*(1-r^(j+2))) :=
    div_pos (mul_pos den (pow_pos hr.1 _)) (mul_pos (d j) (d (j+1)))
  have id j : cost (j+1)-cost j=(T j-c)*((1-r)*r^(j+1)/((1-r^(j+1))*(1-r^(j+2)))) := by
    rw [sign]; ring
  have ex : ∃ j,c≤T j := by obtain ⟨j,h⟩ := unbdd c; exact ⟨j,h.le⟩
  let m := Nat.find ex; have atM : c≤T m := Nat.find_spec ex
  have before j : j<m ↔ T j<c := ⟨fun l => lt_of_not_ge (Nat.find_min ex l),fun h => by
    by_contra! le; exact h.not_ge (atM.trans (inc.monotone le))⟩
  have down j (l : j<m) : cost (j+1)<cost j := sub_neg.mp ((id j) ▸ mul_neg_of_neg_of_pos
    (sub_neg.mpr ((before _).mp l)) (factor _))
  have up j (l : m≤j) : cost j≤cost (j+1) := by
    apply sub_nonneg.mp; rw [id]
    exact mul_nonneg (sub_nonneg.mpr (atM.trans (inc.monotone l))) (factor _).le
  have best j : cost m≤cost j := by
    rcases le_total j m with l|l
    · have desc (n : ℕ) (hn : n≤m) (v : ℕ) (hv : v≤n) : cost n≤cost v := by
        induction n with
        | zero => obtain rfl := Nat.eq_zero_of_le_zero hv; rfl
        | succ n ih =>
          rcases Nat.lt_or_eq_of_le hv with h|rfl
          · exact (down n (by omega)).le.trans (ih (by omega) (by omega))
          · rfl
      exact desc m le_rfl j l
    · induction j,l using Nat.le_induction with
      | base => rfl
      | succ j h ih => exact ih.trans (up j h)
  refine ⟨num,inc,unbdd,m,before,atM,?_⟩; intro j
  constructor
  · intro opt; rcases lt_trichotomy j m with lt|eq|gt
    · exact ((down j lt).not_ge (opt _)).elim
    · exact Or.inl eq
    · right; have eq : j=m+1 := by
        by_contra! ne; have l : m<j-1 := by omega
        have h := mul_pos (sub_pos.mpr (atM.trans_lt (inc l))) (factor (j-1))
        rw [←id,show j-1+1=j by omega] at h; exact (sub_pos.mp h).not_ge (opt _)
      subst j; have tie := le_antisymm (opt m) (best (m+1)); have z := id m
      rw [tie,sub_self] at z
      exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right (factor _).ne')).symm,rfl⟩
  · rintro (rfl|⟨tie,rfl⟩); · exact best
    have z := id m; rw [←tie,sub_self,zero_mul] at z; rw [sub_eq_zero.mp z]; exact best

end MathlibExt.Probability
