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
open Finset Filter
open scoped BigOperators Topology

/-- **A geometric reference has an interval likelihood acceptance region against a mixture.**
Count failures before the first success. Under the alternative, choose a component once with
probabilities proportional to the positive weights. Conditional on it, trials are independent
with its fixed interior failure probability. Compare to a geometric reference with interior
failure probability $r$. Assume at least one component fails more often than $r$. Here $L$ is
the likelihood ratio multiplied by the sum of the weights. Its first differences are strictly
increasing. Its minimum occurs at one integer or at two consecutive integers, and every lower
contour is an interval. Thus a likelihood threshold can favor the mixture only outside a
central interval (one tail may be empty). The first minimiser is the first index with
nonnegative forward difference.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about sampling independent bits at a
shared random bias. The likelihood shape and two-tail testing rule for a persistent mixture of
waiting times are proved here. -/
theorem geometric_two_tail_test {I : Type*} [Fintype I] (w q : I → ℝ) (pw : ∀ i, 0 < w i)
    (pq : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (heavy : ∃ i, r < q i) :
    let L := fun n : ℕ => (∑ i,w i*(1-q i)*(q i)^n)/((1-r)*r^n)
    let d := fun n => L (n+1)-L n
    StrictMono d ∧ ∃ k : ℕ,(∀ n,n<k ↔ d n<0) ∧ 0≤d k ∧
      (∀ n,(∀ j,L n≤L j) ↔ n=k ∨ (d k=0 ∧ n=k+1)) ∧
      ∀ c : ℝ,∀ i j t : ℕ,i≤j → j≤t → L i≤c → L t≤c → L j≤c := by
  classical
  intro L d
  let b := fun i => q i/r; let a := fun i => w i*(1-q i)/(1-r)
  have pb i : 0<b i := div_pos (pq i).1 hr.1
  have pa i : 0<a i := div_pos (mul_pos (pw _) (sub_pos.mpr (pq i).2)) (sub_pos.mpr hr.2)
  have form n : L n=∑ i,a i*(b i)^n := by
    dsimp only [L,a,b]; rw [sum_div]; apply sum_congr rfl; intro i _; rw [div_pow]; field_simp
  have diff n : d n=∑ i,a i*(b i)^n*(b i-1) := by
    dsimp only [d]; rw [form,form,←sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [pow_succ]; ring
  obtain ⟨i,hi⟩ := heavy; have big : 1<b i := (one_lt_div hr.1).mpr hi
  have inc : StrictMono d := strictMono_nat_of_lt_succ fun n => by
    rw [←sub_pos,diff,diff,←sum_sub_distrib]
    have point j : a j*b j^(n+1)*(b j-1)-a j*b j^n*(b j-1)=a j*b j^n*(b j-1)^2 := by
      rw [pow_succ]; ring
    simp_rw [point]
    apply sum_pos' (fun j _ => mul_nonneg (mul_pos (pa j) (pow_pos (pb j) _)).le (sq_nonneg _))
    exact
      ⟨i,mem_univ _,mul_pos (mul_pos (pa i) (pow_pos (pb i) _)) (sq_pos_of_pos (sub_pos.mpr big))⟩
  have existsD : ∃ n,0≤d n := by
    by_contra! neg
    have down : Antitone L := antitone_nat_of_succ_le (fun n => sub_nonpos.mp (neg n).le)
    have lim := (tendsto_pow_atTop_atTop_of_one_lt big).const_mul_atTop (pa i)
    obtain ⟨n,h⟩ := (lim.eventually (eventually_gt_atTop (L 0))).exists
    have low := single_le_sum (s := univ) (f := fun j => a j*b j^n)
      (fun j _ => (mul_pos (pa j) (pow_pos (pb j) _)).le) (mem_univ i)
    rw [←form] at low; exact (not_lt_of_ge (down (Nat.zero_le n))) (lt_of_lt_of_le h low)
  let k := Nat.find existsD; have dk : 0≤d k := Nat.find_spec existsD
  have before n : n<k ↔ d n<0 := ⟨fun lt => lt_of_not_ge (Nat.find_min existsD lt),
    fun h => lt_of_not_ge fun ge => h.not_ge (dk.trans (inc.monotone ge))⟩
  have fall x y (xy : x≤y) (yk : y≤k) : L y≤L x := by
    induction y,xy using Nat.le_induction with
    | base => rfl
    | succ j _ ih =>
      have h := (before j).mp (by omega)
      exact (show L (j+1)≤L j by linarith only [h]).trans (ih (by omega))
  have rise x y (kx : k≤x) (xy : x≤y) : L x≤L y := by
    induction y,xy using Nat.le_induction with
    | base => rfl
    | succ j xj ih =>
      have h := dk.trans (inc.monotone (kx.trans xj)); exact ih.trans (sub_nonneg.mp h)
  have min j : L k≤L j := by
    rcases le_total j k with h|h
    · exact fall _ _ h le_rfl
    · exact rise _ _ le_rfl h
  refine ⟨inc,k,before,dk,?_,?_⟩
  · intro n; constructor
    · intro best; rcases lt_trichotomy n k with lt|eq|gt
      · have h := (before _).mp lt; have le := best (n+1)
        exact (not_lt_of_ge le (sub_neg.mp h)).elim
      · exact Or.inl eq
      · right; have le := (rise (k+1) n (by omega) gt).trans (best k)
        have z : d k=0 := le_antisymm (sub_nonpos.mpr le) dk
        refine ⟨z,?_⟩; by_contra ne; have h := inc (show k<n-1 by omega)
        have back := best (n-1); rw [z] at h; change 0<L (n-1+1)-L (n-1) at h
        rw [Nat.sub_add_cancel (by omega)] at h; linarith
    · rintro (rfl|⟨z,rfl⟩); · exact min
      have eq := sub_eq_zero.mp z; rw [eq]; exact min
  · intro c i j t ij jt li lt; rcases le_total j k with h|h
    · exact (fall _ _ ij h).trans li
    · exact (rise _ _ h jt).trans lt

end MathlibExt.Probability
