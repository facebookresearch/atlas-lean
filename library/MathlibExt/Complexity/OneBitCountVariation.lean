/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonBinomial
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset ProbabilityTheory
open scoped BigOperators

private lemma countPeak {n : ℕ} (p : Fin n → ℝ) (ok : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k ≤ n, (∀ j < k, poissonBinomialPMF p j ≤ poissonBinomialPMF p (j+1)) ∧
      ∀ j ≥ k, poissonBinomialPMF p (j+1) ≤ poissonBinomialPMF p j := by
  induction n with
  | zero => exact ⟨0, le_rfl, by omega, fun j _ =>
      (poissonBinomialPMF_eq_zero_of_lt _ (by omega)).le.trans (poissonBinomialPMF_nonneg ok j)⟩
  | succ n ih =>
    let a := p 0; let q := Fin.tail p
    have ha := ok 0; have hq (i : Fin n) := ok i.succ
    obtain ⟨k,hk,up,down⟩ := ih q hq
    have z : poissonBinomialPMF p 0=(1-a)*poissonBinomialPMF q 0 := by
      conv_lhs => rw [←Fin.cons_self_tail p,poissonBinomialPMF_cons_zero]
    have s j : poissonBinomialPMF p (j+1)=
        a*poissonBinomialPMF q j+(1-a)*poissonBinomialPMF q (j+1) := by
      conv_lhs => rw [←Fin.cons_self_tail p,poissonBinomialPMF_cons_succ]
    have U j (lt : j<k) : poissonBinomialPMF p j≤poissonBinomialPMF p (j+1) := by
      rw [s]; cases j with
      | zero =>
        rw [z]
        exact (mul_le_mul_of_nonneg_left (up 0 lt) (sub_nonneg.mpr ha.2)).trans
          (le_add_of_nonneg_left (mul_nonneg ha.1 (poissonBinomialPMF_nonneg hq 0)))
      | succ j =>
        rw [s]
        exact add_le_add (mul_le_mul_of_nonneg_left (up j (by omega)) ha.1)
          (mul_le_mul_of_nonneg_left (up _ lt) (sub_nonneg.mpr ha.2))
    have D j (lt : k<j) : poissonBinomialPMF p (j+1)≤poissonBinomialPMF p j := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
      rw [s,s]; exact add_le_add (mul_le_mul_of_nonneg_left (down j (by omega)) ha.1)
        (mul_le_mul_of_nonneg_left (down _ lt.le) (sub_nonneg.mpr ha.2))
    rcases le_total (poissonBinomialPMF p k) (poissonBinomialPMF p (k+1)) with le|le
    · exact ⟨k+1,by omega,fun j h => (lt_or_eq_of_le (show j≤k by omega)).elim (U j)
        (fun e => e ▸ le),fun j h => D j (by omega)⟩
    · exact ⟨k,by omega,U,fun j h => (lt_or_eq_of_le h).elim (D j) (fun e => e ▸ le)⟩

/-- **The count law attenuates a single bias change by the largest background atom.**
The background is any sum of independent Bernoulli variables, including deterministic bits
or an empty sum. Add one independent trial, first with success probability $a$ and then
with $b$. The total variation distance between the count laws is $|b-a|$ times the largest
point probability of the background count. An upper tail starting just above a background
mode attains the distance as an absolute difference of probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers bit-count laws. The exact change in
variation for independent heterogeneous trials is proved here. -/
theorem one_bit_count_variation {n : ℕ} (p : Fin n → ℝ) (ok : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let prob := fun t => poissonBinomialPMF (Fin.cons t p)
    let tail := fun t => poissonBinomialTail (Fin.cons t p)
    let tv := (∑ j∈range (n+2),|prob b j-prob a j|)/2
    (∀ j,0≤prob a j ∧ 0≤prob b j) ∧ ∃ k≤n,(∀ j,poissonBinomialPMF p j≤poissonBinomialPMF p k) ∧
      tv=|b-a| * poissonBinomialPMF p k ∧ tv=|tail b (k+1)-tail a (k+1)| := by
  classical
  intro prob tail tv
  have valid t (ht : t∈Set.Icc (0:ℝ) 1) :
      ∀ i : Fin (n+1),(Fin.cons t p : Fin (n+1) → ℝ) i∈Set.Icc (0:ℝ) 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht
    · simpa using ok j
  refine ⟨fun j => ⟨poissonBinomialPMF_nonneg (valid a ha) j,
    poissonBinomialPMF_nonneg (valid b hb) j⟩,?_⟩
  obtain ⟨k,hk,up,down⟩ := countPeak p ok
  have top j : poissonBinomialPMF p j≤poissonBinomialPMF p k := by
    rcases le_total j k with le|le
    · have step (t : ℕ) (h : j≤t) : t≤k → poissonBinomialPMF p j≤poissonBinomialPMF p t := by
        induction t, h using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ t _ ih => exact fun ht => (ih (by omega)).trans (up _ (by omega))
      exact step k le le_rfl
    · exact Nat.le_induction le_rfl (fun t ht ih => (down t ht).trans ih) j le
  let F : ℕ → ℝ := fun j => Nat.casesOn j 0 (poissonBinomialPMF p)
  have peak : F (k+1)=poissonBinomialPMF p k := rfl
  have inc j (lt : j<k+1) : F j≤F (j+1) := by cases j with
    | zero => exact poissonBinomialPMF_nonneg ok 0
    | succ j => exact up j (by omega)
  have dec j (le : k+1≤j) : F (j+1)≤F j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega); exact down t (by omega)
  have id j : |prob b j-prob a j|=|b-a| * |F (j+1)-F j| := by
    rw [←abs_mul,←abs_neg ((b-a)*_)]; congr 1; cases j with
    | zero => dsimp [F,prob]; rw [poissonBinomialPMF_cons_zero,poissonBinomialPMF_cons_zero]; ring
    | succ j => dsimp [F,prob]; rw [poissonBinomialPMF_cons_succ,poissonBinomialPMF_cons_succ]; ring
  have tel (f : ℕ → ℝ) m : (∑ j∈range m,(f (j+1)-f j))=f m-f 0 := by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ,ih]; ring
  have low := sum_congr (rfl : range (k+1)=_)
    (fun j hj => abs_of_nonneg (sub_nonneg.mpr (inc j (mem_range.mp hj))))
  have high := sum_congr (rfl : range (n+1-k)=_)
    (fun j _ => abs_of_nonpos (sub_nonpos.mpr (dec (k+1+j) (by omega))))
  have tvEq : tv=|b-a| * poissonBinomialPMF p k := by
    dsimp only [tv]; simp_rw [id,←mul_sum]
    rw [show n+2=(k+1)+(n+1-k) by omega,sum_range_add,low,high,tel,sum_neg_distrib]
    have shift := tel (fun j => F (k+1+j)) (n+1-k)
    simp only [Nat.add_assoc] at shift ⊢; rw [shift]; have fin : F (k+1+(n+1-k))=0 := by
      rw [show k+1+(n+1-k)=n+1+1 by omega]; exact poissonBinomialPMF_eq_zero_of_lt _ (by omega)
    simp only [Nat.add_assoc] at fin; rw [fin]; change _*(_-0+- (0-F (k+1)))/2=_; rw [peak]; ring
  refine ⟨k,hk,top,tvEq,?_⟩; dsimp only [tail]
  rw [tvEq,poissonBinomialTail_cons_succ,poissonBinomialTail_cons_succ];
  rw [show _+b*poissonBinomialPMF p k-(_+a*poissonBinomialPMF p k)=(b-a)*poissonBinomialPMF p k by
    ring,
    abs_mul,abs_of_nonneg (poissonBinomialPMF_nonneg ok _)]

end MathlibExt.Probability
