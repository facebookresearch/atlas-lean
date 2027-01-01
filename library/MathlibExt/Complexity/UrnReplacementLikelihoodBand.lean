/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Exact likelihood-ratio interval for uniform urn sampling.**
An urn contains $K$ marked and $F$ unmarked balls, with both counts positive and at
least the positive sample size $n$. For an ordered marked/unmarked sequence with $j$ marked
positions, let $L_j$ be its probability when drawing uniformly among the remaining balls
without replacement, divided by its probability when drawing independently and uniformly from
the full urn with replacement. This is also the likelihood ratio of the count, since either
law is uniform within a count layer.
The ratio rises, ties, or falls from $j$ to $j+1$ according as $j(K+F)$ is below,
equal to, or above $K(n-1)$. Every likelihood superlevel set on the counts is an
interval, including at a tied peak. Thus the counts favoring sampling without
replacement at any specified likelihood threshold form a single band.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about sampling a uniform Hamming layer, a
path prefix, and bits at a shared random bias. The ordered count likelihoods for sampling with
and without replacement are proved here. -/
theorem urn_replacement_likelihood_band (K F n : ℕ) (pn : 0 < n) (kn : n ≤ K) (fn : n ≤ F) :
    let fact := fun a j : ℕ => (a.descFactorial j : ℝ)
    let L := fun j => (((K+F:ℕ):ℝ)^n/fact (K+F) n)*
      (fact K j/(K:ℝ)^j)*(fact F (n-j)/(F:ℝ)^(n-j))
    (∀ j<n, (L j≤L (j+1) ↔ j*(K+F)≤K*(n-1)) ∧ (L j=L (j+1) ↔ j*(K+F)=K*(n-1))) ∧
      ∀ c : ℝ,∀ i j k : ℕ,i≤j → j≤k → k≤n → c≤L i → c≤L k → c≤L j := by
  intro fact L
  have pk : 0<(K:ℝ) := by exact_mod_cast pn.trans_le kn
  have pf : 0<(F:ℝ) := by exact_mod_cast pn.trans_le fn
  have fpos a j (hj : j≤a) : 0<fact a j := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hj)
  have up a j (hj : j≤a) : fact a (j+1)=((a:ℝ)-j)*fact a j := by
    simp only [fact,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hj]
  have pos j (hj : j≤n) : 0<L j := by
    dsimp only [L]; apply mul_pos
    · apply mul_pos (div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (fpos _ _ (by omega)))
      exact div_pos (fpos _ _ (by omega)) (pow_pos pk _)
    · exact div_pos (fpos _ _ (by omega)) (pow_pos pf _)
  have step j (hj : j<n) :
      L (j+1)*(K*((F:ℝ)-(n-(j+1):ℕ)))=L j*(((K:ℝ)-j)*F) := by
    let z := n-(j+1); have sub : n-j=z+1 := by dsimp [z]; omega
    dsimp only [L]; rw [sub,up K j (by omega),up F z (by omega),pow_succ,pow_succ (F:ℝ) z]
    change _*(K*((F:ℝ)-z))=_; field_simp; ring
  have side j (hj : j<n) :
      (L j≤L (j+1) ↔ j*(K+F)≤K*(n-1)) ∧ (L j=L (j+1) ↔ j*(K+F)=K*(n-1)) := by
    have p := pos j hj.le; have s := step j hj
    have le : n-(j+1)<F := by omega
    have h : 0<(K:ℝ)*(F-(n-(j+1):ℕ)) := mul_pos pk (sub_pos.mpr (by exact_mod_cast le))
    have a : ((n-(j+1):ℕ):ℝ)=(n:ℝ)-j-1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have b : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have diff : ((K:ℝ)-j)*F-K*(F-(n-(j+1):ℕ))=
        ((K*(n-1):ℕ):ℝ)-((j*(K+F):ℕ):ℝ) := by push_cast; rw [a,b]; ring
    constructor
    · rw [←mul_le_mul_iff_left₀ h,s,mul_le_mul_iff_right₀ p]
      rw [←Nat.cast_le (α := ℝ)]; constructor <;> intro e <;> linarith only [diff,e]
    · rw [←mul_left_inj' h.ne',s,mul_right_inj' p.ne']
      rw [←Nat.cast_inj (R := ℝ)]; constructor <;> intro e <;> linarith only [diff,e]
  refine ⟨side,?_⟩
  intro c i j k ij jk lim left right
  by_cases h : j*(K+F)≤K*(n-1)
  · apply left.trans; induction j,ij using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      have b := (Nat.mul_le_mul_right (K+F) (Nat.le_succ t)).trans h
      exact (ih (by omega) b).trans ((side t (by omega)).1.mpr b)
  · apply right.trans; clear right; induction k,jk using Nat.le_induction with
    | base => rfl
    | succ t jt ih =>
      have b : ¬t*(K+F)≤K*(n-1) := fun le => h ((Nat.mul_le_mul_right _ jt).trans le)
      exact (le_of_not_ge (mt (side t (by omega)).1.mp b)).trans (ih (by omega))

end MathlibExt.Probability
