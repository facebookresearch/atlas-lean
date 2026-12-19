/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **End-pooling losses determine a centered score up to excursion signs.**
On a finite ordered roster with positive masses, two real score lists each have weighted sum
zero. At every cut measure the squared-error loss from replacing the scores on its prefix by
their weighted average, and separately do the same for its suffix. Empty pools have zero loss.
All readings agree exactly when the weighted cumulative scores of one list can be signed to
give those of the other, with signs constant across adjacent nonzero cumulative sums. A sign
may be chosen afresh after a cumulative sum returns to zero. No score ordering is assumed.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §24.1, pp. 477–479, for reconstruction of groups under squared distortion.
Proved here: the unsigned prefix recovery and the exact sign freedoms from two-sided pooling.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem end_pool_score_excursion_signs (n : ℕ) (w f g : ℕ → ℝ) (pos : ∀ i, 0 < w i) :
    let W := fun k => ∑ i ∈ Finset.range k,w i
    let S := fun (h : ℕ → ℝ) k => ∑ i ∈ Finset.range k,w i*h i
    let E := fun (h : ℕ → ℝ) k => ∑ i ∈ Finset.range k,w i*(h i)^2
    let pre := fun h k => E h k-(S h k)^2/W k
    let post := fun h k => E h n-E h k-(S h n-S h k)^2/(W n-W k)
    S f n=0 → S g n=0 → ((∀ k≤n, pre f k=pre g k ∧ post f k=post g k) ↔
      ∃ e : ℕ → ℝ, (∀ k,e k=1 ∨ e k= -1) ∧ (∀ k≤n,S g k=e k*S f k) ∧
        ∀ k<n,S f k≠0 → S f (k+1)≠0 → e k=e (k+1)) := by
  let W := fun k => ∑ i ∈ Finset.range k,w i
  let S := fun (h : ℕ → ℝ) k => ∑ i ∈ Finset.range k,w i*h i
  let E := fun (h : ℕ → ℝ) k => ∑ i ∈ Finset.range k,w i*(h i)^2
  let pre := fun h k => E h k-(S h k)^2/W k
  let post := fun h k => E h n-E h k-(S h n-S h k)^2/(W n-W k)
  change S f n=0 → S g n=0 → ((∀ k≤n,pre f k=pre g k ∧ post f k=post g k) ↔ _)
  intro fn gn
  have sw (h : ℕ → ℝ) (k : ℕ) : S h (k+1)=S h k+w k*h k := Finset.sum_range_succ ..
  have ew (h : ℕ → ℝ) (k : ℕ) : E h (k+1)=E h k+w k*(h k)^2 := Finset.sum_range_succ ..
  have mono : StrictMono W := strictMono_nat_of_lt_succ fun k => by
    dsimp [W]; rw [Finset.sum_range_succ]; linarith only [pos k]
  constructor
  · intro obs
    have en : E f n=E g n := by have h := (obs n le_rfl).1; simpa [pre,fn,gn] using h
    have known (k : ℕ) (hk : k≤n) : (S f k)^2=(S g k)^2 ∧ E f k=E g k := by
      by_cases z : k=0; · subst k; simp [E,S]
      by_cases full : k=n; · subst k; exact ⟨by rw [fn,gn],en⟩
      obtain ⟨h,j⟩ := obs k hk; dsimp only [pre,post] at h j; rw [en,fn,gn] at j
      have wp : 0<W k := by simpa [W] using mono (show 0<k by omega)
      have rem := sub_pos.mpr (mono (lt_of_le_of_ne hk full))
      have s : ((S f k)^2-(S g k)^2)*(1/W k+1/(W n-W k))=0 := by
        linear_combination -h-j
      have eq := sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_right (by positivity))
      exact ⟨eq,by rwa [eq,sub_left_inj] at h⟩
    let e := fun k => if S g k=S f k then (1:ℝ) else -1
    have sign (k : ℕ) : e k=1 ∨ e k= -1 := by dsimp [e]; split_ifs <;> simp
    have mult (k : ℕ) (hk : k≤n) : S g k=e k*S f k := by
      dsimp [e]; split_ifs with h; · simpa using h
      have t := (sq_eq_sq_iff_eq_or_eq_neg.mp (known k hk).1.symm).resolve_left h; simpa using t
    refine ⟨e,sign,mult,?_⟩; intro k hk p q; have a := known k hk.le; have b := known (k+1) hk
    have d : (f k)^2=(g k)^2 := by
      apply mul_left_cancel₀ (pos k).ne'; linarith only [a.2,b.2,ew f k,ew g k]
    have cr : S f k*S f (k+1)=S g k*S g (k+1) := by
      have bs := b.1; rw [sw f k,sw g k] at bs
      rw [sw f k,sw g k]; linear_combination (a.1+bs-(w k)^2*d)/2
    rw [mult k hk.le,mult (k+1) hk] at cr
    have zz : (e k*e (k+1)-1)*(S f k*S f (k+1))=0 := by linear_combination -cr
    have one := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right (mul_ne_zero p q))
    rcases sign k with h|h <;> rw [h] at one ⊢ <;> linarith
  · rintro ⟨e,sign,mult,same⟩
    change ∀ k≤n, S g k=e k*S f k at mult
    change ∀ k<n, S f k≠0 → S f (k+1)≠0 → e k=e (k+1) at same
    have sq (k : ℕ) (hk : k≤n) : (S g k)^2=(S f k)^2 := by
      rw [mult k hk]; rcases sign k with h|h <;> rw [h] <;> ring
    have cross (k : ℕ) (hk : k<n) : S g k*S g (k+1)=S f k*S f (k+1) := by
      rw [mult k hk.le,mult (k+1) hk]
      by_cases z : S f k=0; · rw [z]; ring
      by_cases z' : S f (k+1)=0; · rw [z']; ring
      rw [same k hk z z']; rcases sign (k+1) with h|h <;> rw [h] <;> ring
    have eq (k : ℕ) (hk : k≤n) : E f k=E g k := by
      induction k with
      | zero => simp [E]
      | succ i ih =>
        have h1 := sq i (by omega); have h2 := sq (i+1) hk; have h3 := cross i hk
        rw [sw f i,sw g i] at h2 h3
        have zero : (w i)^2*((g i)^2-(f i)^2)=0 := by linear_combination h2+h1-2*h3
        have z := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (pow_ne_zero 2 (pos i).ne'))
        rw [ew f i,ew g i,ih (by omega),z]
    intro k hk
    dsimp only [pre,post]; rw [fn,gn,eq n le_rfl,eq k hk]
    simp only [zero_sub,neg_sq,sq k hk,and_self]

end InformationTheory
