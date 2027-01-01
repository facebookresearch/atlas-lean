/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Inverting a terminal ancestry histogram -/

@[expose] public section
namespace AncestryRoot
open Finset

/-- **A uniform draw mixes the previous root law with an atom at the newest founder.**
Individual zero is initially alone. Conditional on the entire past, arrival $i+1$
founds with probability $p_i$; otherwise it inherits the root of one uniformly
chosen earlier individual. A new
founder supplies one out of the $i+2$ positions in the next uniform draw.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent finite
choices. The root-label readout is local. Defined here. -/
def hist (p : Nat → ℚ) : Nat → Nat → ℚ
  | 0,j => if j=0 then 1 else 0
  | n+1,j => (1-p n/(n+2:ℚ))*hist p n j+(if j=n+1 then p n/(n+2:ℚ) else 0)

/-- **The ancestry probabilities for individual arrivals average to the reported histogram.**
At each nonfounding arrival the conditional root probability is the average over
all earlier individuals. No observation of the parent chosen at an arrival is used.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives random computation
paths. The uniform-parent identity is local. Proved here. -/
theorem sample (p : Nat → ℚ) (n j : Nat) :
    let root := fun i => match i with
      | 0 => if j=0 then 1 else 0
      | k+1 => (if j=k+1 then p k else 0)+(1-p k)*hist p k j
    (∑ i ∈ range (n+1),root i)=(n+1:ℚ)*hist p n j := by
  intro root; induction n with
  | zero => simp [root,hist]
  | succ n ih => rw [sum_range_succ,ih]; dsimp only [root,hist]; push_cast
                 split_ifs <;> field_simp <;> ring

/-- **A terminal root histogram determines every founder rate by the root's share of its prefix.**
Consider a nonnegative proposed law on the names zero through $n$, with total one
and positive mass on the initial founder. For each later name multiply its mass by
the population at its arrival, then divide by the cumulative mass through that name.
Those are the only rates yielding the law. They are admissible probabilities exactly
when every numerator fits under its corresponding cumulative mass. Valid rates from
zero to one always leave the initial founder a positive chance of being sampled.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
one-histogram parameter inverse is local. Proved here. -/
theorem inverse (n : Nat) (v : Nat → ℚ) (nonneg : ∀ i ≤ n, 0 ≤ v i)
    (first : 0 < v 0) (total : ∑ i ∈ range (n + 1), v i = 1) :
    let pref := fun k => ∑ j ∈ range (k+1),v j
    let rate := fun i : Nat => (i+2:ℚ)*v (i+1)/pref (i+1)
    let fits := fun p => ∀ j≤n,hist p n j=v j
    let valid := fun (p : Nat → ℚ) => ∀ i<n,0≤p i ∧ p i≤1
    (∀ p,fits p ↔ ∀ i<n,p i=rate i) ∧
      ((∃ p,valid p ∧ fits p) ↔ ∀ i<n,(i+2:ℚ)*v (i+1)≤pref (i+1)) ∧
      ∀ p,valid p → 0<hist p n 0 := by
  intro pref rate fits valid
  have inc k : pref (k+1)=pref k+v (k+1) := sum_range_succ ..
  have pos k (kn : k≤n) : 0<pref k := by
    induction k with
    | zero => simpa [pref] using first
    | succ k ih => rw [inc]; exact add_pos_of_pos_of_nonneg (ih (by omega)) (nonneg _ kn)
  have support p k j (h : k<j) : hist p k j=0 := by
    induction k with
    | zero => simp [hist,show j≠0 by omega]
    | succ k ih => simp [hist,ih (by omega),show j≠k+1 by omega]
  have coeff (k : Nat) : rate k/(k+2:ℚ)=v (k+1)/pref (k+1) := by
    dsimp [rate]; field_simp
  have remain k (kn : k+1≤n) : 1-rate k/(k+2:ℚ)=pref k/pref (k+1) := by
    rw [coeff k]; field_simp [(pos _ kn).ne']; linarith [inc k]
  have characterize (p : Nat → ℚ) (k : Nat) (kn : k≤n) :
      (∀ j≤k,hist p k j=v j/pref k) ↔ ∀ i<k,p i=rate i := by
    induction k with
    | zero => simp [hist,pref,first.ne']
    | succ k ih =>
      have earlier := ih (by omega); constructor
      · intro full; have now := full (k+1) le_rfl
        simp only [hist,support p k (k+1) (by omega),mul_zero,ite_true,zero_add] at now
        have pk : p k=rate k := by
          dsimp [rate]; apply (eq_div_iff (pos _ kn).ne').2
          field_simp [(pos _ kn).ne'] at now; linarith
        have back j (jk : j≤k) := full j (by omega)
        have old : ∀ j≤k,hist p k j=v j/pref k := by
          intro j jk; have h := back j jk
          rw [hist,pk,remain k kn,ite_eq_right (by omega),add_zero] at h
          field_simp [(pos _ kn).ne',(pos k (by omega)).ne'] at h ⊢; linarith
        intro i ik; by_cases e : i=k; · simpa [e] using pk
        exact earlier.1 old i (by omega)
      · intro rates j bound; have pk := rates k (by omega)
        rw [hist,pk]; by_cases eq : j=k+1
        · subst j; simp [support p k (k+1) (by omega),coeff k]
        · have jk : j≤k := by omega
          rw [ite_eq_right eq,add_zero,remain k kn,earlier.2 (fun i l => rates i (by omega)) j jk]
          field_simp [(pos _ kn).ne',(pos k (by omega)).ne']
  have iden p : fits p ↔ ∀ i<n,p i=rate i := by
    simpa only [fits,show pref n=1 from total,div_one] using characterize p n le_rfl
  refine ⟨iden,⟨?_,?_⟩,?_⟩
  · rintro ⟨p,ok,h⟩ i lt; have v1 := (ok i lt).2; rw [(iden _).1 h i lt] at v1
    exact (div_le_one (pos _ (by omega))).1 v1
  · intro bound; refine ⟨rate,?_,(iden _).2 (by simp)⟩; intro i lt
    exact ⟨div_nonneg (mul_nonneg (by positivity) (nonneg (i+1) (by omega)))
      (pos (i+1) (by omega)).le,
      (div_le_one (pos _ (by omega))).2 (bound i lt)⟩
  · intro p ok; have stay k (kn : k≤n) : 0<hist p k 0 := by
      induction k with
      | zero => simp [hist]
      | succ k ih =>
        rw [hist,ite_eq_right (by omega),add_zero]; apply mul_pos _ (ih (by omega))
        apply sub_pos.mpr; apply (div_lt_one (by positivity)).2; linarith [(ok k (by omega)).2]
    exact stay n le_rfl

end AncestryRoot
