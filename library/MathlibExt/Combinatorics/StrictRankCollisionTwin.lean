/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Strict rank ratios of address masses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses static bucket addresses. The observations by
ordered address rank and the collision-resolved ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.StrictRankCollisionTwin
open Finset

/-- **Alternating displacement direction of tied-excluded cumulative address probes.**
Let $p_i$ be the mass strictly before bucket $i$. Set the first cumulative change to
one unit. Equality of lower-versus-upper rank odds fixes each subsequent change by
multiplying by minus the reference upper mass divided by its lower mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses static address buckets. This direction for rank
probes that suppress ties is defined here. -/
noncomputable def ray (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | i+2 => -(1-p (i+2))/p (i+1)*ray p (i+1)

/-- **One collision counter leaves at most one rival for the ordered rank observations.**
Both candidate prefix arrays start at zero and finish at one after $n+1$ positive
buckets. Strictly lower and strictly higher ranks are compared after suppressing
an equal address. Read the interior ratios and the unconditional probability of
a tie between two independent draws from that same law. Inside the range, equal
readings permit only the reference prefix array
or its stated displacement. If the latter is not increasing it is not a valid law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan discusses bucket collisions. The alternating prefix
direction and possible reflected law from strict-rank and collision data are derived here. -/
theorem classify (n : ℕ) (p q : ℕ → ℝ) (start : p 0 = 0 ∧ q 0 = 0)
    (last : p (n + 1) = 1 ∧ q (n + 1) = 1) (pos : ∀ i ≤ n, p i < p (i + 1) ∧ q i < q (i + 1)) :
    let U := range (n+1); let d := fun (v : ℕ → ℝ) i ↦ v (i+1)-v i
    let w := ray p; let K := -2*(∑ i∈U,d p i*d w i)/(∑ i∈U,(d w i)^2)
    let ranks := ∀ i, 0 < i → i < n → p i*(1-q (i+1))=q i*(1-p (i+1))
    (ranks ∧ (∑ i∈U,(d p i)^2)=∑ i∈U,(d q i)^2) ↔
      (∀ i≤n+1,q i=p i) ∨ (∀ i≤n+1,q i=p i+K*w i) := by
  intro U d w K ranks
  have inc (i : ℕ) (lo : 0 < i) (hi : i≤n+1) : 0<p i := by
    induction i with
    | zero => omega
    | succ i ih => have h := (pos i (by omega)).1
                   by_cases e : i=0
                   · subst i; linarith only [start.1,h]
                   · exact (ih (by omega) (by omega)).trans h
  have line (h : ranks) : ∀ i≤n+1,q i=p i+(q 1-p 1)*w i := by
    intro i; induction i using Nat.twoStepInduction with
    | zero => intro _; simp [w,ray,start]
    | one => intro _; simp [w,ray]
    | more i _ ih =>
      intro hi; have e : p (i+1)*(1-q (i+2))=q (i+1)*(1-p (i+2)) := by
        by_cases mid : i+1<n
        · exact h _ (by omega) mid
        · rw [show i+2=n+1 by omega,last.1,last.2]; ring
      have pi := inc (i+1) (by omega) (by omega)
      change q (i+2)=p (i+2)+(q 1-p 1)*(-(1-p (i+2))/p (i+1)*w (i+1))
      field_simp; linear_combination -e-(1-p (i+2))*ih (by omega)
  have norm : 0<(∑ i∈U,(d w i)^2) := by
    apply sum_pos' (fun i _ ↦ sq_nonneg _); refine ⟨0,by simp [U],?_⟩; norm_num [d,w,ray]
  have changeCost (z : ℝ) (fit : ∀ i≤n+1,q i=p i+z*w i) :
      (∑ i∈U,(d q i)^2)-(∑ i∈U,(d p i)^2)=
        z*(2*(∑ i∈U,d p i*d w i)+z*(∑ i∈U,(d w i)^2)) := by
    simp only [←sum_sub_distrib,mul_add,mul_sum,←sum_add_distrib]; apply sum_congr rfl
    intro i hi; have bound : i≤n := by simpa [U] using hi
    dsimp only [d]; rw [fit _ (by omega),fit _ (by omega)]; ring
  have rev (z : ℝ) (fit : ∀ i≤n+1,q i=p i+z*w i) : ranks := by
    intro i lo hi; cases i with
    | zero => omega
    | succ j => rw [fit (j+2) (by omega),fit (j+1) (by omega)]
                dsimp only [w,ray]
                field_simp [(inc (j+1) (by omega) (by omega)).ne']; ring
  constructor
  · rintro ⟨h,e⟩; let z := q 1-p 1; have fit := line h; have cost := changeCost z fit
    rw [e,sub_self] at cost; rcases mul_eq_zero.mp cost.symm with zero|zero
    · left; exact fun i hi ↦ by have k := fit i hi; change q i=p i+z*w i at k; simpa [zero] using k
    · right; have val : z=K := (eq_div_iff norm.ne').mpr (by linarith only [zero])
      exact fun i hi ↦ by rw [←val]; exact fit i hi
  · rintro (h|h)
    · have fit : ∀ i≤n+1,q i=p i+0*w i := fun i hi ↦ by simp [h i hi]
      exact ⟨rev 0 fit,by have c := changeCost 0 fit; linarith only [c]⟩
    · have val := div_mul_cancel₀ (-2*(∑ i∈U,d p i*d w i)) norm.ne'; change K*_= _ at val
      have c := changeCost K h; rw [val] at c; exact ⟨rev K h,by linarith only [c]⟩

end MathlibExt.Combinatorics.StrictRankCollisionTwin
