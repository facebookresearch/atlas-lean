/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Visibility-weighted discordance of two clauses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan discusses approximate counting for DNF. The
dilution formula is defined here, and the equal-level versus nested-clause ambiguity
for that formula is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ClauseDiscordanceGainFibers

/-- **Reported odds of exactly one satisfied clause versus both at an exposure.**
For two positive-literal conjunctions at exposure $n$, suppose the common core is
satisfied with positive probability. Conditional on that event, assume that the two
private blocks are satisfied independently with probabilities $u^{-n}$ and $v^{-n}$,
where $u,v≥1$. The common factor cancels in the odds of exactly one clause versus
both. Multiply these odds by a positive relative visibility $g$. An empty first
private block gives $u=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan discusses approximate DNF counting. The
two-clause conditional dilution readout is defined here. -/
def odds (g u v : ℝ) (n : ℕ) := g*(u^n+v^n-2)

/-- **Four readings determine the gain-weighted multiplicities of levels above one.**
Consider the formula `odds` with $u,v,U,V$ at least one and arbitrary real gains.
The readings at exposures one through four agree precisely when, for each level
strictly above one, its multiplicity among the two private levels times the gain
agrees. Zero gain hides every level. In particular, $(g,u,u)$ and $(2g,1,u)$ give
identical readings at every exposure: equal private levels can be indistinguishable
from a nested pair with one empty private block and twice the gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Computational Problem 2.33, p. 29. Vadhan considers the satisfying assignments of DNF
formulas. The gain-weighted private-level criterion for two geometrically diluted clauses is
derived here. -/
theorem classify (g u v G U V : ℝ) (valid : 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ U ∧ 1 ≤ V) :
    let count := fun a b z : ℝ ↦ (if a=z then (1:ℝ) else 0)+(if b=z then 1 else 0)
    ((∀ n : ℕ,1≤n → n≤4 → odds g u v n=odds G U V n) ↔
      ∀ z>1,g*count u v z=G*count U V z) ∧
      (∀ n,odds g u u n=odds (2*g) 1 u n) := by
  classical
  intro count
  constructor
  · constructor
    · intro h z hz
      let hold := fun n ↦ odds g u v n=odds G U V n
      have obs n (hn : n≤4) : hold n := by cases n with
                                           | zero => norm_num [hold,odds]
                                           | succ n => exact h _ (by omega) hn
      let labels := [u,v,U,V].toFinset
      let L := (labels.erase z).toList
      have len : L.length≤3 ∨ z∉[u,v,U,V] := by
        by_cases mem : z∈[u,v,U,V]
        · left; have H : z∈labels := by simpa [labels] using mem
          have K := List.toFinset_card_le [u,v,U,V]; change labels.card≤4 at K
          simp [L,Finset.card_erase_of_mem H]; omega
        · exact .inr mem
      rcases len with short|out
      · let f := fun x : ℝ ↦ (x-1)*(L.map (fun y ↦ x-y)).prod
        have filt (l : List ℝ) n (sz : n+l.length≤3) :
            let val := fun x : ℝ ↦ x^n*(x-1)*(l.map (fun y ↦ x-y)).prod
            g*(val u+val v)=G*(val U+val V) := by
          induction l generalizing n with
          | nil =>
            have a := obs (n+1) (by simp at sz; omega); have b := obs n (by simp at sz; omega)
            dsimp [hold,odds] at a b; simp; linear_combination a-b
          | cons k l ih =>
            simp only [List.length_cons] at sz
            have a := ih (n+1) (by omega); have b := ih n (by omega)
            dsimp only at a b; simp only [List.map_cons,List.prod_cons,pow_succ] at *
            linear_combination a-k*b
        have val x (hx : x∈[u,v,U,V]) : f x=if x=z then f z else 0 := by
          by_cases e : x=z
          · simp [e]
          · simp only [e,↓reduceIte]; apply mul_eq_zero_of_right
            apply List.prod_eq_zero_iff.mpr; apply List.mem_map.mpr; refine ⟨x,?_,sub_self _⟩
            simpa [L,labels,e] using hx
        have nz : f z≠0 := by
          apply mul_ne_zero (sub_ne_zero.mpr hz.ne'); intro e
          obtain ⟨x,hx,eq⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp e)
          have same := sub_eq_zero.mp eq; subst x
          simp [L] at hx
        have w := filt L 0 (by simpa using short)
        dsimp only at w; simp only [pow_zero,one_mul] at w
        change g*(f u+f v)=G*(f U+f V) at w
        rw [val u (by simp),val v (by simp),val U (by simp),val V (by simp)] at w
        apply mul_right_cancel₀ nz; dsimp [count]; split_ifs at * <;> linear_combination w
      · have a : u≠z ∧ v≠z ∧ U≠z ∧ V≠z := by grind
        simp [count,a.1,a.2.1,a.2.2.1,a.2.2.2]
    · intro h n _ _; let K : Finset ℝ := {u,v,U,V}
      have side a b (ha : a∈K) (hb : b∈K) (pa : 1≤a) (pb : 1≤b) :
          (∑ z∈K,(z^n-1)*count a b z)=a^n+b^n-2 := by
        simp only [count,mul_add]; rw [Finset.sum_add_distrib]
        simp_rw [mul_ite,mul_one,mul_zero]; simp [ha,hb]; ring
      dsimp only [odds]; rw [←side u v (by simp [K]) (by simp [K]) valid.1 valid.2.1,
        ←side U V (by simp [K]) (by simp [K]) valid.2.2.1 valid.2.2.2,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z hz
      by_cases above : 1<z
      · linear_combination (z^n-1)*h z above
      · have e : z=1 := by
          simp only [K,Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl|rfl|rfl <;> linarith
        simp [e]
  · intro n; simp [odds]; ring

end MathlibExt.Probability.ClauseDiscordanceGainFibers
