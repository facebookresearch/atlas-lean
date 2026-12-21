/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real

private lemma triple (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  let v : Fin 3 → ℝ := ![a,b,c]
  have h := geom_mean_le_arith_mean_weighted (univ : Finset (Fin 3)) (fun _ => (1/3:ℝ)) v
    (by intros; norm_num) (by norm_num) (fun i _ => by fin_cases i <;> simp_all [v])
  have nn (i : Fin 3) : 0 ≤ v i := by fin_cases i <;> simp_all [v]
  have u := pow_le_pow_left₀ (prod_nonneg (fun i _ => rpow_nonneg (nn i) _)) h 3
  rw [← prod_pow] at u
  have root (x : ℝ) (hx : 0 ≤ x) : (x^((3:ℝ)⁻¹))^3=x := by
    rw [← rpow_mul_natCast hx]; norm_num
  simp [v,Fin.sum_univ_three,Fin.prod_univ_three,root _ ha,root _ hb,root _ hc] at u
  nlinarith only [u]

/-- **Three majority voters have a Condorcet winner with probability 17/18 under uniform rankings.**
Use cyclic comparisons $A>B,B>C,C>A$. Ranks 0,1,2 have exactly one false comparison,
respectively in positions 0,1,2; ranks 3,4,5 reverse those rankings. For three independent
votes drawn from a common law, there is no winner precisely when the majority comparisons
form a cycle. Its probability is six times the sum of the two orientation triple products,
never more than $2/9$. Equal mass on ranks 0,1,2 attains that upper bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.50, p. 65, which asks for the Condorcet winner probability
with three candidates, three majority voters and impartial culture. The value 17/18, the formula
for arbitrary common ranking laws, and the sharp upper bound on cycle probability are proved
here. -/
theorem three_voter_cycle_law :
    let bit := fun (i : Fin 6) (j : Fin 3) => decide ((i.val < 3) = (i.val % 3 ≠ j.val))
    let maj := fun a b c : Bool => (a && b) || (b && c) || (c && a)
    let cycle := fun a b c => let w := fun j => maj (bit a j) (bit b j) (bit c j)
      w 0 = w 1 ∧ w 1 = w 2
    let P := fun (p : Fin 6 → ℝ) => ∑ a, ∑ b, ∑ c, if cycle a b c then p a*p b*p c else 0
    (∀ p, P p = 6*(p 0*p 1*p 2+p 3*p 4*p 5)) ∧
      (∀ p, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → P p ≤ 2/9) ∧
        1-P (fun _ => 1/6) = 17/18 ∧ P (fun i => if i.val < 3 then 1/3 else 0) = 2/9 := by
  intro bit maj cyc P
  have formula p : P p = 6*(p 0*p 1*p 2+p 3*p 4*p 5) := by
    dsimp only [P]; simp only [Fin.sum_univ_succ,Finset.univ_unique,sum_singleton]
    norm_num [cyc,bit,maj,Fin.reduceFinMk]; ring
  refine ⟨formula,?_,by rw [formula]; norm_num,by rw [formula]; norm_num⟩
  intro p pos mass; rw [formula]; let x := p 0+p 1+p 2; let y := p 3+p 4+p 5
  have tot : x+y=1 := by simpa [x,y,Fin.sum_univ_succ,add_assoc] using mass
  have xp : 0≤x := by dsimp [x]; linarith [pos 0,pos 1,pos 2]
  have yp : 0≤y := by dsimp [y]; linarith [pos 3,pos 4,pos 5]
  have u := triple _ _ _ (pos 0) (pos 1) (pos 2); have v := triple _ _ _ (pos 3) (pos 4) (pos 5)
  change _≤x^3 at u; change _≤y^3 at v
  nlinarith only [u,v,congrArg (fun t : ℝ => t^3) tot,mul_nonneg (sq_nonneg x) yp,
    mul_nonneg xp (sq_nonneg y)]

end MathlibExt.Complexity
