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
open Finset Set
open scoped BigOperators

/-- **The generator minimizing the ranked score of a finite iid ensemble.**
Take an ordered finite alphabet with true cumulative probabilities $F_i$. Draw the observation
from $F$ and, independently of that observation, draw $m\ge2$ iid members from a forecast
CDF $G$. Score its empirical CDF by summing the
squared differences from the observed threshold indicators. The unique optimal generator
has $G_i=\min(1,\max(0,(mF_i-1/2)/(m-1)))$. The excess expected score of any other
CDF is at least $(1-1/m)\sum_i(G_i-G_i^*)^2$. The true law itself is optimal only
when all its cumulative values belong to $\{0,1/2,1\}$. Optimizing a deterministic
list of ensemble members is not the problem here: the generator supplies iid draws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product laws. The expected
ranked probability score for a finite iid forecast ensemble and its optimal generator are proved
here. -/
theorem empirical_ensemble_cdf_optimum (n m : ℕ) (hm : 2 ≤ m) (F : Fin (n + 1) → ℝ)
    (unit : ∀ i, F i ∈ Set.Icc (0 : ℝ) 1) (inc : Monotone F) (last : F (Fin.last n) = 1) :
    let M := (m:ℝ)
    let A := fun (g : ℝ) => Nat.rec (motive := fun _ => ℝ → ℝ) (fun x => x^2)
      (fun _ z x => (1-g)*z x+g*z (x+1)) m
    let cell := fun f g : ℝ => ((1-f)*A g 0+f*A g (-M))/M^2
    let cost := fun g : Fin (n+1) → ℝ => ∑ i,cell (F i) (g i)
    let z := fun f : ℝ => (M*f-1/2)/(M-1)
    let Y := fun i => min 1 (max 0 (z (F i)))
    let ok := fun g : Fin (n+1) → ℝ => (∀ i,g i∈Set.Icc (0:ℝ) 1) ∧ Monotone g ∧ g (Fin.last n)=1
    (∀ i x,cell (F i) x=(x-F i)^2+(F i)*(1-F i)+x*(1-x)/M) ∧ ok Y ∧
      (Y=F ↔ ∀ i,F i=0 ∨ F i=1/2 ∨ F i=1) ∧ ∀ g,ok g →
      (1-1/M)*(∑ i,(g i-Y i)^2)≤cost g-cost Y ∧ (cost g=cost Y ↔ g=Y) := by
  intro M A cell cost z Y ok
  have two : (2:ℝ)≤M := by dsimp only [M]; exact_mod_cast hm
  have pM : 0<M := by linarith
  have den : 0<M-1 := by linarith
  have pos : 0<1-1/M := sub_pos.mpr ((div_lt_one pM).mpr (by linarith only [two]))
  have var g (k : ℕ) (x : ℝ) :
      Nat.rec (motive := fun _ => ℝ → ℝ) (fun t => t^2)
        (fun _ f t => (1-g)*f t+g*f (t+1)) k x=(x+(k:ℝ)*g)^2+k*g*(1-g) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => change (1-g)*_+g*_=_; rw [ih x,ih (x+1)]; push_cast; ring
  have form f x : cell f x=(x-f)^2+f*(1-f)+x*(1-x)/M := by
    dsimp only [cell,A]; rw [var,var]
    change ((1-f)*((0+M*x)^2+M*x*(1-x))+f*((-M+M*x)^2+M*x*(1-x)))/M^2=_
    field_simp [pM.ne']; ring
  have ze f : z f*(M-1)=M*f-1/2 := div_mul_cancel₀ _ den.ne'
  have valid : ok Y := by
    refine ⟨fun _ => ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩,?_,?_⟩
    · intro i j ij; exact min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_left (inc ij) pM.le) _) den.le))
    · dsimp only [Y]; rw [last]; apply min_eq_left
      apply (show 1≤z 1 from ?_).trans (le_max_right ..)
      apply (le_div_iff₀ den).mpr; linarith only [two]
  have fixed : Y=F ↔ ∀ i,F i=0 ∨ F i=1/2 ∨ F i=1 := by
    constructor
    · intro eq i; rcases (unit i).1.eq_or_lt with atZero|_
      · exact Or.inl atZero.symm
      have e := congrFun eq i; change min 1 (max 0 (z (F i)))=F i at e
      rcases le_total (z (F i)) 0 with lo|lo
      · rw [max_eq_left lo,min_eq_right zero_le_one] at e; exact Or.inl e.symm
      · rw [max_eq_right lo] at e; rcases le_total (z (F i)) 1 with hi|hi
        · rw [min_eq_right hi] at e; have u := ze (F i); rw [e] at u
          exact Or.inr (Or.inl (by nlinarith only [u]))
        · rw [min_eq_left hi] at e; exact Or.inr (Or.inr e.symm)
    · intro values; funext i; dsimp only [Y]; rcases values i with e|e|e
      · rw [e]; have v : z 0≤0 := by
          dsimp only [z]; apply div_nonpos_of_nonpos_of_nonneg _ den.le; norm_num
        rw [max_eq_left v,min_eq_right zero_le_one]
      · rw [e]; have v : z (1/2)=1/2 := by apply (div_eq_iff den.ne').mpr; ring
        rw [v]; norm_num
      · rw [e]; have v : 1≤z 1 := by apply (le_div_iff₀ den).mpr; linarith
        exact min_eq_left (v.trans (le_max_right ..))
  refine ⟨fun i x => form _ _,valid,fixed,?_⟩; intro g good
  have point i : (1-1/M)*(g i-Y i)^2≤cell (F i) (g i)-cell (F i) (Y i) := by
    have cone : 0≤(g i-Y i)*(Y i-z (F i)) := by
      dsimp only [Y]; rcases le_total (z (F i)) 0 with lo|lo
      · rw [max_eq_left lo,min_eq_right zero_le_one,sub_zero]
        exact mul_nonneg (good.1 _).1 (by linarith)
      · rw [max_eq_right lo]; rcases le_total (z (F i)) 1 with hi|hi
        · rw [min_eq_right hi,sub_self,mul_zero]
        · rw [min_eq_left hi]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (good.1 _).2) (sub_nonpos.mpr hi)
    have eq : cell (F i) (g i)-cell (F i) (Y i)-(1-1/M)*(g i-Y i)^2=
        2*(1-1/M)*((g i-Y i)*(Y i-z (F i))) := by
      rw [form,form]; field_simp [pM.ne']; linear_combination 2*(g i-Y i)*(ze (F i))
    linarith only [eq,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) pos.le) cone]
  have bound := sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [←mul_sum,sum_sub_distrib] at bound
  refine ⟨bound,⟨?_,fun e => e ▸ rfl⟩⟩; intro e; change _≤cost g-cost Y at bound
  rw [e,sub_self] at bound
  have q := nonpos_of_mul_nonpos_right bound pos
  have all := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i-Y i))).mp
    (le_antisymm q (sum_nonneg (fun i _ => sq_nonneg _)))
  funext i; exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp (all i (mem_univ i)))

end MathlibExt.Probability
