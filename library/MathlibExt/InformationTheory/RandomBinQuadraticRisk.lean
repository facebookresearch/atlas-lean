/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Exact squared error of a collision-probability estimate from two random bins.**
Assign each source symbol independently and uniformly to one of two bins. For symbol masses
$p_i$ summing to one, write $L,R$ for the two bin loads. The corrected collision estimate
$2(L^2+R^2)-1$ has expectation $S_2=\sum_i p_i^2$ and mean squared error
$2(S_2^2-\sum_i p_i^4)$. Its centered third moment is
$8(S_2^3-3 S_2 S_4+2 S_6)$, where $S_j=\sum_i p_i^j$. Its variance vanishes exactly
when at most one mass is nonzero. Each assignment to the two bins has equal probability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §11.3, p. 220 (collision probabilities of random hashes).
Proved here: the two-bin estimator, its exact risk, third moment and zero-risk criterion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem random_bin_quadratic_risk (p : List ℝ) (one : p.sum = 1) :
    let E := fun (F : ℝ → ℝ) => p.foldr (fun a f x => (f (x+a)+f (x-a))/2) F 0
    let S₂ := (p.map fun a => a^2).sum
    let S₄ := (p.map fun a => a^4).sum
    let estimate := fun d : ℝ => 2*(((p.sum+d)/2)^2+((p.sum-d)/2)^2)-1
    E estimate = S₂ ∧ E (fun d => (estimate d-S₂)^2) = 2*(S₂^2-S₄) ∧
      (E (fun d => (estimate d-S₂)^2)=0 ↔ (p.filter fun a => decide (a≠0)).length ≤ 1) ∧
      E (fun d => (estimate d-S₂)^3) =
        8*(S₂^3-3*S₂*S₄+2*(p.map fun a => a^6).sum) := by
  classical
  intro E S₂ S₄ estimate
  let step := fun (a : ℝ) (f : ℝ → ℝ) x => (f (x+a)+f (x-a))/2
  let s := fun l : List ℝ => (l.map fun a => a^2).sum
  let t := fun l : List ℝ => (l.map fun a => a^4).sum
  have moments (l : List ℝ) (x : ℝ) :
      (l.foldr step (fun y => y^2) x = x^2+s l) ∧
      ∀ c : ℝ, l.foldr step (fun y => (y^2-c)^2) x = x^4+6*x^2*s l+3*(s l)^2-2*t l-
        2*c*(x^2+s l)+c^2 := by
    induction l generalizing x with
    | nil => refine ⟨by simp [s],?_⟩; intro c; simp [s,t]; ring
    | cons a l ih =>
      have hs : s (a::l)=a^2+s l := rfl
      have ht : t (a::l)=a^4+t l := rfl
      simp only [List.foldr_cons,step,hs,ht]; constructor
      · rw [(ih (x+a)).1,(ih (x-a)).1]; ring
      · intro c; rw [(ih (x+a)).2 c,(ih (x-a)).2 c]; ring
  have square : estimate = fun d : ℝ => d^2 := by funext d; dsimp only [estimate]; rw [one]; ring
  have risk := (moments p 0).2 S₂
  rw [square]
  have eq : E (fun y => (y^2-S₂)^2) = 2*(S₂^2-S₄) := by
    change _ = 0^4+6*0^2*S₂+3*S₂^2-2*S₄-2*S₂*(0^2+S₂)+S₂^2 at risk
    linarith only [risk]
  have nz (l : List ℝ) : 0 ≤ s l ∧ (s l=0 ↔ (l.filter fun a => decide (a≠0)).length = 0) := by
    induction l with
    | nil => simp [s]
    | cons a l ih =>
      change 0 ≤ a^2+s l ∧ _; refine ⟨add_nonneg (sq_nonneg _) ih.1,?_⟩
      by_cases h : a=0
      · subst a; simpa [s] using ih.2
      · have apos : 0 < a^2+s l := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) ih.1
        rw [List.filter_cons_of_pos (by simp [h])]
        change (a^2+s l=0 ↔ _); simp [apos.ne']
  have z (l : List ℝ) : 0 ≤ (s l)^2-t l ∧
      ((s l)^2-t l=0 ↔ (l.filter fun a => decide (a≠0)).length ≤ 1) := by
    induction l with
    | nil => simp [s,t]
    | cons a l ih =>
      have id : (s (a::l))^2-t (a::l) = ((s l)^2-t l)+2*a^2*s l := by
        change (a^2+s l)^2-(a^4+t l)=_; ring
      rw [id]; have nn := mul_nonneg (sq_nonneg a) (nz l).1
      refine ⟨by linarith only [ih.1,nn],?_⟩; by_cases zero : a=0
      · subst a; simpa using ih.2
      · rw [List.filter_cons_of_pos (by simp [zero]),List.length_cons]
        constructor
        · intro h; have prod : a^2*s l = 0 := by linarith only [h,ih.1,nn]
          have len := (nz l).2.mp ((mul_eq_zero.mp prod).resolve_left (pow_ne_zero 2 zero)); omega
        · intro h; have len : (l.filter fun a => decide (a≠0)).length=0 := by omega
          rw [ih.2.mpr (by omega),(nz l).2.mpr len]; ring
  let u := fun l : List ℝ => (l.map fun a => a^6).sum
  let P₆ := fun (l : List ℝ) (x c : ℝ) =>
    x^6+15*x^4*s l+15*x^2*(3*(s l)^2-2*t l)+15*(s l)^3-30*s l*t l+16*u l-
    3*c*(x^4+6*x^2*s l+3*(s l)^2-2*t l)+3*c^2*(x^2+s l)-c^3
  have six (l : List ℝ) (x c : ℝ) : l.foldr step (fun y => (y^2-c)^3) x = P₆ l x c := by
    induction l generalizing x with
    | nil => simp [P₆,s,t,u]; ring
    | cons a l ih =>
      change (l.foldr step _ (x+a)+l.foldr step _ (x-a))/2 = _
      rw [ih,ih]; simp only [P₆,s,t,u,List.map_cons,List.sum_cons]; ring
  refine ⟨by simpa using (moments p 0).1,eq,?_,?_⟩
  · rw [eq]; change 2*((s p)^2-t p)=0 ↔ _; rw [mul_eq_zero]; simp [(z p).2]
  · change p.foldr step _ 0 = _; rw [six]; dsimp only [P₆,u,S₂,S₄,s,t]; ring

end InformationTheory
