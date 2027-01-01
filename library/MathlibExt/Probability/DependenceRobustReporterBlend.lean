/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Robust blending of two calibrated binary reporters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, randomized decisions and repetition, pp. 22–23; §3.5.4, sampling second moments, pp.
68–69. Vadhan discusses independent decision repetitions and second moments. The
uncertain-dependence model and the exact optimal calibrated blend are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DependenceRobustReporterBlend
open Finset

/-- **Binary pair table with a specified common-positive entry.** The two positive marginals are
$p,q$ and $s$ is the common-positive entry. The table is a probability law exactly when $s$ lies
in the interval from $\max(0,p+q-1)$ to $\min(p,q)$; for any other $s$ some cell is negative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, randomized decisions and repetition, pp. 22–23; §3.5.4, sampling second moments, pp.
68–69. Vadhan discusses repeated binary tests. This two-reporter table is defined here. -/
def cells (p q s : ℝ) (x y : Bool) : ℝ :=
  if x then (if y then s else p-s) else (if y then q-s else 1-p-q+s)

/-- **Least worst-case squared loss for a calibrated convex blend.** Each of two binary reporters
has known positive-report rates in both truth classes and a positive gap between its class-one and
class-zero rates. Subtract its class-zero rate and divide by the gap to obtain an unbiased score.
Under a specified law on the two truth classes, consider all within-class couplings of the given
marginals. Nested positive reports attain worst risk for every convex blend. When the worst-case
quadratic has positive curvature, clipping its unconstrained optimum gives the unique minimizer
and the stated exact excess. At zero curvature all blends have the same worst-case risk. Negative
blend weights are not optimized here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, randomized decisions and repetition, pp. 22–23; §3.5.4, sampling second moments, pp.
68–69. Vadhan discusses independent tests and variance under repetition. The extremal dependent
pair, clipped blend and risk criterion are proved here. -/
theorem minimax (a b w : Bool → ℝ) (pa : ∀ t, a t ∈ Set.Icc (0 : ℝ) 1)
    (pb : ∀ t, b t ∈ Set.Icc (0 : ℝ) 1) (wa : ∀ t, 0 ≤ w t) (unit : w false + w true = 1)
    (da : a false < a true) (db : b false < b true) :
    let bit := fun t : Bool ↦ if t then (1:ℝ) else 0
    let x := fun t i ↦ (bit i-a t)/(a true-a false)
    let y := fun t j ↦ (bit j-b t)/(b true-b false)
    let top := fun t ↦ min (a t) (b t)
    let ok := fun s : Bool → ℝ ↦ ∀ t i j,0≤cells (a t) (b t) (s t) i j
    let E := fun s (f : Bool → Bool → Bool → ℝ) ↦
      ∑ t,w t*(∑ i,∑ j,cells (a t) (b t) (s t) i j*f t i j)
    let risk := fun s z ↦ E s (fun t i j ↦ (z*x t i+(1-z)*y t j)^2)
    let A := risk top 1; let B := risk top 0; let C := E top (fun t i j ↦ x t i*y t j)
    let D := A+B-2*C; let h := (B-C)/D; let z := max 0 (min 1 h)
    (∑ t,w t)=1 ∧ ok top ∧ (∀ s,ok s → ∀ t i j,
      (∑ v,cells (a t) (b t) (s t) i v)=(if i then a t else 1-a t) ∧
      (∑ v,cells (a t) (b t) (s t) v j)=(if j then b t else 1-b t)) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1,IsGreatest {v | ∃ s,ok s ∧ risk s u=v} (risk top u)) ∧
      0≤D ∧ (D=0 → ∀ u,risk top u=B) ∧ (0<D → ∀ u ∈ Set.Icc (0:ℝ) 1,
        risk top u-risk top z=D*(u-z)^2+2*D*(u-z)*(z-h) ∧
        risk top z≤risk top u ∧ (risk top u=risk top z ↔ u=z)) := by
  intro bit x y top ok E risk A B C D h z
  have gA := sub_pos.mpr da; have gB := sub_pos.mpr db
  have legal : ok top := by
    intro t i j; dsimp [top,cells]; cases i <;> cases j <;>
      simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals rcases le_total (a t) (b t) with l|l <;> simp [l] <;>
      linarith [(pa t).1,(pa t).2,(pb t).1,(pb t).2]
  have expand (s : Bool → ℝ) u t :
      (∑ i,∑ j,cells (a t) (b t) (top t) i j*(u*x t i+(1-u)*y t j)^2)-
      (∑ i,∑ j,cells (a t) (b t) (s t) i j*(u*x t i+(1-u)*y t j)^2)=
      2*u*(1-u)*(top t-s t)/((a true-a false)*(b true-b false)) := by
    simp only [Fintype.sum_bool,cells,x,y,bit,Bool.false_eq_true,ite_true,ite_false]
    field_simp [gA.ne',gB.ne']; ring
  have nonneg (f : Bool → Bool → Bool → ℝ) (nn : ∀ t i j,0≤f t i j) : 0≤E top f :=
    sum_nonneg fun t _ ↦ mul_nonneg (wa t)
      (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (legal t i j) (nn t i j))
  have quad u : risk top u=D*u^2+2*(C-B)*u+B := by
    simp only [D,A,B,C,risk,E,Fintype.sum_bool]; ring
  have curv : 0≤D := by
    have l := nonneg (fun t i j ↦ (x t i-y t j)^2) (fun _ _ _ ↦ sq_nonneg _)
    have e : D=E top (fun t i j ↦ (x t i-y t j)^2) := by
      simp only [D,A,B,C,risk,E,Fintype.sum_bool]; ring
    rwa [e]
  refine ⟨by simpa [Fintype.sum_bool,add_comm] using unit,legal,?_,?_,curv,?_,?_⟩
  · intro s _ t i j; cases i <;> cases j <;> simp [cells] <;> ring
  · intro u hu; refine ⟨⟨top,legal,rfl⟩,?_⟩; rintro v ⟨s,ls,rfl⟩
    dsimp only [risk,E]; apply sum_le_sum; intro t _; apply mul_le_mul_of_nonneg_left _ (wa t)
    apply sub_nonneg.mp; rw [expand]; have a0 := ls t true false; have b0 := ls t false true
    change 0≤a t-s t at a0; change 0≤b t-s t at b0
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr hu.2))
      (sub_nonneg.mpr (le_min (sub_nonneg.mp a0) (sub_nonneg.mp b0)))) (mul_pos gA gB).le
  · intro d u; have constant : C=B := by
      by_contra ne; let v := -(B+1)/(2*(C-B))
      have l := nonneg (fun t i j ↦ (v*x t i+(1-v)*y t j)^2) (fun _ _ _ ↦ sq_nonneg _)
      change 0≤risk top v at l; rw [quad,d,zero_mul,zero_add] at l
      have e : 2*(C-B)*v= -(B+1) := by dsimp [v]; field_simp [sub_ne_zero.mpr ne]
      linarith only [l,e]
    rw [quad,d,constant]; ring
  · intro hd u hu; have center : D*h=B-C := by dsimp [h]; field_simp [hd.ne']
    have eq : risk top u-risk top z=D*(u-z)^2+2*D*(u-z)*(z-h) := by
      rw [quad,quad]; linear_combination 2*(u-z)*center
    have sign : 0≤(u-z)*(z-h) := by
      dsimp only [z]; rcases le_total h 0 with a|a
      · rw [min_eq_right (by linarith),max_eq_left a]
        exact mul_nonneg (by linarith [hu.1]) (by linarith)
      · rcases le_total h 1 with b|b
        · simp [min_eq_right b,max_eq_right a]
        · rw [min_eq_left b,max_eq_right (by norm_num : (0:ℝ)≤1)]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hu.2]) (by linarith)
    have lb : D*(u-z)^2≤risk top u-risk top z := by rw [eq]; nlinarith [mul_nonneg hd.le sign]
    refine ⟨eq,by nlinarith [mul_nonneg hd.le (sq_nonneg (u-z))],?_⟩
    constructor
    · intro same; by_contra ne; have lt := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      linarith only [same,lb,lt]
    · rintro rfl; rfl

end MathlibExt.Probability.DependenceRobustReporterBlend
