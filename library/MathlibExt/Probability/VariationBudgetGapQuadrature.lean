/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sampled gaps with one variation budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The
anchored variation budget and its exact extremal sums are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.VariationBudgetGapQuadrature
open Finset

/-- **Variation cost through one unsampled gap.** Starting and ending at the two
observed real values, add absolute changes through the intervening list of missing
values. Even an empty gap must pay the absolute endpoint difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle mean estimation. The
total-variation model for ordered gaps is defined here. -/
def travel (a b : ℝ) : List ℝ → ℝ
  | [] => |a-b|
  | x::xs => |a-x|+travel x b xs

private theorem direct (a b : ℝ) (xs : List ℝ) : |a-b|≤travel a b xs := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (abs_sub_le a x b).trans (add_le_add_right (ih x) _)

private theorem via (a b x : ℝ) (xs : List ℝ) (mem : x ∈ xs) : |a-x|+|x-b|≤travel a b xs := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact add_le_add_right (direct x b ys) _
    · have e := ih y h; dsimp only [travel]; linarith only [e,abs_sub_le a y x]

private theorem flat (a b x : ℝ) (n : ℕ) : travel a b (List.replicate n x)≤|a-x|+|x-b| := by
  have h (n : ℕ) : travel x b (List.replicate n x)=|x-b| := by
    induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,travel,ih]
  cases n with | zero => exact abs_sub_le a x b | succ n => simp [List.replicate_succ,travel,h]

/-- **Extrema with a shared variation budget.** If any gap is nonempty, either extremum
can be attained by putting all surplus variation in a longest gap; otherwise the surplus
is unused. A nonempty finite gap family has fixed real anchors, fixed counts of missing sites, and
one shared budget equal to the mandatory anchor changes plus a nonnegative surplus.
Relative to filling each gap with its larger endpoint, the maximum missing sum gains
half the surplus times the largest gap length. The minimum analogously subtracts the
same quantity from the smaller-endpoint fill. Both extrema are attained, including
when every gap is empty. No global range constraint is imposed on the missing values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for estimates of an average from queries.
The variation-budget extrema for sampled gaps are derived here. -/
theorem extrema {I : Type*} [Fintype I] (a b : I → ℝ) (n : I → ℕ)
    (j : I) (long : ∀ i, n i ≤ n j) (s : ℝ) (nonneg : 0 ≤ s) :
    let sums := {v : ℝ | ∃ L : I → List ℝ,(∀ i,(L i).length=n i) ∧
      (∑ i,travel (a i) (b i) (L i)) ≤ (∑ i,|a i-b i|)+s ∧ v=∑ i,(L i).sum}
    IsGreatest sums ((∑ i,(n i:ℝ)*max (a i) (b i))+(n j:ℝ)*s/2) ∧
      IsLeast sums ((∑ i,(n i:ℝ)*min (a i) (b i))-(n j:ℝ)*s/2) := by
  classical
  intro sums
  have geo (a b x : ℝ) : 2*(x-max a b)≤|a-x|+|x-b|-|a-b| ∧
      2*(min a b-x)≤|a-x|+|x-b|-|a-b| := by
    simp only [abs_sub_comm a x]; rcases le_total a b with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> linarith [le_abs_self (x-a),neg_le_abs (x-a),
        le_abs_self (x-b),neg_le_abs (x-b)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      constructor <;> linarith [le_abs_self (x-a),neg_le_abs (x-a),
        le_abs_self (x-b),neg_le_abs (x-b)]
  have bound (L : I → List ℝ) (len : ∀ i,(L i).length=n i)
      (budget : (∑ i,travel (a i) (b i) (L i))≤(∑ i,|a i-b i|)+s) :
      (∑ i,(L i).sum) ≤ (∑ i,(n i:ℝ)*max (a i) (b i))+(n j:ℝ)*s/2 ∧
        (∑ i,(n i:ℝ)*min (a i) (b i))-(n j:ℝ)*s/2 ≤ ∑ i,(L i).sum := by
    let e := fun i ↦ travel (a i) (b i) (L i)-|a i-b i|
    have mass : (∑ i,e i)≤s := by dsimp [e]; rw [sum_sub_distrib]; linarith
    have bounds (l : List ℝ) (u : ℝ) (h : ∀ x∈l,x≤u) : l.sum≤l.length*u := by
      induction l with
      | nil => simp
      | cons x xs ih => simp only [List.sum_cons,List.length_cons,Nat.cast_succ];
                        nlinarith only [h x (by simp),ih (fun y hy ↦ h y (by simp [hy]))]
    have row i : (L i).sum≤(n i:ℝ)*max (a i) (b i)+(n j:ℝ)*e i/2 ∧
        (n i:ℝ)*min (a i) (b i)-(n j:ℝ)*e i/2 ≤ (L i).sum := by
      have xh x (hx : x∈L i) := via (a i) (b i) x (L i) hx
      have hi := bounds (L i) (max (a i) (b i)+e i/2) (fun x hx ↦ by
        have := (geo (a i) (b i) x).1; have := xh x hx; dsimp [e]; linarith)
      have lo' (l : List ℝ) (u : ℝ) (h : ∀ x∈l,u≤x) : l.length*u≤l.sum := by
        induction l with
        | nil => simp
        | cons x xs ih => simp only [List.sum_cons,List.length_cons,Nat.cast_succ];
                          nlinarith only [h x (by simp),ih (fun y hy ↦ h y (by simp [hy]))]
      have lo := lo' (L i) (min (a i) (b i)-e i/2) (fun x hx ↦ by
        have := (geo (a i) (b i) x).2; have := xh x hx; dsimp [e]; linarith)
      rw [len i] at hi lo
      have scale := mul_le_mul_of_nonneg_right (by exact_mod_cast long i : (n i:ℝ)≤n j)
        (show 0≤e i by exact sub_nonneg.mpr (direct ..))
      constructor <;> nlinarith only [hi,lo,scale]
    have h := sum_le_sum (s := univ) (fun i _ ↦ (row i).1)
    have l := sum_le_sum (s := univ) (fun i _ ↦ (row i).2)
    simp only [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum] at h l
    have z := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) (n j))
    constructor <;> linarith
  let d := fun i ↦ if i=j then s/2 else 0
  have ds : (∑ i,d i)=s/2 := by simp [d]
  have gain : (∑ i,(n i:ℝ)*d i)=(n j:ℝ)*s/2 := by simp [d,mul_ite]; ring
  have realize (v : I → ℝ) (bill : ∀ i,|a i-v i|+|v i-b i|≤|a i-b i|+2*d i) :
      (∑ i,(n i:ℝ)*v i)∈sums := by
    refine ⟨fun i ↦ List.replicate (n i) (v i),by simp,?_,by simp [List.sum_replicate]⟩
    have h := sum_le_sum (s := univ) (fun i _ ↦ (flat (a i) (b i) (v i) (n i)).trans (bill i))
    rw [sum_add_distrib,← mul_sum,ds] at h; linarith
  have dp i : 0≤d i := by dsimp [d]; split_ifs <;> linarith
  have high := realize (fun i ↦ max (a i) (b i)+d i) (fun i ↦ by
    have h₁ := le_max_left (a i) (b i); have h₂ := le_max_right (a i) (b i)
    rw [abs_of_nonpos (by linarith [dp i]),abs_of_nonneg (by linarith [dp i])]
    rcases le_total (a i) (b i) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
  have low := realize (fun i ↦ min (a i) (b i)-d i) (fun i ↦ by
    have h₁ := min_le_left (a i) (b i); have h₂ := min_le_right (a i) (b i)
    rw [abs_of_nonneg (by linarith [dp i]),abs_of_nonpos (by linarith [dp i])]
    rcases le_total (a i) (b i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,gain] at high low
  refine ⟨⟨high,?_⟩,⟨low,?_⟩⟩ <;> rintro v ⟨L,len,budget,rfl⟩
  · exact (bound L len budget).1
  · exact (bound L len budget).2

end MathlibExt.Probability.VariationBudgetGapQuadrature
