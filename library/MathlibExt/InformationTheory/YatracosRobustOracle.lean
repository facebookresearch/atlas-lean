/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max

namespace InformationTheory

open Finset

/-- **Yatracos selection tolerates model misspecification.**
Let a nonempty finite dictionary of laws on a finite alphabet be given. For each ordered pair
of candidates compare their masses on the set where the first candidate's density is at least
the second's. Write $d$ for the maximum absolute mass discrepancy on these sets. On pairs of
dictionary candidates, $d$ equals total variation. Given an empirical law $e$, a candidate
minimizing $d(\cdot,e)$ exists. Against any true law $p$, even outside the dictionary, every
such minimizer has total variation error at most $2d(p,e)$ plus three times the TV error of
any dictionary candidate. Here TV is half the sum of absolute mass differences.
The algebraic inequality also holds for signed candidates and targets of total mass one, and
the observed mass vector need not itself be normalized.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.3, (32.46)–(32.51) and Remark 32.5, pp. 620–622, for the
minimum-distance rule and the deterministic oracle inequality for probability laws. The
extension to signed mass-one candidates and targets and an arbitrary observed vector is proved
here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem yatracos_robust_oracle {X J : Type*} [Fintype X] [Fintype J] [Nonempty J]
    (Q : J → X → ℝ) (qn : ∀ j, ∑ x, Q j x = 1) (e : X → ℝ) :
    let tv := fun (a b : X → ℝ) => (∑ x, |a x-b x|)/2
    let delta := fun (a b : X → ℝ) => (univ : Finset (J × J)).sup' univ_nonempty
      (fun ij => |∑ x, if Q ij.2 x ≤ Q ij.1 x then a x-b x else 0|)
    (∀ i j, delta (Q i) (Q j) = tv (Q i) (Q j)) ∧ (∃ i, ∀ j, delta (Q i) e ≤ delta (Q j) e) ∧
      ∀ i, (∀ j, delta (Q i) e ≤ delta (Q j) e) →
      ∀ p : X → ℝ, ∑ x, p x = 1 → ∀ j, tv (Q i) p ≤ 2*delta p e + 3*tv (Q j) p := by
  classical
  intro tv delta
  let event := fun (a b : X → ℝ) (i : J × J) => ∑ x, if Q i.2 x ≤ Q i.1 x then a x-b x else 0
  have de (a b : X → ℝ) (h : ∑ x, a x = ∑ x, b x) : delta a b ≤ tv a b := by
    apply sup'_le; intro i _
    let t := fun x => if Q i.2 x ≤ Q i.1 x then a x-b x else 0
    let u := fun x => if Q i.2 x ≤ Q i.1 x then 0 else a x-b x
    have s : (∑ x, t x)+(∑ x, u x)=0 := by
      rw [← sum_add_distrib]; have eq x : t x+u x=a x-b x := by dsimp only [t,u]; split <;> simp
      simp_rw [eq,sum_sub_distrib,h,sub_self]
    have norm x : |t x|+|u x|=|a x-b x| := by dsimp only [t,u]; split <;> simp
    have hh := add_le_add (abs_sum_le_sum_abs (s := univ) (f := t))
      (abs_sum_le_sum_abs (s := univ) (f := u))
    rw [← sum_add_distrib] at hh; simp_rw [norm] at hh
    rw [show ∑ x, u x = -(∑ x, t x) by linarith,abs_neg] at hh
    change |∑ x, t x| ≤ (∑ x, |a x-b x|)/2; linarith
  have tri (a b c : X → ℝ) : delta a c ≤ delta a b+delta b c := by
    apply sup'_le; intro i hi
    have e : event a c i = event a b i+event b c i := by
      dsimp only [event]; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _; split <;> ring
    change |event a c i| ≤ _; rw [e]; exact (abs_add_le ..).trans (add_le_add
      (le_sup' (fun j => |event a b j|) hi) (le_sup' (fun j => |event b c j|) hi))
  have sym (a b : X → ℝ) : delta a b = delta b a := by
    have ev (i : J × J) : event a b i = -event b a i := by
      dsimp only [event]; rw [← sum_neg_distrib]; apply sum_congr rfl; intro x _; split <;> ring
    dsimp only [delta]; congr 1; funext i; change |event a b i| = |event b a i|; rw [ev,abs_neg]
  have witness i j : delta (Q i) (Q j) = tv (Q i) (Q j) := by
    refine (de _ _ ((qn i).trans (qn j).symm)).antisymm ?_
    have h := le_sup' (s := univ) (fun k => |event (Q i) (Q j) k|) (mem_univ (i,j))
    apply le_trans _ h; dsimp only [tv,event,Prod.fst,Prod.snd]
    have t x : |Q i x-Q j x| = 2*(if Q j x ≤ Q i x then Q i x-Q j x else 0)-(Q i x-Q j x) := by
      by_cases z : Q j x ≤ Q i x
      · rw [ite_eq_left z,abs_of_nonneg (sub_nonneg.mpr z)]; ring
      · rw [ite_eq_right z,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge z))]; ring
    simp_rw [t]; rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,qn,qn]
    linarith [le_abs_self (∑ x, if Q j x ≤ Q i x then Q i x-Q j x else 0)]
  refine ⟨witness,?_,?_⟩
  · obtain ⟨i,_,imin⟩ := exists_min_image univ (fun j => delta (Q j) e) univ_nonempty
    exact ⟨i,fun j => imin j (mem_univ _)⟩
  intro i imin p pn j
  have bound := sum_le_sum (s := univ) fun x _ => abs_sub_le (Q i x) (Q j x) (p x)
  rw [sum_add_distrib] at bound
  have t : tv (Q i) p ≤ tv (Q i) (Q j)+tv (Q j) p := by dsimp [tv]; linarith
  rw [← witness] at t; have a := tri (Q i) e (Q j); rw [sym e (Q j)] at a
  have b := tri (Q j) p e; have c := de (Q j) p ((qn j).trans pn.symm)
  linarith [imin j]

end InformationTheory
