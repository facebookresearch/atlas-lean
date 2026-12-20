/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private def margins {X : Type*} [Fintype X] (p q : X → ℝ) (c : X → X → ℝ) :=
  (∀ i j, 0 ≤ c i j) ∧ (∀ i, ∑ j, c i j = p i) ∧ (∀ j, ∑ i, c i j = q j)

private lemma row_zero {X : Type*} [Fintype X] {p q : X → ℝ} {c : X → X → ℝ}
    (h : margins p q c) (i j : X) (e : p i = 0) : c i j = 0 := by
  apply le_antisymm _ (h.1 i j)
  exact (single_le_sum (fun x _ => h.1 i x) (mem_univ j)).trans_eq ((h.2.1 i).trans e)

private lemma col_zero {X : Type*} [Fintype X] {p q : X → ℝ} {c : X → X → ℝ}
    (h : margins p q c) (i j : X) (e : q j = 0) : c i j = 0 := by
  apply le_antisymm _ (h.1 i j)
  exact (single_le_sum (fun x _ => h.1 x j) (mem_univ i)).trans_eq ((h.2.2 j).trans e)

/-- **All maximal couplings are parameterized by transport between the excess masses.**
For nonnegative masses $p,q$ with equal totals on a finite type, put $d_i=\min(p_i,q_i)$.
Subtracting $d$ on the diagonal is a bijection from the agreement-maximizing couplings to the
nonnegative matrices with row sums $p-d$ and column sums $q-d$. The best agreement is
$\sum_i d_i$. In particular, if all excess on one side lies at one letter, the optimal coupling
is unique even if the other side has many excess letters. Zero masses are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>:
Theorem 7.7(b), eq. (7.20), and its proof, pp. 122–123, together with (7.3), for the best
agreement $\sum_i d_i$ and the coupling that attains it (not read; unverified). See also
Exercise I.44(a), pp. 183–184. The bijection for the whole set of optimal couplings and its
uniqueness consequence are derived here. -/
public theorem maximal_coupling_face {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (mass : ∑ i, p i = ∑ i, q i) :
    let C := fun (a b : X → ℝ) (c : X → X → ℝ) =>
      (∀ i j, 0 ≤ c i j) ∧ (∀ i, ∑ j, c i j = a i) ∧ (∀ j, ∑ i, c i j = b j)
    let d := fun i => min (p i) (q i)
    let r := fun i => p i - d i
    let s := fun i => q i - d i
    let D := fun i j => if i = j then d i else 0
    let opt := fun c => C p q c ∧ (∑ i, c i i) = ∑ i, d i
    IsGreatest {z | ∃ c, C p q c ∧ z = ∑ i, c i i} (∑ i, d i) ∧
      (∃ e : {c // opt c} ≃ {t // C r s t}, ∀ c i j, (e c).val i j = c.val i j - D i j) ∧
      ((∃ a, ∀ i, i ≠ a → r i = 0) ∨ (∃ a, ∀ i, i ≠ a → s i = 0) →
        ∃! c, opt c) := by
  classical
  intro C d r s D opt
  have rn i : 0 ≤ r i := sub_nonneg.mpr (min_le_left _ _)
  have sn i : 0 ≤ s i := sub_nonneg.mpr (min_le_right _ _)
  have sm : ∑ i, r i = ∑ i, s i := by simp only [r,s,sum_sub_distrib,mass]
  have dr i : (∑ j, D i j) = d i := by simp [D]
  have dc j : (∑ i, D i j) = d j := by simp [D]
  have upper {c} (h : C p q c) i : c i i ≤ d i := le_min
    ((single_le_sum (fun j _ => h.1 i j) (mem_univ i)).trans_eq (h.2.1 i))
    ((single_le_sum (fun j _ => h.1 j i) (mem_univ i)).trans_eq (h.2.2 i))
  have diag {c} (h : opt c) i : c i i = d i :=
    (sum_eq_sum_iff_of_le (fun j _ => upper h.1 j)).mp h.2 i (mem_univ i)
  have subtract {c} (h : opt c) : C r s (fun i j => c i j - D i j) := by
    refine ⟨?_,fun i => by rw [sum_sub_distrib, h.1.2.1, dr],
      fun j => by rw [sum_sub_distrib, h.1.2.2, dc]⟩
    intro i j; by_cases e : i = j
    · subst j; simp [D,diag h]
    · simpa [D,e] using h.1.1 i j
  have addback {t} (h : C r s t) : opt (fun i j => t i j + D i j) := by
    have dz i : t i i = 0 := by
      rcases le_total (p i) (q i) with e|e
      · exact row_zero h i i (by simp [r,d,min_eq_left e])
      · exact col_zero h i i (by simp [s,d,min_eq_right e])
    refine ⟨⟨fun i j => add_nonneg (h.1 i j) (by dsimp only [D]; split_ifs <;>
      first | exact le_min (hp _) (hq _) | exact le_rfl), ?_, ?_⟩, ?_⟩
    · intro i; rw [sum_add_distrib, h.2.1,dr]; exact sub_add_cancel _ _
    · intro j; rw [sum_add_distrib, h.2.2,dc]; exact sub_add_cancel _ _
    · simp [dz,D]
  let e : {c // opt c} ≃ {t // C r s t} :=
    { toFun c := ⟨_, subtract c.property⟩
      invFun t := ⟨_, addback t.property⟩
      left_inv c := Subtype.ext (by funext i j; exact sub_add_cancel _ _)
      right_inv t := Subtype.ext (by funext i j; exact add_sub_cancel_right _ _) }
  let S := ∑ i, r i
  have witness : ∃ t, C r s t := by
    by_cases h : S = 0
    · have rz i := (sum_eq_zero_iff_of_nonneg (fun j _ => rn j)).mp h i (mem_univ _)
      have sz i := (sum_eq_zero_iff_of_nonneg (fun j _ => sn j)).mp (sm.symm.trans h) i (mem_univ _)
      exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun i => by simp [rz], fun j => by simp [sz]⟩
    · refine ⟨fun i j => r i * s j / S, fun i j => div_nonneg (mul_nonneg (rn i) (sn j))
        (sum_nonneg (fun i _ => rn i)), ?_, ?_⟩
      · intro i; rw [←sum_div,←mul_sum,←sm]; exact mul_div_cancel_right₀ _ h
      · intro j; rw [←sum_div,←sum_mul]; exact mul_div_cancel_left₀ _ h
  obtain ⟨t, ht⟩ := witness
  let seed : {c // opt c} := e.symm ⟨t, ht⟩
  refine ⟨⟨⟨seed,seed.property.1,seed.property.2.symm⟩, ?_⟩, ⟨e,fun _ _ _ => rfl⟩, ?_⟩
  · rintro _ ⟨c,h,rfl⟩; exact sum_le_sum (fun i _ => upper h i)
  · intro sparse; refine ⟨seed, seed.property, ?_⟩; intro y hy
    apply congrArg Subtype.val (e.injective (show e ⟨y,hy⟩ = e seed from ?_))
    apply Subtype.ext; funext i j
    let x := e ⟨y,hy⟩; let z := e seed
    rcases sparse with ⟨a,ha⟩ | ⟨a,ha⟩
    · have col (u : {t // C r s t}) : u.val a j = s j := by
        rw [←u.property.2.2 j, sum_eq_single a]
        · intro l _ ne; exact row_zero u.property l j (ha l ne)
        · simp
      by_cases h : i = a
      · subst i; exact (col x).trans (col z).symm
      · exact (row_zero x.property i j (ha i h)).trans (row_zero z.property i j (ha i h)).symm
    · have row (u : {t // C r s t}) : u.val i a = r i := by
        rw [←u.property.2.1 i, sum_eq_single a]
        · intro l _ ne; exact col_zero u.property i l (ha l ne)
        · simp
      by_cases h : j = a
      · subst j; exact (row x).trans (row z).symm
      · exact (col_zero x.property i j (ha j h)).trans (col_zero z.property i j (ha j h)).symm

end InformationTheory
