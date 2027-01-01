/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Changing attendance at two seats on a paired board -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairedBoardAttendance
open Finset

/-- **Ratification probability with a designated partner for every seat.** Two
houses have equally many seats and a fixed bijection of partners. A resolution
passes if both members of at least one pair attend. Seats attend independently
at publicly specified probabilities. The pair failures are independent since no
seat has two partners. The board observes only passage, not who appeared.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns a rule
aggregating preferences. The paired attendance rule and its measurements are specified here. -/
def passes {I : Type*} [Fintype I] (e : Equiv.Perm I) (a b : I → ℝ) :=
  1-∏ i, (1 - a i * b (e i))

/-- **Separate attendance changes conceal the pairing, but a two-seat test identifies it.**
Use two houses of the same size $m≥2$, a common ordinary attendance probability
$0<p<1$, and replacements $x,y$ in $[0,1]$ different from $p$. A change at any one
seat against homogeneous attendance gives the same passage probability under every
pairing. Changing one named seat per house instead gives one value if they are not
partners. If they are partners, add $(x-p)(y-p)(1-p^2)^{m-2}$ to that value. This
contrast is nonzero even if one change raises attendance and the other lowers it.
Thus two pairings yield identical complete tables of these two-seat measurements
exactly when they are the same labeled assignment. The replacements and baseline
remain fixed across the table and no pair needs to report its own outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
rules on profiles. Identification from board-level observations is derived here. -/
theorem identify (n : ℕ) (p x y : ℝ) (base : p ∈ Set.Ioo 0 1)
    (first : x ∈ Set.Icc 0 1 ∧ x ≠ p) (second : y ∈ Set.Icc 0 1 ∧ y ≠ p) :
    let mark := fun (i : Fin (n + 2)) (u : ℝ) j => if j=i then u else p
    let r := 1 - p * p; let U := 1 - (1 - x * p) * (1 - p * y) * r ^ n
    let gap := (x - p) * (y - p) * r ^ n
    gap≠0 ∧ (∀ (e f : Equiv.Perm (Fin (n + 2))) i j,
      passes e (mark i x) (fun _ => p)=passes f (mark i x) (fun _ => p) ∧
      passes e (fun _ => p) (mark j y)=passes f (fun _ => p) (mark j y)) ∧
      (∀ (e : Equiv.Perm (Fin (n + 2))) i j, passes e (mark i x) (mark j y)=
        U + if e i=j then gap else 0) ∧ ∀ e f : Equiv.Perm (Fin (n + 2)),
        (∀ i j, passes e (mark i x) (mark j y)=passes f (mark i x) (mark j y)) ↔ e=f := by
  classical
  intro mark r U gap
  have rp : 0<r := by
    dsimp [r]
    nlinarith only [mul_pos (sub_pos.mpr base.2) (show 0<1 + p by linarith only [base.1])]
  have gn : gap≠0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr first.2) (sub_ne_zero.mpr second.2))
    (pow_pos rp n).ne'
  have form (e : Equiv.Perm (Fin (n + 2))) i j u v : passes e (mark i u) (mark j v)=
      (1 - (1 - u * p) * (1 - p * v) * r ^ n)+
        (if e i=j then (u - p) * (v - p) * r ^ n else 0) := by
    let k := e.symm j; let F := fun z => 1 - mark i u z * mark j v (e z)
    have ek : e k=j := e.apply_symm_apply _
    have other z (ni : z≠i) (nk : z≠k) : F z=r := by
      have ne : e z≠j := fun eq => nk (e.injective (eq.trans ek.symm)); simp [F, r, mark, ni, ne]
    change 1 - (∏ z, F z)=_; rw [← prod_erase_mul _ F (mem_univ i)]
    by_cases eq : e i=j
    · have ik : i=k := e.injective (eq.trans ek.symm)
      have q : (∏ z ∈ univ.erase i, F z)=∏ _z ∈ univ.erase i, r := by
        apply prod_congr rfl; intro z hz
        exact other z (mem_erase.mp hz).1 (ik ▸ (mem_erase.mp hz).1)
      have one : F i=1 - u * v := by simp [F, mark, eq]
      rw [q, one]
      simp only [eq,↓reduceIte, prod_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
      rw [show n + 2 - 1=n + 1 by omega, pow_succ]; dsimp [r]; ring
    · have ik : k≠i := fun h => eq (h ▸ ek)
      have mem : k ∈ univ.erase i := mem_erase.mpr ⟨ik, mem_univ _⟩
      rw [← prod_erase_mul _ F mem]
      have q : (∏ z ∈ (univ.erase i).erase k, F z)=∏ _z ∈ (univ.erase i).erase k, r := by
        apply prod_congr rfl; intro z hz; obtain ⟨nk, hi⟩ := mem_erase.mp hz
        exact other z (mem_erase.mp hi).1 nk
      have one : F i=1 - u * p := by simp [F, mark, eq]
      have two : F k=1 - p * v := by simp [F, mark, ik, ek]
      rw [q, one, two]; simp only [eq,↓reduceIte, prod_const, card_erase_of_mem mem,
        card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin]
      rw [show n + 2 - 1 - 1=n by omega]; ring
  have same i : mark i p=fun _ => p := by funext j; simp [mark]
  refine ⟨gn, ?_, fun e i j => form e i j x y, ?_⟩
  · intro e f i j; constructor
    · rw [← same j, form, form]; simp
    · rw [← same i, form, form]; simp
  · intro e f; constructor
    · intro law; apply Equiv.ext; intro i
      have h := law i (e i); rw [form, form] at h
      by_contra ne; have opp : f i≠e i := Ne.symm ne
      simp only [opp,↓reduceIte, add_zero] at h
      exact gn (by dsimp [gap]; linarith only [h])
    · rintro rfl; exact fun _ _ => rfl

end MathlibExt.GameTheory.PairedBoardAttendance
