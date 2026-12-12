/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying discrepancies from named two-label coarsenings

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan defines statistical difference and describes its
half-norm formula. The inverse from variation lost under pair merges is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairMergeVariationCapFibers
open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- **Variation lost on merging two opposite discrepancy labels.** Let one label
have excess mass $a$ and the other deficit $b$, with both magnitudes nonnegative. Before
coarsening they contribute $(a+b)/2$ to total variation; after coarsening only their net
mass is seen. A merge of labels with the same sign has no loss.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan gives statistical distance in half-norm form. The
named pair-merge measurement is defined here. -/
noncomputable def loss (a b : ℝ) := (a+b-|a-b|)/2

/-- **The largest pair loss is the common clipping level.** For known finite nonempty
excess and deficit sides with nonnegative magnitudes, measure all cross-side pair merges.
Each row maximum reveals its excess magnitude clipped at the largest observed loss,
and each column maximum likewise reveals
its deficit magnitude at that level. All preimages have exactly these clipped values and
cannot carry mass strictly above the level on both sides. These conditions suffice, even
with ties or zeros. For differences of probability laws the separate equal-total constraint
on the two sides must also be respected.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan describes total variation and coarsening. This
complete inverse from pair losses and its common clipping level are proved here. -/
theorem classify (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    let E := fun i j ↦ loss (a i) (b j)
    let r := fun i ↦ univ.sup' univ_nonempty (E i)
    let c := fun j ↦ univ.sup' univ_nonempty (fun i ↦ E i j)
    let m := univ.sup' univ_nonempty r
    (∀ i,r i=min (a i) m) ∧ (∀ j,c j=min (b j) m) ∧ 0 ≤ m ∧
      ∀ A : I → ℝ,∀ B : J → ℝ,(∀ i j,loss (A i) (B j)=E i j) ↔
        (∀ i,min (A i) m=r i) ∧ (∀ j,min (B j) m=c j) ∧
          ((∀ i,A i ≤ m) ∨ ∀ j,B j ≤ m) := by
  classical
  intro E r c m
  have val (u v : ℝ) : loss u v=min u v := by
    dsimp [loss]; rcases le_total u v with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]; ring
  obtain ⟨i,_,ai⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty a
  obtain ⟨j,_,bj⟩ := exists_mem_eq_sup' (s := (univ : Finset J)) univ_nonempty b
  have LA k : a k ≤ a i := ai ▸ le_sup' a (mem_univ k)
  have LB k : b k ≤ b j := bj ▸ le_sup' b (mem_univ k)
  have row k : r k=min (a k) (b j) := by
    apply le_antisymm (sup'_le _ _ (fun t _ ↦ by
      dsimp [E]; rw [val]; exact min_le_min_left _ (LB t)))
    exact (val _ _ ▸ le_sup' (E k) (mem_univ j))
  have col k : c k=min (b k) (a i) := by
    apply le_antisymm (sup'_le _ _ (fun t _ ↦ by
      dsimp [E]; rw [val,min_comm]; exact min_le_min_left _ (LA t)))
    have h : E i k ≤ c k := le_sup' (fun t ↦ E t k) (mem_univ i)
    change loss (a i) (b k) ≤ c k at h; rw [val,min_comm] at h; exact h
  have top : m=min (a i) (b j) := by
    apply le_antisymm (sup'_le _ _ (fun t _ ↦ by rw [row]; exact min_le_min_right _ (LA t)))
    exact row i ▸ le_sup' r (mem_univ i)
  have R k : r k=min (a k) m := by rw [top,row,← min_assoc,min_eq_left (LA k)]
  have C k : c k=min (b k) m := by rw [top,col,min_comm (a i),← min_assoc,min_eq_left (LB k)]
  have pair i j : E i j=min (r i) (c j) := by
    dsimp [E]; rw [val,R,C]
    have lim : min (a i) (b j) ≤ m := by rw [top]; exact min_le_min (LA i) (LB j)
    calc _ = min (min (a i) (b j)) m := (min_eq_left lim).symm
         _ = _ := by grind
  refine ⟨R,C,top ▸ le_min (ha i) (hb j),?_⟩; intro A B; constructor
  · intro eq; have read i j : min (A i) (B j)=E i j := (val ..) ▸ eq i j
    obtain ⟨s,_,mx⟩ := exists_mem_eq_sup' univ_nonempty r
    obtain ⟨t,_,hit⟩ := exists_mem_eq_sup' univ_nonempty (E s)
    have high : m=E s t := mx.trans hit
    have cap i j : E i j ≤ m := (le_sup' (E i) (mem_univ j)).trans (le_sup' r (mem_univ i))
    have small : (∀ i,A i ≤ m) ∨ ∀ j,B j ≤ m := by
      by_contra! fail; obtain ⟨⟨i,hi⟩,j,hj⟩ := fail
      exact (lt_min hi hj).not_ge ((read i j).trans_le (cap i j))
    have am : m ≤ A s := high.trans_le ((read s t).symm.trans_le (min_le_left ..))
    have bm : m ≤ B t := high.trans_le ((read s t).symm.trans_le (min_le_right ..))
    refine ⟨?_,?_,small⟩
    · intro i; apply le_antisymm
      · exact (min_le_min_left (A i) bm).trans ((read i t).trans_le (le_sup' _ (mem_univ t)))
      · apply sup'_le; intro j _; rw [← read]
        exact le_min (min_le_left ..) ((read i j).trans_le (cap i j))
    · intro j; apply le_antisymm
      · rw [min_comm]; exact (min_le_min_right (B j) am).trans
          ((read s j).trans_le (le_sup' (fun i ↦ E i j) (mem_univ s)))
      · apply sup'_le; intro i _; rw [← read]
        exact le_min (min_le_right ..) ((read i j).trans_le (cap i j))
  · rintro ⟨R,C,S⟩ i j; rw [val,pair,← R,← C]; rcases S with S|S
    · have h := S i; grind
    · have h := S j; grind

end MathlibExt.Probability.PairMergeVariationCapFibers
