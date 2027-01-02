/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Bringing complementary royalty caps down to an output target -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LicenseCapBuydown
open Finset

/-- **Reduction in the effective component price at the target output.** Each license
is essential. At the target, the uncapped component price is $Q>0$. Its original
cap is $Q+h$ with slack $h≥0$. After a face cut of $x$ the applied price is the
smaller of $Q$ and $Q+h-x$. Deduct this from $Q$; a legal cut costs its full face
amount even when the price was originally below the cap. The quantity response
test in terms of total effective price is taken as input, not re-derived here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The target-price response and the face-cut cost are specified here. -/
def saved (Q h x : ℝ) := Q - min Q (Q + h - x)

/-- **Reaching a royalty reduction target requires crossing the cheapest slack gaps.**
Suppose $n$ essential components have the same positive uncapped target price $Q$,
with nonnegative cap slacks listed in nondecreasing order. Require total effective
price cuts of at least $D$, where $kQ<D≤(k+1)Q$ and $k<n$. Each individual face cut
must lie between zero and the entire original cap. The smallest total face reduction
is $D$ plus the first $k+1$ cap slacks. An attaining intervention eliminates the first
$k$ caps, cuts the next cap enough to meet the residual target, and leaves the rest
unchanged. For every feasible policy its bill above this minimum is exactly the
excess effective cut plus excess slack crossed at sites with positive savings plus
any spending on sites yielding no savings. All three terms are nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns alternatives.
The amount and sources of excess intervention cost are obtained here. -/
theorem cuts (n k : ℕ) (h : ℕ → ℝ) (Q D : ℝ) (price : 0 < Q) (room : k < n)
    (slack : ∀ i < n, 0 ≤ h i) (ord : MonotoneOn h (Set.Iio n))
    (demand : k * Q < D ∧ D ≤ (k + 1) * Q) :
    let R := range n; let sum := fun f : ℕ → ℝ => ∑ i ∈ R, f i
    let B := (∑ i ∈ range (k + 1), h i); let val := fun x i => saved Q (h i) (x i)
    let F := fun x => R.filter (fun i => 0<val x i)
    let ok := fun x => (∀ i<n, x i ∈ Set.Icc 0 (Q + h i)) ∧ D≤sum (val x)
    let w := fun i : ℕ => if i<k then h i + Q else if i=k then h i + (D - k * Q) else 0
    ok w ∧ sum w=D + B ∧ IsLeast {z : ℝ | ∃ x, ok x ∧ sum x=z} (D + B) ∧
      ∀ x, ok x → let A := ∑ i ∈ F x, h i; let U := ∑ i ∈ R \ F x, x i
        B≤A ∧ 0≤U ∧ sum x - (D + B)=(sum (val x) - D) + (A - B) + U := by
  classical
  intro R sum B val F ok w
  have form t z : saved Q t z=max 0 (z - t) := by
    dsimp [saved]; simp only [max_def, min_def]; split_ifs <;> linarith
  have rem : 0<D - k * Q ∧ D - k * Q≤Q := ⟨sub_pos.mpr demand.1, by nlinarith only [demand.2]⟩
  let t := fun i : ℕ => if i<k then Q else if i=k then D - k * Q else 0
  have v i (hi : i<n) : val w i=t i := by
    dsimp [val, w, t]; rw [form]; simp only [max_def]; split_ifs <;> linarith [slack i hi, rem.1]
  have legal i (hi : i<n) : w i ∈ Set.Icc 0 (Q + h i) := by
    dsimp [w]; split_ifs <;> constructor <;> linarith [slack i hi, rem.1, rem.2]
  have split (f : ℕ → ℝ) (tail : ∀ i, k + 1 ≤ i → f i=0) : sum f=(∑ i ∈ range k, f i) + f k := by
    change (∑ i ∈ range n, f i)=_; rw [show n=(k + 1) + (n - (k + 1)) by omega, sum_range_add];
    have z : (∑ i ∈ range (n - (k + 1)), f (k + 1 + i))=0 :=
      sum_eq_zero fun i _ => tail _ (by omega)
    rw [z, add_zero, sum_range_succ]
  have reached : sum (val w)=D := by
    have e : sum (val w)=sum t := sum_congr rfl (fun i hi => v i (mem_range.mp hi))
    rw [e, split t (by intro i hi; simp [t, show ¬i<k by omega, show i≠k by omega])]
    have p : (∑ i ∈ range k, t i)=(∑ _i ∈ range k, Q) :=
      sum_congr rfl (fun i hi => by simp [t, mem_range.mp hi])
    rw [p]; simp [t]
  have bill : sum w=D + B := by
    rw [split w (by intro i hi; simp [w, show ¬i<k by omega, show i≠k by omega])]
    dsimp [B]; rw [sum_range_succ]
    have e : (∑ i ∈ range k, w i)=∑ i ∈ range k, (h i + Q) :=
      sum_congr rfl (fun i hi => by simp [w, mem_range.mp hi])
    rw [e, sum_add_distrib]; simp [w]; ring
  have cheapest (S : Finset ℕ) : S ⊆ R → (∑ i ∈ range S.card, h i)≤∑ i ∈ S, h i := by
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S high ih =>
      intro sub; have ne : a ∉ S := fun e => (high a e).false
      have n := mem_range.mp (sub (mem_insert_self ..))
      have le := card_le_card (show S ⊆ range a from fun i hi => mem_range.mpr (high i hi))
      rw [card_range] at le; rw [card_insert_of_notMem ne, sum_insert ne, sum_range_succ]
      linarith only [ord (le.trans_lt n) n le, ih ((subset_insert ..).trans sub)]
  have account x (hx : ok x) : let A := ∑ i ∈ F x, h i; let U := ∑ i ∈ R \ F x, x i
      B≤A ∧ 0≤U ∧ sum x - (D + B)=(sum (val x) - D) + (A - B) + U := by
    intro A U; have sub : F x ⊆ R := filter_subset ..
    have exactVal : ∑ i ∈ F x, val x i=sum (val x) := by
      apply sum_subset_zero_on_sdiff sub <;> intros
      · rename_i i hi; have ne := (mem_sdiff.mp hi).2; have m := (mem_sdiff.mp hi).1
        have short : ¬0<val x i := fun pos => ne (mem_filter.mpr ⟨m, pos⟩)
        exact le_antisymm (le_of_not_gt short) (by dsimp [val]; rw [form]; exact le_max_left ..)
      · rfl
    have bound : sum (val x)≤(F x).card * Q := by
      rw [← exactVal]; calc _ ≤ ∑ _i ∈ F x, Q := by
                             apply sum_le_sum; intro i hi
                             dsimp [val]; rw [form]; apply max_le price.le
                             linarith only [(hx.1 i (mem_range.mp (sub hi))).2]
                           _ = _ := by simp
    have size : k + 1≤(F x).card := by
      by_contra no; have z : ((F x).card : ℝ)≤k := by exact_mod_cast (show (F x).card≤k by omega)
      linarith only [bound, hx.2, demand.1, mul_le_mul_of_nonneg_right z price.le]
    have lim := card_le_card sub; change _≤(range n).card at lim; rw [card_range] at lim
    have part : B≤(∑ i ∈ range (F x).card, h i) := sum_le_sum_of_subset_of_nonneg (range_mono size)
      (fun i hi _ => slack i ((mem_range.mp hi).trans_le lim))
    have z := sum_sdiff sub (f := x)
    have id : (∑ i ∈ F x, x i)=∑ i ∈ F x, (val x i + h i) := by
      apply sum_congr rfl; intro i hi; have pos := (mem_filter.mp hi).2
      dsimp [val] at pos ⊢; rw [form] at pos ⊢
      rw [max_def] at pos ⊢; split_ifs at pos ⊢ <;> linarith
    rw [id, sum_add_distrib, exactVal] at z
    have nn : 0≤U := sum_nonneg (fun i hi => (hx.1 i (mem_range.mp (mem_sdiff.mp hi).1)).1)
    exact ⟨part.trans (cheapest _ sub), nn, by dsimp [A, U, sum] at *; linarith only [z]⟩
  refine ⟨⟨legal, reached.ge⟩, bill,⟨⟨w,⟨legal, reached.ge⟩, bill⟩, ?_⟩, account⟩
  rintro z ⟨x, h, rfl⟩; obtain ⟨l, u, eq⟩ := account x h; linarith only [l, u, eq, h.2]

end MathlibExt.GameTheory.LicenseCapBuydown
