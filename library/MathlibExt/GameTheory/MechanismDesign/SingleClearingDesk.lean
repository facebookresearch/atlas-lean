/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Committing a book of claims to a single remittance desk -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SingleClearingDesk
open Finset

/-- **Bill for routing client claims.** Measure each client's claim $w_i$ by its
cost at its cheaper desk. Its two desks add relative charges $l_i,r_i$, one zero.
Send fraction $p_i$ through the left desk and the rest right. A uniform $p_i=p$
also gives the expected bill of choosing just one desk for the entire book by an
independent coin with left probability $p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The desk tariffs and claim normalization are specified here. -/
def bill {I : Type*} [Fintype I] (w l r p : I → ℝ) :=
  ∑ i, w i * (1 + p i * l i + (1 - p i) * r i)

/-- **A common routing decision has the same worst premium before and after seeing claims.**
For a finite clientele let $u,v>0$ be the attained largest relative markups on
the two desks. Claims are nonnegative and normalized to total one in cheaper-desk
units. Dedicated routing costs one. The unique advance lottery guaranteeing a bill
of at most $1+uv/(u+v)$ uses left probability $v/(u+v)$. Even after observation the
least expensive single desk can cost exactly this much: a mixture of the two most
exposed clients forces it. For any book, equality after observation holds precisely
when *both* pure desk bills equal that ceiling. A randomized rule need not be used
after observation. Splits in dedicated routing may be chosen client by client.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the randomized
choice convention. The commitment comparison and extremal books are derived here. -/
theorem routing {I : Type*} [Fintype I] (l r : I → ℝ) (i j : I) (u v : ℝ)
    (up : 0 < u) (vp : 0 < v) (left : ∀ k, l k ∈ Set.Icc 0 u)
    (right : ∀ k, r k ∈ Set.Icc 0 v) (cheap : ∀ k, l k = 0 ∨ r k = 0)
    (li : l i = u) (rj : r j = v) :
    let W := fun w : I → ℝ => (∀ k, 0≤w k) ∧ (∑ k, w k)=1
    let C := fun (w : I → ℝ) p => bill w l r (fun _ => p)
    let P := v / (u + v); let M := 1 + P * u
    (∀ w, W w → IsLeast {b | ∃ p : I → ℝ, (∀ k, p k ∈ Set.Icc 0 1) ∧ bill w l r p=b} 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, (∀ w, W w → C w p≤M) ↔ p=P) ∧
      IsGreatest {z | ∃ w, W w ∧ min (C w 1) (C w 0)=z} M ∧
      ∀ w, W w → (min (C w 1) (C w 0)=M ↔ C w 1=M ∧ C w 0=M) := by
  classical
  intro W C P M; have den := add_pos up vp
  have pos : 0<P := div_pos vp den; have one : P<1 := (div_lt_one den).2 (by linarith)
  have balance : P * u=(1 - P) * v := by
    have e : P * (u + v)=v := div_mul_cancel₀ _ den.ne'; linarith only [e]
  let δ := fun (k z : I) => if z=k then (1 : ℝ) else 0
  have legal k : W (δ k) := by exact ⟨fun z => by dsimp [δ]; split_ifs <;> norm_num, by simp [δ]⟩
  have pure k p : C (δ k) p=1 + p * l k + (1 - p) * r k := by simp [C, bill, δ, ite_mul]
  have ri : r i=0 := (cheap i).resolve_left (li ▸ up.ne')
  have lj : l j=0 := (cheap j).resolve_right (rj ▸ vp.ne')
  have upper w (wh : W w) : C w P≤M := by
    have per k : 1 + P * l k + (1 - P) * r k≤M := by
      rcases cheap k with a|b
      · dsimp [M]; rw [a, balance]
        nlinarith only [mul_le_mul_of_nonneg_left (right k).2 (sub_nonneg.mpr one.le)]
      · dsimp [M]; rw [b]; nlinarith only [mul_le_mul_of_nonneg_left (left k).2 pos.le]
    have sum := sum_le_sum (s := (univ : Finset I))
      (fun k _ => mul_le_mul_of_nonneg_left (per k) (wh.1 k))
    rw [← sum_mul, wh.2, one_mul] at sum; exact sum
  have affine w p : C w p=p * C w 1 + (1 - p) * C w 0 := by
    dsimp [C, bill]; rw [mul_sum, mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
  have worst w (wh : W w) : min (C w 1) (C w 0)≤M := by
    have bound := upper w wh; rw [affine] at bound
    rcases le_total (C w 1) (C w 0) with l|r
    · rw [min_eq_left l]
      nlinarith only [bound, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr one.le)]
    · rw [min_eq_right r]; nlinarith only [bound, mul_le_mul_of_nonneg_left r pos.le]
  refine ⟨?_, ?_,⟨?_, fun _ ⟨w, h, e⟩ => e ▸ worst w h⟩, ?_⟩
  · intro w wh; refine ⟨⟨fun k => if l k=0 then 1 else 0, ?_, ?_⟩, ?_⟩
    · intro k; by_cases hl : l k=0 <;> simp [hl]
    · rw [← wh.2]; dsimp [bill]; apply sum_congr rfl; intro k _
      by_cases hl : l k=0
      · simp [hl, wh.2]
      · simp [hl, (cheap k).resolve_left hl]
    · rintro z ⟨p, hp, rfl⟩; rw [← wh.2]; apply sum_le_sum; intro k _
      have fee := add_nonneg (mul_nonneg (hp k).1 (left k).1)
        (mul_nonneg (sub_nonneg.mpr (hp k).2) (right k).1)
      nlinarith only [mul_nonneg (wh.1 k) fee]
  · intro p _; constructor
    · intro all; have a := all _ (legal i); have b := all _ (legal j)
      rw [pure, li, ri] at a; rw [pure, lj, rj] at b; dsimp [M] at a b; rw [balance] at b
      apply le_antisymm
      · by_contra! h; nlinarith only [a, mul_lt_mul_of_pos_right h up]
      · by_contra! h; nlinarith only [b, mul_lt_mul_of_pos_right h vp]
    · rintro rfl; exact upper
  · let z := fun k => P * δ i k + (1 - P) * δ j k
    have total : W z := by
      refine ⟨fun k => add_nonneg (mul_nonneg pos.le ((legal i).1 k))
        (mul_nonneg (sub_nonneg.mpr one.le) ((legal j).1 k)), ?_⟩
      dsimp [z]; rw [sum_add_distrib,← mul_sum,← mul_sum, (legal i).2, (legal j).2]; ring
    have comb p : C z p=P * C (δ i) p + (1 - P) * C (δ j) p := by
      dsimp [C, bill, z]; rw [mul_sum, mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    have hi : C z 1=M := by rw [comb, pure, pure, li, ri, lj, rj]; dsimp [M]; ring
    have lo : C z 0=M := by
      rw [comb, pure, pure, li, ri, lj, rj]; dsimp [M]; nlinarith only [balance]
    exact ⟨z, total, by rw [hi, lo, min_self]⟩
  · intro w wh; constructor
    · intro hit; have a := min_le_left (C w 1) (C w 0); have b := min_le_right (C w 1) (C w 0)
      rw [hit] at a b; have cap := upper w wh; rw [affine] at cap
      constructor
      · apply le_antisymm _ a; by_contra! h
        nlinarith only [cap, mul_lt_mul_of_pos_left h pos,
          mul_le_mul_of_nonneg_left b (sub_nonneg.mpr one.le)]
      · apply le_antisymm _ b; by_contra! h
        nlinarith only [cap, mul_le_mul_of_nonneg_left a pos.le,
          mul_lt_mul_of_pos_left h (sub_pos.mpr one)]
    · rintro ⟨a, b⟩; rw [a, b, min_self]

end MathlibExt.GameTheory.SingleClearingDesk
