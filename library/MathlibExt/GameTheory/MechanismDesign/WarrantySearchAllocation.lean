/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Committing inspection counts when a claim can be filed at either desk -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WarrantySearchAllocation
open Finset

/-- **Worst probability of missing a filed claim by the agreed deadline.** The
claim is at one of two sites. A read at its actual site misses independently with
probability $u$ on the left or $v$ on the right. A policy draws a number of left
reads before starting; a book of possible left counts $r_i≤N$ has probabilities
$w_i$. The remaining reads go right. After discovery no further reads are needed;
without discovery the only feedback so far is failure. The filing site is not
revealed when the plan is drawn.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the expected payoff of a
lottery over pure strategies (the weighted sums in `miss`). The independent per-read misses,
the two repositories and the deadline guarantee are part of the model specified here. -/
def miss {I : Type*} [Fintype I] (u v : ℝ) (N : ℕ) (r : I → ℕ) (w : I → ℝ) :=
  max (∑ i, w i * u ^ (r i)) (∑ i, w i * v ^ (N - r i))

/-- **Only counts beside the crossing are needed, and more dispersed lotteries cost more.**
Assume both per-read miss rates are strictly between zero and one. Take total
budget $k+1+j$; left counts $k,k+1$ straddle the crossing of the two miss risks,
including equality. The displayed probability on $k$ equalizes the risks. No
finite lottery of feasible counts has smaller worst risk, and positive mass at any
other count makes it strictly worse. This treats policies with repeated menu entries
as well. For two reads with miss rates one half and one quarter, the lotteries with masses
$(1-t)^2$, $2t(1-t)$ and $t^2$ on $0$, $1$ and $2$ left reads, for $t\in[0,1]$, have least
worst risk `miss` equal to $49/100$, while the lottery with mass $3/4$ on one left read and
$1/4$ on two has `miss` equal to $7/16$. Read as a plan, the first family is the left count
of an independent per-read site coin that goes left with probability $t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, supplies the draw
convention. The deadline optimum and the comparison of inspection lotteries are derived here. -/
theorem warranty (u v : ℝ) (hu : u ∈ Set.Ioo 0 1) (hv : v ∈ Set.Ioo 0 1) (k j : ℕ)
    (low : v ^ (j + 1) ≤ u ^ k) (high : u ^ (k + 1) ≤ v ^ j) :
    let N := k + 1 + j; let X := fun i : ℕ => u ^ i; let Y := fun i : ℕ => v ^ (N - i)
    let d := X k - X (k + 1); let e := Y (k + 1) - Y k
    let p := (Y (k + 1) - X (k + 1)) / (d + e); let V := p * X k + (1 - p) * X (k + 1)
    p ∈ Set.Icc 0 1 ∧ p * Y k + (1 - p) * Y (k + 1)=V ∧
      (∀ {I : Type*} [Fintype I],∀ (r : I → ℕ) (w : I → ℝ), (∀ i, r i≤N) →
        (∀ i, 0≤w i) → (∑ i, w i)=1 → V≤miss u v N r w ∧
          (miss u v N r w=V → ∀ i, 0 < w i → r i=k ∨ r i=k + 1)) ∧
      let both := fun t : ℝ => miss (I := Fin 3) (1 / 2) (1 / 4) 2 (fun i => (i : ℕ))
        ![(1 - t) ^ 2, 2 * t * (1 - t), t ^ 2]
      IsLeast {z | ∃ t ∈ Set.Icc (0 : ℝ) 1, both t=z} (49 / 100) ∧
        miss (I := Bool) (1 / 2) (1 / 4) 2 (fun b => if b then 1 else 2)
          (fun b => if b then 3 / 4 else 1 / 4)=7 / 16 ∧ (7 / 16 : ℝ)<49 / 100 := by
  intro N X Y d e p V
  have anti (z : ℝ) (h : z ∈ Set.Ioo 0 1) : StrictAnti (fun i : ℕ => z ^ i) := by
    apply strictAnti_nat_of_succ_lt; intro i; rw [pow_succ]
    nlinarith only [mul_pos (pow_pos h.1 i) (sub_pos.mpr h.2)]
  have ou := anti u hu; have ov := anti v hv
  have y0 : Y k=v ^ (j + 1) := by dsimp [Y, N]; congr 1; omega
  have y1 : Y (k + 1)=v ^ j := by dsimp [Y, N]; congr 1; omega
  have dp : 0<d := sub_pos.mpr (ou (Nat.lt_succ_self k))
  have ep : 0<e := by dsimp [e]; rw [y0, y1]; exact sub_pos.mpr (ov (Nat.lt_succ_self j))
  have den := add_pos dp ep
  have pp : p ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg (by rw [y1]; exact sub_nonneg.mpr high) den.le, (div_le_one den).2 ?_⟩
    dsimp [d, e]; rw [y0, y1]; linarith only [low]
  have pd : p * (d + e)=Y (k + 1) - X (k + 1) := div_mul_cancel₀ _ den.ne'
  have balance : p * Y k + (1 - p) * Y (k + 1)=V := by
    dsimp [d, e] at pd; dsimp [V]; nlinarith only [pd]
  let F := fun t => e * X t + d * Y t
  have same : F (k + 1)=F k := by dsimp [F, d, e]; ring
  have E : e=v ^ j * (1 - v) := by dsimp [e]; rw [y1, y0, pow_succ]; ring
  have D : d=u ^ k * (1 - u) := by dsimp [d, X]; rw [pow_succ]; ring
  have slope i (room : i < N) : F (i + 1) - F i=
      d * (1 - v) * v ^ (N - (i + 1)) - e * (1 - u) * u ^ i := by
    dsimp [F, X, Y]; rw [show N - i=(N - (i + 1)) + 1 by omega, pow_succ v, pow_succ u]; ring
  have equality : d * (1 - v) * v ^ j=e * (1 - u) * u ^ k := by rw [E, D]; ring
  have Epos := mul_pos ep (sub_pos.mpr hu.2); have Dpos := mul_pos dp (sub_pos.mpr hv.2)
  have desc i (lo : i < k) : F (i + 1)<F i := by
    have t := slope i (by dsimp [N]; omega)
    have r := mul_lt_mul_of_pos_left (ov (show j<N - (i + 1) by dsimp [N]; omega)) Dpos
    have l := mul_lt_mul_of_pos_left (ou lo) Epos; linarith only [t, r, l, equality]
  have asc i (lo : k < i) (hi : i < N) : F i<F (i + 1) := by
    have t := slope i hi
    have r := mul_lt_mul_of_pos_left (ov (show N - (i + 1)<j by dsimp [N] at *; omega)) Dpos
    have l := mul_lt_mul_of_pos_left (ou lo) Epos; linarith only [t, r, l, equality]
  have chain (g : ℕ → ℝ) (a b : ℕ) (ab : a≤b) : (∀ i, a ≤ i → i < b → g i≤g (i + 1)) → g a≤g b := by
    induction b, ab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b ab ih =>
      intro h; exact (ih (fun i ai ib => h i ai (by omega))).trans (h b ab (by omega))
  have certificate i (cap : i ≤ N) : F k≤F i ∧ (F i=F k → i=k ∨ i=k + 1) := by
    rcases lt_trichotomy i k with lo|eq|hi
    · have c := chain (fun j => -F j) (i + 1) k lo (fun j _ jk => by linarith only [desc j jk])
      have strict : F k<F i := by linarith only [c, desc i lo]
      exact ⟨strict.le, fun e => False.elim (strict.ne' e)⟩
    · rw [eq]; simp
    · by_cases eq : i=k + 1
      · rw [eq, same]; simp
      · have c := chain F (k + 2) i (by omega) (fun j kj ji => (asc j (by omega) (by omega)).le)
        have strict := (asc (k + 1) (by omega) (by omega)).trans_le c; rw [same] at strict
        exact ⟨strict.le, fun e => False.elim (strict.ne' e)⟩
  have ref : F k=(d + e) * V := by
    calc
      _ = p * F k + (1 - p) * F (k + 1) := by rw [same]; ring
      _ = d * (p * Y k + (1 - p) * Y (k + 1)) + e * (p * X k + (1 - p) * X (k + 1)) := by
        dsimp [F]; ring
      _ = (d + e) * V := by rw [balance]; change d * V + e * V=_; ring
  refine ⟨pp, balance, ?_, ?_⟩
  · intro I _ r w cap nn one; classical
    let M := miss u v N r w
    have a : (∑ i, w i * X (r i))≤M := le_max_left ..
    have b : (∑ i, w i * Y (r i))≤M := le_max_right ..
    have limit : (∑ i, w i * F (r i))≤(d + e) * M := by
      have expand i : w i * F (r i)=e * (w i * X (r i)) + d * (w i * Y (r i)) := by
        dsimp [F]; ring
      simp_rw [expand]; rw [sum_add_distrib,← mul_sum,← mul_sum]
      nlinarith only [mul_le_mul_of_nonneg_left a ep.le, mul_le_mul_of_nonneg_left b dp.le]
    have lower := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
      mul_le_mul_of_nonneg_left (certificate (r i) (cap i)).1 (nn i))
    rw [← sum_mul, one, one_mul, ref] at lower
    refine ⟨(le_of_mul_le_mul_left ((lower.trans limit)) den), ?_⟩
    intro hit i wi; change M=V at hit; rw [hit] at limit
    have nn' j : 0≤w j * (F (r j) - F k) :=
      mul_nonneg (nn j) (sub_nonneg.mpr (certificate _ (cap j)).1)
    have q := single_le_sum (fun j (_ : j ∈ (univ : Finset I)) => nn' j) (mem_univ i)
    simp only [mul_sub, sum_sub_distrib,← sum_mul, one, one_mul] at q
    have exactF : F (r i)=F k := by
      by_contra ne; have gt := lt_of_le_of_ne (certificate _ (cap i)).1 (Ne.symm ne)
      nlinarith only [q, ref, limit, mul_pos wi (sub_pos.mpr gt)]
    exact (certificate _ (cap i)).2 exactF
  · intro both
    have key (t : ℝ) : both t = max ((1 - t / 2) ^ 2) (((1 + 3 * t) / 4) ^ 2) := by
      simp only [both, miss, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      congr 1 <;> ring
    refine ⟨⟨⟨3 / 5, by norm_num, by rw [key]; norm_num⟩, ?_⟩,
      by norm_num [miss, Fintype.sum_bool], by norm_num⟩
    rintro _ ⟨t, ht, rfl⟩; rw [key]; rcases le_total t (3 / 5) with l|r
    · have small : 7 / 10≤1 - t / 2 := by linarith
      apply le_trans _ (le_max_left ..)
      nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ)≤7 / 10) small]
    · have small : 7 / 10≤(1 + 3 * t) / 4 := by linarith
      apply le_trans _ (le_max_right ..)
      nlinarith only [mul_self_le_mul_self (by norm_num : (0 : ℝ)≤7 / 10) small]

end MathlibExt.GameTheory.WarrantySearchAllocation
