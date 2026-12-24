/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # A two-token advantage in competing for two festival audiences -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.FestivalBudgetMix
open Finset

/-- **Audience value secured by the larger sponsor.** Both sponsors split $n$
flexible tokens between two festivals; the larger sponsor additionally starts with
one committed token at each venue. Count flexible tokens $i$ sent by the larger to
the first festival and $j$ sent by the smaller to the second. The larger must win
strictly at a venue to get its audience. The first audience is worth $r$ and the
second one unit, so the smaller seeks to minimize the larger's combined return.
For all natural numbers $i$ and $j$, `receipt n r i j` is $r$ if $n\le i+j$, plus $1$ if
$i+j\le n$. For $i,j\le n$ these are the conditions under which the larger sponsor's $1+i$
tokens beat the smaller sponsor's $n-j$ at the first festival, and its $1+(n-i)$ tokens beat
$j$ at the second.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
mixed actions. The sponsorship token contest and tie rule are defined here. -/
def receipt (n : ℕ) (r : ℝ) (i j : ℕ) :=
  (if n ≤ i + j then r else 0) + (if i + j ≤ n then 1 else 0)

/-- **The extra tokens yield a guaranteed premium of $(r-1)/(r^{n+1}-1)$.** Let $n$ be a
natural number and $r>1$. Put $S=\sum_{i=0}^n r^i$, $P_i=r^i/S$ and $V=r+1/S$. Call
$w:\mathbb N\to\mathbb R$ a distribution if $w_i\ge0$ for $i\le n$ and
$\sum_{i=0}^n w_i=1$; against a count $j$ of the smaller sponsor, the larger sponsor's
distribution $w$ earns $\sum_{i=0}^n w_i\,\mathrm{receipt}(n,r,i,j)$. Then $P$ is a
distribution and earns exactly $V$ against every $j\le n$. For every distribution $w$,
earning at least $V$ against every $j\le n$ holds if and only if $w_i=P_i$ for all $i\le n$,
and earning at most $V$ against every $j\le n$ holds if and only if $w_i=P_i$ for all
$i\le n$. Moreover $V-r=(r-1)/(r^{n+1}-1)$, and for every $j\le n$ there is $i\le n$ with
$\mathrm{receipt}(n,r,i,j)=r+1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares alternative
choices. The geometric mixture and its premium are derived here. -/
theorem festivals (n : ℕ) (r : ℝ) (rich : 1 < r) :
    let M := range (n + 1); let S := ∑ i ∈ M, r ^ i; let P := fun i => r ^ i / S; let V := r + 1 / S
    let law := fun w : ℕ → ℝ => (∀ i≤n, 0≤w i) ∧ (∑ i ∈ M, w i)=1
    let play := fun (w : ℕ → ℝ) j => ∑ i ∈ M, w i * receipt n r i j
    law P ∧ (∀ j≤n, play P j=V) ∧ (∀ w, law w →
      ((∀ j≤n, V≤play w j) ↔ ∀ i≤n, w i=P i) ∧
      ((∀ j≤n, play w j≤V) ↔ ∀ i≤n, w i=P i)) ∧
      V - r=(r - 1) / (r ^ (n + 1) - 1) ∧ ∀ j≤n,∃ i≤n, receipt n r i j=r + 1 := by
  intro M S P V law play
  have rp : 0<r := lt_trans zero_lt_one rich
  have mem i : i ∈ M ↔ i≤n := by simp [M]
  have d0 : 0 ∈ M := (mem 0).2 (by omega)
  have sp : 0<S := lt_of_lt_of_le (pow_pos rp 0) (single_le_sum (fun i _ => pow_nonneg rp.le i) d0)
  have pp i : 0<P i := div_pos (pow_pos rp i) sp
  have mass : law P := ⟨fun i _ => (pp i).le, by
    dsimp only [P]; rw [← sum_div]; exact div_self sp.ne'⟩
  have sym i j : receipt n r i j=receipt n r j i := by simp only [receipt, Nat.add_comm i j]
  have step w j (hj : j<n) : play w (j + 1) - play w j=r * w (n - (j + 1)) - w (n - j) := by
    have change i : w i * receipt n r i (j + 1) - w i * receipt n r i j=
        (if i=n - (j + 1) then r * w i else 0) - (if i=n - j then w i else 0) := by
      dsimp [receipt]; split_ifs <;> first | omega | ring
    dsimp only [play]; rw [← sum_sub_distrib]; simp_rw [change]; rw [sum_sub_distrib]
    simp [mem, show n - (j + 1)≤n by omega, show n - j≤n by omega]
  have flat j (hj : j≤n) : play P j=play P 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := step P j (by omega)
      rw [show n - j=n - (j + 1) + 1 by omega] at h; dsimp only [P] at h; rw [pow_succ] at h
      have rearr : r * (r ^ (n - (j + 1)) / S)=r ^ (n - (j + 1)) * r / S := by ring
      rw [rearr, sub_self] at h; linarith only [h, ih (by omega)]
  have top : play P n=V := by
    have each i (hi : i ∈ M) : P i * receipt n r i n=P i * r + (if i=0 then P i else 0) := by
      dsimp [receipt]; split_ifs <;> first | omega | ring
    dsimp only [play]; rw [sum_congr rfl each, sum_add_distrib,← sum_mul, mass.2]; simp [d0, V, P]
  have value j (hj : j≤n) : play P j=V := (flat j hj).trans ((flat n le_rfl).symm.trans top)
  have unique w (lw : law w) (all : ∀ j≤n, play w j=V) i (hi : i≤n) : w i=P i := by
    have form k (hk : k≤n) : w k=w 0 * r ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have v := step w (n - (k + 1)) (by omega)
        rw [all _ (by omega), all _ (by omega), show n - (n - (k + 1) + 1)=k by omega,
          show n - (n - (k + 1))=k + 1 by omega] at v
        rw [ih (by omega)] at v; rw [pow_succ]; nlinarith only [v]
    have e := sum_congr rfl (fun k (hk : k ∈ M) => form k ((mem k).1 hk))
    rw [lw.2,← mul_sum] at e; have x0 : w 0=1 / S := (eq_div_iff sp.ne').2 e.symm
    rw [form _ hi, x0]; dsimp [P]; ring
  have avg w (lw : law w) : (∑ j ∈ M, P j * play w j)=V := by
    have part i j : P j * (w i * receipt n r i j)=w i * (P j * receipt n r j i) := by
      rw [sym i j]; ring
    dsimp only [play]; simp_rw [mul_sum, part]; rw [sum_comm]
    simp_rw [← mul_sum]; change (∑ i ∈ M, w i * play P i)=V
    rw [sum_congr rfl (fun i (hi : i ∈ M) => by rw [value i ((mem i).1 hi)]),
      ← sum_mul, lw.2, one_mul]
  refine ⟨mass, value, ?_, ?_, ?_⟩
  · intro w lw
    have equalize (same : ∀ i≤n, w i=P i) j (hj : j≤n) : play w j=V := by
      rw [← value j hj]; exact sum_congr rfl fun i hi => by rw [same i ((mem _).1 hi)]
    have allEq (side : (∀ j≤n, V≤play w j) ∨ (∀ j≤n, play w j≤V)) j (hj : j≤n) : play w j=V := by
      have id := avg w lw; have z : (∑ i ∈ M, P i * V)=V := by rw [← sum_mul, mass.2, one_mul]
      by_contra ne; rcases side with l|u
      · have v := sum_lt_sum (s := M) (fun i hi =>
          mul_le_mul_of_nonneg_left (l i ((mem i).1 hi)) (pp i).le)
            ⟨j, (mem j).2 hj, mul_lt_mul_of_pos_left (lt_of_le_of_ne (l j hj) (Ne.symm ne)) (pp j)⟩
        linarith only [v, z, id]
      · have v := sum_lt_sum (s := M) (fun i hi =>
          mul_le_mul_of_nonneg_left (u i ((mem i).1 hi)) (pp i).le)
            ⟨j, (mem j).2 hj, mul_lt_mul_of_pos_left (lt_of_le_of_ne (u j hj) ne) (pp j)⟩
        linarith only [v, z, id]
    exact ⟨⟨fun l => unique w lw (allEq (Or.inl l)), fun s j h => (equalize s j h).ge⟩,
      fun u => unique w lw (allEq (Or.inr u)), fun s j h => (equalize s j h).le⟩
  · have e : S * (r - 1)=r ^ (n + 1) - 1 := geom_sum_mul r (n + 1)
    have non := mul_pos sp (sub_pos.mpr rich); rw [e] at non
    apply (eq_div_iff non.ne').2; rw [← e]; dsimp [V]; field_simp; ring
  · intro j hj; refine ⟨n - j, by omega, ?_⟩; dsimp [receipt]; rw [Nat.sub_add_cancel hj]; simp

end MathlibExt.GameTheory.FestivalBudgetMix
