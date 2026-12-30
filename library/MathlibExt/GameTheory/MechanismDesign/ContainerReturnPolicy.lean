/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Feasible uniform deposits and refunds with voluntary purchase -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ContainerReturnPolicy
open Finset

/-- **Implementing a return roster at a balanced program budget.** Two finite nonempty
groups are to buy one container each; the first returns it and the second discards it.
Net consumption values before deposits are $v,u$ and private return costs are $c,h$.
Returning earns refund $r$; buying costs deposit $p$. Customers buy on indifference
with abstention and return on indifference with discarding. Program operating cost $K$
is covered exactly by deposits net of refunds. No outside financing is available.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, considers funding a public
project. The deposit, refund and purchase constraints are defined here. -/
def Supports {I J : Type*} [Fintype I] [Fintype J] (v c : I → ℝ) (u h : J → ℝ)
    (K p r : ℝ) := 0 ≤ r ∧ 0 ≤ p ∧
      (∀ i, v i - p + r - c i ≥ max 0 (v i - p)) ∧
      (∀ j, 0 ≤ u j - p ∧ u j - p + r - h j < u j - p) ∧
      ((Fintype.card I : ℝ) + Fintype.card J) * p=(Fintype.card I : ℝ) * r + K

/-- **Complete refund interval and attainable boundary deposits.** Assume nonnegative
net operating cost $K$. Let $s$ be the target fraction returning and $k$ the per-customer
cost. Financing forces $p=k+sr$. Refunds must cover each returner's cost $c_i$ and be
at least $(k+c_i-v_i)/(1-s)$ for that buyer to participate. Let $L$ be the maximum of
these lower bounds and zero. Write $U=\min_j(u_j-k)/s$ and $H=\min_j h_j$ over intended
discarders. Exactly the refunds $L≤r≤U$ with $r<H$ work. Feasibility is equivalent to
$L≤U$ and $L<H$; the least deposit is $k+sL$. The closed upper bound $k+sU$ is attainable
exactly when $L≤U<H$. In particular a discarder's return-cost tie is never admissible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, discusses project costs.
The deposit-refund feasibility interval and its endpoints are proved here. -/
theorem policies {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (v c : I → ℝ) (u h : J → ℝ) (K : ℝ) (cost : 0 ≤ K) :
    let n := (Fintype.card I : ℝ) + Fintype.card J; let s := Fintype.card I / n; let k := K / n
    let L := max 0 (univ.sup' univ_nonempty (fun i => max (c i) ((k + c i - v i) / (1 - s))))
    let U := univ.inf' univ_nonempty (fun j => (u j - k) / s); let H := univ.inf' univ_nonempty h
    (∀ p r, Supports v c u h K p r ↔ p=k + s * r ∧ L ≤ r ∧ r ≤ U ∧ r < H) ∧
      ((∃ p r, Supports v c u h K p r) ↔ L ≤ U ∧ L < H) ∧
      (L ≤ U → L < H → IsLeast {p | ∃ r, Supports v c u h K p r} (k + s * L)) ∧
      ((∃ r, Supports v c u h K (k + s * U) r) ↔ L ≤ U ∧ U < H) := by
  classical
  intro n s k L U H
  have i0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have j0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  have npos : 0 < n := add_pos i0 j0
  have sp : 0 < s := div_pos i0 npos
  have gap : 0 < 1 - s := sub_pos.mpr ((div_lt_one npos).2 (by dsimp [n]; linarith))
  have kp : 0 ≤ k := div_nonneg cost npos.le
  have eq p r : Supports v c u h K p r ↔ p=k + s * r ∧ L ≤ r ∧ r ≤ U ∧ r < H := by
    have A :
        ((Fintype.card I : ℝ) + Fintype.card J) * p=(Fintype.card I : ℝ) * r + K ↔ p=k + s * r := by
      change n * p=_ ↔ _; dsimp [k, s]; field_simp [npos.ne']; constructor <;> intro z <;> linarith
    dsimp only [Supports]; rw [A]; dsimp [L, U, H]
    rw [max_le_iff, sup'_le_iff, le_inf'_iff, lt_inf'_iff]
    constructor
    · rintro ⟨rn, _, target, no, rfl⟩; refine ⟨rfl,⟨rn, ?_⟩, ?_, ?_⟩
      · intro i _; obtain ⟨zero, better⟩ := max_le_iff.mp (target i)
        exact max_le (by linarith) ((div_le_iff₀ gap).2 (by linarith only [zero]))
      · intro j _; exact (le_div_iff₀ sp).2 (by linarith [(no j).1])
      · intro j _; linarith [(no j).2]
    · rintro ⟨rfl,⟨rn, lo⟩, up, strict⟩
      refine ⟨rn, add_nonneg kp (mul_nonneg sp.le rn), ?_, ?_, rfl⟩
      · intro i; obtain ⟨eff, val⟩ := max_le_iff.mp (lo i (mem_univ i))
        have z := (div_le_iff₀ gap).1 val; apply max_le <;> linarith
      · intro j; have z := (le_div_iff₀ sp).1 (up j (mem_univ j)); have y := strict j (mem_univ j)
        constructor <;> linarith
  refine ⟨eq, ?_, ?_, ?_⟩ <;> simp_rw [eq]
  · constructor
    · rintro ⟨_, r, _, l, u, e⟩; exact ⟨l.trans u, l.trans_lt e⟩
    · rintro ⟨u, e⟩; exact ⟨_, L, rfl, le_rfl, u, e⟩
  · intro u e; refine ⟨⟨L, rfl, le_rfl, u, e⟩, ?_⟩
    rintro _ ⟨r, rfl, l, _, _⟩; linarith [mul_le_mul_of_nonneg_left l sp.le]
  · constructor
    · rintro ⟨r, e, l, _, strict⟩
      have same : s * U=s * r := by linarith
      have z := mul_left_cancel₀ sp.ne' same
      exact z ▸ And.intro l strict
    · rintro ⟨l, e⟩; exact ⟨U, rfl, l, le_rfl, e⟩

end MathlibExt.GameTheory.ContainerReturnPolicy
