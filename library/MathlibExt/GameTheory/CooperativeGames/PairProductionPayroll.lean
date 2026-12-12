/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Funding stable promises in the pair-production game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PairProductionPayroll
open Finset

/-- **A payroll that covers every coalition's production.** A coalition with $k$ members
can carry $\lfloor k/2\rfloor$ bars. It cannot block a vector of promises if their sum
to its members covers that value. The sponsor need not balance promises against the
value of the grand coalition: it purchases promises at possibly different positive unit
costs. The empty coalition imposes no constraint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, specifies pair
production and the coalition inequalities. External funding is considered here. -/
def stable {I : Type*} (x : I → ℝ) :=
  ∀ S : Finset I, ((S.card / 2 : ℕ) : ℝ) ≤ ∑ i ∈ S, x i

/-- **Cheapest coalition-stable promises with unequal funding costs.** For a nonempty
finite group let $c_i>0$ be the cost per unit promised to member $i$, $C$ their sum,
and choose a member $k$ of maximum cost. It suffices to check singles and pairs.
The least cash bill is $\min(C/2,C-c_k)$. Promising a half to everyone attains it when
$2c_k≤C$; promising zero to $k$ and one to everyone else attains it when $2c_k≥C$.
More precisely, for any $0≤u≤1/2$ the schedule paying $u$ to $k$ and $1-u$ to the others
is stable, with bill $C-c_k+(2c_k-C)u$. Thus at equality every interpolation is optimal.
This is an external payroll optimum, not an assertion that the ordinary core is nonempty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.1, pp. 205–206, describes the
miner game. The weighted funding minimum and interpolating promises are derived here. -/
theorem minimumBill {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (c : I → ℝ) (cost : ∀ i, 0 < c i) (k : I) (major : ∀ i, c i ≤ c k) :
    let C := ∑ i, c i; let bill := fun x : I → ℝ => ∑ i, c i * x i
    let wages := fun (u : ℝ) (i : I) => if i=k then u else 1 - u
    (∀ x : I → ℝ, stable x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i j, i ≠ j → 1 ≤ x i + x j) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), stable (wages u) ∧
        bill (wages u)=C - c k + (2 * c k - C) * u) ∧
      IsLeast {z | ∃ x, stable x ∧ bill x=z} (min (C / 2) (C - c k)) := by
  intro C bill wages
  have pair (x : I → ℝ) : stable x ↔ (∀ i, 0 ≤ x i) ∧ ∀ i j, i ≠ j → 1 ≤ x i + x j := by
    constructor
    · intro h; refine ⟨fun i => by simpa using h {i}, ?_⟩
      intro i j ne; have h2 := h {i, j}; simpa [ne] using h2
    · rintro ⟨nx, ps⟩ S; induction S using Finset.strongInductionOn with
      | _ S ih =>
        by_cases small : S.card ≤ 1
        · rw [show S.card / 2=0 by omega, Nat.cast_zero]; exact sum_nonneg (fun i _ => nx i)
        · obtain ⟨i, j, hi, hj, ne⟩ := one_lt_card_iff.mp (by omega : 1 < S.card)
          have hj' := mem_erase.mpr ⟨ne.symm, hj⟩
          have sub := (erase_subset j (S.erase i)).trans_ssubset (erase_ssubset hi)
          have low := ih _ sub; have a := sum_erase_add _ x hi; have b := sum_erase_add _ x hj'
          have n := card_erase_of_mem hi; have m := card_erase_of_mem hj'
          have count : S.card / 2=((S.erase i).erase j).card / 2 + 1 := by omega
          rw [count, Nat.cast_add, Nat.cast_one]; linarith only [low, a, b, ps i j ne]
  let step := fun (i : I) (u j : ℝ) l => if l=i then u else j
  have price i u v : bill (step i u v)=c i * u + (C - c i) * v := by
    dsimp [bill, step]; classical
    have f j : c j * (if j=i then u else v)=(if j=i then c i * (u - v) else 0) + c j * v := by
      split_ifs with e <;> subst_vars <;> ring
    simp_rw [f]; rw [sum_add_distrib,← sum_mul]; simp [C]; ring
  have schedule u (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) : stable (wages u) ∧
      bill (wages u)=C - c k + (2 * c k - C) * u := by
    refine ⟨(pair _).2 ⟨?_, ?_⟩, ?_⟩
    · intro i; dsimp [wages]; split_ifs <;> linarith [hu.1, hu.2]
    · intro i j ne; dsimp [wages]; split_ifs <;> grind [hu.2]
    · change bill (step k u (1 - u))=_; rw [price]; ring
  refine ⟨pair, schedule,⟨?_, ?_⟩⟩
  · rcases le_total (C / 2) (C - c k) with a|a
    · rw [min_eq_left a]; refine ⟨_, (schedule (1 / 2) (by constructor <;> norm_num)).1, ?_⟩
      rw [(schedule _ (by constructor <;> norm_num)).2]; ring
    · rw [min_eq_right a]; refine ⟨_, (schedule 0 (by constructor <;> norm_num)).1, ?_⟩
      rw [(schedule _ (by constructor <;> norm_num)).2]; ring
  · rintro _ ⟨x, h, rfl⟩; obtain ⟨nx, ps⟩ := (pair x).1 h
    obtain ⟨i, _, lo⟩ := exists_min_image univ x univ_nonempty
    by_cases half : 1 / 2 ≤ x i
    · apply (min_le_left ..).trans
      have t : ∑ j, c j * (1 / 2) ≤ bill x := sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (half.trans (lo _ (mem_univ _))) (cost j).le)
      rw [← sum_mul] at t; dsimp [C]; linarith only [t]
    · let u := x i; have bound : bill (step i u (1 - u)) ≤ bill x := by
        apply sum_le_sum; intro j _; apply mul_le_mul_of_nonneg_left _ (cost j).le
        dsimp [step, u]; split_ifs with e
        · rw [e]
        · linarith only [ps j i e]
      rw [price] at bound; have a := min_le_left (C / 2) (C - c k)
      have b := (min_le_right (C / 2) (C - c k)).trans (sub_le_sub_left (major i) C)
      change ¬1 / 2 ≤ u at half
      nlinarith only [bound, mul_nonneg (show 0 ≤ 2 * u by linarith [nx i]) (sub_nonneg.mpr a),
        mul_nonneg (show 0 ≤ 1 - 2 * u by linarith) (sub_nonneg.mpr b)]

end MathlibExt.GameTheory.PairProductionPayroll
