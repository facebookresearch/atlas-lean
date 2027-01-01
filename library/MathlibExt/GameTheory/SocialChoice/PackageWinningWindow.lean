/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Bundling can create a majority for a package with negative aggregate surplus -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PackageWinningWindow
open Finset

/-- **Net gains from a package of projects with local benefits and shared costs.** There
is one local project per voter. Each adopted project costs every voter one unit. Its
own voter alone receives a gross benefit of $q+1/2$. Utilities add across projects,
and the comparison is with adopting nothing. A voter supports a package if and only if
its net gain is strictly positive. There are no payments between voters.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns profile
aggregation. The package payoffs and majority vote are defined here. -/
def gain {n : ℕ} (q : ℕ) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ j ∈ S, if i=j then (q : ℝ) - 1 / 2 else -1

/-- **Exactly the intermediate package sizes win despite aggregate losses at every size.**
For $2k+1$ voters, choose any ceiling $q$ from $k+1$ through $2k$. Every package of
$k+1$ through $q$ projects passes a strict majority, independently of its members'
identities. No smaller package passes, even though its members favor it when nonempty.
Above the ceiling everyone strictly prefers rejection. All nonempty packages, including
the ones passing by a majority, have strictly negative total surplus. In particular,
adding further projects can turn the prevailing majority into unanimous opposition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
from rankings. The middle band and strict welfare comparisons are proved here. -/
theorem window (k q : ℕ) (lo : k < q) (hi : q ≤ 2 * k) :
    let I := Fin (2 * k + 1)
    ∀ S : Finset I,
      let yes := univ.filter fun i => 0<gain q S i
      (2 * k + 1<2 * yes.card ↔ k<S.card ∧ S.card≤q) ∧
        (q<S.card → ∀ i, gain q S i<0) ∧ (S.Nonempty → (∑ i, gain q S i)<0) ∧
        ((∃ T : Finset I, 2 * k + 1<2 * (univ.filter fun i => 0<gain q T i).card) ∧
          ∀ i : I,¬2 * k + 1<2 * (univ.filter fun j => 0<gain q {i} j).card) := by
  intro I
  have g (S : Finset I) i : gain q S i=(if i ∈ S then (q : ℝ) + 1 / 2 else 0) - S.card := by
    dsimp [gain]; have term j : (if i=j then (q : ℝ) - 1 / 2 else -1)=
        (if j=i then (q : ℝ) + 1 / 2 else 0) - 1 := by split_ifs <;> grind
    simp_rw [term]; rw [sum_sub_distrib]; simp
  have eq (S : Finset I) : (univ.filter fun i => 0<gain q S i)=
      (if S.card≤q then S else ∅) := by
    ext i; simp only [mem_filter, mem_univ, true_and, g]
    by_cases sz : S.card≤q
    · rw [ite_eq_left sz]; by_cases m : i ∈ S
      · rw [ite_eq_left m]
        exact iff_of_true (by linarith only [show (S.card : ℝ)≤q by exact_mod_cast sz]) m
      · rw [ite_eq_right m]
        exact iff_of_false (by have := Nat.cast_nonneg (α := ℝ) S.card; linarith) m
    · rw [ite_eq_right sz]; simp only [notMem_empty, iff_false]; split_ifs
      · have h : (q : ℝ) + 1≤S.card := by exact_mod_cast (show q + 1≤S.card by omega)
        linarith
      · have := Nat.cast_nonneg (α := ℝ) S.card; linarith
  have won (S : Finset I) : (2 * k + 1<2 * (univ.filter fun i => 0<gain q S i).card) ↔
      k<S.card ∧ S.card≤q := by rw [eq]; split_ifs <;> simp_all; omega
  intro S yes; refine ⟨won S, ?_, ?_, ?_, ?_⟩
  · intro big i; rw [g]; split_ifs
    · have z : (q : ℝ) + 1≤S.card := by exact_mod_cast big
      linarith only [z]
    · have z : 0<(S.card : ℝ) := by exact_mod_cast (show 0<S.card by omega)
      linarith only [z]
  · intro live; simp_rw [g]; rw [sum_sub_distrib]
    simp only [one_div, sum_ite_mem, subset_univ, inf_of_le_right, sum_const, smul_add,
      nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, sub_neg, I]
    have pos : (0 : ℝ)<S.card := by exact_mod_cast live.card_pos
    have lim : (q : ℝ)≤2 * k := by exact_mod_cast hi
    nlinarith only [mul_pos pos (show 0<2 * (k : ℝ) + 1 - ((q : ℝ) + 1 / 2) by linarith only [lim])]
  · let T := univ.filter fun i : I => i.val<q
    have sz : T.card=q := by
      let e : Fin q ↪ I := ⟨fun i => ⟨i.val, by omega⟩,
        fun i j h => Fin.ext (congrArg (fun t : I => t.val) h)⟩
      have same : T=univ.map e := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_map, T, e]; constructor
        · intro m; exact ⟨⟨i.val, m⟩, rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [same]; simp
    exact ⟨T, (won T).2 (by rw [sz]; exact ⟨lo, le_rfl⟩)⟩
  · intro i; rw [won]; simp; omega

end MathlibExt.GameTheory.PackageWinningWindow
