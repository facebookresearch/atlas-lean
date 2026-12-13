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

/-! # Paying initially content voters to join a collective petition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TransferablePetitionCosigners
open Finset

/-- **Total benefit available to the signers before paying a petition fee.** In an
electorate of $6m²$ people the common decision is the mean of their reports in the
unit interval. All initially report one half. One person wants decision one and
the rest want one half, with squared distance as loss. Of $k$ signers let $e$ count
those wanting one. Their revised reports are $z$; nonsigners do not move. Sum the
reductions in individual losses, allowing money to circulate among the signers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a choice
against alternatives. The petition and its transferable payoffs are specified here. -/
def gain (m e : ℕ) {k : ℕ} (z : Fin k → ℝ) :=
  let d := (∑ i, (z i - 1 / 2)) / (6 * (m : ℝ) ^ 2)
  (e : ℝ) * (1 / 4 - (d - 1 / 2) ^ 2) - ((k : ℝ) - e) * d ^ 2

/-- **The strongest petition recruits voters it moves strictly away from their ideals.**
For positive integer $m$, allow every size $k≤6m²$, membership count $e≤\min(1,k)$
of the sole dissenter, and all revised reports in the unit interval. The least fixed
fee ruling out strictly profitable petitions is $1/(9m)$. Equality requires exactly
$2m$ signers, including the dissenter, reporting one apiece. They move the decision
up by $1/(6m)$, so the other $2m-1$ signers all lose before any compensation.
Transfers within the group do not alter the fee threshold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the alternative
payoff comparison. The constituency and sharp filing fee are derived here. -/
theorem petition (m : ℕ) (live : 0 < m) :
    let N := 6 * m ^ 2; let F := 1 / (9 * (m : ℝ))
    (∀ f : ℝ, (∀ k≤N,∀ e≤min 1 k,∀ z : Fin k → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
      gain m e z≤f) ↔ F≤f) ∧
      ∀ k≤N,∀ e≤min 1 k,∀ z : Fin k → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
        (gain m e z=F ↔ e=1 ∧ k=2 * m ∧ ∀ i, z i=1) := by
  intro N F; have mp : 0<(m : ℝ) := by exact_mod_cast live
  have pos : 0<F := by dsimp [F]; positivity
  have fee : F * (9 * (m : ℝ))=1 := by dsimp [F]; field_simp
  have one : 1≤2 * m := by omega
  have fits : 2 * m≤N := by dsimp [N]; nlinarith [Nat.mul_le_mul_right m (show 1≤m by omega)]
  have attain (k e : ℕ) (z : Fin k → ℝ) (ek : e=1) (cost : k=2 * m) (full : ∀ i, z i=1) :
      gain m e z=F := by
    subst e; subst k; dsimp [gain, F]; simp_rw [full]; simp; field_simp; ring
  have limits (k e : ℕ) (ok : e≤min 1 k) (z : Fin k → ℝ) (iz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) :
      gain m e z≤F ∧ (gain m e z=F → e=1 ∧ k=2 * m ∧ ∀ i, z i=1) := by
    let d := (∑ i, (z i - 1 / 2)) / (6 * (m : ℝ) ^ 2)
    have npos : 0<6 * (m : ℝ) ^ 2 := by positivity
    have shift : d * (6 * (m : ℝ) ^ 2)=∑ i, (z i - 1 / 2) := div_mul_cancel₀ _ npos.ne'
    have all : (∑ i, (z i - 1 / 2))≤∑ _ : Fin k, (1 / 2 : ℝ) := by
      exact sum_le_sum (fun i _ => by linarith [(iz i).2])
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
    have slots : 12 * (m : ℝ) ^ 2 * d≤k := by linarith only [shift, all]
    have bill : gain m e z=(e : ℝ) * d - (k : ℝ) * d ^ 2 := by
      change _ * _ - _ * d ^ 2=_; dsimp [gain, d]; ring
    have ep : e≤1 := ok.trans (min_le_left ..)
    by_cases active : e=1 ∧ 0<d
    · obtain ⟨eq, dp⟩ := active; have E : (e : ℝ)=1 := by exact_mod_cast eq
      rw [E, one_mul] at bill
      have slack := mul_le_mul_of_nonneg_right slots (sq_nonneg d)
      have comp : gain m e z≤d - 12 * (m : ℝ) ^ 2 * d ^ 3 := by nlinarith only [bill, slack]
      have poly : (F - (d - 12 * (m : ℝ) ^ 2 * d ^ 3)) * (9 * m)=
          (6 * (m : ℝ) * d - 1) ^ 2 * (3 * m * d + 1) := by
        nlinarith only [fee]
      have fac : 0<3 * (m : ℝ) * d + 1 := by positivity
      have top : d - 12 * (m : ℝ) ^ 2 * d ^ 3≤F := by
        by_contra! high
        exact (not_lt_of_ge (mul_nonneg (sq_nonneg _) fac.le)) (poly ▸
          mul_neg_of_neg_of_pos (sub_neg.mpr high) (show 0<9 * (m : ℝ) by positivity))
      refine ⟨comp.trans top, ?_⟩; intro hit
      have tight := le_antisymm top (hit ▸ comp)
      have critical : 6 * (m : ℝ) * d - 1=0 := by
        by_contra c; nlinarith only [poly, tight, mul_pos (sq_pos_of_ne_zero c) fac,
          congrArg (fun x : ℝ => x * (9 * m)) tight]
      have cap : (k : ℝ)=12 * (m : ℝ) ^ 2 * d := by
        by_contra neq; have strict := lt_of_le_of_ne slots (Ne.symm neq)
        nlinarith only [bill, tight, hit, mul_lt_mul_of_pos_right strict (sq_pos_of_pos dp)]
      have size : (k : ℝ)=2 * m := by
        nlinarith only [cap, congrArg (fun x : ℝ => 2 * m * x) critical]
      refine ⟨eq, by exact_mod_cast size, ?_⟩; intro i
      have gap := single_le_sum (f := fun i : Fin k => 1 - z i)
        (fun j _ => sub_nonneg.mpr (iz j).2) (mem_univ i)
      rw [sum_sub_distrib] at gap shift; simp at gap shift
      linarith only [gap, shift, cap, (iz i).2]
    · have no : (e : ℝ) * d≤0 := by
        by_cases none : e=0
        · simp [none]
        · have only : e=1 := by omega
          have down : d≤0 := by by_contra! h; exact active ⟨only, h⟩
          simpa [only] using down
      have neg : gain m e z≤0 := by
        nlinarith only [bill, no, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg d)]
      exact ⟨neg.trans pos.le, fun h => False.elim ((neg.trans_lt pos).ne h)⟩
  refine ⟨?_, fun k _ e le z iz =>
    ⟨(limits k e le z iz).2, fun ⟨a, b, c⟩ => attain k e z a b c⟩⟩
  intro f; constructor
  · intro all
    have h := all (2 * m) fits 1 (le_min le_rfl one) (fun _ => 1) (fun _ => by norm_num)
    rwa [attain (2 * m) 1 _ rfl rfl (fun _ => rfl)] at h
  · intro fbig k _ e le z iz; exact (limits k e le z iz).1.trans fbig

end MathlibExt.GameTheory.TransferablePetitionCosigners
