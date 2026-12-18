/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.Order.Field.Rat

/-!
# Marginal contributions under proportional approval voting

An approval election has a finite electorate `V`, a candidate type `C` with decidable equality
(not required to be finite), finite ballots `A i : Finset C`, and any finite committee
`W : Finset C` (empty committees allowed; no fixed committee-size bounds).
The PAV score is `∑ i, harmonic |W ∩ A i|`. This file proves that the total removal
contribution `∑ w ∈ W, (PAV W - PAV (W.erase w))` equals the number of voters approving
a member of `W`, which is at most `|V|`, and that adding `c ∉ W` increases the score by
`∑ i ∈ {i | c ∈ A i}, 1 / (|A i ∩ W| + 1)`. Removing `w` lowers voter `i`'s harmonic
term by `1 / |W ∩ A i|` exactly when `w ∈ A i`; summing over `w` gives `1` per
represented voter. The addition formula is the same computation for one candidate.

## Main results

* `MathlibExt.GameTheory.SocialChoice.ApprovalCommittee.pavScore_marginal_contributions`:
  the removal total, its bound, and the addition formula above.

## References

* H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh,
  *Justified Representation in Approval-Based Committee Voting*, Social Choice and Welfare
  48(2) (2017) 461–485, Theorem 6 and its proof, p. 471 (the removal contributions; also
  arXiv:1407.8269v4, pp. 10–11).
* M. Lackner and P. Skowron, *Multi-Winner Voting with Approval Preferences*,
  SpringerBriefs in Intelligent Systems (2023), Section 4.2, proof of Theorem 4.3
  (the addition formula), arXiv:2007.01795v5, p. 61.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

private theorem erase_inter_card {C : Type*} [DecidableEq C] (W : Finset C)
    (S : Finset C) (w : C) (hw : w ∈ W) :
    ((W.erase w) ∩ S).card = if w ∈ S then (W ∩ S).card - 1 else (W ∩ S).card := by
  rw [Finset.erase_inter, Finset.card_erase_eq_ite]
  by_cases hmem : w ∈ W ∩ S
  · have hs : w ∈ S := (Finset.mem_inter.mp hmem).2
    simp [hmem, hs]
  · have hs : w ∉ S := by
      intro hS
      exact hmem (Finset.mem_inter.mpr ⟨hw, hS⟩)
    simp [hmem, hs]

private theorem insert_inter_card {C : Type*} [DecidableEq C] (W : Finset C)
    (S : Finset C) (c : C) (hc : c ∉ W) :
    ((insert c W) ∩ S).card = if c ∈ S then (W ∩ S).card + 1 else (W ∩ S).card := by
  have hcomm : (insert c W) ∩ S = S ∩ insert c W := Finset.inter_comm _ _
  rw [hcomm, Finset.insert_inter]
  by_cases hmem : c ∈ S
  · simp only [hmem, ite_true]
    have hc' : c ∉ S ∩ W := by
      simp [Finset.mem_inter, hc]
    rw [Finset.card_insert_of_notMem hc']
    congr 1
    rw [Finset.inter_comm]
  · simp only [hmem, ite_false]
    rw [Finset.inter_comm]

private theorem harmonic_succ_sub (n : ℕ) :
    harmonic (n + 1) - harmonic n = (((n + 1 : ℕ) : ℚ))⁻¹ := by
  rw [harmonic_succ, add_sub_cancel_left]

private theorem harmonic_sub_pred {n : ℕ} (hn : n ≠ 0) :
    harmonic n - harmonic (n - 1) = ((n : ℚ))⁻¹ := by
  match n with
  | 0 => exact absurd rfl hn
  | m + 1 =>
    rw [Nat.add_sub_cancel, harmonic_succ, add_sub_cancel_left]

private theorem voter_removal {C : Type*} [DecidableEq C] (W : Finset C)
    (S : Finset C) (w : C) (hw : w ∈ W) :
    harmonic (W ∩ S).card - harmonic ((W.erase w) ∩ S).card =
      if w ∈ S then (((W ∩ S).card : ℚ))⁻¹ else 0 := by
  by_cases hmem : w ∈ S
  · simp only [hmem, ite_true]
    have hcard : ((W.erase w) ∩ S).card = (W ∩ S).card - 1 := by
      rw [erase_inter_card W S w hw]
      simp [hmem]
    rw [hcard]
    have hne : (W ∩ S).card ≠ 0 := by
      apply Finset.card_ne_zero.mpr
      exact ⟨w, Finset.mem_inter.mpr ⟨hw, hmem⟩⟩
    exact harmonic_sub_pred hne
  · simp only [hmem, ite_false]
    have hcard : ((W.erase w) ∩ S).card = (W ∩ S).card := by
      rw [erase_inter_card W S w hw]
      simp [hmem]
    rw [hcard, sub_self]

private theorem voter_addition {C : Type*} [DecidableEq C] (W : Finset C)
    (S : Finset C) (c : C) (hc : c ∉ W) :
    harmonic ((insert c W) ∩ S).card - harmonic (W ∩ S).card =
      if c ∈ S then ((((W ∩ S).card + 1 : ℕ) : ℚ))⁻¹ else 0 := by
  by_cases hmem : c ∈ S
  · simp only [hmem, ite_true]
    have hcard : ((insert c W) ∩ S).card = (W ∩ S).card + 1 := by
      rw [insert_inter_card W S c hc]
      simp [hmem]
    rw [hcard]
    exact harmonic_succ_sub _
  · simp only [hmem, ite_false]
    have hcard : ((insert c W) ∩ S).card = (W ∩ S).card := by
      rw [insert_inter_card W S c hc]
      simp [hmem]
    rw [hcard, sub_self]

private theorem per_voter_sum {C : Type*} [DecidableEq C] (W : Finset C)
    (S : Finset C) :
    (∑ w ∈ W, (harmonic (W ∩ S).card - harmonic ((W.erase w) ∩ S).card)) =
      if (S ∩ W).Nonempty then (1 : ℚ) else 0 := by
  have hterm : ∀ w ∈ W, (harmonic (W ∩ S).card - harmonic ((W.erase w) ∩ S).card) =
      (if w ∈ S then (((W ∩ S).card : ℚ))⁻¹ else 0) := fun w hw => voter_removal W S w hw
  rw [Finset.sum_congr rfl hterm]
  have hfilter : (∑ w ∈ W, (if w ∈ S then (((W ∩ S).card : ℚ))⁻¹ else (0 : ℚ))) =
      ∑ w ∈ W.filter (fun w => w ∈ S), (((W ∩ S).card : ℚ))⁻¹ := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hinter : W.filter (fun w => w ∈ S) = W ∩ S := Finset.filter_mem_eq_inter
  rw [hinter]
  by_cases hne : (S ∩ W).Nonempty
  · have hne' : (W ∩ S).Nonempty := by
      rw [Finset.inter_comm]
      exact hne
    have hcard_ne : (W ∩ S).card ≠ 0 := Finset.card_ne_zero.mpr hne'
    simp only [hne, ite_true]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcast_ne : (((W ∩ S).card : ℚ)) ≠ 0 := by
      exact_mod_cast hcard_ne
    exact mul_inv_cancel₀ hcast_ne
  · simp only [hne, ite_false]
    have hempty : W ∩ S = ∅ := by
      by_contra hcon
      have : (W ∩ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcon
      have : (S ∩ W).Nonempty := by
        rw [Finset.inter_comm]
        exact this
      exact hne this
    rw [hempty, Finset.sum_empty]

private theorem inv_succ_eq_one_div (n : ℕ) :
    ((((n + 1 : ℕ) : ℚ)))⁻¹ = (1 : ℚ) / ((n : ℚ) + 1) := by
  rw [Nat.cast_add, Nat.cast_one, inv_eq_one_div]

private theorem removal_sum {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) :
    (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w))) =
      ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℚ) := by
  unfold pavScore
  have hdiff : ∀ w ∈ W, ((∑ i, harmonic (W ∩ A i).card) -
      (∑ i, harmonic ((W.erase w) ∩ A i).card)) =
      ∑ i, (harmonic (W ∩ A i).card - harmonic ((W.erase w) ∩ A i).card) := by
    intro w _
    rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hdiff]
  have hswap : (∑ w ∈ W, ∑ i, (harmonic (W ∩ A i).card -
      harmonic ((W.erase w) ∩ A i).card)) =
      ∑ i, ∑ w ∈ W, (harmonic (W ∩ A i).card - harmonic ((W.erase w) ∩ A i).card) := by
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ i ∈ (Finset.univ : Finset V), (∑ w ∈ W, (harmonic (W ∩ A i).card -
      harmonic ((W.erase w) ∩ A i).card)) =
      (if (A i ∩ W).Nonempty then (1 : ℚ) else 0) := fun i _ => per_voter_sum W (A i)
  rw [Finset.sum_congr rfl hinner]
  have hboole : (∑ i ∈ (Finset.univ : Finset V),
      (if (A i ∩ W).Nonempty then (1 : ℚ) else 0)) =
      (((Finset.univ : Finset V).filter fun i => (A i ∩ W).Nonempty).card : ℚ) :=
    Finset.sum_boole _ _
  exact hboole

private theorem addition_formula {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) (c : C) (hc : c ∉ W) :
    pavScore A (insert c W) - pavScore A W =
      ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
        (1 : ℚ) / ((A i ∩ W).card + 1) := by
  unfold pavScore
  have hdiff : (∑ i, harmonic ((insert c W) ∩ A i).card) -
      (∑ i, harmonic (W ∩ A i).card) =
      ∑ i, (harmonic ((insert c W) ∩ A i).card - harmonic (W ∩ A i).card) := by
    rw [← Finset.sum_sub_distrib]
  rw [hdiff]
  have hterm : ∀ i : V, (harmonic ((insert c W) ∩ A i).card - harmonic (W ∩ A i).card) =
      (if c ∈ A i then ((((W ∩ A i).card + 1 : ℕ) : ℚ))⁻¹ else 0) :=
    fun i => voter_addition W (A i) c hc
  have hsum : (∑ i, (harmonic ((insert c W) ∩ A i).card - harmonic (W ∩ A i).card)) =
      ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
        ((((W ∩ A i).card + 1 : ℕ) : ℚ))⁻¹ := by
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [← Finset.sum_filter]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  have hcard_eq : (W ∩ A i).card = (A i ∩ W).card := by
    rw [Finset.inter_comm]
  rw [hcard_eq, inv_succ_eq_one_div]

/-- **Marginal contributions under proportional approval voting.** For a finite electorate `V`,
any candidate type `C` with decidable equality (not necessarily finite), finite approval ballots
`A : V → Finset C`, and any finite committee `W : Finset C` (no size bounds required), the total
removal contribution equals the number of voters approving at least one member of `W`, which is at
most the number of voters. Adding any candidate `c ∉ W` increases the PAV score by the sum, over
voters approving `c`, of `1 / (|A i ∩ W| + 1)`.

The score is the existing rational-valued `pavScore`, using harmonic numbers. The electorate
is the finite type `V`, so `n = Fintype.card V`; ballots may be empty.

Sources: H. Aziz, M. Brill, V. Conitzer, E. Elkind, R. Freeman and T. Walsh,
*Justified Representation in Approval-Based Committee Voting*, Social Choice and Welfare
48(2) (2017) 461–485, Theorem 6 and its proof, p. 471 (the removal contributions; also
arXiv:1407.8269v4, pp. 10–11); M. Lackner and P. Skowron, *Multi-Winner Voting with Approval
Preferences*, SpringerBriefs in Intelligent Systems (2023), Section 4.2, proof of Theorem 4.3
(the addition formula), arXiv:2007.01795v5, p. 61. -/
public theorem pavScore_marginal_contributions {V C : Type*} [Fintype V]
    [DecidableEq C] (A : V → Finset C) (W : Finset C) :
    (∑ w ∈ W, (pavScore A W - pavScore A (W.erase w))) =
        ((Finset.univ.filter fun i => (A i ∩ W).Nonempty).card : ℚ) ∧
      (Finset.univ.filter fun i => (A i ∩ W).Nonempty).card ≤ Fintype.card V ∧
      ∀ c : C, c ∉ W →
        pavScore A (insert c W) - pavScore A W =
          ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i),
            (1 : ℚ) / ((A i ∩ W).card + 1)
    := by
  refine ⟨removal_sum A W, Finset.card_le_univ _, fun c hc => addition_formula A W c hc⟩

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
