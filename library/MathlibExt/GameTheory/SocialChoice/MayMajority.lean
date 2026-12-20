/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.EquivFin

/-!
# May's theorem

On a finite, possibly empty electorate, a total rule aggregating ternary preferences between
exactly two alternatives is simple majority precisely when it is anonymous, neutral, and positively
responsive. The vote and outcome `0` mean indifference; a zero margin returns `0`. We use the
form of positive responsiveness that permits raising multiple entries at once. It is equivalent to
May's single-entry condition: the first increase produces `1`, and each later increase preserves it.

## References

* Kenneth O. May, *A Set of Independent Necessary and Sufficient Conditions for Simple Majority
  Decision*, Econometrica **20**(4) (1952), 680–684. Conditions I–IV and the Theorem, pp. 681–682;
  the sufficiency argument spans pp. 682–683, equations (2)–(4).
-/

namespace MathlibExt.GameTheory.SocialChoice

open scoped BigOperators

local notation "Vote" => Set.Icc (-1 : ℤ) 1

variable {Voter : Type*} [Fintype Voter]

private def reversed (p : Voter → Vote) (i : Voter) : Vote :=
  ⟨-(p i : ℤ), Int.neg_le_neg (p i).2.2, Int.neg_le_neg (p i).2.1⟩

private theorem sum_reversed (p : Voter → Vote) :
    ∑ i, (reversed p i : ℤ) = -(∑ i, (p i : ℤ)) :=
  Finset.sum_neg_distrib (fun i => (p i : ℤ))

private theorem sum_eq_vote_count_sub (p : Voter → Vote) :
    ∑ i, (p i : ℤ) =
      ((Finset.univ.filter fun i => (p i : ℤ) = 1).card : ℤ) -
        (Finset.univ.filter fun i => (p i : ℤ) = -1).card := by
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ⟨hlo, hhi⟩ := (p i).2
  split_ifs <;> omega

-- Anonymity applies to balanced profiles because each sign fiber can be matched
-- with the opposite sign fiber (and the zero fiber with itself).
private theorem exists_perm_reversed (p : Voter → Vote) (h : ∑ i, (p i : ℤ) = 0) :
    ∃ σ : Equiv.Perm Voter, reversed p ∘ σ = p := by
  rw [sum_eq_vote_count_sub] at h
  have hcount : (Finset.univ.filter fun i => (p i : ℤ) = 1).card =
      (Finset.univ.filter fun i => (p i : ℤ) = -1).card := by omega
  have fiberCard (z : ℤ) : Fintype.card {i : Voter // (p i : ℤ) = z} =
      Fintype.card {i : Voter // (p i : ℤ) = -z} := by
    by_cases hp : z = 1
    · subst z
      simpa only [Fintype.card_subtype] using hcount
    by_cases hn : z = -1
    · subst z
      simpa only [Fintype.card_subtype, neg_neg] using hcount.symm
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    have ⟨hlo, hhi⟩ := (p i).2
    omega
  let fibers (z : ℤ) : {i : Voter // (p i : ℤ) = z} ≃
      {i : Voter // (reversed p i : ℤ) = z} :=
    (Fintype.equivOfCardEq (fiberCard z)).trans <| Equiv.subtypeEquivRight fun i => by
      change (p i : ℤ) = -z ↔ -(p i : ℤ) = z
      omega
  refine ⟨Equiv.ofFiberEquiv fibers, ?_⟩
  funext i
  exact Subtype.ext (Equiv.ofFiberEquiv_map fibers i)

-- Remove just the excess positive votes, making them indifferent without changing any other vote.
private theorem exists_balanced_below (p : Voter → Vote) (h : 0 < ∑ i, (p i : ℤ)) :
    ∃ q : Voter → Vote, (∑ i, (q i : ℤ)) = 0 ∧
      (∀ i, (q i : ℤ) ≤ (p i : ℤ)) ∧ ∃ i, (q i : ℤ) < (p i : ℤ) := by
  classical
  let pos := Finset.univ.filter fun i => (p i : ℤ) = 1
  let neg := Finset.univ.filter fun i => (p i : ℤ) = -1
  have hsum : (∑ i, (p i : ℤ)) = (pos.card : ℤ) - neg.card := sum_eq_vote_count_sub p
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.sub_le pos.card neg.card)
  have hvote (i : Voter) (hi : i ∈ s) : (p i : ℤ) = 1 := (Finset.mem_filter.mp (hsub hi)).2
  let q (i : Voter) : Vote := if i ∈ s then ⟨0, by decide⟩ else p i
  refine ⟨q, ?_, ?_, ?_⟩
  · have hdiff : (∑ i, (p i : ℤ)) - ∑ i, (q i : ℤ) = (s.card : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ i, (if i ∈ s then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ s
          · simp [q, hi, hvote i hi]
          · simp [q, hi]
        _ = (s.card : ℤ) := by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  · intro i
    by_cases hi : i ∈ s
    · simp [q, hi, hvote i hi]
    · simp [q, hi]
  · have hs : 0 < s.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hs
    exact ⟨i, by simp [q, hi, hvote i hi]⟩

/-- **May's theorem.** For any finite voter type `Voter` (possibly empty), let `D` assign every
profile a unique outcome for two alternatives. Both votes and outcomes take the values `-1`, `0`,
`1`, denoting preference for the second alternative, indifference, and preference for the first.
Then `D` is anonymous (invariant under voter permutations), neutral (negating every vote negates
the outcome), and positively responsive (from outcome `0` or `1`, raising at least one vote and
lowering none gives outcome `1`) if and only if its outcome on every profile is the sign of the
sum of votes. Ties, including the empty profile, give `0`.

Kenneth O. May, *A Set of Independent Necessary and Sufficient Conditions for Simple Majority
Decision*, Conditions I–IV and the Theorem, pp. 681–682. The function type encodes Condition I;
positive responsiveness permits the equivalent form with several increases. -/
public theorem may_majority_iff (D : (Voter → Vote) → Vote) :
    ((∀ (p : Voter → Vote) (σ : Equiv.Perm Voter), D (p ∘ σ) = D p) ∧
      (∀ p : Voter → Vote,
        (D (fun i => ⟨-(p i : ℤ), Int.neg_le_neg (p i).2.2,
          by simpa only [Int.neg_neg] using Int.neg_le_neg (p i).2.1⟩) : ℤ) = -(D p : ℤ)) ∧
      (∀ p q : Voter → Vote, 0 ≤ (D p : ℤ) →
        (∀ i, (p i : ℤ) ≤ (q i : ℤ)) → (∃ i, (p i : ℤ) < (q i : ℤ)) → (D q : ℤ) = 1)) ↔
    ∀ p : Voter → Vote, (D p : ℤ) = Int.sign (∑ i, (p i : ℤ)) := by
  constructor
  · rintro ⟨hAnon, hNeutral, hResp⟩
    have neutral (p : Voter → Vote) : (D (reversed p) : ℤ) = -(D p : ℤ) := hNeutral p
    have balanced (p : Voter → Vote) (h : ∑ i, (p i : ℤ) = 0) : (D p : ℤ) = 0 := by
      obtain ⟨σ, hσ⟩ := exists_perm_reversed p h
      have he := hAnon (reversed p) σ
      rw [hσ] at he
      have hval := congrArg Subtype.val he
      have hn := neutral p
      omega
    have positive (p : Voter → Vote) (h : 0 < ∑ i, (p i : ℤ)) : (D p : ℤ) = 1 := by
      obtain ⟨q, hq, hle, hlt⟩ := exists_balanced_below p h
      exact hResp q p ((balanced q hq).ge) hle hlt
    intro p
    rcases lt_trichotomy (∑ i, (p i : ℤ)) 0 with hneg | hzero | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]
      have hp : 0 < ∑ i, (reversed p i : ℤ) := by rw [sum_reversed]; omega
      have hd := positive (reversed p) hp
      rw [neutral] at hd
      omega
    · simp [hzero, balanced p hzero]
    · rw [Int.sign_eq_one_of_pos hpos, positive p hpos]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro p σ
      apply Subtype.ext
      rw [h, h]
      exact congrArg Int.sign (Equiv.sum_comp σ (fun i => (p i : ℤ)))
    · intro p
      change (D (reversed p) : ℤ) = -(D p : ℤ)
      rw [h, h, sum_reversed, Int.sign_neg]
    · rintro p q hp hle ⟨i, hi⟩
      rw [h] at hp ⊢
      exact Int.sign_eq_one_of_pos <|
        (Int.sign_nonneg_iff.mp hp).trans_lt
          (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩)

end MathlibExt.GameTheory.SocialChoice
