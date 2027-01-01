/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomKSat

/-!
# Support-then-signs law of a random proper-clause formula

For natural numbers `n`, `k` and `m` with `k ≤ n`, the counting probability of an event on
ordered `m`-tuples of proper `k`-clauses on `n` variables is the sum, over the `m`-tuples of
signed supports whose decoded clauses form a formula in the event, of the product over the
`m` clauses of `1 / C(n, k)` for the support and `1 / 2` for each sign.

## Main results

* `MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted.formulaProbability`:
  the counting probability of an event on ordered `m`-tuples of proper `k`-clauses.
* `formulaProbability_eq_support_sign_product`:
  the support-then-signs law above.

The proof counts supports and signs through the private helpers
`MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted.card_signedClause`,
`MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted.card_properFormula` and
`MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted.supportSign_weight`.

## References

* OpenAI, [FixedClauseThreshold.lean, lines 5–8](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L8):
  proper clauses choose distinct variables uniformly with independent fair signs, and formulas
  are independent uniform clause draws with replacement.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

open scoped BigOperators
open Cslib.Combinatorics.RandomKSat

open Classical in
/-- For natural numbers `n, k, m` and an event on ordered `m`-tuples of proper `k`-clauses on
`n` variables, the counting probability of the event: the number of formulas in it divided by
the number of all such formulas, with totalized division (`x / 0 = 0`). -/
noncomputable def formulaProbability (n k m : ℕ) (event : Formula n k m → Prop) : ℝ :=
  (Fintype.card { F : Formula n k m // event F } : ℝ) / (Fintype.card (Formula n k m) : ℝ)

/-- The signed `k`-clauses on `n` variables (`k`-element supports with a Boolean sign on each
member) are `(n.choose k) * 2 ^ k` in number. -/
private theorem card_signedClause (n k : ℕ) :
    Fintype.card (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool)
      = n.choose k * 2 ^ k := by
  rw [Fintype.card_sigma]
  have hfun : ∀ s : { s : Finset (Fin n) // s.card = k },
      Fintype.card (↥s.val → Bool) = 2 ^ k := by
    intro s
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, s.2]
  rw [Finset.sum_congr rfl (fun s _ => hfun s), Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, Fintype.card_fin]
  simp

/-- The ordered `m`-tuples of proper `k`-clauses on `n` variables are
`((n.choose k) * 2 ^ k) ^ m` in number. -/
private theorem card_properFormula (n k m : ℕ) :
    Fintype.card (Formula n k m) = (n.choose k * 2 ^ k) ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_congr (clauseEquiv n k),
    card_signedClause]

/-- For `k ≤ n`, the support factor `1 / C(n, k)` times the sign factors `1 / 2` over a
`k`-element support `s` equals `1 / (C(n, k) * 2 ^ k)`. -/
private theorem supportSign_weight (n k : ℕ) (hk : k ≤ n)
    (s : { s : Finset (Fin n) // s.card = k }) :
    (1 / (n.choose k : ℝ)) * ∏ _i : ↥s.val, (1 / 2 : ℝ)
      = 1 / ((n.choose k : ℝ) * 2 ^ k) := by
  have hCk : (∏ _i : ↥s.val, (1 / 2 : ℝ)) = (1 / 2) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, s.2]
  have hC : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Nat.choose_pos hk)
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hCk, div_pow, one_pow]
  field_simp

open Classical in
/-- **Support-then-signs law of a random proper-clause formula.** If `k ≤ n`, then for every
event on ordered `m`-tuples of proper `k`-clauses on `n` variables, its counting probability is
the sum, over the `m`-tuples of signed supports whose clauses, decoded by `clauseEquiv n k`, form
a formula in the event, of the product over the `m` clauses of `1 / C(n, k)` for the support and
`1 / 2` for each of its signs.

Source: OpenAI, [FixedClauseThreshold.lean, lines 5–8](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L5-L8):
proper clauses choose distinct variables uniformly with independent fair signs, and formulas
are independent uniform clause draws with replacement.

Sources: The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source. -/
public theorem formulaProbability_eq_support_sign_product (n k m : ℕ) (hk : k ≤ n)
    (event : Formula n k m → Prop) :
    formulaProbability n k m event =
      ∑ F : Fin m → (Σ s : {s : Finset (Fin n) // s.card = k}, ↥s.val → Bool),
        if event (fun j => (clauseEquiv n k).symm (F j)) then
          ∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (F j).1.val, (1 / 2 : ℝ))
        else 0
    := by
  have hfactor : ∀ (G : Fin m → (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool))
      (j : Fin m),
      (1 / (n.choose k : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ)
        = 1 / ((n.choose k : ℝ) * 2 ^ k) :=
    fun G j => supportSign_weight n k hk (G j).1
  have hterm : ∀ G : Fin m → (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool),
      (∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ)))
        = (1 / (((n.choose k : ℕ) : ℝ) * 2 ^ k)) ^ m := by
    intro G
    simp only [hfactor G]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ G : Fin m → (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool),
        if event (fun j => (clauseEquiv n k).symm (G j)) then
          ∏ j : Fin m, ((1 / (n.choose k : ℝ)) * ∏ _i : (G j).1.val, (1 / 2 : ℝ))
        else 0)
      = (Fintype.card { G : Fin m → (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool) //
          event (fun j => (clauseEquiv n k).symm (G j)) } : ℝ)
        * (1 / (((n.choose k : ℕ) : ℝ) * 2 ^ k)) ^ m := by
    simp only [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
  have hEvent : Fintype.card
        { G : Fin m → (Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool) //
          event (fun j => (clauseEquiv n k).symm (G j)) } =
      Fintype.card { F : Formula n k m // event F } := by
    refine Fintype.card_congr
      ((Equiv.piCongrRight (fun _ : Fin m => clauseEquiv n k)).symm.subtypeEquiv
        (p := fun G => event (fun j => (clauseEquiv n k).symm (G j))) (q := event)
        fun G => Iff.rfl)
  have hcast : ((((n.choose k * 2 ^ k) ^ m : ℕ)) : ℝ)
      = (((n.choose k : ℕ) : ℝ) * 2 ^ k) ^ m := by
    simp [Nat.cast_pow, Nat.cast_mul]
  unfold formulaProbability
  rw [← hEvent, card_properFormula, hsum, hcast, div_pow, one_pow, mul_one_div]

end MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted
