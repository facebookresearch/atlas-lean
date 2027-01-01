/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Recovering integer completion costs from performance bonds -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ContractBondCostLaw
open Finset

/-- **Contractor margin at a specified effective delivery cutoff.** A contractor with
publicly realized integer cost $i$ can complete for price $t-B$ or walk away and lose
bond $B$. Both actions incur carrying cost $rB$. Completing instead of walking away gains
$t-i$, which is negative for $i>t$. The option to complete rather than walk away is worth
the positive part of $t-i$. Its expectation is the sum below when the cost masses are $p_i$.
The expected net margin after the better action is therefore
this sum minus $(1+r)B$. An indifferent contractor contributes zero to the sum.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.1.2, p. 268, describes contractor
costs in procurement. The forfeitable bond payoff is defined here. -/
def optionMargin (p : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range t, p i * ((t : ℝ) - i)

/-- **Break-even bond quotes identify the cost distribution and the carrying rate.**
Suppose costs lie on $0,\ldots,N$ and one observes bond quotes $B_t$ for effective
cutoffs $0,\ldots,N+1$. Put $d_i=B_{i+1}-B_i$. A nonnegative carrying rate and a cost
law exist exactly when $B_0=0$, the increments are nonnegative and nondecreasing, and
$0<d_N≤1$. In every fit the carrying rate is $1/d_N-1$, the mass at zero is $d_0/d_N$,
and the mass at each positive $i≤N$ is $(d_i-d_{i-1})/d_N$. Zero cost masses, adjacent
tied quotes, zero carrying cost and a one-point cost support are all allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 15.1.2, p. 268, concerns procurement
with a cost to complete. The bond-quote realizability and identification are proved here. -/
theorem bondQuotes (N : ℕ) (B : ℕ → ℝ) :
    let d := fun i => B (i + 1) - B i; let top := d N
    let P := fun i => (d i - (if i=0 then 0 else d (i - 1))) / top
    let fits := fun r (p : ℕ → ℝ) => 0 ≤ r ∧ (∀ i ≤ N, 0 ≤ p i) ∧
      (∑ i ∈ range (N + 1), p i)=1 ∧ ∀ t ≤ N + 1, optionMargin p t=(1 + r) * B t
    let shape := B 0=0 ∧ 0 ≤ d 0 ∧ (∀ i < N, d i ≤ d (i + 1)) ∧ top ∈ Set.Ioc 0 1
    ((∃ r p, fits r p) ↔ shape) ∧ ∀ r p, fits r p ↔
      shape ∧ r=top⁻¹ - 1 ∧ ∀ i ≤ N, p i=P i := by
  intro d top P fits shape
  have inc (p : ℕ → ℝ) t : optionMargin p (t + 1) - optionMargin p t=∑ i ∈ range (t + 1), p i := by
    dsimp [optionMargin]; rw [sum_range_succ, sum_range_succ p]; push_cast
    rw [show (∑ i ∈ range t, p i * ((t : ℝ) + 1 - i))=
        (∑ i ∈ range t, p i * ((t : ℝ) - i))+∑ i ∈ range t, p i by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring]; ring
  have necessary r p (fit : fits r p) : shape ∧ r=top⁻¹ - 1 ∧ ∀ i ≤ N, p i=P i := by
    obtain ⟨nr, np, tot, price⟩ := fit; have den : 0 < 1 + r := by linarith
    have cdf i (hi : i ≤ N) : (1 + r) * d i=∑ k ∈ range (i + 1), p k := by
      dsimp [d]; linarith only [inc p i, price i (by omega), price (i + 1) (by omega)]
    have peak := cdf N le_rfl; rw [tot] at peak; change (1 + r) * top=1 at peak
    have tp : 0 < top := pos_of_mul_pos_right (peak.symm ▸ zero_lt_one) den.le
    have inv : r=top⁻¹ - 1 := by
      have e := (eq_div_iff tp.ne').2 peak; simpa using (show r=1 / top - 1 by linarith only [e])
    have atom i (hi : i ≤ N) : (1 + r) * (d i - (if i=0 then 0 else d (i - 1)))=p i := by
      cases i with
      | zero => simpa using cdf 0 (Nat.zero_le N)
      | succ j => have v := cdf (j + 1) hi; rw [sum_range_succ] at v
                  simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
                  linarith only [v, cdf j (by omega)]
    have z := price 0 (by omega); simp [optionMargin] at z
    refine ⟨⟨z.resolve_left den.ne', ?_, ?_, ?_, ?_⟩, inv, ?_⟩
    · have e := cdf 0 (Nat.zero_le _); simp at e
      exact nonneg_of_mul_nonneg_right (e.symm ▸ np 0 (Nat.zero_le _)) den
    · intro i hi; have a := atom (i + 1) (by omega); simp at a
      apply sub_nonneg.mp; exact nonneg_of_mul_nonneg_right (a.symm ▸ np _ (by omega)) den
    · exact tp
    · nlinarith only [peak, mul_nonneg nr tp.le]
    · intro i hi; apply (eq_div_iff tp.ne').2; linear_combination -top * atom i hi+
        (d i - (if i=0 then 0 else d (i - 1))) * peak
  have sufficient r p (s : shape) (rv : r=top⁻¹ - 1) (atoms : ∀ i ≤ N, p i=P i) : fits r p := by
    obtain ⟨z, first, up, tp⟩ := s; have tpos := tp.1; have D : 1 + r=1 / top := by rw [rv]; ring
    have cdf i (hi : i ≤ N) : ∑ k ∈ range (i + 1), p k=d i / top := by
      induction i with
      | zero => simp [atoms 0 (Nat.zero_le _), P]
      | succ j ih => rw [sum_range_succ, ih (by omega), atoms _ hi]; dsimp [P]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (le_div_iff₀ tpos).2 (by linarith [tp.2] : 1 * top ≤ 1); linarith only [D, h]
    · intro i hi; rw [atoms i hi]; apply div_nonneg _ tpos.le
      cases i with
      | zero => simpa using first
      | succ j => simpa using up j (by omega)
    · rw [cdf N le_rfl]; exact div_self tpos.ne'
    · intro t ht; induction t with
      | zero => simp [optionMargin, z]
      | succ j ih => have a := inc p j; rw [cdf j (by omega), ih (by omega)] at a
                     dsimp [d] at a; rw [D] at a ⊢; linear_combination a
  exact ⟨⟨fun ⟨r, p, h⟩ => (necessary r p h).1, fun s =>
    ⟨_, P, sufficient _ _ s rfl (fun _ _ => rfl)⟩⟩,
    fun r p => ⟨necessary r p, fun ⟨s, e, a⟩ => sufficient r p s e a⟩⟩

end MathlibExt.GameTheory.ContractBondCostLaw
