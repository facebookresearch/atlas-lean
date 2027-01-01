/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Half-tick bid audits and optimal unbiased grid reports -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BidRoundingAudit

open Finset

/-- **Utility summed over diagnostic rival bids.** A bidder with nonnegative integer value $v$
submits a nonnegative integer bid $b$ in a two-bidder second-price auction. Audit against each
rival threshold $1/2,3/2,\ldots,H-1/2$ once, with a common horizon $H$ that is at least $v$ and at
least every bid compared. Winning pays value minus threshold; losing pays zero. For $b≤H$ this
audit sums exactly the first $b$ terms, independently of the tie-breaking rule. This sum does not
posit a private-value prior for the rival.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.2, p. 264, asks for a rival bid
witnessing misreport loss. The equally spaced diagnostic audit is defined here. -/
def utilitySum (v b : ℕ) := ∑ j ∈ range b, ((v : ℝ) - ((j : ℝ) + 1 / 2))

private theorem sum_id (v b : ℕ) : utilitySum v b = (b : ℝ) * v - (b : ℝ) ^ 2 / 2 := by
  induction b with
  | zero => simp [utilitySum]
  | succ b ih => dsimp [utilitySum] at *; rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- **Audit loss and the exact cost of unbiased rounding.** Values and bids are nonnegative
integers. Summing over the half-tick rival reports up to a horizon that covers $v$ and every
possible bid, a bid $b$ loses $(b-v)^2/2$ relative to truthful reporting. For a lottery on
nonnegative integer reports that has mean $v$, suppose each report is either at most $l$ or at
least $h$, with $l≤v≤h$. Twice its mean audit loss equals $(v-l)(h-v)$ plus the mean of
$(b-l)(b-h)$. This second term is nonnegative, and is zero precisely when all positive-mass reports
are at the two bracketing prices. The result includes a truthful available tick.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the second-price
rule. The audit identity, rounding bound and support characterization are proved here. -/
theorem audit {I : Type*} [Fintype I] (b : I → ℕ) (p : I → ℝ) (v l h : ℕ)
    (np : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1) (mean : (∑ i, p i * (b i : ℝ)) = v)
    (lh : l ≤ h) (gap : ∀ i, b i ≤ l ∨ h ≤ b i) :
    let loss := ∑ i, p i * (utilitySum v v - utilitySum v (b i))
    let floor := ((v : ℝ) - l) * ((h : ℝ) - v)
    2 * loss = floor+∑ i, p i * ((b i : ℝ) - l) * ((b i : ℝ) - h) ∧ floor ≤ 2 * loss ∧
      (floor=2 * loss ↔ ∀ i, 0 < p i → b i=l ∨ b i=h) := by
  intro loss floor
  have point (i) : 2 * (p i * (utilitySum v v - utilitySum v (b i))) =
      p i * ((b i : ℝ) - l) * ((b i : ℝ) - h) + p i * floor+
        (p i * (b i : ℝ) - p i * v) * ((l : ℝ) + h - 2 * v) := by
    dsimp [floor]; rw [sum_id, sum_id]; ring
  have eq : 2 * loss = floor+∑ i, p i * ((b i : ℝ) - l) * ((b i : ℝ) - h) := by
    dsimp only [loss]; rw [mul_sum]; simp_rw [point, sum_add_distrib]
    rw [← sum_mul,← sum_mul, sum_sub_distrib,← sum_mul, mean, mass]; ring
  have nn (i) : 0 ≤ p i * ((b i : ℝ) - l) * ((b i : ℝ) - h) := by
    rw [mul_assoc]; apply mul_nonneg (np i); rcases gap i with a|a
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast a))
        (sub_nonpos.mpr (by exact_mod_cast a.trans lh))
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast lh.trans a))
        (sub_nonneg.mpr (by exact_mod_cast a))
  refine ⟨eq, by linarith [sum_nonneg (s := univ) fun i _ => nn i], ?_⟩
  rw [eq]; constructor
  · intro z; have zero : (∑ i, p i * ((b i : ℝ) - l) * ((b i : ℝ) - h))=0 := by linarith
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 zero
    intro i pi; have h := each i (mem_univ _); rcases mul_eq_zero.mp h with h | h
    · left; exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pi.ne')
    · right; exact_mod_cast sub_eq_zero.mp h
  · intro z; have e (i) : p i * ((b i : ℝ) - l) * ((b i : ℝ) - h)=0 := by
      by_cases pp : p i=0
      · simp [pp]
      · rcases z i (lt_of_le_of_ne (np i) (Ne.symm pp)) with h | h <;> simp [h]
    simp_rw [e]; simp

/-- **A least-loss reporting lottery on a sparse menu.** Let $l<h$ be available nonnegative
integer bids bracketing the nonnegative integer value $v$, and let the audit horizon cover $v$ and
every available bid. Among all unbiased laws on a finite menu that includes the
two brackets but no intervening bid, half the product of the two bracket distances is the
least audit loss. It is attained by assigning masses $(h-v)/(h-l)$ and $(v-l)/(h-l)$ to
the two brackets. If $v$ equals an available bracket, truthful bidding incurs zero loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 14.2, p. 264, asks about a single
misreport. The optimal randomized sparse-menu audit is proved here. -/
theorem attain {I : Type*} [Fintype I] (b : I → ℕ) (i j : I) (v : ℕ)
    (lo : b i ≤ v) (hi : v ≤ b j) (sep : b i < b j) (gap : ∀ k, b k ≤ b i ∨ b j ≤ b k) :
    let f := fun p : I → ℝ => ∑ k, p k * (utilitySum v v - utilitySum v (b k))
    IsLeast {z : ℝ | ∃ p, (∀ k, 0 ≤ p k) ∧ (∑ k, p k)=1 ∧ (∑ k, p k * (b k : ℝ))=v ∧ f p=z}
      (((v : ℝ) - b i) * ((b j : ℝ) - v) / 2) := by
  classical
  intro f; let l : ℝ := b i; let h : ℝ := b j; let t := (h - v) / (h - l)
  have d : l < h := by dsimp [l, h]; exact_mod_cast sep
  have a : l ≤ v := by dsimp [l]; exact_mod_cast lo
  have B : (v : ℝ) ≤ h := by dsimp [h]; exact_mod_cast hi
  have pn : 0 ≤ t := div_nonneg (sub_nonneg.mpr B) (sub_pos.mpr d).le
  have cap : t ≤ 1 := (div_le_one (sub_pos.mpr d)).2 (by linarith)
  have id : t * (h - l) = h - v := div_mul_cancel₀ _ (sub_pos.mpr d).ne'
  let p := fun k => (if k=i then t else 0) + (if k=j then 1 - t else 0)
  have nn k : 0 ≤ p k := by dsimp [p]; split_ifs <;> linarith
  have mix (g : I → ℝ) : (∑ k, p k * g k) = t * g i + (1 - t) * g j := by
    dsimp [p]; simp_rw [add_mul, ite_mul, zero_mul, sum_add_distrib]; simp
  have mass : (∑ k, p k)=1 := by simpa using mix (fun _ => 1)
  have mean : (∑ k, p k * (b k : ℝ))=v := by rw [mix]; change t * l + (1 - t) * h=v; linarith
  have hit := (audit b p v (b i) (b j) nn mass mean sep.le gap).2.2.mpr (by
    intro k pk; by_cases e : k=i
    · exact Or.inl (e ▸ rfl)
    · by_cases q : k=j
      · exact Or.inr (q ▸ rfl)
      · simp [p, e, q] at pk)
  refine ⟨⟨p, nn, mass, mean, by dsimp only [f]; linarith⟩, ?_⟩
  rintro _ ⟨q, nq, s, m, rfl⟩; have v := (audit b q v (b i) (b j) nq s m sep.le gap).2.1
  dsimp only [f]; linarith

end MathlibExt.GameTheory.BidRoundingAudit
