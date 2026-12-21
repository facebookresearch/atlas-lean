/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionVCG
import Mathlib.Tactic

/-! # Pivot revenue when a second unit bidder enters -/

@[expose] public section
namespace MathlibExt.GameTheory.PackageEntryRevenue

/-- **Total pivot revenue for two licenses.** The package bidder values the pair at $a$ and
one license at zero. Two other bidders want at most one license each, with values $b,c≥0$.
For $a≥0$, efficient welfare is $\max(a,b+c)$. Each pivot charge equals the best welfare
without that bidder minus the other bidders' welfare in the chosen allocation. Summing the
three charges subtracts twice the original welfare from the three deletion welfares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, gives a unit-value
example with two licenses. The arbitrary-value deletion formula is defined here; for nonnegative
values `revenue_eq_vcgPayment` proves that it is the total VCG payment on `profile a b c`. -/
def revenue (a b c : ℝ) := b + c + max a c + max a b - 2 * max a (b + c)

open MechanismDesign.CombinatorialAuction Finset in
/-- **The two-license bid profile.** Three bidders and two items: bidder 0 values the pair at
$a$ and every smaller bundle at zero; bidders 1 and 2 value every nonempty bundle at $b$ and
$c$ respectively, and the empty bundle at zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, with arbitrary values in place of
the example's. -/
noncomputable def profile (a b c : ℝ) : Fin 3 → Finset (Fin 2) → ℝ := fun i S =>
  if i = 0 then (if S = univ then a else 0)
  else if i = 1 then (if S.Nonempty then b else 0) else (if S.Nonempty then c else 0)

open MechanismDesign.CombinatorialAuction Finset in
private lemma ofOwner_bundle (f : Fin 2 → Option (Fin 3)) (i : Fin 3) :
    (Allocation.ofOwner f).bundle i = univ.filter fun m => f m = some i := by
  ext m; simp [Allocation.mem_ofOwner]

open MechanismDesign.CombinatorialAuction Finset in
private lemma maxWelfare_profile (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    maxWelfare (profile a b c) = max a (b + c) := by
  have val (A : Allocation (Fin 3) (Fin 2)) : ∑ i, profile a b c i (A.bundle i) =
      (if A.bundle 0 = univ then a else 0) + (if (A.bundle 1).Nonempty then b else 0) +
        (if (A.bundle 2).Nonempty then c else 0) := by
    simp [Fin.sum_univ_three, profile]
  apply le_antisymm
  · refine sup'_le _ _ fun A _ => ?_
    rw [val]
    by_cases h0 : A.bundle 0 = univ
    · have e (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : A.bundle j = ∅ :=
        eq_empty_of_forall_notMem fun x hx =>
          disjoint_left.mp (A.disjoint_bundle hj) (h0 ▸ mem_univ x) hx
      simp only [h0, e 1 (by decide), e 2 (by decide), ↓reduceIte]
      simp
    · have h1 : (if (A.bundle 1).Nonempty then b else 0) ≤ b := by split_ifs <;> linarith
      have h2 : (if (A.bundle 2).Nonempty then c else 0) ≤ c := by split_ifs <;> linarith
      simp only [h0, ↓reduceIte]
      linarith [le_max_right a (b + c)]
  · apply max_le
    · let A : Allocation (Fin 3) (Fin 2) := Allocation.ofOwner fun _ => some 0
      have e0 : A.bundle 0 = univ := by rw [ofOwner_bundle]; decide
      have e1 : A.bundle 1 = ∅ := by rw [ofOwner_bundle]; decide
      have e2 : A.bundle 2 = ∅ := by rw [ofOwner_bundle]; decide
      have w := welfare_le_maxWelfare (profile a b c) A
      rw [val, e0, e1, e2] at w
      simpa using w
    · let A : Allocation (Fin 3) (Fin 2) :=
        Allocation.ofOwner fun m => some (if m = 0 then 1 else 2)
      have e0 : A.bundle 0 = ∅ := by rw [ofOwner_bundle]; decide
      have e1 : A.bundle 1 = {0} := by rw [ofOwner_bundle]; decide
      have e2 : A.bundle 2 = {1} := by rw [ofOwner_bundle]; decide
      have ne : (∅ : Finset (Fin 2)) ≠ univ := by decide
      have w := welfare_le_maxWelfare (profile a b c) A
      rw [val, e0, e1, e2] at w
      simp only [ne, ↓reduceIte] at w
      simpa using w

open MechanismDesign.CombinatorialAuction Finset in
/-- **`revenue` is the total VCG payment.** For real $a$ and nonnegative $b,c$, the three VCG
(Clarke pivot) payments of the combinatorial-auction mechanism `vcgPayment` on the bid profile
`profile a b c` sum to `revenue a b c`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 16.2.3 and (16.1), p. 290, define the pivot
payments; the closed form is derived here. -/
theorem revenue_eq_vcgPayment (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∑ i, vcgPayment (profile a b c) i = revenue a b c := by
  have pay (i : Fin 3) : vcgPayment (profile a b c) i =
      maxWelfare (Function.update (profile a b c) i 0) -
        ∑ j ∈ univ.erase i, profile a b c j ((allocate (profile a b c)).bundle j) := by
    rw [vcgPayment_eq, ← clarkePivot_eq_maxWelfare_others,
      clarkePivot_eq_maxWelfare_update_zero]
  have u0 : Function.update (profile a b c) 0 0 = profile 0 b c := by
    funext i S; fin_cases i <;> simp [profile]
  have u1 : Function.update (profile a b c) 1 0 = profile a 0 c := by
    funext i S; fin_cases i <;> simp [profile]
  have u2 : Function.update (profile a b c) 2 0 = profile a b 0 := by
    funext i S; fin_cases i <;> simp [profile]
  have W := welfare_allocate (profile a b c)
  rw [maxWelfare_profile a b c hb hc] at W
  simp only [Fin.sum_univ_three, pay, u0, u1, u2, sum_erase_eq_sub (mem_univ _)]
  rw [maxWelfare_profile 0 b c hb hc, maxWelfare_profile a 0 c le_rfl hc,
    maxWelfare_profile a b 0 hb le_rfl]
  rw [Fin.sum_univ_three] at W
  unfold revenue
  rw [max_eq_right (add_nonneg hb hc), zero_add, add_zero]
  linarith

/-- **Entry and the revenue peak.** For nonnegative bids, while the package weakly wins, pivot
revenue equals the sum of both unit bids. When $a\le b+c$, pivot revenue is
$(a-b)_++(a-c)_+$, where $x_+=\max(0,x)$. At an efficient tie the
two formulas agree. Holding $a,b$ fixed, the maximum entry revenue is $a$, attained at
$c=(a-b)_+$. Entry with zero value gives $\min(a,b)$ and every entrant bidding at least $a$
gives the same revenue $(a-b)_+$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, states the drop from one
billion to zero at its specified bids. The revenue branches, tie case and peak are proved here. -/
theorem entry_curve (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    revenue a b 0 = min a b ∧ revenue a b (max 0 (a - b)) = a ∧
    IsGreatest {z : ℝ | ∃ c ≥ 0, z = revenue a b c} a ∧ ∀ c ≥ 0,
      (b + c ≤ a → revenue a b c = b + c) ∧
      (a ≤ b + c → revenue a b c = max 0 (a - b) + max 0 (a - c)) ∧
      (a ≤ c → revenue a b c = max 0 (a - b)) := by
  have branches (c : ℝ) (hc : 0 ≤ c) :
      (b + c ≤ a → revenue a b c = b + c) ∧
      (a ≤ b + c → revenue a b c = max 0 (a - b) + max 0 (a - c)) ∧
      (a ≤ c → revenue a b c = max 0 (a - b)) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> unfold revenue <;>
      simp only [max_def] <;> split_ifs <;> linarith
  have peak : revenue a b (max 0 (a - b)) = a := by
    unfold revenue; simp only [max_def]; split_ifs <;> linarith
  refine ⟨?_, peak,⟨⟨_, le_max_left .., peak.symm⟩, ?_⟩, branches⟩
  · unfold revenue; simp only [max_def, min_def]; split_ifs <;> linarith
  · rintro _ ⟨c, hc, rfl⟩; unfold revenue; simp only [max_def]; split_ifs <;> linarith

/-- **When a strong entrant lowers receipts.** With a nonnegative package value $a$, incumbent
unit value $b≥0$ and entrant value $c≥a$, seller receipts are strictly less than without
entry exactly when $a>0$ and $2b>a$, and $a$ minus the revenue equals $\min(a,b)$ (that $a$ is
the largest entry revenue is proved in `entry_curve`). These statements include zero values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.8, p. 292, gives one participation
reversal. The interval of incumbent bids yielding a strict reversal and the loss are proved here. -/
theorem strong_entrant (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a ≤ c) :
    (revenue a b c < revenue a b 0 ↔ 0 < a ∧ a < 2 * b) ∧ a - revenue a b c = min a b := by
  obtain ⟨baseline, _, _, curve⟩ := entry_curve a b ha hb
  rw [(curve c (ha.trans hc)).2.2 hc, baseline]; simp only [max_def, min_def]; split_ifs <;> grind

end MathlibExt.GameTheory.PackageEntryRevenue
