/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Rejection bonds and school placement -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RejectionBondPlacement

/-- **An applicant's expected payoff with a forfeitable rejection bond.** There are
$m$ seats of common value $V$. With $k$ applications, the school admits everyone if
places suffice, and otherwise chooses a uniform set of $m$ successful applicants.
Admitted students recover the whole bond; a rejected applicant loses $b$, receives
no seat and cannot return to an outside placement. Outside payoffs below accrue
only to those who never applied. The value at an empty pool is the uncrowded rate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares the payoffs
from unilateral choices. The admission lottery and bond are specified here. -/
def award (m k : ℕ) (V b : ℝ) :=
  if k≤m then V else (m : ℝ) / k * V - (1 - (m : ℝ) / k) * b

/-- **Higher rejection bonds can destroy placement selection without collecting any revenue.**
There are $m>0$ students in each of two groups, with outside options $0≤L<H<V$.
Take a nonnegative rejection bond $b$ strictly above $mV-(m+1)H$. Every pure
entry equilibrium fills the $m$ seats without rejection. Below $mV-(m+1)L$, exactly
the group with the lower outside option applies. At or above that second cutoff,
every split of $m$ seats between the groups is an equilibrium, with a welfare loss
of $j(H-L)$ relative to efficient assignment if $j$ high-outside-option students
apply. Equilibrium allows indifference. The maximum loss is attained when all $m$
entrants come from the high group; the bond is never collected at either extreme.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns mutual
best responses. The two bond cutoffs and attainable placement losses are derived here. -/
theorem placement (m : ℕ) (capacity : 0 < m) (L H V b : ℝ)
    (values : 0 ≤ L ∧ L < H ∧ H < V) (cash : 0 ≤ b)
    (hold : (m : ℝ) * V - (m + 1) * H < b) :
    let D := (m : ℝ) * V - (m + 1) * L
    let eq := fun i j : ℕ => i ≤ m ∧ j ≤ m ∧ (0 < i → L ≤ award m (i + j) V b) ∧
      (0 < j → H ≤ award m (i + j) V b) ∧ (i < m → award m (i + j + 1) V b ≤ L) ∧
      (j < m → award m (i + j + 1) V b ≤ H)
    let W := fun i j : ℕ => ((i + j : ℕ) : ℝ) * award m (i + j) V b
      + ((m - i : ℕ) : ℝ) * L + ((m - j : ℕ) : ℝ) * H
    (∀ i j, eq i j ↔ i + j = m ∧ (j = 0 ∨ D ≤ b)) ∧
      (∀ i j, eq i j → W m 0 - W i j = (j : ℝ) * (H - L)) ∧ (eq 0 m ↔ D ≤ b) := by
  intro D eq W
  have mp : 0 < (m : ℝ) := by exact_mod_cast capacity
  have one : (0 : ℝ) < m + 1 := by positivity
  have vpos : 0 < V + b := by linarith only [values.1, values.2.1, values.2.2, cash]
  have clear k (le : k ≤ m) : award m k V b = V := by simp [award, le]
  have crowded k (gt : m < k) : award m k V b = ((m : ℝ) * (V + b)) / k - b := by
    dsimp [award]; simp only [Nat.not_le_of_lt gt,↓reduceIte]; ring
  have border : award m (m + 1) V b < H ∧ (award m (m + 1) V b ≤ L ↔ D ≤ b) := by
    rw [crowded _ (by omega), Nat.cast_add_one]; constructor
    · apply sub_lt_iff_lt_add.mpr; apply (div_lt_iff₀ one).2; nlinarith only [hold]
    · rw [sub_le_iff_le_add, div_le_iff₀ one]; dsimp [D]
      constructor <;> intro h <;> nlinarith only [h]
  have mono k (gt : m < k) : award m k V b ≤ award m (m + 1) V b := by
    rw [crowded k gt, crowded _ (by omega), Nat.cast_add_one]; apply sub_le_sub_right
    apply div_le_div_of_nonneg_left (mul_nonneg mp.le vpos.le) one
    exact_mod_cast (show m + 1 ≤ k by omega)
  have law i j : eq i j ↔ i + j = m ∧ (j = 0 ∨ D ≤ b) := by
    constructor
    · rintro ⟨ci, cj, _, hj, lo, _⟩
      have size : i + j = m := by
        rcases lt_trichotomy (i + j) m with low|same|big
        · have e := lo (by omega); rw [clear _ (by omega)] at e
          linarith only [values.2.1, values.2.2, e]
        · exact same
        · have u := hj (by omega); exact ((mono _ big).trans_lt border.1).not_ge u |>.elim
      refine ⟨size, ?_⟩; by_cases no : j = 0
      · exact Or.inl no
      · have v := lo (by omega); rw [size] at v; exact Or.inr (border.2.1 v)
    · rintro ⟨size, cases⟩; refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro _; rw [size, clear m le_rfl]; exact values.2.1.le.trans values.2.2.le
      · intro _; rw [size, clear m le_rfl]; exact values.2.2.le
      · intro less; rw [size]; apply border.2.2; rcases cases with h | h; exacts [by omega, h]
      · intro _; rw [size]; exact border.1.le
  refine ⟨law, ?_, ?_⟩
  · intro i j ok; have s := ((law i j).1 ok).1; have eq : m - i = j := by omega
    have c : j ≤ m := by omega
    dsimp [W]
    simp only [s, clear m le_rfl, eq, Nat.cast_sub c, Nat.sub_self,
      Nat.cast_zero, zero_mul, add_zero]; ring
  · rw [law]; simp [Nat.ne_of_gt capacity]

end MathlibExt.GameTheory.RejectionBondPlacement
