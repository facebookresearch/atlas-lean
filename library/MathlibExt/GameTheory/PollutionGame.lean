/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.GameTheory.PollutionGame

/-- **Expected water and treatment cost.** The rates $p,q,r$ are independent probabilities of
purifying, $p$ for the focal firm and $q,r$ for its two rivals. The focal firm pays one when it
purifies. It also incurs cost three if at least two
firms pollute: when it purifies this requires both rivals to pollute, and when it pollutes
this requires at least one rival to pollute.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §4.3, Example 4.3.2, pp. 82–85, gives the pure action costs
(negatives of utilities) and analyzes independent purification probabilities. The real polynomial
here extends the expected-cost expression outside the probability interval only algebraically. -/
noncomputable def cost (p q r : ℝ) : ℝ :=
  p * (1 + 3 * (1-q) * (1-r)) + (1-p) * 3 * (1-q*r)

/-- **Equilibrium purification rates.** Each of the three firms chooses an independent
randomization. Holding the other two rates fixed, no replacement probability for the focal
firm can lower its expected cost.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §4.3, Definition 4.3.5, p. 83, defines mixed Nash
equilibrium by unilateral payoff comparisons. Example 4.3.2, pp. 82–85, uses costs of purification
and pollution; the three interval-valued cost-minimization tests are the encoding here. -/
def IsEquilibrium (p q r : unitInterval) : Prop :=
  (∀ s : unitInterval, cost p q r ≤ cost s q r) ∧
    (∀ s : unitInterval, cost q p r ≤ cost s p r) ∧
    (∀ s : unitInterval, cost r p q ≤ cost s p q)

private abbrev gain (q r : ℝ) := 3*(q+r-2*q*r)-1
private abbrev stable (p q r : ℝ) := (0 < p → 0 ≤ gain q r) ∧ (p < 1 → gain q r ≤ 0)

private theorem best_iff (p q r : unitInterval) :
    (∀ s : unitInterval, cost p q r ≤ cost s q r) ↔ stable p q r := by
  have hd (s : unitInterval) : cost s q r - cost p q r = ((p:ℝ)-s) * gain q r := by
    unfold cost gain; ring
  constructor
  · intro h; constructor
    · intro hp; have h0 := sub_nonneg.mpr (h 0); rw [hd] at h0
      exact nonneg_of_mul_nonneg_right h0 (by simpa using hp)
    · intro hp; have h1 := sub_nonneg.mpr (h 1); rw [hd] at h1
      exact nonpos_of_mul_nonneg_right h1 (by simpa using sub_neg.mpr hp)
  · rintro ⟨h0,h1⟩ s; rw [← sub_nonneg, hd]
    rcases le_total (s:ℝ) p with h | h
    · rcases eq_or_lt_of_le h with h | h
      · rw [h, sub_self, zero_mul]
      · exact mul_nonneg (sub_nonneg.mpr h.le) (h0 (s.2.1.trans_lt h))
    · rcases eq_or_lt_of_le h with h | h
      · rw [h, sub_self, zero_mul]
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) (h1 (h.trans_le s.2.2))

private theorem roots (x : ℝ) :
    gain x x = 0 ↔ x = (3 - Real.sqrt 3)/6 ∨ x = (3 + Real.sqrt 3)/6 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  dsimp [gain]; constructor
  · intro hx
    have hprod : (6*x-(3-Real.sqrt 3))*(6*x-(3+Real.sqrt 3)) = 0 := by nlinarith only [hx,h]
    rcases mul_eq_zero.mp hprod with e | e
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> nlinarith only [h]

private theorem classify {p q r : ℝ} (hp : 0 ≤ p) (hr : r ≤ 1) (hpq : p ≤ q) (hqr : q ≤ r)
    (a : stable p q r) (b : stable q p r) (c : stable r p q) :
    (p=0 ∧ q=0 ∧ r=0) ∨ (p=0 ∧ q=1 ∧ r=1) ∨ (p=2/3 ∧ q=2/3 ∧ r=1) ∨
      (p=q ∧ q=r ∧ (p=(3-Real.sqrt 3)/6 ∨ p=(3+Real.sqrt 3)/6)) := by
  by_cases hp0 : p = 0
  · subst p
    by_cases hr0 : r = 0
    · exact Or.inl ⟨rfl, by linarith, hr0⟩
    by_cases hq1 : q = 1
    · exact Or.inr (Or.inl ⟨rfl,hq1,by linarith⟩)
    exfalso
    have cr := c.1 (by grind); have qb := b.2 (by grind)
    dsimp [gain] at cr qb
    have eq1 : q = 1/3 := by linarith
    have eq2 : r = 1/3 := by linarith
    have bad := a.2 (by norm_num); rw [eq1,eq2] at bad; norm_num [gain] at bad
  · have pp : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    by_cases hr1 : r = 1
    · subst r
      have q1 : q < 1 := by
        by_contra! nq; have eq : q = 1 := by linarith
        have h := a.1 pp; rw [eq] at h; norm_num [gain] at h
      have qa := le_antisymm (a.2 (hpq.trans_lt q1)) (a.1 pp)
      have pb := le_antisymm (b.2 q1) (b.1 (pp.trans_le hpq))
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp [gain] at pb; linarith,
        by dsimp [gain] at qa; linarith, rfl⟩))
    · have rr : r < 1 := lt_of_le_of_ne hr hr1
      have s₁ := le_antisymm (a.2 (hpq.trans hqr |>.trans_lt rr)) (a.1 pp)
      have s₂ := le_antisymm (b.2 (hqr.trans_lt rr)) (b.1 (pp.trans_le hpq))
      have s₃ := le_antisymm (c.2 rr) (c.1 (pp.trans_le (hpq.trans hqr)))
      dsimp [gain] at s₁ s₂ s₃
      have nq : 1-2*q ≠ 0 := by
        intro h
        have hq : q = 1/2 := by linarith
        rw [hq] at s₁; linarith
      have hpr : p = r := by
        have eq : (p-r)*(1-2*q)=0 := by linarith only [s₁,s₃]
        exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nq)
      have pq : p=q := by linarith
      have qr : q=r := by linarith
      subst q; subst r
      exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,(roots p).mp s₁⟩))

/-- **Classification of the three-firm equilibria.** Listing purification probabilities in
ascending order gives five possibilities: $(0,0,0)$, $(0,1,1)$, $(2/3,2/3,1)$, and the two
constant triples with rate $(3\pm\sqrt{3})/6$. Including assignments to named firms yields
four pure profiles, three partially mixed profiles and two fully mixed profiles.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
Authors’ version of 13 December 2016, §4.3, Example 4.3.2 and equations (4.2)–(4.4), pp. 82–85.
The analysis lists the pure, partly mixed and fully mixed equilibria, including the two common
interior purification rates. Their sorted if-and-only-if formulation is proved here. -/
theorem equilibrium_iff_sorted (p q r : unitInterval) (hpq : p ≤ q) (hqr : q ≤ r) :
    IsEquilibrium p q r ↔ ((p:ℝ)=0 ∧ (q:ℝ)=0 ∧ (r:ℝ)=0) ∨
      ((p:ℝ)=0 ∧ (q:ℝ)=1 ∧ (r:ℝ)=1) ∨ ((p:ℝ)=2/3 ∧ (q:ℝ)=2/3 ∧ (r:ℝ)=1) ∨
      ((p:ℝ)=q ∧ (q:ℝ)=r ∧ ((p:ℝ)=(3-Real.sqrt 3)/6 ∨ (p:ℝ)=(3+Real.sqrt 3)/6)) := by
  simp only [IsEquilibrium, best_iff]
  constructor
  · rintro ⟨a,b,c⟩; exact classify p.2.1 r.2.2 hpq hqr a b c
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩)
    all_goals try { rw [a,b,c]; norm_num [stable, gain] }
    have h := (roots _).mpr c
    rw [← b, ← a]; simp [stable,h]

private theorem cost_comm (p q r : ℝ) : cost p q r = cost p r q := by unfold cost; ring

/-- **Relabelling the firms.** Interchanging two firms or cycling the three purification
probabilities preserves equilibrium. Together, these permutations allow the rates to be
examined in ascending order.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §4.3, Example 4.3.2, pp. 82–85, for the symmetric
pollution model; invariance under these generators is proved here. -/
theorem equilibrium_relabel (p q r : unitInterval) :
    (IsEquilibrium p q r ↔ IsEquilibrium q p r) ∧ (IsEquilibrium p q r ↔ IsEquilibrium q r p) := by
  have swap (a b c : unitInterval) (h : IsEquilibrium a b c) : IsEquilibrium b a c := by
    refine ⟨h.2.1, h.1, fun s => ?_⟩
    simpa only [cost_comm _ (a:ℝ) (b:ℝ)] using h.2.2 s
  have cyc (a b c : unitInterval) (h : IsEquilibrium a b c) : IsEquilibrium b c a := by
    refine ⟨fun s => ?_, fun s => ?_, h.1⟩
    · simpa only [cost_comm _ (a:ℝ) (c:ℝ)] using h.2.1 s
    · simpa only [cost_comm _ (a:ℝ) (b:ℝ)] using h.2.2 s
  exact ⟨⟨swap _ _ _, swap _ _ _⟩, ⟨cyc _ _ _, fun h => cyc _ _ _ (cyc _ _ _ h)⟩⟩

end MathlibExt.GameTheory.PollutionGame
