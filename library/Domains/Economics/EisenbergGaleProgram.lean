/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket
public import MathlibExt.Analysis.Convex.LagrangeDuality
import Domains.Economics.FisherEquilibriumExistence
import Domains.Economics.FisherEquilibriumGeometry

/-!
# The Eisenberg–Gale program and its Lagrange multipliers

For a linear Fisher market, the Eisenberg–Gale program maximizes
`∑ i, budget i * log (utility i ⬝ᵥ x i)` over the nonnegative allocations `x` that hand out at
most one unit of each good. This file states the whole Eisenberg–Gale theorem for the program:
its optimal solutions together with its optimal Lagrange multipliers are the market equilibria,
the equilibrium allocations form a convex set, and the equilibrium utilities and prices are
unique.

The program is written as the minimization of `-∑ i, budget i * log (utility i ⬝ᵥ x i)` over the
nonnegative allocations giving every buyer positive utility, subject to
`∑ i, x i j - 1 ≤ 0` for every good `j`. Its Lagrangian, dual function and dual value are those
of `MathlibExt.Analysis.Convex.LagrangeDuality`, with one multiplier per good.

## Main definition

* `LinearFisherMarket.IsEisenbergGaleMultiplier`: the optimal Lagrange multipliers.

## Main statements

* `LinearFisherMarket.IsEquilibrium.isEisenbergGaleMultiplier`: equilibrium prices are optimal
  multipliers.
* `LinearFisherMarket.eisenbergGale_program`: the Eisenberg–Gale theorem.

## References

* [V. V. Vazirani, *Combinatorial algorithms for market equilibria*, in *Algorithmic Game Theory*
  (§5.2, program (5.1) and Theorem 5.1)][nisan2007algorithmic]
* [D. Chakrabarty, N. Devanur and V. V. Vazirani, *Rationality and strongly polynomial solvability
  of Eisenberg–Gale markets with two agents* (§2.1, program (4) and
  Theorem 2.1)][chakrabartyDevanurVaziraniEG2]
* E. Eisenberg and D. Gale, *Consensus of subjective probabilities: the pari-mutuel method*,
  Ann. Math. Statist. 30 (1959), 165–168.
-/

@[expose] public section

namespace MathlibExt.Economics

open Matrix MathlibExt.Analysis.Convex.LagrangeDuality

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]

/-- **Optimal Lagrange multipliers of the Eisenberg–Gale program.** The program is to minimize
`-∑ i, budget i * log (utility i ⬝ᵥ x i)` over the nonnegative allocations `x` giving every buyer
positive utility, subject to `∑ i, x i j - 1 ≤ 0` for every good `j`. A vector `p` with one entry
for each good is an optimal multiplier vector of these constraints if `p j ≥ 0` for every `j` and
the Lagrange dual function at `p`, the infimum over those allocations of
`-∑ i, budget i * log (utility i ⬝ᵥ x i) + ∑ j, p j * (∑ i, x i j - 1)`, is the dual optimal value,
its supremum over all nonnegative multiplier vectors. -/
def IsEisenbergGaleMultiplier (M : LinearFisherMarket B G) (p : G → ℝ) : Prop :=
  let D : Set (B → G → ℝ) := {x | (∀ i j, 0 ≤ x i j) ∧ ∀ i, 0 < M.utility i ⬝ᵥ x i}
  let f₀ : (B → G → ℝ) → ℝ := fun x => -M.eisenbergGaleObjective x
  let f : G → (B → G → ℝ) → ℝ := fun j x => ∑ i, x i j - 1
  0 ≤ p ∧ dualFunction D f₀ f p = dualValue D f₀ f

variable {M : LinearFisherMarket B G}

/-- The Lagrangian of the Eisenberg–Gale program. -/
private noncomputable def lag (M : LinearFisherMarket B G) (x : B → G → ℝ) (p : G → ℝ) : ℝ :=
  lagrangian (fun x => -M.eisenbergGaleObjective x) (fun j x => ∑ i, x i j - 1) x p

private theorem lag_eq (x : B → G → ℝ) (p : G → ℝ) :
    lag M x p = -M.eisenbergGaleObjective x + ∑ j, p j * (∑ i, x i j - 1) := rfl

/-- At equilibrium prices the Lagrangian is at least the value of the program. -/
private theorem IsEquilibrium.neg_objective_le_lag {q : G → ℝ} {y z : B → G → ℝ}
    (h : M.IsEquilibrium q y) (hz : ∀ i j, 0 ≤ z i j) (hzu : ∀ i, 0 < M.utility i ⬝ᵥ z i) :
    -M.eisenbergGaleObjective y ≤ lag M z q := by
  have hterm (i) : M.budget i * Real.log (M.utility i ⬝ᵥ z i) ≤
      M.budget i * Real.log (M.utility i ⬝ᵥ y i) + (∑ j, q j * z i j - M.budget i) := by
    have hU := h.utility_pos i
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hzu i) hU)
    rw [Real.log_div (hzu i).ne' hU.ne'] at hlog
    have h₁ := mul_le_mul_of_nonneg_left hlog (M.budget_pos i).le
    have h₂ : M.budget i * (M.utility i ⬝ᵥ z i / M.utility i ⬝ᵥ y i) ≤ ∑ j, q j * z i j := by
      rw [← mul_div_assoc, div_le_iff₀ hU, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have := mul_le_mul_of_nonneg_right (h.budget_mul_utility_le i j) (hz i j)
      linarith
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  rw [lag_eq]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.sum_price_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold eisenbergGaleObjective
  linarith

/-- The dual optimal value is the value of the program. -/
private theorem IsEisenbergGaleOptimal.dualValue_eq {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    dualValue {x | (∀ i j, 0 ≤ x i j) ∧ ∀ i, 0 < M.utility i ⬝ᵥ x i}
      (fun x => -M.eisenbergGaleObjective x) (fun j x => ∑ i, x i j - 1) =
        ((-M.eisenbergGaleObjective x : ℝ) : EReal) := by
  obtain ⟨q, hq⟩ := hx.exists_isEquilibrium
  refine le_antisymm (iSup₂_le fun μ hμ => dualFunction_le_of_feasible hμ ⟨hx.1.1, hx.2.1⟩
    fun j => sub_nonpos.2 (hx.1.2 j)) ?_
  refine le_trans (le_iInf₂ fun z hz => ?_) (le_iSup₂ (f := fun μ _ => dualFunction _ _ _ μ) q
    (fun j => hq.1 j))
  exact EReal.coe_le_coe_iff.2 (hq.neg_objective_le_lag hz.1 hz.2)

/-- **Equilibrium prices are optimal multipliers** of the Eisenberg–Gale program. -/
theorem IsEquilibrium.isEisenbergGaleMultiplier {p : G → ℝ} {x : B → G → ℝ}
    (h : M.IsEquilibrium p x) : M.IsEisenbergGaleMultiplier p := by
  refine ⟨h.1, le_antisymm (le_iSup₂ (f := fun μ _ => dualFunction _ _ _ μ) p h.1) ?_⟩
  rw [h.isEisenbergGaleOptimal.dualValue_eq]
  exact le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 (h.neg_objective_le_lag hz.1 hz.2)

/-- At an optimal solution, optimal multipliers bound the marginal rates and add up to at most the
total budget. -/
private theorem IsEisenbergGaleMultiplier.bounds {p : G → ℝ} {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) (hp : M.IsEisenbergGaleMultiplier p) :
    (∀ i j, M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j) ∧
      ∑ j, p j ≤ ∑ i, M.budget i := by
  classical
  obtain ⟨hp0, hdual⟩ := hp
  rw [hx.dualValue_eq] at hdual
  have hlag {z : B → G → ℝ} (hz : ∀ i j, 0 ≤ z i j) (hzu : ∀ i, 0 < M.utility i ⬝ᵥ z i) :
      M.eisenbergGaleObjective z - M.eisenbergGaleObjective x ≤
        ∑ j, p j * (∑ i, z i j - 1) := by
    have h₁ : ((-M.eisenbergGaleObjective x : ℝ) : EReal) ≤ (lag M z p : ℝ) :=
      hdual.ge.trans (iInf₂_le z ⟨hz, hzu⟩)
    have h₂ := EReal.coe_le_coe_iff.1 h₁
    rw [lag_eq] at h₂
    linarith
  -- Complementary slackness.
  have hslack : ∑ j, p j * (∑ i, x i j - 1) = 0 := by
    refine le_antisymm (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hp0 j) (sub_nonpos.2 (hx.1.2 j))) ?_
    have := hlag hx.1.1 hx.2.1
    linarith
  constructor
  · intro i j
    set r := M.utility i j / (M.utility i ⬝ᵥ x i) with hr
    have hU := hx.2.1 i
    have hr0 : 0 ≤ r := div_nonneg (M.utility_nonneg i j) hU.le
    -- Giving buyer `i` a further amount `t` of good `j`.
    have key (t : ℝ) (ht : 0 < t) : M.budget i * r ≤ p j * (1 + t * r) := by
      let z : B → G → ℝ := x + Pi.single i (Pi.single j t)
      have hzi (k) : M.utility k ⬝ᵥ z k =
          M.utility k ⬝ᵥ x k + if k = i then M.utility i j * t else 0 := by
        by_cases hk : k = i
        · subst hk
          simp [z, dotProduct_add]
        · simp [z, hk]
      have hd : (0 : B → G → ℝ) ≤ Pi.single i (Pi.single j t) :=
        Pi.single_nonneg.2 (Pi.single_nonneg.2 ht.le)
      have hznn : ∀ k l, 0 ≤ z k l := fun k l => add_nonneg (hx.1.1 k l) (hd k l)
      have hzu (k) : 0 < M.utility k ⬝ᵥ z k := by
        rw [hzi]
        refine add_pos_of_pos_of_nonneg (hx.2.1 k) ?_
        split_ifs
        exacts [mul_nonneg (M.utility_nonneg i j) ht.le, le_rfl]
      have h := hlag hznn hzu
      have hobj : M.eisenbergGaleObjective z - M.eisenbergGaleObjective x =
          M.budget i * Real.log (1 + t * r) := by
        unfold eisenbergGaleObjective
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · rw [hzi, ite_eq_left rfl, ← mul_sub, ← Real.log_div (by
            have := hzu i
            rw [hzi, ite_eq_left rfl] at this
            exact this.ne') hU.ne', add_div, div_self hU.ne', hr]
          ring_nf
        · intro k _ hk
          rw [hzi, ite_eq_right hk, add_zero, sub_self]
        · simp
      have hsum : ∑ l, p l * (∑ k, z k l - 1) = p j * t := by
        have hl (l) : ∑ k, z k l = ∑ k, x k l + (Pi.single j t : G → ℝ) l := by
          simp only [z, Pi.add_apply, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk
            simp [hk]
          · simp
        simp only [hl, add_sub_right_comm, mul_add, Finset.sum_add_distrib, hslack, zero_add]
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      rw [hobj, hsum] at h
      have hpos : 0 < 1 + t * r := by positivity
      have hlog : t * r / (1 + t * r) ≤ Real.log (1 + t * r) := by
        have := Real.one_sub_inv_le_log_of_pos hpos
        refine le_of_eq_of_le ?_ this
        field_simp
        ring
      have h' := (mul_le_mul_of_nonneg_left hlog (M.budget_pos i).le).trans h
      rw [← mul_div_assoc, div_le_iff₀ hpos] at h'
      have : t * (M.budget i * r) ≤ t * (p j * (1 + t * r)) := by linarith
      exact le_of_mul_le_mul_left this ht
    rw [mul_div_assoc, ← hr]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpr : 0 ≤ p j * r := mul_nonneg (hp0 j) hr0
    have h := key (ε / (p j * r + 1)) (div_pos hε (by linarith))
    have : p j * (ε / (p j * r + 1) * r) ≤ ε := by
      rw [show p j * (ε / (p j * r + 1) * r) = ε * (p j * r / (p j * r + 1)) by ring]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
    linarith
  · -- Scaling the allocation by `1 - t`.
    set P := ∑ j, p j
    set E := ∑ i, M.budget i
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun j _ => hp0 j
    have key (t : ℝ) (ht : 0 < t) (ht1 : t < 1) : P * (1 - t) ≤ E := by
      have hs : 0 < 1 - t := sub_pos.2 ht1
      have hu (k) : M.utility k ⬝ᵥ ((1 - t) • x) k = (1 - t) * (M.utility k ⬝ᵥ x k) := by
        rw [Pi.smul_apply, dotProduct_smul, smul_eq_mul]
      have h := hlag (z := (1 - t) • x) (fun k l => mul_nonneg hs.le (hx.1.1 k l))
        (fun k => by rw [hu]; exact mul_pos hs (hx.2.1 k))
      have hobj : M.eisenbergGaleObjective ((1 - t) • x) - M.eisenbergGaleObjective x =
          E * Real.log (1 - t) := by
        unfold eisenbergGaleObjective
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hu, Real.log_mul hs.ne' (hx.2.1 k).ne']
        ring
      have hsum : ∑ l, p l * (∑ k, ((1 - t) • x) k l - 1) = -(t * P) := by
        have hl (l) : p l * (∑ k, ((1 - t) • x) k l - 1) =
            (1 - t) * (p l * (∑ k, x k l - 1)) - t * p l := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        simp only [hl, Finset.sum_sub_distrib, ← Finset.mul_sum, hslack]
        ring
      rw [hobj, hsum] at h
      have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => (M.budget_pos i).le
      have hlog : -(t / (1 - t)) ≤ Real.log (1 - t) := by
        refine le_of_eq_of_le ?_ (Real.one_sub_inv_le_log_of_pos hs)
        field_simp
        ring
      have h' := (mul_le_mul_of_nonneg_left hlog hE).trans h
      have h'' : t * P ≤ E * t / (1 - t) := by
        rw [mul_div_assoc]
        linarith
      rw [le_div_iff₀ hs] at h''
      exact le_of_mul_le_mul_left (by linarith : t * (P * (1 - t)) ≤ t * E) ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hd : 0 < P + ε + 1 := by linarith
    have h := key (ε / (P + ε + 1)) (by positivity) ((div_lt_one hd).2 (by linarith))
    have : P * (ε / (P + ε + 1)) ≤ ε := by
      rw [show P * (ε / (P + ε + 1)) = ε * (P / (P + ε + 1)) by ring]
      exact mul_le_of_le_one_right hε.le ((div_le_one hd).2 (by linarith))
    linarith

variable (M) in
/-- **Eisenberg–Gale convex program for linear Fisher markets.** Let `M` be a linear Fisher market
with finitely many buyers and goods. The Eisenberg–Gale program maximizes
`∑ i, budget i * log (utility i ⬝ᵥ x i)` over the allocations `x ≥ 0` with `∑ i, x i j ≤ 1` for
every good `j`.

1. If `x` is optimal and `p` is an optimal vector of Lagrange multipliers of the constraints
   `∑ i, x i j ≤ 1`, then `(p, x)` is an equilibrium. An equilibrium exists, and at every
   equilibrium all prices are positive and all goods are fully sold.
2. Every equilibrium allocation is optimal, and the set of equilibrium allocations is convex.
3. Any two equilibria give each buyer the same utility and have the same prices.

Source: [V. V. Vazirani, *Combinatorial algorithms for market equilibria*, in *Algorithmic Game
Theory* (§5.2, program (5.1), conditions (i)–(iv) and Theorem 5.1)][nisan2007algorithmic];
[D. Chakrabarty, N. Devanur and V. V. Vazirani, *Rationality and strongly polynomial solvability of
Eisenberg–Gale markets with two agents* (§2.1, conditions (1)–(3), program (4) and
Theorem 2.1)][chakrabartyDevanurVaziraniEG2]; E. Eisenberg and D. Gale, *Consensus of subjective
probabilities: the pari-mutuel method*, Ann. Math. Statist. 30 (1959), 165–168. -/
theorem eisenbergGale_program :
    ((∀ x p, M.IsEisenbergGaleOptimal x → M.IsEisenbergGaleMultiplier p → M.IsEquilibrium p x) ∧
      (∃ p x, M.IsEquilibrium p x) ∧
      ∀ p x, M.IsEquilibrium p x → (∀ j, 0 < p j) ∧ ∀ j, ∑ i, x i j = 1) ∧
    ((∀ p x, M.IsEquilibrium p x → M.IsEisenbergGaleOptimal x) ∧
      Convex ℝ {x | ∃ p, M.IsEquilibrium p x}) ∧
    ∀ p x q y, M.IsEquilibrium p x → M.IsEquilibrium q y →
      (∀ i, M.utility i ⬝ᵥ x i = M.utility i ⬝ᵥ y i) ∧ p = q := by
  refine ⟨⟨fun x p hx hp => ?_, M.exists_isEquilibrium,
    fun p x h => ⟨h.price_pos, fun j => h.2.2.2 j (h.price_pos j)⟩⟩,
    ⟨fun p x h => h.isEisenbergGaleOptimal, convex_setOf_exists_isEquilibrium⟩,
    fun p x q y h h' => ⟨h.utility_eq h', h.price_eq h'⟩⟩
  obtain ⟨q, hq⟩ := hx.exists_isEquilibrium
  obtain ⟨hrate, hsum⟩ := hp.bounds hx
  have hle (j) : q j ≤ p j := by
    obtain ⟨i, hi⟩ := (hq.isGreatest_price j).1
    exact hi ▸ hrate i j
  rw [← hq.sum_price_eq] at hsum
  have heq := (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1
    (le_antisymm (Finset.sum_le_sum fun j _ => hle j) hsum)
  rwa [show p = q from funext fun j => (heq j (Finset.mem_univ j)).symm]

end LinearFisherMarket

end MathlibExt.Economics
