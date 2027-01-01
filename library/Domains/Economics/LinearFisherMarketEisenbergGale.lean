/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Eisenberg–Gale optima are equilibria (necessity)

Let `x` be an optimal solution of the Eisenberg–Gale program of a linear Fisher market. Varying
`x` in the direction that moves a small amount of good `j` from buyer `i'` to buyer `i` (or, when
good `j` is not fully sold, that simply gives a small amount to buyer `i`) and differentiating the
objective `∑ i, budget i * log (utility i ⬝ᵥ x i)` gives comparison rates between buyers. With
the prices `p j = max_i (budget i * utility i j / (utility i ⬝ᵥ x i))`, the allocation and these
prices satisfy the three equilibrium conditions, hence form an equilibrium. This is the necessity
half of the Eisenberg–Gale theorem: every optimum of the program is an equilibrium allocation.

## Main results

* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_price_ratio_le`: the marginal-rate
  comparisons at an optimum.
* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions`: prices
  satisfying the equilibrium conditions exist.
* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_isEquilibrium`: an optimum is an
  equilibrium allocation.

## References

* E. Eisenberg and D. Gale, *Consensus of subjective probabilities: the pari-mutuel method*,
  _Ann. Math. Statist._ 30 (1959), 165–168: the Eisenberg–Gale convex program.
* D. Chakrabarty, N. R. Devanur and V. V. Vazirani, *Rationality and strongly polynomial
  solvability of Eisenberg–Gale markets with two agents*, Theorem 2.1 (numbering of the
  preprint; journal version _SIAM J. Discrete Math._ 24(3) (2010), 1117–1136,
  doi:10.1137/070693072): the convex program (4) and the equilibrium conditions (1)–(3).
* V. V. Vazirani, *Combinatorial algorithms for market equilibria*, Chapter 5 of
  _Algorithmic Game Theory_, edited by N. Nisan, T. Roughgarden, É. Tardos and
  V. V. Vazirani, Cambridge University Press, 2007, §5.2, Theorem 5.1: optima of the
  Eisenberg–Gale program (5.1) are market equilibria, via the Karush–Kuhn–Tucker conditions.
-/

namespace MathlibExt.Economics

open Matrix

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]
  {M : LinearFisherMarket B G}

private theorem hasDerivAt_nonpos_of_eventually_le {f : ℝ → ℝ} {f' : ℝ}
    {δ : ℝ} (hderiv : HasDerivAt f f' 0) (hδ : 0 < δ)
    (hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, f ε ≤ f 0) : f' ≤ 0 := by
  refine le_of_tendsto hderiv.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht.1).le (sub_nonpos.mpr (hle t ht))

private theorem hasDerivAt_budget_log_add (c u v : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun ε : ℝ => c * Real.log (u + ε * v)) (c * (v / u)) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  simpa using (h.log (by simpa using hu)).const_mul c

/-- **First-order condition at an Eisenberg–Gale optimum.** Let `x` be an optimal solution, `v`
a direction and `δ > 0`, such that for every `ε ∈ (0, δ]` the allocation `x + ε • v` is
nonnegative (`0 ≤ x i k + ε * v i k`), oversells no good
(`∑ i, x i k + ε * ∑ i, v i k ≤ 1`) and gives every buyer `i` the positive utility
`utility i ⬝ᵥ x i + ε * utility i ⬝ᵥ v i`. Then the derivative of the objective at `x` in
direction `v` is nonpositive: `∑ i, budget i * (utility i ⬝ᵥ v i / utility i ⬝ᵥ x i) ≤ 0`. -/
private theorem sum_budget_mul_div_nonpos_of_optimal {x v : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) {δ : ℝ} (hδ : 0 < δ)
    (hnn : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i k, 0 ≤ x i k + ε * v i k)
    (hsupply : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ k, ∑ i, x i k + ε * ∑ i, v i k ≤ 1)
    (hpos : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i,
      0 < M.utility i ⬝ᵥ x i + ε * M.utility i ⬝ᵥ v i) :
    ∑ i, M.budget i * (M.utility i ⬝ᵥ v i / (M.utility i ⬝ᵥ x i)) ≤ 0 := by
  obtain ⟨-, hxpos, hopt⟩ := hx
  have hfeas : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, IsFeasible (x + ε • v) := by
    intro ε hε
    refine ⟨fun i k => hnn ε hε i k, fun k => ?_⟩
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using hsupply ε hε k
  have hU : ∀ (ε : ℝ) (i : B), M.utility i ⬝ᵥ (x + ε • v) i
      = M.utility i ⬝ᵥ x i + ε * M.utility i ⬝ᵥ v i := by
    intro ε i
    rw [Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hderiv : HasDerivAt (fun ε : ℝ => M.eisenbergGaleObjective (x + ε • v))
      (∑ i, M.budget i * (M.utility i ⬝ᵥ v i / (M.utility i ⬝ᵥ x i))) 0 := by
    simp only [eisenbergGaleObjective, hU]
    exact HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_budget_log_add (M.budget i) _ _ (hxpos i).ne'
  refine hasDerivAt_nonpos_of_eventually_le hderiv hδ fun ε hε => ?_
  rw [zero_smul, add_zero]
  refine hopt _ (hfeas ε hε) fun i => ?_
  rw [hU ε i]
  exact hpos ε hε i

private theorem transfer_rate_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) {i i' : B} {j : G}
    (hxj : 0 < x i' j) :
    M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
      ≤ M.budget i' * M.utility i' j / (M.utility i' ⬝ᵥ x i') := by
  classical
  by_cases hii : i = i'
  · subst hii
    exact le_refl _
  obtain ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ := hx
  have hui : 0 < M.utility i ⬝ᵥ x i := hpos i
  have hui' : 0 < M.utility i' ⬝ᵥ x i' := hpos i'
  set δ : ℝ := min (x i' j)
    (M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1)) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min hxj (div_pos hui'
      (add_pos_of_nonneg_of_pos (M.utility_nonneg i' j) zero_lt_one))
  set v : B → G → ℝ :=
    Pi.single i (Pi.single j 1) - Pi.single i' (Pi.single j 1) with hvdef
  have hvi : v i = Pi.single j 1 := by simp [hvdef, hii]
  have hvi' : v i' = -Pi.single j 1 := by simp [hvdef, Ne.symm hii]
  have hvo : ∀ i'' : B, i'' ≠ i → i'' ≠ i' → v i'' = 0 := by
    intro i'' hi hi'
    simp [hvdef, hi, hi']
  have hsingle : (0 : G → ℝ) ≤ Pi.single j 1 :=
    Pi.single_nonneg.mpr zero_le_one
  have hnn' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' k, 0 ≤ x i'' k + ε * v i'' k := by
    intro ε hε i'' k
    obtain ⟨hε0, hεδ⟩ := Set.mem_Ioc.mp hε
    by_cases hii'' : i'' = i
    · rw [hii'', hvi]
      exact add_nonneg (hnn i k) (mul_nonneg hε0.le (hsingle k))
    · by_cases hii''' : i'' = i'
      · rw [hii''', hvi', Pi.neg_apply, mul_neg, ← sub_eq_add_neg]
        by_cases hkj : k = j
        · have hεδxj : ε ≤ x i' j :=
            le_trans hεδ (by rw [hδdef]; exact min_le_left _ _)
          rw [hkj, Pi.single_eq_same, mul_one]
          exact sub_nonneg.mpr hεδxj
        · rw [Pi.single_eq_of_ne hkj, mul_zero, sub_zero]
          exact hnn i' k
      · rw [hvo i'' hii'' hii''', Pi.zero_apply, mul_zero, add_zero]
        exact hnn i'' k
  have hsupply' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ k,
      ∑ i'', x i'' k + ε * ∑ i'', v i'' k ≤ 1 := by
    intro ε _ k
    rw [Fintype.sum_eq_add (f := fun i'' => v i'' k) i i' hii
        fun i'' ⟨hi, hi'⟩ => by rw [hvo i'' hi hi', Pi.zero_apply],
      hvi, hvi', Pi.neg_apply, add_neg_cancel, mul_zero, add_zero]
    exact hsupply k
  have hpos' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' : B,
      0 < M.utility i'' ⬝ᵥ x i'' + ε * M.utility i'' ⬝ᵥ v i'' := by
    intro ε hε i''
    obtain ⟨hε0, hεδ⟩ := Set.mem_Ioc.mp hε
    by_cases hii'' : i'' = i
    · rw [hii'', hvi, dotProduct_single, mul_one]
      have hnn' : 0 ≤ ε * M.utility i j :=
        mul_nonneg hε0.le (M.utility_nonneg i j)
      linarith [hui, hnn']
    · by_cases hii''' : i'' = i'
      · rw [hii''', hvi', dotProduct_neg, dotProduct_single, mul_one, mul_neg,
          ← sub_eq_add_neg]
        have hεδ' : ε ≤ M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1) :=
          le_trans hεδ (by rw [hδdef]; exact min_le_right _ _)
        have hv1 : (0 : ℝ) < M.utility i' j + 1 :=
          add_pos_of_nonneg_of_pos (M.utility_nonneg i' j) zero_lt_one
        linarith only [hε0, (le_div_iff₀ hv1).mp hεδ']
      · rw [hvo i'' hii'' hii''', dotProduct_zero, mul_zero, add_zero]
        exact hpos i''
  have hrate := sum_budget_mul_div_nonpos_of_optimal
    ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ hδpos hnn' hsupply' hpos'
  have hsum : ∑ i'' : B, M.budget i'' * (M.utility i'' ⬝ᵥ v i'' / (M.utility i'' ⬝ᵥ x i''))
      = M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
        - M.budget i' * M.utility i' j / (M.utility i' ⬝ᵥ x i') := by
    rw [Fintype.sum_eq_add i i' hii fun i'' ⟨hi, hi'⟩ => by
        rw [hvo i'' hi hi', dotProduct_zero, zero_div, mul_zero],
      hvi, hvi', dotProduct_neg, dotProduct_single, dotProduct_single, mul_one, mul_one]
    ring
  rw [hsum] at hrate
  exact sub_nonpos.mp hrate

private theorem increase_rate_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) {i : B} {j : G}
    (hlt : ∑ i' : B, x i' j < 1) :
    M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ 0 := by
  classical
  obtain ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ := hx
  set δ : ℝ := 1 - ∑ i' : B, x i' j with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact sub_pos.mpr hlt
  set v : B → G → ℝ := Pi.single i (Pi.single j 1) with hvdef
  have hvi : v i = Pi.single j 1 := by simp [hvdef]
  have hvo : ∀ i'' : B, i'' ≠ i → v i'' = 0 := by
    intro i'' hi
    simp [hvdef, hi]
  have hv : 0 ≤ v := Pi.single_nonneg.mpr (Pi.single_nonneg.mpr zero_le_one)
  have hnn' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' k, 0 ≤ x i'' k + ε * v i'' k :=
    fun ε hε i'' k => add_nonneg (hnn i'' k) (mul_nonneg hε.1.le (hv i'' k))
  have hsupply' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ k,
      ∑ i'', x i'' k + ε * ∑ i'', v i'' k ≤ 1 := by
    intro ε hε k
    rw [Fintype.sum_eq_single (f := fun i'' => v i'' k) i
        fun i'' hi => by rw [hvo i'' hi, Pi.zero_apply],
      hvi]
    by_cases hkj : k = j
    · rw [hkj, Pi.single_eq_same, mul_one]
      linarith [hε.2]
    · rw [Pi.single_eq_of_ne hkj, mul_zero, add_zero]
      exact hsupply k
  have hpos' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' : B,
      0 < M.utility i'' ⬝ᵥ x i'' + ε * M.utility i'' ⬝ᵥ v i'' := by
    intro ε hε i''
    obtain ⟨hε0, -⟩ := Set.mem_Ioc.mp hε
    have hterm : 0 ≤ ε * M.utility i'' ⬝ᵥ v i'' :=
      mul_nonneg hε0.le (dotProduct_nonneg_of_nonneg (M.utility_nonneg i'') (hv i''))
    linarith [hpos i'', hterm]
  have hrate := sum_budget_mul_div_nonpos_of_optimal
    ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ hδpos hnn' hsupply' hpos'
  rw [Fintype.sum_eq_single i fun i'' hi => by
      rw [hvo i'' hi, dotProduct_zero, zero_div, mul_zero],
    hvi, dotProduct_single, mul_one, ← mul_div_assoc] at hrate
  exact hrate

/-- If `x` is an optimal solution of the Eisenberg–Gale program, there are positive prices `p`
with `budget i * utility i j / (utility i ⬝ᵥ x i) ≤ p j` for every buyer `i` and good `j`,
with equality whenever `0 < x i j`, and every good is fully sold: `∑ i, x i j = 1`. -/
theorem IsEisenbergGaleOptimal.exists_price_ratio_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, (∀ j, 0 < p j) ∧
      (∀ i j, M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j) ∧
      (∀ i j, 0 < x i j → M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) = p j) ∧
      (∀ j, ∑ i, x i j = 1) := by
  let rate (j : G) (i : B) := M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
  choose buyer _ hmax using fun j => Finset.exists_max_image Finset.univ (rate j)
    ((M.exists_valuing_buyer j).elim fun i _ => ⟨i, Finset.mem_univ i⟩)
  have hle (i : B) (j : G) : rate j i ≤ rate j (buyer j) := hmax j i (Finset.mem_univ i)
  have hprice (j : G) : 0 < rate j (buyer j) := by
    obtain ⟨i, hi⟩ := M.exists_valuing_buyer j
    exact (div_pos (mul_pos (M.budget_pos i) hi) (hx.2.1 i)).trans_le (hle i j)
  refine ⟨fun j => rate j (buyer j), hprice, hle, ?_, ?_⟩
  · intro i j hxij
    exact (hle i j).antisymm (transfer_rate_le hx hxij)
  · intro j
    exact (hx.1.2 j).eq_of_not_lt fun hlt => (hprice j).not_ge (increase_rate_le hx hlt)

/-- An optimal solution `x` of the Eisenberg–Gale program satisfies, for some prices `p`, the
three equilibrium conditions of Chakrabarty, Devanur and Vazirani: every positively priced good
is fully sold, a buyer receives only goods of highest utility-to-price ratio, and every buyer
spends exactly her budget. -/
theorem IsEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, M.SatisfiesEquilibriumConditions p x := by
  obtain ⟨p, hpos, hle, heq, hfull⟩ := hx.exists_price_ratio_le
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (hpos j).le
  · exact hx.1
  · intro j _
    exact hfull j
  · intro i j hxij k
    have hpj : p j
        = M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) :=
      (heq i j hxij).symm
    have hrk : M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i)
        ≤ p k := hle i k
    have h1 : M.utility i j
          * (M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i))
        ≤ M.utility i j * p k :=
      mul_le_mul_of_nonneg_left hrk (M.utility_nonneg i j)
    rw [hpj]
    have heq' : M.utility i k
          * (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i))
        = M.utility i j
          * (M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i)) := by
      ring
    rwa [heq']
  · intro i
    have hu : 0 < M.utility i ⬝ᵥ x i := hx.2.1 i
    have hterm : ∀ j : G, p j * x i j
        = (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j := by
      intro j
      by_cases hxij : x i j = 0
      · rw [hxij, mul_zero, mul_zero]
      · have hpos' : 0 < x i j := by
          by_contra hcon
          push Not at hcon
          exact hxij (le_antisymm hcon (hx.1.1 i j))
        rw [heq i j hpos']
    unfold dotProduct
    have hsum : ∑ j : G, p j * x i j = ∑ j : G,
          (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    have hfactor : ∑ j : G,
          (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j
        = (M.budget i / (M.utility i ⬝ᵥ x i))
          * ∑ j : G, M.utility i j * x i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, hfactor]
    have hdot : ∑ j : G, M.utility i j * x i j
        = M.utility i ⬝ᵥ x i := rfl
    rw [hdot, div_mul_cancel₀ _ (ne_of_gt hu)]

/-- **Necessity in the Eisenberg–Gale theorem.** An optimal solution of the Eisenberg–Gale
program is an equilibrium allocation. -/
theorem IsEisenbergGaleOptimal.exists_isEquilibrium {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, M.IsEquilibrium p x := by
  obtain ⟨p, hp⟩ := hx.exists_satisfiesEquilibriumConditions
  exact ⟨p, M.isEquilibrium_iff_satisfiesEquilibriumConditions.mpr hp⟩

end LinearFisherMarket

end MathlibExt.Economics
