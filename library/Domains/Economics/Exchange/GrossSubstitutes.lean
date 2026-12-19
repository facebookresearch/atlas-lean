/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.BracketedPriceAdjustment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Gross substitutes for excess demand functions

Following Codenotti and Varadarajan (Algorithmic Game Theory, §6.1.4), an excess demand function
`z` on finitely many goods has **weak gross substitutes** (WGS) if, whenever `p` is a strictly
positive price vector and `p' ≥ p` coordinatewise with `p'ⱼ = pⱼ`, the excess demand for good
`j` does not fall: `zⱼ(p) ≤ zⱼ(p')`. It has (strict) **gross substitutes** (GS) if moreover the
inequality is strict whenever `p' ≠ p`. Raising the prices of other goods never lowers, and under
GS strictly raises, the demand for good `j`. Both conditions concern only strictly positive
prices; nothing is said at the boundary of the orthant.

GS implies WGS, but not conversely: the zero excess demand function (a no-trade economy) has WGS,
fails GS as soon as there are two goods, and clears every market at every price, so WGS does not
make equilibrium prices unique even up to scaling. The remark immediately after the definition
in §6.1.4 (p. 138) attributes uniqueness up to scaling to WGS; the weak comparison alone does not
imply it. Weak inequalities are preserved by aggregation; aggregate excess demand has GS if
every consumer's demand has WGS and some consumer's has GS.

The demand `xₗ(p) = αₗ (p · e) / pₗ` has GS for strictly positive coefficients `α` and a
strictly positive endowment `e`. At positive prices, nonnegative coefficients summing to one
represent fixed expenditure shares, which need not be equal.

With two goods, GS gives at most one positive relative price `c` at which `(c, 1)` clears both
markets. If a positive price bracket, continuity, endpoint signs and budget exhaustion hold as in
`bisection_unique_of_isGrossSubstitutes`, the midpoints of every valid bisection sequence for
that bracket converge to `c`.

Nothing here is a tâtonnement convergence theorem.

## References

* B. Codenotti and K. Varadarajan, *Computation of market equilibria by convex programming*,
  in N. Nisan, T. Roughgarden, É. Tardos and V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Chapter 6, §6.1.4.
-/

open Filter Topology

namespace MathlibExt.Economics

/-- **Weak gross substitutes** (Algorithmic Game Theory, §6.1.4). For every strictly positive
price vector `p`, every `p' ≥ p` and every good `j` with `p'ⱼ = pⱼ`, `zⱼ(p) ≤ zⱼ(p')`. -/
def IsWeakGrossSubstitutes {L : Type*} (z : (L → ℝ) → L → ℝ) : Prop :=
  ∀ p p' : L → ℝ, (∀ l, 0 < p l) → p ≤ p' → ∀ j, p' j = p j → z p j ≤ z p' j

/-- **Gross substitutes** (Algorithmic Game Theory, §6.1.4). For every strictly positive price
vector `p`, every `p' ≥ p` with `p' ≠ p`, and every good `j` with `p'ⱼ = pⱼ`, `zⱼ(p) < zⱼ(p')`. -/
def IsGrossSubstitutes {L : Type*} (z : (L → ℝ) → L → ℝ) : Prop :=
  ∀ p p' : L → ℝ, (∀ l, 0 < p l) → p ≤ p' → p ≠ p' → ∀ j, p' j = p j → z p j < z p' j

namespace IsGrossSubstitutes

/-- Gross substitutes implies weak gross substitutes. -/
theorem isWeakGrossSubstitutes {L : Type*} {z : (L → ℝ) → L → ℝ}
    (h : IsGrossSubstitutes z) : IsWeakGrossSubstitutes z := by
  intro p p' hp hle j hj
  by_cases hne : p = p'
  · rw [hne]
  · exact (h p p' hp hle hne j hj).le

end IsGrossSubstitutes

/-- A constant excess demand function, such as the zero excess demand of a no-trade economy,
has weak gross substitutes. -/
theorem isWeakGrossSubstitutes_const {L : Type*} (c : L → ℝ) :
    IsWeakGrossSubstitutes (fun _ : L → ℝ => c) :=
  fun _ _ _ _ _ _ => le_rfl

/-- With at least two goods, a constant excess demand function does not have gross substitutes.
So weak gross substitutes does not imply gross substitutes. -/
theorem not_isGrossSubstitutes_const {L : Type*} [Nontrivial L] (c : L → ℝ) :
    ¬ IsGrossSubstitutes (fun _ : L → ℝ => c) := by
  classical
  intro h
  obtain ⟨j, k, hjk⟩ := exists_pair_ne L
  have hlt := h (fun _ => 1) (Function.update (fun _ => 1) k 2) (fun _ => one_pos)
    (by
      intro l
      by_cases hl : l = k
      · subst hl
        simp only [Function.update_self]
        norm_num
      · simp [Function.update_of_ne hl])
    (by
      intro he
      have := congrFun he k
      simp only [Function.update_self] at this
      norm_num at this)
    j (by simp [Function.update_of_ne hjk])
  exact lt_irrefl _ hlt

/-- Subtracting a constant bundle (an endowment) preserves weak gross substitutes. -/
theorem IsWeakGrossSubstitutes.sub_const {L : Type*} {x : (L → ℝ) → L → ℝ}
    (h : IsWeakGrossSubstitutes x) (e : L → ℝ) :
    IsWeakGrossSubstitutes (fun p => x p - e) := by
  intro p p' hp hle j hj
  simpa using h p p' hp hle j hj

/-- Subtracting a constant bundle (an endowment) preserves gross substitutes. -/
theorem IsGrossSubstitutes.sub_const {L : Type*} {x : (L → ℝ) → L → ℝ}
    (h : IsGrossSubstitutes x) (e : L → ℝ) :
    IsGrossSubstitutes (fun p => x p - e) := by
  intro p p' hp hle hne j hj
  simpa using h p p' hp hle hne j hj

/-- **Aggregation of weak gross substitutes.** A finite sum of excess demand functions with weak
gross substitutes has weak gross substitutes. -/
theorem isWeakGrossSubstitutes_sum {I L : Type*} [Fintype I] {z : I → (L → ℝ) → L → ℝ}
    (h : ∀ i, IsWeakGrossSubstitutes (z i)) :
    IsWeakGrossSubstitutes (fun p => ∑ i, z i p) := by
  intro p p' hp hle j hj
  simp only [Finset.sum_apply]
  exact Finset.sum_le_sum fun i _ => h i p p' hp hle j hj

/-- **Aggregation of gross substitutes.** If every summand has weak gross substitutes and some
summand has gross substitutes, the sum has gross substitutes. -/
theorem isGrossSubstitutes_sum {I L : Type*} [Fintype I] {z : I → (L → ℝ) → L → ℝ}
    (h : ∀ i, IsWeakGrossSubstitutes (z i)) (k : I) (hk : IsGrossSubstitutes (z k)) :
    IsGrossSubstitutes (fun p => ∑ i, z i p) := by
  intro p p' hp hle hne j hj
  simp only [Finset.sum_apply]
  exact Finset.sum_lt_sum (fun i _ => h i p p' hp hle j hj)
    ⟨k, Finset.mem_univ k, hk p p' hp hle hne j hj⟩

namespace ExchangeEquilibriumExistence.ExchangeEconomy

/-- **Aggregate excess demand inherits weak gross substitutes.** If every consumer's demand
function has weak gross substitutes, so does the aggregate excess demand of the economy. -/
theorem isWeakGrossSubstitutes_excessDemand {I L : Type*} [Fintype I]
    (E : ExchangeEconomy I L) (h : ∀ i, IsWeakGrossSubstitutes (E.demand i)) :
    IsWeakGrossSubstitutes E.excessDemand := by
  have := isWeakGrossSubstitutes_sum (fun i => (h i).sub_const (E.endowment i))
  intro p p' hp hle j hj
  simpa [excessDemand, Finset.sum_apply] using this p p' hp hle j hj

/-- **Aggregate excess demand inherits gross substitutes.** If every consumer's demand function
has weak gross substitutes and some consumer's has gross substitutes, the aggregate excess demand
has gross substitutes. -/
theorem isGrossSubstitutes_excessDemand {I L : Type*} [Fintype I]
    (E : ExchangeEconomy I L) (h : ∀ i, IsWeakGrossSubstitutes (E.demand i)) (k : I)
    (hk : IsGrossSubstitutes (E.demand k)) :
    IsGrossSubstitutes E.excessDemand := by
  have := isGrossSubstitutes_sum (fun i => (h i).sub_const (E.endowment i)) k
    (hk.sub_const (E.endowment k))
  intro p p' hp hle hne j hj
  simpa [excessDemand, Finset.sum_apply] using this p p' hp hle hne j hj

end ExchangeEquilibriumExistence.ExchangeEconomy

/-- Demand with fixed expenditure coefficients `α` and endowment `e`: the quantity of good `l`
is `α l * (p ⬝ᵥ e) / p l`. At strictly positive prices, expenditure on `l` is `α l * (p ⬝ᵥ e)`.
Nonnegative coefficients summing to one represent expenditure shares; they need not be equal. -/
noncomputable def shareDemand {L : Type*} [Fintype L] (α e : L → ℝ) (p : L → ℝ) : L → ℝ :=
  fun l => α l * (p ⬝ᵥ e) / p l

/-- At strictly positive prices, if the fixed coefficients sum to one, total expenditure on
`shareDemand α e p` equals the endowment value `p ⬝ᵥ e`. -/
theorem dotProduct_shareDemand {L : Type*} [Fintype L] {α : L → ℝ} (hα : ∑ l, α l = 1)
    (e : L → ℝ) {p : L → ℝ} (hp : ∀ l, 0 < p l) :
    p ⬝ᵥ shareDemand α e p = p ⬝ᵥ e := by
  have h : ∀ l, p l * shareDemand α e p l = α l * (p ⬝ᵥ e) := by
    intro l
    simp only [shareDemand]
    field_simp [(hp l).ne']
  calc p ⬝ᵥ shareDemand α e p = ∑ l, p l * shareDemand α e p l := rfl
    _ = ∑ l, α l * (p ⬝ᵥ e) := Finset.sum_congr rfl fun l _ => h l
    _ = p ⬝ᵥ e := by rw [← Finset.sum_mul, hα, one_mul]

/-- With strictly positive coefficients and a strictly positive endowment, fixed-share demand
satisfies gross substitutes on strictly positive prices. -/
theorem isGrossSubstitutes_shareDemand {L : Type*} [Fintype L] {α e : L → ℝ}
    (hα : ∀ l, 0 < α l) (he : ∀ l, 0 < e l) : IsGrossSubstitutes (shareDemand α e) := by
  intro p p' hp hle hne j hj
  have hk : ∃ k, p k < p' k := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun l => le_antisymm (hle l) (hcon l))
  obtain ⟨k, hk⟩ := hk
  have hval : p ⬝ᵥ e < p' ⬝ᵥ e :=
    Finset.sum_lt_sum (fun l _ => mul_le_mul_of_nonneg_right (hle l) (he l).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_right hk (he k)⟩
  simp only [shareDemand, hj]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hval (hα j)) (hp j)

/-- **Uniqueness of the normalized two-good equilibrium price under gross substitutes.** If a
two-good excess demand function has gross substitutes, at most one relative price `c > 0` clears
the market for the numeraire good at `(c, 1)`. -/
theorem eq_of_isGrossSubstitutes_of_excessDemand_one_eq_zero {z : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hz : IsGrossSubstitutes z) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : z (normalizedPrice c) 1 = 0) (h' : z (normalizedPrice c') 1 = 0) : c = c' := by
  have key : ∀ {s t : ℝ}, 0 < s → s < t → z (normalizedPrice s) 1 < z (normalizedPrice t) 1 := by
    intro s t hs hst
    refine hz _ _ (normalizedPrice_pos hs) ?_ ?_ 1 rfl
    · intro l
      fin_cases l
      · exact hst.le
      · exact le_rfl
    · intro he
      have := congrFun he 0
      simp only [normalizedPrice_zero] at this
      exact hst.ne this
  rcases lt_trichotomy c c' with hlt | heq | hgt
  · have := key hc hlt
    rw [h, h'] at this
    exact absurd this (lt_irrefl 0)
  · exact heq
  · have := key hc' hgt
    rw [h, h'] at this
    exact absurd this (lt_irrefl 0)

namespace ExchangeEquilibriumExistence.ExchangeEconomy

/-- **Bracketed price search under gross substitutes.** Under the hypotheses of
`bisection_excessDemand_eq_zero_with_rate`, if moreover aggregate excess demand has gross
substitutes, there is exactly one relative price `c > 0` at which both markets clear at `(c, 1)`,
it lies in `[a, b]`, and the midpoints of every bisection sequence for `-Z₁` from `a` to `b`
converge to it with error at most `(b - a)/2^(n+1)`. -/
theorem bisection_unique_of_isGrossSubstitutes {I : Type*} [Fintype I]
    (E : ExchangeEconomy I (Fin 2)) (hgs : IsGrossSubstitutes E.excessDemand) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b)
    (hcont : ContinuousOn (fun q => E.excessDemand (normalizedPrice q) 0) (Set.Icc a b))
    (ha : 0 ≤ E.excessDemand (normalizedPrice a) 0)
    (hb : E.excessDemand (normalizedPrice b) 0 ≤ 0)
    (hbudget : ∀ q ∈ Set.Icc a b, ∀ i, normalizedPrice q ⬝ᵥ E.demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ E.endowment i) :
    ∃ c ∈ Set.Icc a b, E.excessDemand (normalizedPrice c) = 0 ∧
      (∀ c', 0 < c' → E.excessDemand (normalizedPrice c') = 0 → c' = c) ∧
      ∀ u v : ℕ → ℝ, MetaMathlibExt.IsBisectionSequence
          (fun q => -E.excessDemand (normalizedPrice q) 0) a b u v →
        Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 c) ∧
          ∀ n, |(u n + v n) / 2 - c| ≤ (b - a) / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨u₀, v₀, h₀⟩ := MetaMathlibExt.exists_isBisectionSequence
    (fun q => -E.excessDemand (normalizedPrice q) 0) a b
  obtain ⟨c, hc, hcpos, hzero, -, -⟩ :=
    E.bisection_excessDemand_eq_zero_with_rate ha0 hab hcont ha hb hbudget u₀ v₀ h₀
  have huniq : ∀ c', 0 < c' → E.excessDemand (normalizedPrice c') = 0 → c' = c :=
    fun c' hc' h' => eq_of_isGrossSubstitutes_of_excessDemand_one_eq_zero hgs hc' hcpos
      (by rw [h']; rfl) (by rw [hzero]; rfl)
  refine ⟨c, hc, hzero, huniq, fun u v huv => ?_⟩
  obtain ⟨d, -, hdpos, hdzero, htend, hrate⟩ :=
    E.bisection_excessDemand_eq_zero_with_rate ha0 hab hcont ha hb hbudget u v huv
  obtain rfl := huniq d hdpos hdzero
  exact ⟨htend, hrate⟩

end ExchangeEquilibriumExistence.ExchangeEconomy

end MathlibExt.Economics
