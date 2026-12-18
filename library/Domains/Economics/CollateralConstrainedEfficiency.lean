/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.EconomyWithCollateralizedSecurities
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith

/-!
# Constrained efficiency of collateral equilibrium

In the economy with collateralized securities of Geanakoplos and Zame, a family of plans is
admissible for a collateral equilibrium when it is socially feasible, each sale of securities is
backed by its collateral, and each plan meets the budget constraint of every state at date $1$ at
the equilibrium commodity prices, deliveries on securities being the lesser of the promise and the
value of the collateral. The plans of a collateral equilibrium are Pareto undominated among the
admissible families: no admissible reallocation of consumption and of holdings in the given
securities, evaluated at the equilibrium commodity prices, makes every consumer at least as well
off and some consumer better off.

## Main definitions

* `IsAdmissible`: the admissible families of plans for a collateral equilibrium.

## Main results

* `not_paretoDominates_of_mem_equilibria`: in an economy with collateralized securities, no
  admissible family of plans Pareto dominates the plans of a collateral equilibrium.
* `not_paretoDominates_of_isCollateralEquilibrium`: the same for any linear durability maps that
  preserve nonnegative bundles and utilities strictly monotone in date-$1$ consumption and in
  perishable date-$0$ consumption, the only standing assumptions the proof uses.

## Implementation notes

Bundles, prices, plans, deliveries, required collateral and the goods that survive to date $1$ are
those of the module `Domains.Economics.EconomyWithCollateralizedSecurities`, and a collateral
equilibrium is `WantedExt.Economics.isCollateralEquilibrium`. The economy with collateralized
securities is the one `WantedExt.Economics.economy_with_collateralized_securities` builds from data
that meet the standing assumptions. `not_paretoDominates_of_isCollateralEquilibrium` assumes only
the standing assumptions its proof uses: the durability maps $F_s$ preserve nonnegative bundles,
and each utility strictly increases when consumption weakly increases everywhere and strictly in
some coordinate at date $1$ or in some perishable coordinate at date $0$ (Assumptions 3(c) and
3(d)); `not_paretoDominates_of_mem_equilibria` applies it to the economy.

The proof fills in the source's argument. A plan that meets the collateral constraint and every
state budget but leaves money unspent at date $0$ can be strictly improved within the budget set:
buy more of a commodity at date $0$ and consume, at date $1$, what is left of it, which the state
budgets pay for exactly. So, in a Pareto dominating admissible family, no plan leaves money unspent
at date $0$, and the plan of a consumer who is strictly better off overspends there. Summed over
consumers, the date-$0$ budgets then contradict social feasibility.

## References

* [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework*
  (Section 7, Theorem 4, p. 485)][geanakoplos2014collateral]
-/

@[expose] public noncomputable section

open WantedExt.Economics

namespace Domains.Economics.CollateralConstrainedEfficiency

variable {S L I J : ℕ}

/-- **Admissible plans for a collateral equilibrium.** With $S$ states at date $1$, $L$
commodities at each spot, $I$ consumers and $J$ securities, linear durability maps $F_s$, a
bundle $x_0$ consumed at date $0$ leaving $F_s(x_0)$ in state $s$, endowments $e^i$, and, for each
security $j$, a promise $A_j(s, p)$ in each state $s$ at commodity prices $p$ and a
collateral bundle $c_j$, a family of plans $(\hat x^i, \hat\varphi^i, \hat\psi^i)$, a consumption
bundle with purchases and sales of the securities for each consumer $i$, is admissible at the
commodity prices $p$, positive in every coordinate, when:

1. the bundles and portfolios are nonnegative;
2. it is socially feasible: $\sum_i \hat x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$, where
   $(0, F(e^i_0))$ is the bundle with nothing at date $0$ and $F_s(e^i_0)$ in each state $s$, and
   $\sum_i \hat\varphi^i = \sum_i \hat\psi^i$;
3. each plan meets the collateral constraint $\hat x^i_0 \ge \sum_j \hat\psi^i_j c_j$;
4. each plan meets the budget constraint of every state $s$ at the prices $p$:
   $p_s \cdot \hat x^i_s + D_s(\hat\psi^i) \le p_s \cdot e^i_s + p_s \cdot F_s(\hat x^i_0)
   + D_s(\hat\varphi^i)$, where $D_s(\theta) = \sum_j \theta_j \min(A_j(s, p), p_s \cdot F_s(c_j))$
   is what a portfolio $\theta$ delivers in state $s$.

Here $p_t$, $x_t$ and $e_t$ are the parts of $p$, $x$ and $e$ at spot $t$, the date-$0$ spot being
$t = 0$.

Source: introduced here, for the plans of [J. Geanakoplos and W. R. Zame, *Collateral
equilibrium, I: a basic framework* (Section 7, Theorem 4, p. 485)][geanakoplos2014collateral],
whose conditions (a)–(c) are items 2 and 4 here; item 3 is not among them, but the proof there,
which takes a plan that also meets the date-$0$ budget to lie in the budget set, needs it. -/
def IsAdmissible (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (p : CommodityPrices S L) (b : Fin I → CollateralPlan S L J) : Prop :=
  (∀ i, 0 ≤ (b i).consumption ∧ 0 ≤ (b i).purchases ∧ 0 ≤ (b i).sales) ∧
    (∑ i, (b i).consumption) = (∑ i, e i) + ∑ i, survivingGoods F (e i none) ∧
    (∑ i, (b i).purchases) = ∑ i, (b i).sales ∧
    (∀ i, requiredCollateral c (b i).sales ≤ (b i).consumption none) ∧
    ∀ i s, p.val (some s) ⬝ᵥ (b i).consumption (some s) +
        portfolioDelivery F A c (b i).sales s p ≤
      p.val (some s) ⬝ᵥ e i (some s) + p.val (some s) ⬝ᵥ F s ((b i).consumption none) +
        portfolioDelivery F A c (b i).purchases s p

-- A plan that meets the collateral constraint and every state budget, and spends less than its
-- date-0 income, can be strictly improved within the budget set: buy `ε` more units of commodity
-- `ℓ` at date 0, with `ε` the unspent income over its price, and consume what is left of them at
-- date 1.
private theorem exists_mem_collateralBudgetSet_lt (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (A : Fin J → Fin S × CommodityPrices S L → ℝ) (c : Fin J → Fin L → ℝ)
    (u : CommodityBundle S L → ℝ) (hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x)
    (hustrict : ∀ x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u x < u y)
    {e : CommodityBundle S L} {p : CommodityPrices S L} {q : SecurityPrices J}
    {b : CollateralPlan S L J} (hx : 0 ≤ b.consumption) (hφ : 0 ≤ b.purchases)
    (hψ : 0 ≤ b.sales) (hcoll : requiredCollateral c b.sales ≤ b.consumption none)
    (hstate : ∀ s, p.val (some s) ⬝ᵥ b.consumption (some s) +
        portfolioDelivery F A c b.sales s p ≤
      p.val (some s) ⬝ᵥ e (some s) + p.val (some s) ⬝ᵥ F s (b.consumption none) +
        portfolioDelivery F A c b.purchases s p)
    (hslack : p.val none ⬝ᵥ b.consumption none + q.val ⬝ᵥ b.purchases <
      p.val none ⬝ᵥ e none + q.val ⬝ᵥ b.sales) (ℓ : Fin L) :
    ∃ b' ∈ collateralBudgetSet F A c e p q, u b.consumption < u b'.consumption := by
  -- One unit of commodity `ℓ` at date 0 and what is left of it in each state.
  set δ : Fin L → ℝ := Pi.single ℓ 1 with hδ
  have hδnn : 0 ≤ δ := Pi.single_nonneg.mpr zero_le_one
  have hFδ : ∀ s, 0 ≤ F s δ := fun s => hFpos s δ hδnn
  set d : CommodityBundle S L := fun t => t.elim δ fun s => F s δ with hd
  have hdnn : 0 ≤ d := by
    intro t
    cases t with
    | none => exact hδnn
    | some s => exact hFδ s
  have hp₀ : 0 < p.val none ℓ := p.2 none ℓ
  set ε : ℝ := (p.val none ⬝ᵥ e none + q.val ⬝ᵥ b.sales -
    (p.val none ⬝ᵥ b.consumption none + q.val ⬝ᵥ b.purchases)) / p.val none ℓ with hε
  have hεpos : 0 < ε := div_pos (by linarith) hp₀
  set x' : CommodityBundle S L := b.consumption + ε • d with hx'
  have hx'0 : x' none = b.consumption none + ε • δ := rfl
  have hx's : ∀ s, x' (some s) = b.consumption (some s) + ε • F s δ := fun _ => rfl
  have hle : b.consumption ≤ x' := le_add_of_nonneg_right (smul_nonneg hεpos.le hdnn)
  refine ⟨⟨x', b.purchases, b.sales⟩, ⟨hx.trans hle, hφ, hψ, ?_, ?_, fun s => ?_⟩, ?_⟩
  · -- The date-0 budget holds with equality.
    change p.val none ⬝ᵥ x' none + q.val ⬝ᵥ b.purchases ≤ p.val none ⬝ᵥ e none + q.val ⬝ᵥ b.sales
    rw [hx'0, dotProduct_add, dotProduct_smul, hδ, dotProduct_single, mul_one, smul_eq_mul, hε,
      div_mul_cancel₀ _ hp₀.ne']
    linarith
  · exact hcoll.trans (hle none)
  · -- Each state budget gains as much income as spending.
    change p.val (some s) ⬝ᵥ x' (some s) + portfolioDelivery F A c b.sales s p ≤
      p.val (some s) ⬝ᵥ e (some s) + p.val (some s) ⬝ᵥ F s (x' none) +
        portfolioDelivery F A c b.purchases s p
    rw [hx's, hx'0, map_add, map_smul, dotProduct_add, dotProduct_add, dotProduct_smul]
    linarith [hstate s]
  · refine hustrict _ _ hx hle ?_
    by_cases hper : isPerishable F ℓ
    · refine Or.inr ⟨ℓ, hper, ?_⟩
      change b.consumption none ℓ < (b.consumption none + ε • δ) ℓ
      rw [Pi.add_apply, Pi.smul_apply, hδ, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith
    · obtain ⟨s, hs⟩ := not_forall.mp hper
      obtain ⟨m, hm⟩ := Function.ne_iff.mp hs
      refine Or.inl ⟨s, m, ?_⟩
      have hpos : 0 < F s δ m := lt_of_le_of_ne (hFδ s m) (Ne.symm hm)
      change b.consumption (some s) m < (b.consumption (some s) + ε • F s δ) m
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith

/-- **Constrained efficiency of collateral equilibrium under strict monotonicity.** With $S$
states at date $1$, $L$ commodities at each spot, $I$ consumers and $J$ securities, let the
durability maps $F_s$, a
bundle $x_0$ consumed at date $0$ leaving $F_s(x_0)$ in state $s$, be linear maps that preserve
nonnegative bundles, and let each consumer $i$, with endowment $e^i$, have a utility
$u^i$ on bundles that strictly increases from a nonnegative bundle $x$ to any bundle $y \ge x$
that is larger in some coordinate at date $1$, or in the date-$0$ coordinate of some perishable
commodity, one of which no part remains in any state. Let security $j$ promise $A_j(s, p)$ in state
$s$ at commodity prices $p$ and be backed by the collateral bundle $c_j$. Let commodity prices $p$,
positive in every coordinate, nonnegative security prices $q$ and plans $(x^i, \varphi^i, \psi^i)$
form a collateral equilibrium (`WantedExt.Economics.isCollateralEquilibrium`), and let the plans
$(\hat x^i, \hat\varphi^i, \hat\psi^i)$ form an admissible family at the prices $p$
(`IsAdmissible`): socially feasible, with each sale backed by its collateral and every state budget
met at $p$. Then the admissible plans do not Pareto dominate the equilibrium plans: it is not the
case that $u^i(\hat x^i) \ge u^i(x^i)$ for every consumer $i$ and $u^i(\hat x^i) > u^i(x^i)$ for
some consumer $i$.

Source: [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 7,
Theorem 4 and its proof, p. 485)][geanakoplos2014collateral], which states it for economies
meeting the standing assumptions of Section 2.5 (Assumptions 1–3, p. 450), Assumptions 3(c) and
3(d) among them, and for plans meeting its conditions (a)–(c), without the collateral constraint
that admissibility here also asks for and on which its proof relies. -/
theorem not_paretoDominates_of_isCollateralEquilibrium
    (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) (hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x)
    (hustrict : ∀ i x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u i x < u i y)
    {p : CommodityPrices S L} {q : SecurityPrices J} {a b : Fin I → CollateralPlan S L J}
    (heq : isCollateralEquilibrium F e u A c p q a) (hb : IsAdmissible F e A c p b) :
    ¬ ((∀ i, u i (a i).consumption ≤ u i (b i).consumption) ∧
      ∃ i, u i (a i).consumption < u i (b i).consumption) := by
  rintro ⟨hweak, i₀, hstrict⟩
  obtain ⟨-, -, -, hopt⟩ := heq
  obtain ⟨hnn, hcom, hsec, hcoll, hstate⟩ := hb
  -- Some commodity exists: otherwise all bundles are equal and no consumer is better off.
  have hL : Nonempty (Fin L) := by
    by_contra hL
    rw [not_nonempty_iff] at hL
    have : (b i₀).consumption = (a i₀).consumption :=
      funext fun _ => funext fun l => isEmptyElim l
    rw [this] at hstrict
    exact lt_irrefl _ hstrict
  obtain ⟨ℓ⟩ := hL
  -- The date-0 budget slack of each admissible plan.
  set slack : Fin I → ℝ := fun i => p.val none ⬝ᵥ e i none + q.val ⬝ᵥ (b i).sales -
    (p.val none ⬝ᵥ (b i).consumption none + q.val ⬝ᵥ (b i).purchases) with hslack
  -- A plan with nonnegative slack lies in its consumer's budget set.
  have hmem : ∀ i, 0 ≤ slack i → b i ∈ collateralBudgetSet F A c (e i) p q := by
    intro i hi
    have hi' : p.val none ⬝ᵥ (b i).consumption none + q.val ⬝ᵥ (b i).purchases ≤
        p.val none ⬝ᵥ e i none + q.val ⬝ᵥ (b i).sales := by
      simp only [hslack] at hi
      linarith
    exact ⟨(hnn i).1, (hnn i).2.1, (hnn i).2.2, hi', hcoll i, hstate i⟩
  -- No admissible plan has positive slack.
  have hle : ∀ i, slack i ≤ 0 := by
    intro i
    refine le_of_not_gt fun hpos => ?_
    have hpos' : p.val none ⬝ᵥ (b i).consumption none + q.val ⬝ᵥ (b i).purchases <
        p.val none ⬝ᵥ e i none + q.val ⬝ᵥ (b i).sales := by
      simp only [hslack] at hpos
      linarith
    obtain ⟨b', hb', hlt⟩ := exists_mem_collateralBudgetSet_lt F A c (u i) hFpos (hustrict i)
      (hnn i).1 (hnn i).2.1 (hnn i).2.2 (hcoll i) (hstate i) hpos' ℓ
    exact absurd ((hweak i).trans_lt hlt) (not_lt.mpr (hopt i b' hb'))
  -- The plan of the strictly better-off consumer has negative slack.
  have hlt : slack i₀ < 0 := by
    refine lt_of_not_ge fun hnonneg => ?_
    exact absurd hstrict (not_lt.mpr (hopt i₀ (b i₀) (hmem i₀ hnonneg)))
  -- Social feasibility makes the slacks sum to zero.
  have hsum : ∑ i, slack i = 0 := by
    have h0 : ∑ i, (b i).consumption none = ∑ i, e i none := by
      have := congrFun hcom none
      simp only [Finset.sum_apply, Pi.add_apply] at this
      rw [this]
      simp [survivingGoods]
    simp only [hslack, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← dotProduct_sum, h0, hsec]
    ring
  have hneg : ∑ i, slack i < 0 :=
    Finset.sum_neg' (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hlt⟩
  linarith

/-- **Constrained efficiency of collateral equilibrium.** Consider an economy with collateralized
securities, with $S \ge 1$ states at date $1$, $L \ge 1$ commodities at each spot, $I \ge 1$
consumers and $J$ securities, built by `WantedExt.Economics.economy_with_collateralized_securities`
from linear durability maps $F_s$, endowments $e^i$, utilities $u^i$, promises $A_j$ and collateral
bundles $c_j$ that meet its standing assumptions. Let commodity prices $p$, positive in every
coordinate, nonnegative security prices $q$ and plans $(x^i, \varphi^i, \psi^i)$ form a collateral
equilibrium of the economy, and let the plans $(\hat x^i, \hat\varphi^i, \hat\psi^i)$ form an
admissible family at the prices $p$ (`IsAdmissible`): socially feasible, with each sale backed by
its collateral and every state budget met at $p$. Then the admissible plans do not Pareto dominate
the equilibrium plans: it is not the case that $u^i(\hat x^i) \ge u^i(x^i)$ for every consumer $i$
and $u^i(\hat x^i) > u^i(x^i)$ for some consumer $i$.

Source: [J. Geanakoplos and W. R. Zame, *Collateral equilibrium, I: a basic framework* (Section 7,
Theorem 4 and its proof, p. 485)][geanakoplos2014collateral], which states it for plans meeting
its conditions (a)–(c), without the collateral constraint that admissibility here also asks for
and on which its proof relies. -/
theorem not_paretoDominates_of_mem_equilibria (S L I J : ℕ) (hS : 1 ≤ S) (hL : 1 ≤ L)
    (hI : 1 ≤ I) (F : Fin S → (Fin L → ℝ) →ₗ[ℝ] (Fin L → ℝ)) (e : Fin I → CommodityBundle S L)
    (u : Fin I → CommodityBundle S L → ℝ) (A : Fin J → Fin S × CommodityPrices S L → ℝ)
    (c : Fin J → Fin L → ℝ) (hFcont : Continuous (fun z : Fin S × (Fin L → ℝ) => F z.1 z.2))
    (hFpos : ∀ s x, 0 ≤ x → 0 ≤ F s x) (hAcont : ∀ j, Continuous (A j))
    (hAnn : ∀ j s p, 0 ≤ A j (s, p)) (hcn : ∀ j, 0 ≤ c j) (he : ∀ i, 0 ≤ e i ∧ e i ≠ 0)
    (hagg : ∀ t l, 0 < ((∑ i, e i) + survivingGoods F ((∑ i, e i) none)) t l)
    (hucont : ∀ i, ContinuousOn (u i) {x | 0 ≤ x})
    (huqc : ∀ i, QuasiconcaveOn ℝ {x | 0 ≤ x} (u i))
    (humono : ∀ i, MonotoneOn (u i) {x | 0 ≤ x})
    (hustrict : ∀ i x y, 0 ≤ x → x ≤ y →
      ((∃ s l, x (some s) l < y (some s) l) ∨
        (∃ l, isPerishable F l ∧ x none l < y none l)) →
      u i x < u i y)
    {p : CommodityPrices S L} {q : SecurityPrices J} {a b : Fin I → CollateralPlan S L J}
    (h : (p, q, a) ∈ (economy_with_collateralized_securities S L I J hS hL hI F e u A c hFcont
      hFpos hAcont hAnn hcn he hagg hucont huqc humono hustrict).val.equilibria)
    (hb : IsAdmissible F e A c p b) :
    ¬ ((∀ i, u i (a i).consumption ≤ u i (b i).consumption) ∧
      ∃ i, u i (a i).consumption < u i (b i).consumption) :=
  not_paretoDominates_of_isCollateralEquilibrium F e u A c hFpos hustrict
    (((economy_with_collateralized_securities S L I J hS hL hI F e u A c hFcont hFpos hAcont hAnn
      hcn he hagg hucont huqc humono hustrict).2.2.2.2.2.2.2 p q a).mp h) hb

end Domains.Economics.CollateralConstrainedEfficiency
