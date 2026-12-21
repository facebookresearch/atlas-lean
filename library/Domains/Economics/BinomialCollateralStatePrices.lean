/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.TwoPeriodCollateralEconomy

/-!
# State prices of a binomial collateral equilibrium

In a binomial two-period collateral economy with debt contracts, label the terminal states so
that the dividends satisfy $0 < d_D < d_U$, and suppose the max min contract $j^* = d_D$, the
largest promise that never defaults, is offered. When every contract is a positive promise, every
collateralized portfolio with summable deliveries pays at least as much in the up state as in the
down state, and a nonnegative amount in the down state. The asset price and the price of $j^*$
determine unique state prices $a$ and $b$. In a collateral
equilibrium of an economy satisfying its standing conditions, every traded contract and every
investor's portfolio is priced by $a$ and $b$. Both state prices are positive when every
investor gives positive discounted probability to both states and the aggregate initial asset
holding is positive; positive weights alone give $a > 0$.
-/

public section

namespace Domains.Economics.BinomialCollateralStatePrices

open WantedExt.Economics.TwoPeriodCollateralEconomyWanted

variable {H S : Type*}

/-- **Payoff of a portfolio.** For terminal dividends $d$ and a menu $J$ of debt contracts, the
portfolio with asset holding $y$ and contract trades $\varphi \in \mathbb R^J$ (a positive entry is
a sale, a negative entry a purchase) pays $w_s = y\,d_s - \sum_{j \in J} \varphi_j \min\{j, d_s\}$
in state $s$. For an infinite menu the sum is an infinite sum, and an infinite sum of a
non-summable family is read as $0$.

Source: as defined on the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
noncomputable def payoff (d : S → ℝ) {J : Set ℝ} (y : ℝ) (φ : J → ℝ) (s : S) : ℝ :=
  y * d s - ∑' j, φ j * debtDelivery d j.val s

/-- **Cost of a portfolio.** At asset price $p$ and contract prices $\pi$, the portfolio with
asset holding $y$ and contract trades $\varphi$ costs $p\,y - \sum_{j \in J} \varphi_j \pi_j$.
For an infinite menu the sum is an infinite sum, and an infinite sum of a non-summable family is
read as $0$.

Source: as defined on the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
noncomputable def cost {J : Set ℝ} (p : ℝ) (π : J → ℝ) (y : ℝ) (φ : J → ℝ) : ℝ :=
  p * y - ∑' j, φ j * π j

/-- **Collateralized portfolios.** The portfolio with asset holding $y$ and contract trades
$\varphi$ is collateralized when $\sum_{j \in J} \max\{0, \varphi_j\} \le y$: each unit of a
contract sold is backed by one unit of the asset. For an infinite menu the positive parts
$\max\{0, \varphi_j\}$ are also required to be summable; this requirement is ours, is automatic
for a finite menu, and is imposed by the budget sets of the economy too.

Source: as defined on the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
def IsCollateralized {J : Set ℝ} (y : ℝ) (φ : J → ℝ) : Prop :=
  (Summable fun j => max 0 (φ j)) ∧ ∑' j, max 0 (φ j) ≤ y

theorem payoff_def (d : S → ℝ) {J : Set ℝ} (y : ℝ) (φ : J → ℝ) (s : S) :
    payoff d y φ s = y * d s - ∑' j, φ j * debtDelivery d j.val s := by
  rw [payoff]

theorem cost_def {J : Set ℝ} (p : ℝ) (π : J → ℝ) (y : ℝ) (φ : J → ℝ) :
    cost p π y φ = p * y - ∑' j, φ j * π j := by
  rw [cost]

theorem isCollateralized_iff {J : Set ℝ} (y : ℝ) (φ : J → ℝ) :
    IsCollateralized y φ ↔ (Summable fun j => max 0 (φ j)) ∧ ∑' j, max 0 (φ j) ≤ y := by
  rw [IsCollateralized]

variable {d : S → ℝ} {e : S ≃ Bool}

-- A statement about every state is one about the two states.
private theorem forall_state {P : S → Prop} :
    (∀ s, P s) ↔ P (e.symm true) ∧ P (e.symm false) := by
  refine ⟨fun h => ⟨h _, h _⟩, fun h s => ?_⟩
  have hs := e.symm_apply_apply s
  cases hb : e s with
  | false => rw [hb] at hs; rw [← hs]; exact h.2
  | true => rw [hb] at hs; rw [← hs]; exact h.1

-- The delivery in the up state exceeds the one in the down state by at most the dividend
-- difference.
private theorem debtDelivery_up_sub_down_le (hnd : IsNondegenerateBinomial d e) (j : ℝ) :
    debtDelivery d j (e.symm true) - debtDelivery d j (e.symm false) ≤
      d (e.symm true) - d (e.symm false) := by
  unfold debtDelivery
  rcases le_total j (d (e.symm false)) with h | h
  · rw [min_eq_left h, min_eq_left (h.trans hnd.2.le)]; linarith [hnd.2]
  · rw [min_eq_right h]
    rcases le_total j (d (e.symm true)) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']

/-- **Payoff cone.** Let the terminal dividends satisfy $0 < d_D < d_U$ and let every contract
of the menu $J$ be a positive promise. Every collateralized portfolio $(y, \varphi)$ has a payoff
$w$ with $w_U \ge w_D \ge 0$, provided the deliveries $\varphi_j \min\{j, d_s\}$ are summable.
The summability hypothesis is ours: it is automatic for a finite menu and holds for every plan in
a budget set of the economy.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem payoff_cone (hnd : IsNondegenerateBinomial d e) {J : Set ℝ} (hJ : ∀ j ∈ J, 0 < j)
    {y : ℝ} {φ : J → ℝ} (hdel : ∀ s, Summable fun j => φ j * debtDelivery d j.val s)
    (hcol : IsCollateralized y φ) :
    payoff d y φ (e.symm false) ≤ payoff d y φ (e.symm true) ∧ 0 ≤ payoff d y φ (e.symm false) := by
  obtain ⟨hmax, hcol⟩ := (isCollateralized_iff _ _).1 hcol
  have hdD := hnd.1
  have hdU : 0 < d (e.symm true) := hnd.1.trans hnd.2
  constructor
  · -- `w_U - w_D = y (d_U - d_D) - Σ φ_j (δ_U(j) - δ_D(j)) ≥ (y - Σ φ_j⁺)(d_U - d_D) ≥ 0`.
    have hsub : Summable fun j : J => φ j * (debtDelivery d j.val (e.symm true) -
        debtDelivery d j.val (e.symm false)) := by
      simpa only [mul_sub] using (hdel (e.symm true)).sub (hdel (e.symm false))
    have hle : ∑' j : J, φ j * (debtDelivery d j.val (e.symm true) -
          debtDelivery d j.val (e.symm false)) ≤
        ∑' j : J, max 0 (φ j) * (d (e.symm true) - d (e.symm false)) := by
      refine Summable.tsum_le_tsum (fun j => ?_) hsub (hmax.mul_right _)
      have h1 : debtDelivery d j.val (e.symm false) ≤ debtDelivery d j.val (e.symm true) :=
        min_le_min_left _ hnd.2.le
      have h2 := debtDelivery_up_sub_down_le hnd (d := d) j.val
      have h3 : φ j ≤ max 0 (φ j) := le_max_right _ _
      have h4 : 0 ≤ max 0 (φ j) := le_max_left _ _
      nlinarith
    rw [hmax.tsum_mul_right] at hle
    have hsplit : ∑' j : J, φ j * (debtDelivery d j.val (e.symm true) -
        debtDelivery d j.val (e.symm false)) =
        ∑' j : J, φ j * debtDelivery d j.val (e.symm true) -
          ∑' j : J, φ j * debtDelivery d j.val (e.symm false) := by
      rw [← Summable.tsum_sub (hdel _) (hdel _)]
      simp only [mul_sub]
    rw [payoff_def, payoff_def]
    nlinarith [hnd.2]
  · have hle : ∑' j : J, φ j * debtDelivery d j.val (e.symm false) ≤
        ∑' j : J, max 0 (φ j) * d (e.symm false) := by
      refine Summable.tsum_le_tsum (fun j => ?_) (hdel _) (hmax.mul_right _)
      have h1 : 0 ≤ debtDelivery d j.val (e.symm false) := le_min (hJ j.val j.2).le hdD.le
      have h2 : debtDelivery d j.val (e.symm false) ≤ d (e.symm false) := min_le_right _ _
      have h3 : φ j ≤ max 0 (φ j) := le_max_right _ _
      have h4 : 0 ≤ max 0 (φ j) := le_max_left _ _
      nlinarith
    rw [hmax.tsum_mul_right] at hle
    rw [payoff_def]
    nlinarith

/-- **The payoff cone is spanned by two payoffs.** Let the terminal dividends satisfy
$0 < d_D < d_U$, so that the max min contract is $j^* = d_D$. A payoff $w$ satisfies
$w_U \ge w_D \ge 0$ exactly when it lies in the cone spanned by $(d_U - j^*, 0)$ and
$(j^*, j^*)$.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem payoff_cone_iff (hnd : IsNondegenerateBinomial d e) (w : S → ℝ) :
    (w (e.symm false) ≤ w (e.symm true) ∧ 0 ≤ w (e.symm false)) ↔
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
        w (e.symm true) = α * (d (e.symm true) - maxMinDebt d e) + β * maxMinDebt d e ∧
        w (e.symm false) = β * maxMinDebt d e := by
  rw [maxMinDebt, min_eq_right hnd.2.le]
  have hD := hnd.1
  have hDU : 0 < d (e.symm true) - d (e.symm false) := sub_pos.2 hnd.2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(w (e.symm true) - w (e.symm false)) / (d (e.symm true) - d (e.symm false)),
      w (e.symm false) / d (e.symm false), div_nonneg (by linarith) hDU.le,
      div_nonneg h2 hD.le, ?_, ?_⟩
    · field_simp; ring
    · field_simp
  · rintro ⟨α, β, hα, hβ, h1, h2⟩
    constructor
    · rw [h1, h2]; nlinarith
    · rw [h2]; positivity

/-- **Uniqueness of the state prices.** Let the terminal dividends satisfy $0 < d_D < d_U$ and
let the max min contract $j^* = d_D$ be among the contracts. For an asset price $p$ and contract
prices $\pi$ there are unique real numbers $a, b$ with $p = a\,d_U + b\,d_D$ and
$\pi_{j^*} = (a + b)\,j^*$.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which states it for the prices of a collateral equilibrium, and credits [A. Fostel and
J. Geanakoplos, *Leverage and default in binomial economies: a complete characterization*
(Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1 (Payoff Cone Lemma) and 2
(State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial State Pricing Corollary,
p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem existsUnique_statePrices {E : DebtEconomyData H S}
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    (p : ℝ) (π : E.contracts → ℝ) :
    ∃! ab : ℝ × ℝ, p = ab.1 * E.dividend (e.symm true) + ab.2 * E.dividend (e.symm false) ∧
      π ⟨_, hj⟩ = (ab.1 + ab.2) * maxMinDebt E.dividend e := by
  have hD := hnd.1
  have hDU : 0 < E.dividend (e.symm true) - E.dividend (e.symm false) := sub_pos.2 hnd.2
  set q := π ⟨_, hj⟩
  rw [maxMinDebt, min_eq_right hnd.2.le]
  refine ⟨((p - q) / (E.dividend (e.symm true) - E.dividend (e.symm false)),
    q / E.dividend (e.symm false) -
      (p - q) / (E.dividend (e.symm true) - E.dividend (e.symm false))), ⟨?_, ?_⟩, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    simp only at h1 h2
    have ha : a = (p - q) / (E.dividend (e.symm true) - E.dividend (e.symm false)) := by
      rw [eq_div_iff hDU.ne']; linarith
    have hb : b = q / E.dividend (e.symm false) - a := by
      rw [eq_sub_iff_add_eq, eq_div_iff hD.ne']; linarith
    rw [hb, ha]

/-! ### Modified plans -/

variable [Fintype H] [Fintype S] {E : DebtEconomyData H S}

-- A plan whose positions change on a finite set stays in the budget set when the changes in
-- consumption, asset holding, deliveries and collateral are covered.
omit [Fintype H] [Fintype S] in
private theorem mem_budgetSet_add {h : H} {p : ℝ} {π : E.contracts → ℝ}
    {z : DebtPlan S E.contracts} (hz : z ∈ budgetSet E h p π)
    (F : Finset E.contracts) (Δ : E.contracts → ℝ) (hΔ : ∀ k ∉ F, Δ k = 0) (dy : ℝ)
    (c : Option S → ℝ) (hc : ∀ t, 0 ≤ c t) (hy : 0 ≤ z.asset + dy)
    (h0 : c none - z.consumption none + p * dy ≤ ∑ k ∈ F, Δ k * π k)
    (hs : ∀ s, c (some s) - z.consumption (some s) ≤
      dy * E.dividend s - ∑ k ∈ F, Δ k * debtDelivery E.dividend k.val s)
    (hcol : ∑ k ∈ F, (max 0 (z.position k + Δ k) - max 0 (z.position k)) ≤ dy) :
    (⟨c, z.asset + dy, fun k => z.position k + Δ k⟩ : DebtPlan S E.contracts) ∈
      budgetSet E h p π := by
  obtain ⟨-, -, hsπ, hsδ, hsmax, hz0, hzs, hzcol⟩ := hz
  have hlin : ∀ g : E.contracts → ℝ, Summable (fun k => z.position k * g k) →
      HasSum (fun k => (z.position k + Δ k) * g k)
        (∑' k, z.position k * g k + ∑ k ∈ F, Δ k * g k) := by
    intro g hg
    have hfin : HasSum (fun k => Δ k * g k) (∑ k ∈ F, Δ k * g k) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hΔ k hk, zero_mul])
    simpa only [add_mul] using hg.hasSum.add hfin
  have hmaxsum : HasSum (fun k => max 0 (z.position k + Δ k))
      (∑' k, max 0 (z.position k) +
        ∑ k ∈ F, (max 0 (z.position k + Δ k) - max 0 (z.position k))) := by
    have h2 : HasSum (fun k => max 0 (z.position k + Δ k) - max 0 (z.position k))
        (∑ k ∈ F, (max 0 (z.position k + Δ k) - max 0 (z.position k))) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by rw [hΔ k hk, add_zero, sub_self])
    convert hsmax.hasSum.add h2 using 1
    funext k; ring
  refine ⟨hc, hy, (hlin π hsπ).summable, fun s => (hlin _ (hsδ s)).summable, hmaxsum.summable,
    ?_, fun s => ?_, ?_⟩
  · dsimp only
    rw [(hlin π hsπ).tsum_eq]
    have : p * (z.asset + dy - E.initialAsset h) = p * (z.asset - E.initialAsset h) + p * dy := by
      ring
    linarith
  · dsimp only
    rw [(hlin _ (hsδ s)).tsum_eq, add_mul]
    linarith [hzs s, hs s]
  · dsimp only
    rw [hmaxsum.tsum_eq]
    linarith

-- More root consumption is strictly better.
private theorem expectedUtility_lt_update_none [DecidableEq S] (hE : EconomyConditions E) {h : H}
    {c : Option S → ℝ} (hc : ∀ t, 0 ≤ c t) {δ : ℝ} (hδ : 0 < δ) :
    expectedUtility E h c < expectedUtility E h (Function.update c none (c none + δ)) := by
  unfold expectedUtility
  have hu := hE.utility_strictly_increasing h (Set.mem_Ici.2 (hc none))
    (Set.mem_Ici.2 (by linarith [hc none])) (by linarith : c none < c none + δ)
  simp only [Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true,
    Function.update_of_ne]
  linarith

-- More consumption in a state of positive discounted probability is strictly better.
private theorem expectedUtility_lt_update_some [DecidableEq S] (hE : EconomyConditions E) {h : H}
    {c : Option S → ℝ} (hc : ∀ t, 0 ≤ c t) {s : S} (hβ : 0 < E.discount h * E.probability h s)
    {δ : ℝ} (hδ : 0 < δ) :
    expectedUtility E h c < expectedUtility E h (Function.update c (some s) (c (some s) + δ)) := by
  unfold expectedUtility
  have hu := hE.utility_strictly_increasing h (Set.mem_Ici.2 (hc (some s)))
    (Set.mem_Ici.2 (by linarith [hc (some s)])) (by linarith : c (some s) < c (some s) + δ)
  have hsum : ∑ s', E.probability h s' *
        E.utility h (Function.update c (some s) (c (some s) + δ) (some s')) =
      ∑ s', E.probability h s' * E.utility h (c (some s')) +
        E.probability h s * (E.utility h (c (some s) + δ) - E.utility h (c (some s))) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ s)]
    have hrest : ∑ s' ∈ Finset.univ.erase s, E.probability h s' *
          E.utility h (Function.update c (some s) (c (some s) + δ) (some s')) =
        ∑ s' ∈ Finset.univ.erase s, E.probability h s' * E.utility h (c (some s')) := by
      refine Finset.sum_congr rfl (fun s' hs' => ?_)
      rw [Function.update_of_ne (by simpa using Finset.ne_of_mem_erase hs')]
    rw [hrest, Function.update_self]
    ring
  have h0 : Function.update c (some s) (c (some s) + δ) none = c none := by
    rw [Function.update_of_ne (by simp)]
  rw [h0, hsum]
  nlinarith [mul_pos hβ (sub_pos.2 hu)]

-- A traded contract has a buyer and a seller.
omit [Fintype S] in
private theorem exists_neg_and_pos {x : H → DebtPlan S E.contracts} {k : E.contracts}
    (hclear : ∑ h, (x h).position k = 0) (htr : ∃ h, (x h).position k ≠ 0) :
    (∃ h, (x h).position k < 0) ∧ ∃ h, 0 < (x h).position k := by
  obtain ⟨h₀, h₀ne⟩ := htr
  constructor
  · by_contra hcon
    push Not at hcon
    exact h₀ne ((Finset.sum_eq_zero_iff_of_nonneg (fun h _ => hcon h)).1 hclear h₀
      (Finset.mem_univ _))
  · by_contra hcon
    push Not at hcon
    exact h₀ne ((Finset.sum_eq_zero_iff_of_nonpos (fun h _ => hcon h)).1 hclear h₀
      (Finset.mem_univ _))

-- `max 0` is subadditive.
private theorem max_zero_add_sub_le (u v : ℝ) : max 0 (u + v) - max 0 u ≤ max 0 v := by
  have h1 : u ≤ max 0 u := le_max_right _ _
  have h2 : v ≤ max 0 v := le_max_right _ _
  have h3 : 0 ≤ max 0 u := le_max_left _ _
  have h4 : 0 ≤ max 0 v := le_max_left _ _
  have : max 0 (u + v) ≤ max 0 u + max 0 v := max_le (by linarith) (by linarith)
  linarith

-- The replicating portfolio of a payoff `w`: `y` units of the asset and `φ` units of `j*` sold.
private theorem replicate {a b p q dU dD wU wD y φ : ℝ} (hp : p = a * dU + b * dD)
    (hq : q = (a + b) * dD) (hy : y * (dU - dD) = wU - wD) (hφ : φ * dD = y * dD - wD) :
    y * dU - φ * dD = wU ∧ y * dD - φ * dD = wD ∧ p * y - φ * q = a * wU + b * wD := by
  have h1 : y * dU - φ * dD = wU := by linarith
  have h2 : y * dD - φ * dD = wD := by linarith
  refine ⟨h1, h2, ?_⟩
  rw [hp, hq]
  linear_combination a * h1 + b * h2

-- A buyer of a contract other than `j*` would gain by replicating it if it cost more than its
-- state-price value.
private theorem price_le_of_buyer (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e) {k : E.contracts}
    (hne : k ≠ ⟨_, hj⟩) {h : H} (hbuy : (x h).position k < 0) :
    π k ≤ a * debtDelivery E.dividend k.val (e.symm true) +
      b * debtDelivery E.dividend k.val (e.symm false) := by
  classical
  obtain ⟨-, -, hbud, -, -, -, -, hopt⟩ := heq
  have hD := hnd.1
  have hDU : 0 < E.dividend (e.symm true) - E.dividend (e.symm false) := sub_pos.2 hnd.2
  have hjsd : ∀ s, debtDelivery E.dividend (maxMinDebt E.dividend e) s =
      E.dividend (e.symm false) := by
    rw [forall_state (e := e), maxMinDebt, min_eq_right hnd.2.le]
    exact ⟨min_eq_left hnd.2.le, min_self _⟩
  replace hπ : π ⟨_, hj⟩ = (a + b) * E.dividend (e.symm false) := by
    rw [hπ, maxMinDebt, min_eq_right hnd.2.le]
  have hzb := hbud h
  have hkpos : 0 < k.val := hE.contract_pos k.val k.2
  have hδD : 0 ≤ debtDelivery E.dividend k.val (e.symm false) :=
    le_min hkpos.le hD.le
  have hδDU : debtDelivery E.dividend k.val (e.symm false) ≤
      debtDelivery E.dividend k.val (e.symm true) := min_le_min_left _ hnd.2.le
  generalize hδU : debtDelivery E.dividend k.val (e.symm true) = δU at *
  generalize hδD' : debtDelivery E.dividend k.val (e.symm false) = δD at *
  by_contra hlt
  push Not at hlt
  have htpos : 0 < -(x h).position k := by linarith
  set t := -(x h).position k with ht
  set y := (t * δU - t * δD) / (E.dividend (e.symm true) - E.dividend (e.symm false)) with hydef
  set φ := y - t * δD / E.dividend (e.symm false) with hφdef
  have hy : y * (E.dividend (e.symm true) - E.dividend (e.symm false)) = t * δU - t * δD :=
    div_mul_cancel₀ _ hDU.ne'
  have hφ : φ * E.dividend (e.symm false) = y * E.dividend (e.symm false) - t * δD := by
    rw [hφdef, sub_mul, div_mul_cancel₀ _ hD.ne']
  obtain ⟨hrU, hrD, hrc⟩ := replicate hp hπ hy hφ
  have hy0 : 0 ≤ y := div_nonneg (by nlinarith) hDU.le
  have hφy : φ ≤ y := by
    rw [hφdef]; linarith [div_nonneg (mul_nonneg htpos.le hδD) hD.le]
  have hsvpos : 0 < t * (π ⟨k.val, k.2⟩ - (a * δU + b * δD)) := mul_pos htpos (by linarith)
  have hmem := mem_budgetSet_add hzb ({k, ⟨_, hj⟩} : Finset E.contracts)
    (fun i => if i = k then t else if i = ⟨_, hj⟩ then φ else 0)
    (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [ite_eq_right hi.1, ite_eq_right hi.2]) y
    (Function.update (x h).consumption none
      ((x h).consumption none + t * (π ⟨k.val, k.2⟩ - (a * δU + b * δD))))
    (fun τ => by
      rcases eq_or_ne τ none with rfl | hτ
      · rw [Function.update_self]; linarith [hzb.1 none]
      · rw [Function.update_of_ne hτ]; exact hzb.1 τ)
    (by linarith [hzb.2.1])
    (by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl,
        Function.update_self]
      nlinarith [hrc])
    (fun s => by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl,
        Function.update_of_ne (by simp), hjsd s, sub_self]
      revert s
      rw [forall_state (e := e)]
      constructor
      · rw [hδU]; linarith
      · rw [hδD']; linarith)
    (by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl, ht,
        add_neg_cancel, max_self, max_eq_left_of_lt hbuy]
      linarith [max_zero_add_sub_le ((x h).position ⟨_, hj⟩) φ, max_le hy0 hφy])
  exact absurd (hopt h _ hmem) (not_le.2 (expectedUtility_lt_update_none hE hzb.1 hsvpos))

-- A seller of a contract other than `j*` would gain by replacing the contract and its collateral
-- by a replicating portfolio if the contract sold for less than its state-price value.
private theorem le_price_of_seller (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e) {k : E.contracts}
    (hne : k ≠ ⟨_, hj⟩) {h : H} (hsell : 0 < (x h).position k) :
    a * debtDelivery E.dividend k.val (e.symm true) +
      b * debtDelivery E.dividend k.val (e.symm false) ≤ π k := by
  classical
  obtain ⟨-, -, hbud, -, -, -, -, hopt⟩ := heq
  have hD := hnd.1
  have hDU : 0 < E.dividend (e.symm true) - E.dividend (e.symm false) := sub_pos.2 hnd.2
  have hjsd : ∀ s, debtDelivery E.dividend (maxMinDebt E.dividend e) s =
      E.dividend (e.symm false) := by
    rw [forall_state (e := e), maxMinDebt, min_eq_right hnd.2.le]
    exact ⟨min_eq_left hnd.2.le, min_self _⟩
  replace hπ : π ⟨_, hj⟩ = (a + b) * E.dividend (e.symm false) := by
    rw [hπ, maxMinDebt, min_eq_right hnd.2.le]
  have hzb := hbud h
  have hδDle : debtDelivery E.dividend k.val (e.symm false) ≤ E.dividend (e.symm false) :=
    min_le_right _ _
  have hδsub := debtDelivery_up_sub_down_le hnd (d := E.dividend) k.val
  have htle : (x h).position k ≤ (x h).asset := by
    have h1 := hzb.2.2.2.2.1.le_tsum k (fun j _ => le_max_left 0 ((x h).position j))
    rw [max_eq_right hsell.le] at h1
    exact h1.trans hzb.2.2.2.2.2.2.2
  generalize hδU : debtDelivery E.dividend k.val (e.symm true) = δU at *
  generalize hδD' : debtDelivery E.dividend k.val (e.symm false) = δD at *
  subst hp
  by_contra hlt
  push Not at hlt
  set t := (x h).position k with ht
  set y := (t * (E.dividend (e.symm true) - δU) - t * (E.dividend (e.symm false) - δD)) /
    (E.dividend (e.symm true) - E.dividend (e.symm false)) with hydef
  set φ := y - t * (E.dividend (e.symm false) - δD) / E.dividend (e.symm false) with hφdef
  have hy : y * (E.dividend (e.symm true) - E.dividend (e.symm false)) =
      t * (E.dividend (e.symm true) - δU) - t * (E.dividend (e.symm false) - δD) :=
    div_mul_cancel₀ _ hDU.ne'
  have hφ : φ * E.dividend (e.symm false) =
      y * E.dividend (e.symm false) - t * (E.dividend (e.symm false) - δD) := by
    rw [hφdef, sub_mul, div_mul_cancel₀ _ hD.ne']
  obtain ⟨hrU, hrD, hrc⟩ := replicate rfl hπ hy hφ
  have hy0 : 0 ≤ y := div_nonneg (by nlinarith) hDU.le
  have hφy : φ ≤ y := by
    rw [hφdef]; linarith [div_nonneg (mul_nonneg hsell.le (sub_nonneg.2 hδDle)) hD.le]
  have hsvpos : 0 < t * (a * δU + b * δD - π ⟨k.val, k.2⟩) := mul_pos hsell (by linarith)
  have hmem := mem_budgetSet_add hzb ({k, ⟨_, hj⟩} : Finset E.contracts)
    (fun i => if i = k then -t else if i = ⟨_, hj⟩ then φ else 0)
    (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [ite_eq_right hi.1, ite_eq_right hi.2]) (y - t)
    (Function.update (x h).consumption none
      ((x h).consumption none + t * (a * δU + b * δD - π ⟨k.val, k.2⟩)))
    (fun τ => by
      rcases eq_or_ne τ none with rfl | hτ
      · rw [Function.update_self]; linarith [hzb.1 none]
      · rw [Function.update_of_ne hτ]; exact hzb.1 τ)
    (by linarith)
    (by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl,
        Function.update_self]
      nlinarith [hrc])
    (fun s => by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl,
        Function.update_of_ne (by simp), hjsd s, sub_self]
      revert s
      rw [forall_state (e := e)]
      constructor
      · rw [hδU]; nlinarith [hrU]
      · rw [hδD']; nlinarith [hrD])
    (by
      rw [Finset.sum_pair hne, ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl, ← ht,
        add_neg_cancel, max_self, max_eq_right hsell.le]
      linarith [max_zero_add_sub_le ((x h).position ⟨_, hj⟩) φ, max_le hy0 hφy])
  exact absurd (hopt h _ hmem) (not_le.2 (expectedUtility_lt_update_none hE hzb.1 hsvpos))

/-! ### State prices -/

/-- **Traded contracts are priced by the state prices.** Take a binomial two-period
collateral economy with debt contracts satisfying the economy's standing conditions, with terminal
dividends $0 < d_D < d_U$ and the max min contract $j^* = d_D$ among the contracts. Let $(p, \pi)$
with plans $(c^h, y^h, \varphi^h)_h$ be a collateral equilibrium, and let $a, b$ be its state
prices: $p = a\,d_U + b\,d_D$ and $\pi_{j^*} = (a + b)\,j^*$.
Every contract $j$ that some investor trades has price
$\pi_j = a\min\{j, d_U\} + b\min\{j, d_D\}$.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem price_eq_of_traded (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e) {k : E.contracts}
    (htr : ∃ h, (x h).position k ≠ 0) :
    π k = a * min k.val (E.dividend (e.symm true)) + b * min k.val (E.dividend (e.symm false)) := by
  rcases eq_or_ne k ⟨_, hj⟩ with rfl | hne
  · rw [hπ]
    dsimp only
    rw [maxMinDebt, min_eq_right hnd.2.le, min_eq_left hnd.2.le, min_self]
    ring
  · obtain ⟨⟨hb, hbuy⟩, ⟨hs, hsell⟩⟩ := exists_neg_and_pos (heq.2.2.2.2.2.2.1 k) htr
    exact le_antisymm (price_le_of_buyer hE hnd hj heq hp hπ hne hbuy)
      (le_price_of_seller hE hnd hj heq hp hπ hne hsell)

/-- **Portfolio costs at the state prices.** Take a binomial two-period
collateral economy with debt contracts satisfying the economy's standing conditions, with terminal
dividends $0 < d_D < d_U$ and the max min contract $j^* = d_D$ among the contracts. Let $(p, \pi)$
with plans $(c^h, y^h, \varphi^h)_h$ be a collateral equilibrium, and let $a, b$ be its state
prices: $p = a\,d_U + b\,d_D$ and $\pi_{j^*} = (a + b)\,j^*$.
Each investor's equilibrium portfolio costs $a\,w_U + b\,w_D$, where $w$ is
its payoff.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem cost_eq (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e) (h : H) :
    cost p π (x h).asset (x h).position =
      a * payoff E.dividend (x h).asset (x h).position (e.symm true) +
        b * payoff E.dividend (x h).asset (x h).position (e.symm false) := by
  have hzb := heq.2.2.1 h
  have hterm : ∀ k, (x h).position k * π k = a * ((x h).position k *
      debtDelivery E.dividend k.val (e.symm true)) + b * ((x h).position k *
        debtDelivery E.dividend k.val (e.symm false)) := by
    intro k
    by_cases hk : (x h).position k = 0
    · rw [hk]; ring
    · rw [price_eq_of_traded hE hnd hj heq hp hπ ⟨h, hk⟩]
      unfold debtDelivery
      ring
  have hU := hzb.2.2.2.1 (e.symm true)
  have hD := hzb.2.2.2.1 (e.symm false)
  rw [cost_def, payoff_def, payoff_def, tsum_congr hterm,
    Summable.tsum_add (hU.mul_left a) (hD.mul_left b), hU.tsum_mul_left, hD.tsum_mul_left, hp]
  ring

/-- **The up-state price is positive.** Take a binomial two-period
collateral economy with debt contracts satisfying the economy's standing conditions, with terminal
dividends $0 < d_D < d_U$ and the max min contract $j^* = d_D$ among the contracts. Let $(p, \pi)$
with plans $(c^h, y^h, \varphi^h)_h$ be a collateral equilibrium, and let $a, b$ be its state
prices: $p = a\,d_U + b\,d_D$ and $\pi_{j^*} = (a + b)\,j^*$.
If every investor $h$ has positive discounted probabilities $\beta_h \gamma^h_U$
and $\beta_h \gamma^h_D$ of the two states, then $a > 0$.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem statePrice_up_pos (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e)
    (hβ : ∀ h, 0 < E.discount h * E.probability h (e.symm true) ∧
      0 < E.discount h * E.probability h (e.symm false)) : 0 < a := by
  classical
  by_contra ha
  push Not at ha
  obtain ⟨h⟩ : Nonempty H := by
    by_contra hH
    rw [not_nonempty_iff] at hH
    have := hE.root_aggregate_pos
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact lt_irrefl _ this
  obtain ⟨-, -, hbud, -, -, -, -, hopt⟩ := heq
  have hD := hnd.1
  have hDU : 0 < E.dividend (e.symm true) - E.dividend (e.symm false) := sub_pos.2 hnd.2
  have hjsd : ∀ s, debtDelivery E.dividend (maxMinDebt E.dividend e) s =
      E.dividend (e.symm false) := by
    rw [forall_state (e := e), maxMinDebt, min_eq_right hnd.2.le]
    exact ⟨min_eq_left hnd.2.le, min_self _⟩
  replace hπ : π ⟨_, hj⟩ = (a + b) * E.dividend (e.symm false) := by
    rw [hπ, maxMinDebt, min_eq_right hnd.2.le]
  have hzb := hbud h
  have hUD : (some (e.symm false) : Option S) ≠ some (e.symm true) := by
    simp [e.symm.injective.eq_iff]
  have hmem := mem_budgetSet_add hzb ({⟨_, hj⟩} : Finset E.contracts)
    (fun i => if i = ⟨_, hj⟩ then 1 else 0)
    (fun i hi => ite_eq_right (Finset.notMem_singleton.1 hi)) 1
    (Function.update (x h).consumption (some (e.symm true))
      ((x h).consumption (some (e.symm true)) +
        (E.dividend (e.symm true) - E.dividend (e.symm false))))
    (fun τ => by
      rcases eq_or_ne τ (some (e.symm true)) with rfl | hτ
      · rw [Function.update_self]; linarith [hzb.1 (some (e.symm true))]
      · rw [Function.update_of_ne hτ]; exact hzb.1 τ)
    (by linarith [hzb.2.1])
    (by
      rw [Finset.sum_singleton, ite_eq_left rfl, Function.update_of_ne (by simp), hπ, hp]
      nlinarith)
    (fun s => by
      rw [Finset.sum_singleton, ite_eq_left rfl, hjsd s]
      revert s
      rw [forall_state (e := e)]
      constructor
      · rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hUD]; linarith)
    (by
      rw [Finset.sum_singleton, ite_eq_left rfl]
      linarith [max_zero_add_sub_le ((x h).position ⟨_, hj⟩) 1,
        max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)])
  exact absurd (hopt h _ hmem) (not_le.2 (expectedUtility_lt_update_some hE hzb.1 (hβ h).1 hDU))

/-- **The down-state price is positive.** Take a binomial two-period
collateral economy with debt contracts satisfying the economy's standing conditions, with terminal
dividends $0 < d_D < d_U$ and the max min contract $j^* = d_D$ among the contracts. Let $(p, \pi)$
with plans $(c^h, y^h, \varphi^h)_h$ be a collateral equilibrium, and let $a, b$ be its state
prices: $p = a\,d_U + b\,d_D$ and $\pi_{j^*} = (a + b)\,j^*$.
If every investor $h$ has positive discounted probabilities $\beta_h \gamma^h_U$
and $\beta_h \gamma^h_D$ of the two states and the aggregate initial asset holding
$\sum_h y^h_{0*}$ is positive, then $b > 0$.

Source: Derived here from the repository page [State prices of a binomial collateral equilibrium](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Economics/general-equilibrium/incomplete-markets-and-collateral/leverage-and-default-in-binomial-economies/state-prices-of-a-binomial-collateral-equilibrium.md),
which credits [A. Fostel and J. Geanakoplos, *Leverage and default in binomial economies: a
complete characterization* (Section 3.2.1, the proof of the Binomial No-Default Theorem, steps 1
(Payoff Cone Lemma) and 2 (State Pricing Lemma), pp. 2204–2206, and the proof of the Binomial
State Pricing Corollary, p. 2208)][fostel2015leverage] (not read; unverified). -/
theorem statePrice_down_pos (hE : EconomyConditions E)
    (hnd : IsNondegenerateBinomial E.dividend e) (hj : maxMinDebt E.dividend e ∈ E.contracts)
    {p : ℝ} {π : E.contracts → ℝ} {x : H → DebtPlan S E.contracts}
    (heq : isCollateralEquilibrium E p π x) {a b : ℝ}
    (hp : p = a * E.dividend (e.symm true) + b * E.dividend (e.symm false))
    (hπ : π ⟨_, hj⟩ = (a + b) * maxMinDebt E.dividend e)
    (hβ : ∀ h, 0 < E.discount h * E.probability h (e.symm true) ∧
      0 < E.discount h * E.probability h (e.symm false))
    (hY : 0 < ∑ h, E.initialAsset h) : 0 < b := by
  classical
  by_contra hb
  push Not at hb
  have hcost := cost_eq hE hnd hj heq hp hπ
  obtain ⟨-, -, hbud, -, -, hasset, hclear, hopt⟩ := heq
  have hD := hnd.1
  have hDU : 0 < E.dividend (e.symm true) - E.dividend (e.symm false) := sub_pos.2 hnd.2
  have hjsd : ∀ s, debtDelivery E.dividend (maxMinDebt E.dividend e) s =
      E.dividend (e.symm false) := by
    rw [forall_state (e := e), maxMinDebt, min_eq_right hnd.2.le]
    exact ⟨min_eq_left hnd.2.le, min_self _⟩
  replace hπ : π ⟨_, hj⟩ = (a + b) * E.dividend (e.symm false) := by
    rw [hπ, maxMinDebt, min_eq_right hnd.2.le]
  -- Aggregate payoffs are the aggregate asset's dividends.
  have hagg : ∀ s, ∑ h, ∑' k, (x h).position k * debtDelivery E.dividend k.val s = 0 := by
    intro s
    rw [← Summable.tsum_finsetSum (fun h _ => (hbud h).2.2.2.1 s)]
    simp_rw [← Finset.sum_mul, hclear, zero_mul, tsum_zero]
  have hY' : ∑ h, (x h).asset = ∑ h, E.initialAsset h := by
    rw [Finset.sum_sub_distrib] at hasset; linarith
  have hsum : ∀ s, ∑ h, payoff E.dividend (x h).asset (x h).position s =
      (∑ h, E.initialAsset h) * E.dividend s := by
    intro s
    simp_rw [payoff_def]
    rw [Finset.sum_sub_distrib, hagg s, ← Finset.sum_mul, hY', sub_zero]
  obtain ⟨h, -, hlt⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun h => payoff E.dividend (x h).asset (x h).position (e.symm false))
    (g := fun h => payoff E.dividend (x h).asset (x h).position (e.symm true)) (by
      rw [hsum, hsum]; exact mul_lt_mul_of_pos_left hnd.2 hY)
  have hzb := hbud h
  obtain ⟨-, hwD⟩ := payoff_cone hnd (fun j hj' => hE.contract_pos j hj') hzb.2.2.2.1
    ((isCollateralized_iff _ _).2 ⟨hzb.2.2.2.2.1, hzb.2.2.2.2.2.2.2⟩)
  set wU := payoff E.dividend (x h).asset (x h).position (e.symm true) with hwUdef
  set wD := payoff E.dividend (x h).asset (x h).position (e.symm false) with hwDdef
  have hcosth := hcost h
  rw [cost_def] at hcosth
  have hUD : (some (e.symm true) : Option S) ≠ some (e.symm false) := by
    simp [e.symm.injective.eq_iff]
  set v := -(wU / E.dividend (e.symm false)) with hv
  have hv0 : v ≤ 0 := by rw [hv]; exact neg_nonpos.2 (div_nonneg (by linarith) hD.le)
  have hite : ∀ g : E.contracts → ℝ,
      HasSum (fun i => (if i = ⟨_, hj⟩ then v else 0) * g i) (v * g ⟨_, hj⟩) := fun g => by
    convert hasSum_ite_eq (⟨_, hj⟩ : E.contracts) (v * g ⟨_, hj⟩) using 1
    funext i
    split_ifs with hi
    · rw [hi]
    · rw [zero_mul]
  have hlinπ := hite π
  have hlinδ := fun s => hite (fun k => debtDelivery E.dividend k.val s)
  have hmax : HasSum (fun i => max 0 (if i = (⟨_, hj⟩ : E.contracts) then v else 0)) (max 0 v) := by
    convert hasSum_ite_eq (⟨_, hj⟩ : E.contracts) (max 0 v) using 1
    funext i
    split_ifs <;> simp
  have hc' : ∀ τ, 0 ≤ Function.update (x h).consumption (some (e.symm false))
      ((x h).consumption (some (e.symm false)) + (wU - wD)) τ := fun τ => by
    rcases eq_or_ne τ (some (e.symm false)) with rfl | hτ
    · rw [Function.update_self]; linarith [hzb.1 (some (e.symm false))]
    · rw [Function.update_of_ne hτ]; exact hzb.1 τ
  have hmem : (⟨Function.update (x h).consumption (some (e.symm false))
      ((x h).consumption (some (e.symm false)) + (wU - wD)), 0,
      fun k => if k = ⟨_, hj⟩ then v else 0⟩ : DebtPlan S E.contracts) ∈ budgetSet E h p π := by
    refine ⟨hc', le_rfl, hlinπ.summable, fun s => (hlinδ s).summable, hmax.summable, ?_,
      fun s => ?_, ?_⟩
    · dsimp only
      rw [hlinπ.tsum_eq, Function.update_of_ne (by simp), hπ]
      have h0 := hzb.2.2.2.2.2.1
      have hvπ : v * ((a + b) * E.dividend (e.symm false)) = -((a + b) * wU) := by
        rw [hv]; field_simp
      rw [hvπ]
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨hb, (sub_pos.2 hlt).le⟩)]
    · dsimp only
      rw [(hlinδ s).tsum_eq, hjsd s]
      have hvd : v * E.dividend (e.symm false) = -wU := by rw [hv]; field_simp
      revert s
      rw [forall_state (e := e)]
      constructor
      · rw [Function.update_of_ne hUD, zero_mul, hvd]
        have := hzb.2.2.2.2.2.2.1 (e.symm true)
        rw [hwUdef, payoff_def]
        linarith
      · rw [Function.update_self, zero_mul, hvd]
        have := hzb.2.2.2.2.2.2.1 (e.symm false)
        rw [hwDdef, payoff_def] at *
        linarith
    · dsimp only
      rw [hmax.tsum_eq, max_eq_left hv0]
  exact absurd (hopt h _ hmem)
    (not_le.2 (expectedUtility_lt_update_some hE hzb.1 (hβ h).2 (sub_pos.2 hlt)))

end Domains.Economics.BinomialCollateralStatePrices
