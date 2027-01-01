/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LeastCore
public import MathlibExt.GameTheory.WeightedVoting
public import MathlibExt.GameTheory.ApproximateCore
public import MathlibExt.GameTheory.CoreWorthCertificate
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The sharp core obstruction in Four Stockholders

Changing the quota can create veto players. At the original quota there is no veto; more
quantitatively, even an efficient vector of unrestricted real transfers must leave a proper
coalition with a shortfall of at least one third.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 12.3.3 and Exercise 12.a, p. 208. The example
gives the six-share quota, coalition values and Shapley powers; the exercise asks for core
emptiness. The quota comparison, balanced certificate and sharp least-core computation are
proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FourStockholders

open Finset ShapleyValue SimpleGame WeightedVoting BondarevaShapleyWanted ApproximateCore
open Nucleolus LeastCoreWanted

private abbrev P := Fin 4
private abbrev shares (i : P) := i.val + 1

/-- **Four-stockholder voting game at a positive quota.**
The four holders have one, two, three and four shares in order (indices zero through three).
At a positive integer quota $q$ a coalition has transferable worth one if its shares total at
least $q$, and zero otherwise. A quota above ten makes even the grand coalition lose.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.3.3, p. 208, gives these weights at quota six. The arbitrary
positive quota used for comparison, including quotas above total weight, is defined here. -/
noncomputable def game (q : ℕ) (hq : 0 < q) : CoopGame (Fin 4) :=
  weightedGame (fun i => i.val + 1) q hq

private noncomputable abbrev v := game 6 (by decide)
private theorem worth6 (S : Finset P) :
    v.charFun ↑S = if 6 ≤ ∑ j ∈ S, shares j then 1 else 0 := weightedGame_charFun_coe S
private theorem total_shares : ∑ i, shares i = 10 := by decide
private theorem remaining (i : P) : ∑ j ∈ univ.erase i, shares j = 9 - i.val := by
  revert i; decide
private theorem grand (q : ℕ) (hq : 0 < q) :
    (game q hq).charFun Set.univ = if q ≤ 10 then 1 else 0 := by
  rw [game, weightedGame_charFun_univ, total_shares]

/-- **All core allocations as the four-stockholder quota varies.**
With shares $1,2,3,4$ and positive integer quota $q\le10$, a real allocation is in the core
exactly when it is nonnegative, totals one and pays nothing to each holder whose removal
leaves enough shares to win. Equivalently a holder of $w$ shares may receive positive payoff
only if $q+w>10$. For $q>10$ the only core allocation is the zero vector. Over all positive
quotas the core is nonempty exactly for $q\ge7$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.3.3 and Exercise 12.a, p. 208, specify the quota-six game and ask
for its core obstruction. The change of quota and complete allocation criterion are proved here. -/
theorem quota_core (q : ℕ) (hq : 0 < q) :
    (∀ x : Fin 4 → ℝ, IsCoreAllocation (game q hq) x ↔
      if q ≤ 10 then (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, q + (i.val + 1) ≤ 10 → x i = 0
      else x = 0) ∧ ((∃ x, IsCoreAllocation (game q hq) x) ↔ 7 ≤ q) := by
  by_cases h : q ≤ 10
  · have simple : IsSimple (game q hq) := isSimple_weightedGame_iff.mpr (total_shares ▸ h)
    have veto (i : P) : IsVeto (game q hq) i ↔ 10 < q + (i.val + 1) := by
      rw [game, isVeto_weightedGame_iff, remaining]; have hi := i.isLt; omega
    constructor
    · intro x; rw [ite_eq_left h, isCoreAllocation_iff_veto simple]; simp only [veto, not_lt]
    · rw [exists_isCoreAllocation_iff simple]; constructor
      · rintro ⟨i, hi⟩; have := (veto i).mp hi; have := i.isLt; omega
      · intro hi; exact ⟨3, (veto 3).mpr (by change 10 < q + 4; omega)⟩
  · have zero (S : Finset P) : (game q hq).charFun ↑S = 0 := by
      rw [game, weightedGame_charFun_coe]; apply ite_eq_right
      change ¬ q ≤ ∑ i ∈ S, shares i
      have hle : ∑ i ∈ S, shares i ≤ 10 := total_shares ▸ sum_le_sum_of_subset (subset_univ S)
      omega
    have iff0 (x : P → ℝ) : IsCoreAllocation (game q hq) x ↔ x = 0 := by
      constructor
      · rintro ⟨he, hc⟩; rw [grand, ite_eq_right h] at he
        have hn (i : P) : 0 ≤ x i := by
          have hh := hc {i}; rw [zero, sum_singleton] at hh; exact hh
        funext i; exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (mem_univ i)
      · rintro rfl; exact ⟨by simp [grand, h], fun S => by simp [zero]⟩
    simp only [ite_eq_right h, iff0]
    exact ⟨fun _ => trivial, ⟨fun _ => by omega, fun _ => ⟨0, rfl⟩⟩⟩

private theorem grand6 : v.charFun Set.univ = 1 := by rw [grand]; norm_num

private abbrev C24 : Finset P := {1, 3}
private abbrev C134 : Finset P := {0, 2, 3}
private abbrev C123 : Finset P := {0, 1, 2}
private abbrev cert : Finset (Finset P) := {C24, C134, C123}

/-- **Balanced winning-coalition certificate at quota six.**
For holders named by their shares, give coalitions $24$, $134$, $123$ weight one half each
and all other coalitions zero. Each holder is covered with total weight one. The weighted
coalition worth is $3/2$, whereas efficiency supplies only one unit. These nonnegative weights
therefore obstruct a core allocation in the six-share game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.3.3 and Exercise 12.a, p. 208, specify the winning coalitions
and ask to show core emptiness. The balanced certificate and its obstruction are proved here. -/
theorem balanced_obstruction :
    let w := fun S : Finset (Fin 4) =>
      if S ∈ ({{1, 3}, {0, 2, 3}, {0, 1, 2}} : Finset _) then (1 / 2 : ℝ) else 0
    IsBalancedWeights w ∧ (∑ S, w S * (game 6 (by decide)).charFun ↑S) = 3 / 2 ∧
      ¬ ∃ x, IsCoreAllocation (game 6 (by decide)) x := by
  let w := fun S : Finset P => if S ∈ cert then (1 / 2 : ℝ) else 0
  change IsBalancedWeights w ∧ (∑ S, w S * v.charFun ↑S) = 3 / 2 ∧ _
  have cov : ∀ i : P, ((univ.filter (i ∈ ·)).filter (· ∈ cert)).card = 2 := by decide
  have good : ∀ S ∈ cert, 6 ≤ ∑ j ∈ S, shares j := by decide
  have worth (S : Finset P) : w S * v.charFun ↑S = w S := by
    rw [worth6]; by_cases h : S ∈ cert
    · rw [ite_eq_left (good S h), mul_one]
    · simp only [w, ite_eq_right h, zero_mul]
  have h0 : (∅ : Finset P) ∉ cert := by decide
  have hsize : (univ.filter (fun S : Finset P => S ∈ cert)).card = 3 := by decide
  have hw : IsBalancedWeights w := ⟨by exact ite_eq_right h0,
    fun S => by dsimp [w]; split <;> norm_num,
    fun i => by dsimp [w]; rw [← sum_filter, sum_const, cov]; norm_num⟩
  have hsum : (∑ S, w S * v.charFun ↑S) = 3 / 2 := by
    simp_rw [worth]; dsimp [w]; rw [← sum_filter, sum_const, hsize]; norm_num
  refine ⟨hw, hsum, fun ⟨x, hx⟩ => not_isCoreAllocation_of_balancedGap hw ?_ x hx⟩
  rw [grand6, hsum]; norm_num

private noncomputable abbrev opt : P → ℝ := ![0, 1 / 3, 1 / 3, 1 / 3]
private abbrev four : 2 ≤ Fintype.card P := by decide

-- Rational arithmetic checks all proper coalitions, then the inequalities are cast to reals.
private theorem checked {a : P → ℚ} {x : P → ℝ} {t : ℚ} (hx : ∀ i, x i = (a i : ℝ))
    (h : ∀ S : Finset P, (if 6 ≤ ∑ i ∈ S, shares i then (1 : ℚ) else 0) - ∑ i ∈ S, a i ≤ t) :
    ∀ S : Finset P, excess v x S ≤ (t : ℝ) := by
  intro S; rw [excess, worth6]; simp_rw [hx]; rw [← Rat.cast_sum]
  have hh := h S; by_cases hw : 6 ≤ ∑ i ∈ S, shares i
  · rw [ite_eq_left hw] at hh ⊢; exact_mod_cast hh
  · rw [ite_eq_right hw] at hh ⊢; exact_mod_cast hh

private theorem opt_feasible : opt ∈ strongEpsilonCore v (1 / 3) := by
  refine ⟨?_, ?_⟩
  · change ∑ i, opt i = _; rw [grand6]; norm_num [Fin.sum_univ_four, opt]
  · have hl := checked (a := ![0, 1 / 3, 1 / 3, 1 / 3]) (x := opt) (t := 1 / 3)
      (by intro i; fin_cases i <;> norm_num [opt]) (by decide +kernel)
    intro S _; simpa using hl S

private theorem small_slack {x : P → ℝ} {t : ℝ} (h : x ∈ strongEpsilonCore v t) :
    1 / 3 ≤ t ∧ (t ≤ 1 / 3 → x = opt) := by
  obtain ⟨eff, stable⟩ := h
  change ∑ i, x i = _ at eff; rw [grand6, Fin.sum_univ_four] at eff
  have hA := stable C24 (by decide); have hB := stable C134 (by decide)
  have hC := stable C123 (by decide); have hD := stable {2, 3} (by decide)
  have hE := stable {0, 1, 3} (by decide)
  simp only [excess, worth6] at hA hB hC hD hE
  norm_num [shares, C24, C134, C123] at hA hB hC hD hE
  refine ⟨by linarith, fun ht => ?_⟩
  funext i; fin_cases i <;> norm_num [opt] <;> linarith

/-- **Exact strong-core threshold and its unique least-core allocation.**
For Four Stockholders with shares $1,2,3,4$ and quota six, let the strong $t$-core consist of
real efficient allocations with coalition excess (worth minus allocated sum) at most $t$ for
every proper nonempty coalition. It is nonempty exactly when $t\ge1/3$. At the threshold the
entire set is the single allocation $(0,1/3,1/3,1/3)$ in increasing share order. Equivalently
this singleton is the least core: it minimizes the largest such excess over all efficient real
transfers, without first assuming individual rationality or nonnegative coordinates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.3.3 and Exercise 12.a, p. 208, give this game and ask about its
ordinary core. The sharp additive relaxation, uniqueness and least-core identification are
proved here. -/
theorem least_core :
    (∀ t : ℝ, (strongEpsilonCore (game 6 (by decide)) t).Nonempty ↔ 1 / 3 ≤ t) ∧
    strongEpsilonCore (game 6 (by decide)) (1 / 3) = {![0, 1 / 3, 1 / 3, 1 / 3]} ∧
    (leastCore (game 6 (by decide)) (by decide)).1 = {![0, 1 / 3, 1 / 3, 1 / 3]} := by
  have eq (x : P → ℝ) (t : ℝ) : x ∈ strongEpsilonCore v t ↔
      x ∈ preimputations v ∧ largestExcess v four x ≤ t := by
    change (_ ∧ ∀ S ∈ properCoalitions, excess v x S ≤ t) ↔ _
    rw [largestExcess, sup'_le_iff]
  have low (x : P → ℝ) (hx : x ∈ preimputations v) :=
    (small_slack ((eq x _).mpr ⟨hx, le_rfl⟩)).1
  have ho := (eq opt _).mp opt_feasible
  -- The attained minimum one third feeds the least-core linear program.
  have hε : IsLeast (largestExcess v four '' preimputations v) (1 / 3) :=
    ⟨⟨opt, ho.1, le_antisymm ho.2 (low opt ho.1)⟩, by rintro _ ⟨y, hy, rfl⟩; exact low y hy⟩
  obtain ⟨-, hlc, hnon, -⟩ := leastCore_linearProgram v four hε
  refine ⟨hnon, ?_, ?_⟩
  · ext x; exact ⟨fun h => (small_slack h).2 le_rfl, fun h => h ▸ opt_feasible⟩
  · ext x; rw [← hlc x]; change _ ↔ x = opt
    constructor
    · rintro ⟨he, hs⟩
      exact (small_slack ⟨he, fun S hS => by rw [excess]; linarith [hs S hS]⟩).2 le_rfl
    · rintro rfl
      obtain ⟨he, hs⟩ := opt_feasible
      exact ⟨he, fun S hS => by have h := hs S hS; rw [excess] at h; linarith⟩

/-- **Worst shortfall of the Shapley power allocation in Four Stockholders.**
With quota six and shares $1,2,3,4$, the Shapley allocation in this order is
$(1/12,1/4,1/4,5/12)$. Its largest excess over proper nonempty coalitions is $5/12$, witnessed
by the holders of one, two and three shares. Thus the Shapley allocation needs strictly more
uniform additive slack than the least core, whose optimum is one third.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 12.3.3, p. 208, computes these Shapley powers; Exercise 12.a asks
about ordinary core emptiness. The pivot count verification, exact shortfall and comparison
with the least-core optimum are derived here. -/
theorem shapley_shortfall :
    shapleyFormula (game 6 (by decide)) = ![1 / 12, 1 / 4, 1 / 4, 5 / 12] ∧
    largestExcess (game 6 (by decide)) (by decide) (shapleyFormula (game 6 (by decide))) = 5 / 12 ∧
    excess (game 6 (by decide)) (shapleyFormula (game 6 (by decide))) {0, 1, 2} = 5 / 12 := by
  have hc : ∀ i : P, ((univ : Finset (Fin (Fintype.card P) ≃ P)).filter fun e =>
      ∑ j ∈ predecessors e i, shares j < 6 ∧ 6 ≤ ∑ j ∈ predecessors e i, shares j + shares i).card =
        (![2, 6, 6, 10] : P → ℕ) i := by decide +kernel
  have val : shapleyFormula v = ![1 / 12, 1 / 4, 1 / 4, 5 / 12] := by
    funext i; change shapleyFormula (weightedGame shares 6 _) i = _
    rw [shapleyFormula_weightedGame, hc]; fin_cases i <;> norm_num [Nat.factorial]
  have upper := checked (a := ![1 / 12, 1 / 4, 1 / 4, 5 / 12]) (x := shapleyFormula v) (t := 5 / 12)
    (by intro i; rw [val]; fin_cases i <;> norm_num) (by decide +kernel)
  have hit : excess v (shapleyFormula v) C123 = 5 / 12 := by
    rw [excess, worth6, val]; norm_num [C123, shares]
  refine ⟨val, le_antisymm ?_ ?_, hit⟩
  · rw [largestExcess, sup'_le_iff]; intro S _; simpa using upper S
  · rw [← hit]; exact le_sup' (f := excess v (shapleyFormula v)) (b := C123) (by decide)

end MathlibExt.GameTheory.FourStockholders
