/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.CompetitiveEquilibrium
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The core of a pure exchange economy

A coalition, a finite set of traders, blocks an allocation of an `ExchangeEconomy` when it can share
out its own endowments so that each of its members is at least as well off and one of them is better
off (`Blocks`). The core is the set of feasible allocations that no coalition blocks (`IsInCore`).

`isInCore_of_isCompetitiveEquilibrium` shows that, when every utility is locally nonsatiated on the
nonnegative orthant, the allocation of a competitive equilibrium with free disposal
(`ExchangeEconomy.IsCompetitiveEquilibrium`) lies in the core. A core allocation is Pareto efficient
(`isParetoEfficient_of_isInCore`), and in it a trader whose endowment is nonnegative likes their
bundle at least as well as that endowment (`utility_endowment_le_of_isInCore`).

The declarations live in the namespace `Domains.Economics.Exchange.Core`, after the module's path,
so they take the economy as an explicit argument, as in `IsInCore E x`.

## Implementation notes

The proof runs the argument of `isParetoEfficient_of_isWalrasianEquilibrium` inside a coalition.
At equilibrium prices, a bundle that a trader prefers strictly to the one demanded costs more than
the trader's endowment, and, by local nonsatiation, a bundle the trader likes at least as well
costs at least as much. Summed over a blocking coalition, its new bundles would cost more than its
endowments, although they use no more of any good and no price is negative. The price vector need
not be nonzero: at the zero price vector every nonnegative bundle is affordable, so by local
nonsatiation no bundle maximizes a trader's utility, and the trader's demand set is empty.

## References

- [K. C. Border, *The welfare theorems and the core of an economy* (§12.5)][border2019welfarecore]
-/

@[expose] public section

namespace Domains.Economics.Exchange.Core

open MathlibExt.Economics

variable {I L : Type*} (E : ExchangeEconomy I L)

/-- **Blocking coalition of an exchange economy.**
Consider a pure exchange economy with a set $L$ of goods, in which a bundle is a point of
$\mathbb{R}^L$, a real quantity of each good, and each trader $i$ owns an endowment bundle
$\omega_i$ and ranks bundles by a utility $u_i$. A coalition, a finite set $S$ of traders, blocks an
allocation $x = (x_i)_i$ when its members can share out their own endowments so that each is at
least as well off and one is better off: there are bundles $y_i \ge 0$ for $i \in S$ with
$\sum_{i \in S} y_i \le \sum_{i \in S} \omega_i$ good by good, $u_i(y_i) \ge u_i(x_i)$ for every
$i \in S$, and $u_j(y_j) > u_j(x_j)$ for some $j \in S$, so that $S$ is nonempty.

Source: [K. C. Border, *The welfare theorems and the core of an economy* (§12.5, Definition 12.5.1,
condition 2′, p. 12–8)][border2019welfarecore], stated there for finitely many consumers and goods
and a coalition that shares out exactly its endowments; any set of goods and of traders, and
letting a coalition use only part of its endowments (free disposal), are derived here. -/
def Blocks (S : Finset I) (x : I → L → ℝ) : Prop :=
  ∃ y : I → L → ℝ, (∀ i ∈ S, 0 ≤ y i) ∧ ∑ i ∈ S, y i ≤ ∑ i ∈ S, E.endowment i ∧
    (∀ i ∈ S, E.utility i (x i) ≤ E.utility i (y i)) ∧
      ∃ j ∈ S, E.utility j (x j) < E.utility j (y j)

/-- **Core of an exchange economy.**
Consider a pure exchange economy with finitely many traders and a set $L$ of goods, in which a
bundle is a point of $\mathbb{R}^L$, a real quantity of each good, and each trader $i$ owns an
endowment bundle $\omega_i$ and ranks bundles by a utility $u_i$. An allocation $x = (x_i)_i$ lies
in the core when it is feasible, that is, every bundle $x_i$ is nonnegative and
$\sum_i x_i \le \sum_i \omega_i$ good by good, and no coalition blocks it: no finite set $S$ of
traders can share out its own endowments as bundles $y_i \ge 0$ with
$\sum_{i \in S} y_i \le \sum_{i \in S} \omega_i$, $u_i(y_i) \ge u_i(x_i)$ for every $i \in S$ and
$u_j(y_j) > u_j(x_j)$ for some $j \in S$.

Source: [K. C. Border, *The welfare theorems and the core of an economy* (§12.5, Definition 12.5.1,
p. 12–8)][border2019welfarecore], stated there for finitely many goods, allocations that share out
exactly the total endowment (p. 12–5), and the core of the allocations that no coalition blocks with
every member strictly better off; any set of goods, ruling out weak blocking, and free disposal in
feasibility and in blocking, are derived here. -/
def IsInCore [Fintype I] (x : I → L → ℝ) : Prop :=
  E.IsFeasible x ∧ ∀ S : Finset I, ¬ Blocks E S x

section Prices

variable [Fintype L]

-- At prices `p`, a nonnegative bundle that trader `i` prefers strictly to a bundle the trader
-- demands costs more than the trader's endowment.
private lemma endowment_value_lt {i : I} {p xi y : L → ℝ} (hxi : xi ∈ E.demandSet i p)
    (hy : 0 ≤ y) (hlt : E.utility i xi < E.utility i y) :
    p ⬝ᵥ E.endowment i < p ⬝ᵥ y := by
  by_contra hle
  exact absurd (hxi.2 y ⟨hy, le_of_not_gt hle⟩) (not_le_of_gt hlt)

-- Under local nonsatiation, a nonnegative bundle that trader `i` likes at least as well as a
-- bundle the trader demands costs at least the trader's endowment at prices `p`. Adapted from the
-- proof of `isParetoEfficient_of_isWalrasianEquilibrium`.
private lemma endowment_value_le {i : I} {p xi y : L → ℝ}
    (hLNS : Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    (hxi : xi ∈ E.demandSet i p) (hy : 0 ≤ y) (hge : E.utility i xi ≤ E.utility i y) :
    p ⬝ᵥ E.endowment i ≤ p ⬝ᵥ y := by
  by_contra hcon
  have hlt : p ⬝ᵥ y < p ⬝ᵥ E.endowment i := lt_of_not_ge hcon
  have hδpos : 0 < p ⬝ᵥ E.endowment i - p ⬝ᵥ y := sub_pos.mpr hlt
  have hSnonneg : 0 ≤ ∑ l, |p l| := Finset.sum_nonneg (fun l _ => abs_nonneg _)
  have hεpos : 0 < (p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1) :=
    div_pos hδpos (by linarith)
  obtain ⟨z, hz_nonneg, hdist, hbetter⟩ := hLNS y hy _ hεpos
  have hclose : ∀ l, |z l - y l| < (p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1) :=
    fun l => by
      have hl := dist_le_pi_dist z y l
      rw [Real.dist_eq] at hl
      exact hl.trans_lt hdist
  have hdecomp : p ⬝ᵥ z - p ⬝ᵥ y = p ⬝ᵥ (z - y) := (dotProduct_sub p z y).symm
  have hbound :
      |p ⬝ᵥ (z - y)| ≤ (∑ l, |p l|) * ((p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1)) := by
    have hdot : p ⬝ᵥ (z - y) = ∑ l, p l * (z l - y l) := rfl
    rw [hdot]
    calc |∑ l, p l * (z l - y l)|
        ≤ ∑ l, |p l * (z l - y l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, |p l| * ((p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1)) := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hclose l).le (abs_nonneg _)
      _ = (∑ l, |p l|) * ((p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1)) :=
          (Finset.sum_mul _ _ _).symm
  have hsmall : (∑ l, |p l|) * ((p ⬝ᵥ E.endowment i - p ⬝ᵥ y) / ((∑ l, |p l|) + 1)) <
      p ⬝ᵥ E.endowment i - p ⬝ᵥ y := by
    have hpos : 0 < (∑ l, |p l|) + 1 := by linarith
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    nlinarith [hδpos, hSnonneg]
  have hzaff : p ⬝ᵥ z ≤ p ⬝ᵥ E.endowment i := by
    have hle_abs : p ⬝ᵥ (z - y) ≤ |p ⬝ᵥ (z - y)| := le_abs_self _
    linarith [hdecomp, hbound, hsmall, hle_abs]
  exact absurd (hxi.2 z ⟨hz_nonneg, hzaff⟩) (not_le_of_gt (hge.trans_lt hbetter))

end Prices

/-- **Competitive equilibrium allocations lie in the core.**
Consider a pure exchange economy with finitely many traders and finitely many goods, in which each
trader $i$ owns an endowment $\omega_i$ and ranks bundles by a utility $u_i$ that is locally
nonsatiated on the nonnegative orthant: arbitrarily close to every nonnegative bundle there is a
nonnegative bundle of higher utility. Let a price vector $p$ and an allocation $x = (x_i)_i$ form
a competitive equilibrium with free disposal: the endowments and prices are nonnegative, each
$x_i$ maximizes $u_i$ over the nonnegative bundles $z$ with $p \cdot z \le p \cdot \omega_i$, no
good is used beyond its total endowment, and every good with a positive price is used exactly up
to its total endowment. Then $x$ lies in the core: it is feasible, and no coalition, a finite set
$S$ of traders, can share out its own endowments as bundles $y_i \ge 0$ with
$\sum_{i \in S} y_i \le \sum_{i \in S} \omega_i$, $u_i(y_i) \ge u_i(x_i)$ for every $i \in S$ and
$u_j(y_j) > u_j(x_j)$ for some $j \in S$. The price vector need not be nonzero.

Source: [K. C. Border, *The welfare theorems and the core of an economy* (§12.5, Theorem 12.5.3, pp.
12–8 and 12–9)][border2019welfarecore], stated there for monotonic utilities, Walrasian equilibrium
allocations and the core of allocations that no coalition blocks with every member strictly better
off. The form here, with locally nonsatiated utilities, a competitive equilibrium with free disposal
that may have the zero price vector, and a core of allocations feasible with free disposal that no
coalition weakly blocks with free disposal, is derived here. -/
theorem isInCore_of_isCompetitiveEquilibrium [Fintype I] [Fintype L]
    (hLNS : ∀ i, Consumer.LocallyNonsatiated (E.utility i) {z | 0 ≤ z})
    {p : L → ℝ} {x : I → L → ℝ} (h : E.IsCompetitiveEquilibrium p x) : IsInCore E x := by
  obtain ⟨-, hp, hdem, hclear⟩ := h
  refine ⟨⟨fun i => (hdem i).1.1, fun l => sub_nonpos.mp (hclear l).1⟩, ?_⟩
  intro S hS
  obtain ⟨y, hy0, hysum, hge, j, hjS, hlt⟩ := hS
  have hstrict : p ⬝ᵥ E.endowment j < p ⬝ᵥ y j :=
    endowment_value_lt E (hdem j) (hy0 j hjS) hlt
  have hweak : ∀ i ∈ S, p ⬝ᵥ E.endowment i ≤ p ⬝ᵥ y i :=
    fun i hi => endowment_value_le E (hLNS i) (hdem i) (hy0 i hi) (hge i hi)
  have hsum : ∑ i ∈ S, p ⬝ᵥ E.endowment i < ∑ i ∈ S, p ⬝ᵥ y i :=
    Finset.sum_lt_sum hweak ⟨j, hjS, hstrict⟩
  have hmono : p ⬝ᵥ (∑ i ∈ S, y i) ≤ p ⬝ᵥ (∑ i ∈ S, E.endowment i) := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hysum l) (hp l)
  rw [dotProduct_sum, dotProduct_sum] at hmono
  exact absurd hmono (not_le_of_gt hsum)

/-- **Core allocations are Pareto efficient.**
Consider a pure exchange economy with finitely many traders, in which each trader $i$ owns an
endowment $\omega_i$ and ranks bundles by a utility $u_i$. Let $x$ be an allocation in the core: it
is feasible, that is, every bundle $x_i$ is nonnegative and $\sum_i x_i \le \sum_i \omega_i$ good by
good, and no coalition, a finite set $S$ of traders, can share out its own endowments as bundles
$y_i \ge 0$ with $\sum_{i \in S} y_i \le \sum_{i \in S} \omega_i$, $u_i(y_i) \ge u_i(x_i)$ for every
$i \in S$ and $u_j(y_j) > u_j(x_j)$ for some $j \in S$. Then $x$ is Pareto efficient: it is
feasible, and no feasible allocation $y$, with every bundle $y_i$ nonnegative and
$\sum_i y_i \le \sum_i \omega_i$ good by good, has $u_i(y_i) \ge u_i(x_i)$ for every trader $i$ and
$u_j(y_j) > u_j(x_j)$ for some trader $j$.

Source: derived here. -/
theorem isParetoEfficient_of_isInCore [Fintype I] {x : I → L → ℝ} (h : IsInCore E x) :
    E.IsParetoEfficient x := by
  refine ⟨h.1, ?_⟩
  rintro ⟨y, hy, hge, j, hlt⟩
  exact h.2 Finset.univ
    ⟨y, fun i _ => hy.1 i, hy.2, fun i _ => hge i, j, Finset.mem_univ j, hlt⟩

/-- **Core allocations are individually rational.**
Consider a pure exchange economy with finitely many traders, in which each trader $i$ owns an
endowment $\omega_i$ and ranks bundles by a utility $u_i$. Let $x$ be an allocation in the core: it
is feasible, that is, every bundle $x_i$ is nonnegative and $\sum_i x_i \le \sum_i \omega_i$ good by
good, and no coalition, a finite set $S$ of traders, can share out its own endowments as bundles
$y_i \ge 0$ with $\sum_{i \in S} y_i \le \sum_{i \in S} \omega_i$, $u_i(y_i) \ge u_i(x_i)$ for every
$i \in S$ and $u_j(y_j) > u_j(x_j)$ for some $j \in S$. Then a trader $i$ whose endowment $\omega_i$
is nonnegative likes their bundle at least as well as their endowment: $u_i(\omega_i) \le u_i(x_i)$.

Source: derived here. -/
theorem utility_endowment_le_of_isInCore [Fintype I] {x : I → L → ℝ} (h : IsInCore E x) (i : I)
    (he : 0 ≤ E.endowment i) : E.utility i (E.endowment i) ≤ E.utility i (x i) := by
  by_contra hcon
  have hlt : E.utility i (x i) < E.utility i (E.endowment i) := lt_of_not_ge hcon
  refine h.2 {i} ⟨E.endowment, fun k hk => ?_, le_rfl, fun k hk => ?_, i,
    Finset.mem_singleton_self i, hlt⟩
  · rw [Finset.mem_singleton.mp hk]
    exact he
  · rw [Finset.mem_singleton.mp hk]
    exact hlt.le

end Domains.Economics.Exchange.Core
