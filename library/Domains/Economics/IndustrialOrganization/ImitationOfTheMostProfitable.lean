/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic

/-!
# Imitation of the most profitable firm and the Walrasian output

Several firms sell one good: each firm chooses its output, the price depends on the total output,
and every firm has the same cost function. If every firm copies the output of a firm that earns
most, which common output does imitation keep, and which does it spread?

* `profit`: the price at the total output times the output of a firm, minus its cost.
* `IsWalrasian`: an output $w$ of a set $X$ is Walrasian for $N$ firms when, at the price that $N$
  firms producing $w$ create, no output in $X$ earns more than $w$.
* `IsImitation`: one round of imitation, in which every firm copies the output of a firm with the
  greatest profit.
* `profit_deviant_lt`: with a strictly decreasing inverse demand, when all firms but one produce a
  Walrasian output $w$ and that firm another output of $X$, it earns strictly less than each other
  firm.
* `profit_lt_mutant`: when all firms but one produce an output $x \ne w$ of $X$ and that firm
  produces $w$, it earns strictly more than each other firm.
* `isImitation_walrasian`: with at least two firms, one round of imitation from either profile
  gives every firm the output $w$.
* `isWalrasian_linear`: with the linear inverse demand $a - b Q$, $b \ne 0$, and the constant unit
  cost $c$, the output $(a - c) / (b N)$ is Walrasian over all real outputs, and when every firm
  produces it every firm earns $0$.

**Reading.** The comparisons are between the profits of firms in the same profile, not between
the profits of one firm in two profiles: a firm that leaves the Walrasian output earns less than
the others, and a firm that moves to it earns more than the others. Imitation of the most
profitable firm only looks at these comparisons, so from both profiles it leads in one round to
the Walrasian output, at which, with linear demand and a constant unit cost, every firm earns $0$.
The two profiles are those with one firm away from a common output; the hypotheses on the demand
are only that it strictly decreases, and the cost and the set of outputs are arbitrary.

Nothing is claimed about other profiles, about imitation with mistakes or about the long run.

## References

* A. A. Cournot, *Recherches sur les principes mathématiques de la théorie des richesses*,
  Hachette (1838), Chapter VII.
* M. E. Schaffer, *Are profit-maximisers the best survivors? A Darwinian model of economic natural
  selection*, Journal of Economic Behavior and Organization 12 (1989), 29–45.
* F. Vega-Redondo, *The evolution of Walrasian behavior*, Econometrica 65 (1997), 375–384.
-/

@[expose] public section

namespace Domains.Economics.IndustrialOrganization.ImitationOfTheMostProfitable

open Finset

variable {ι : Type*} [Fintype ι]

/-- **The profit of a firm: the price at the total output times its output, minus the cost of its
output.** For a finite set of firms with outputs $q_k$, an inverse demand $P$, which gives the price
for each total output, and a cost function $C$, common to all firms, the profit of firm $i$ is
$P\left(\sum_k q_k\right) q_i - C(q_i)$.

Source: the profit of a firm in the oligopoly of A. A. Cournot, *Recherches sur les principes
mathématiques de la théorie des richesses*, Hachette (1838), Chapter VII; written here for any
inverse demand and any common cost. -/
def profit (P C : ℝ → ℝ) (q : ι → ℝ) (n : ι) : ℝ :=
  P (∑ k, q k) * q n - C (q n)

/-- **An output $w$ in a set $X$ is Walrasian for $N$ firms when, at the price $P(N w)$ that $N$
firms producing $w$ create, no output in $X$ earns more than $w$.** For an inverse demand $P$ and a
cost function $C$: $w \in X$, and $P(N w) y - C(y) \le P(N w) w - C(w)$ for every $y \in X$.

Source: in substance the Walrasian output of F. Vega-Redondo, *The evolution of Walrasian behavior*,
Econometrica 65 (1997), 375–384, for a symmetric oligopoly. -/
def IsWalrasian (N : ℕ) (P C : ℝ → ℝ) (X : Set ℝ) (w : ℝ) : Prop :=
  w ∈ X ∧ IsMaxOn (fun y => P (N * w) * y - C y) X w

/-- **One round of imitation: every firm copies the output of a firm with the greatest profit.** For
an inverse demand $P$, a cost function $C$ and two profiles of outputs $q$ and $q'$ of the same
firms: for every firm $i$ there is a firm $j$ whose profit at $q$ is at least that of every firm,
and $q'_i = q_j$. When several firms share the greatest profit, each firm may copy any of them.

Source: in substance the imitation of the most profitable firm in F. Vega-Redondo, *The evolution of
Walrasian behavior*, Econometrica 65 (1997), 375–384; written here as one round, with ties broken in
any way. -/
def IsImitation (P C : ℝ → ℝ) (q q' : ι → ℝ) : Prop :=
  ∀ m, ∃ n, (∀ k, profit P C q k ≤ profit P C q n) ∧ q' m = q n

/-! ### One firm away from a common output -/

-- The total output when every firm but `j` produces `w` and `j` produces `y`.
private lemma sum_update (j : ι) (w y : ℝ) [DecidableEq ι] :
    ∑ k, Function.update (fun _ => w) j y k = (Fintype.card ι) * w + (y - w) := by
  have h : Function.update (fun _ : ι => w) j y = fun k => w + if k = j then y - w else 0 := by
    funext k
    rw [Function.update_apply]
    split_ifs <;> ring
  rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **When all firms but one produce a Walrasian output $w$, with a strictly decreasing inverse
demand and any common cost, and that one firm produces another output $y$ of $X$, it earns strictly
less than each other firm.** Let a finite set of $N$ firms sell one good, firm $k$ producing $q_k$,
at the price $P(Q)$ for the total output $Q = \sum_k q_k$, each firm paying the cost $C(q_k)$, so
that firm $k$ earns $P(Q) q_k - C(q_k)$. Let $X$ be a set of outputs, and let $w \in X$ be a
Walrasian output: no $y \in X$ gives $P(N w) y - C(y) > P(N w) w - C(w)$. Let $P$ be strictly
decreasing, let $y \in X$ with $y \ne w$, and let firm $j$ produce $y$ and every other firm $w$.
Then the profit of $j$ is strictly less than the profit of every firm $i \ne j$.

Source: in substance, the comparison and its idea are those of M. E. Schaffer, *Are
profit-maximisers the best survivors? A Darwinian model of economic natural selection*, Journal of
Economic Behavior and Organization 12 (1989), 29–45, and of F. Vega-Redondo, *The evolution of
Walrasian behavior*, Econometrica 65 (1997), 375–384; derived here for every strictly decreasing
inverse demand, every cost and every set of outputs. -/
theorem profit_deviant_lt [DecidableEq ι] {P C : ℝ → ℝ} {X : Set ℝ} {w y : ℝ}
    (hP : StrictAnti P) (hw : IsWalrasian (Fintype.card ι) P C X w) (hy : y ∈ X) (hyw : y ≠ w)
    {k j : ι} (hkj : k ≠ j) :
    profit P C (Function.update (fun _ => w) j y) j <
      profit P C (Function.update (fun _ => w) j y) k := by
  have hw' : P (Fintype.card ι * w) * y - C y ≤ P (Fintype.card ι * w) * w - C w :=
    isMaxOn_iff.1 hw.2 y hy
  simp only [profit, sum_update, Function.update_self, Function.update_of_ne hkj]
  set N : ℝ := (Fintype.card ι : ℝ)
  rcases lt_or_gt_of_ne hyw with h | h
  · have hp : P (N * w) < P (N * w + (y - w)) := hP (by linarith)
    nlinarith
  · have hp : P (N * w + (y - w)) < P (N * w) := hP (by linarith)
    nlinarith

/-- **When all firms but one produce an output $x$ of $X$, with a strictly decreasing inverse demand
and any common cost, and that one firm produces a Walrasian output $w \ne x$, it earns strictly more
than each other firm.** Let a finite set of $N$ firms sell one good, firm $k$ producing $q_k$, at
the price $P(Q)$ for the total output $Q = \sum_k q_k$, each firm paying the cost $C(q_k)$, so that
firm $k$ earns $P(Q) q_k - C(q_k)$. Let $X$ be a set of outputs, and let $w \in X$ be a Walrasian
output: no $y \in X$ gives $P(N w) y - C(y) > P(N w) w - C(w)$. Let $P$ be strictly decreasing, let
$x \in X$ with $x \ne w$, and let firm $j$ produce $w$ and every other firm $x$. Then the profit of
every firm $i \ne j$ is strictly less than the profit of $j$.

Source: in substance, the comparison and its idea are those of M. E. Schaffer, *Are
profit-maximisers the best survivors? A Darwinian model of economic natural selection*, Journal of
Economic Behavior and Organization 12 (1989), 29–45, and of F. Vega-Redondo, *The evolution of
Walrasian behavior*, Econometrica 65 (1997), 375–384; derived here for every strictly decreasing
inverse demand, every cost and every set of outputs. -/
theorem profit_lt_mutant [DecidableEq ι] {P C : ℝ → ℝ} {X : Set ℝ} {w x : ℝ}
    (hP : StrictAnti P) (hw : IsWalrasian (Fintype.card ι) P C X w) (hx : x ∈ X) (hxw : x ≠ w)
    {k j : ι} (hkj : k ≠ j) :
    profit P C (Function.update (fun _ => x) j w) k <
      profit P C (Function.update (fun _ => x) j w) j := by
  have hw' : P (Fintype.card ι * w) * x - C x ≤ P (Fintype.card ι * w) * w - C w :=
    isMaxOn_iff.1 hw.2 x hx
  have hN : (2 : ℝ) ≤ Fintype.card ι := by
    have : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨k, j, hkj⟩
    exact_mod_cast this
  simp only [profit, sum_update, Function.update_self, Function.update_of_ne hkj]
  set N : ℝ := (Fintype.card ι : ℝ)
  have hQ : N * x + (w - x) = N * w + (N - 1) * (x - w) := by ring
  rw [hQ]
  rcases lt_or_gt_of_ne hxw with h | h
  · have hp : P (N * w) < P (N * w + (N - 1) * (x - w)) := hP (by nlinarith)
    nlinarith
  · have hp : P (N * w + (N - 1) * (x - w)) < P (N * w) := hP (by nlinarith)
    nlinarith

/-- **With at least two firms, a strictly decreasing inverse demand and any common cost, one round
of imitation, in which every firm copies the output of a firm with the greatest profit, leads to all
firms producing a Walrasian output $w$, both when one firm leaves $w$ for an output $x$ of $X$ and
when one firm moves to $w$ from a common output $x$ of $X$.** Let a finite set of $N \ge 2$ firms
sell one good, firm $k$ producing $q_k$, at the price $P(Q)$ for the total output $Q = \sum_k q_k$,
each firm paying the cost $C(q_k)$, so that firm $k$ earns $P(Q) q_k - C(q_k)$. Let $X$ be a set of
outputs, and let $w \in X$ be a Walrasian output: no $y \in X$ gives
$P(N w) y - C(y) > P(N w) w - C(w)$. Let $P$ be strictly decreasing and $x \in X$. In one round of
imitation every firm $i$ takes the output $q_j$ of a firm $j$ whose profit is at least that of every
firm. If one firm produces $x$ and every other firm $w$, or one firm produces $w$ and every other
firm $x$, then every round of imitation gives every firm the output $w$.

Source: in substance, the comparison and its idea are those of M. E. Schaffer, *Are
profit-maximisers the best survivors? A Darwinian model of economic natural selection*, Journal of
Economic Behavior and Organization 12 (1989), 29–45, and of F. Vega-Redondo, *The evolution of
Walrasian behavior*, Econometrica 65 (1997), 375–384; derived here for every strictly decreasing
inverse demand, every cost and every set of outputs. -/
theorem isImitation_walrasian [DecidableEq ι] {P C : ℝ → ℝ} {X : Set ℝ} {w x : ℝ}
    (hP : StrictAnti P) (hw : IsWalrasian (Fintype.card ι) P C X w) (hx : x ∈ X)
    (hN : 2 ≤ Fintype.card ι) (j : ι) {q' : ι → ℝ} :
    (IsImitation P C (Function.update (fun _ => w) j x) q' → q' = fun _ => w) ∧
      (IsImitation P C (Function.update (fun _ => x) j w) q' → q' = fun _ => w) := by
  obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
  by_cases hxw : x = w
  · subst hxw
    have e : Function.update (fun _ : ι => x) j x = fun _ => x := Function.update_eq_self j _
    refine ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩
    · obtain ⟨l, -, hl⟩ := h i
      rw [hl, e]
    · obtain ⟨l, -, hl⟩ := h i
      rw [hl, e]
  refine ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩
  · obtain ⟨l, hmax, hl⟩ := h i
    rw [hl]
    by_cases hlj : l = j
    · subst hlj
      exact absurd (hmax k) (not_le.2 (profit_deviant_lt hP hw hx hxw hk))
    · exact Function.update_of_ne hlj _ _
  · obtain ⟨l, hmax, hl⟩ := h i
    rw [hl]
    by_cases hlj : l = j
    · subst hlj
      exact Function.update_self _ _ _
    · exact absurd (hmax j) (not_le.2 (profit_lt_mutant hP hw hx hxw hlj))

/-- **With $N \ge 1$ firms, the linear inverse demand $a - b Q$ with $b \ne 0$ and the constant unit
cost $c$, the output $(a - c) / (b N)$ is Walrasian over all real outputs, and when every firm
produces it every firm earns $0$.** Let $w = (a - c) / (b N)$. Then
$(a - b N w) y - c y \le (a - b N w) w - c w$ for every real $y$, and $(a - b N w) w - c w = 0$.

Source: derived here. -/
theorem isWalrasian_linear {a b c : ℝ} (hb : b ≠ 0) (hN : 0 < Fintype.card ι) :
    IsWalrasian (Fintype.card ι) (fun Q => a - b * Q) (fun y => c * y) Set.univ
        ((a - c) / (b * Fintype.card ι)) ∧
      ∀ k : ι, profit (fun Q => a - b * Q) (fun y => c * y)
        (fun _ : ι => (a - c) / (b * Fintype.card ι)) k = 0 := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hprice : a - b * ((Fintype.card ι : ℝ) * ((a - c) / (b * Fintype.card ι))) = c := by
    field_simp
    ring
  refine ⟨⟨Set.mem_univ _, isMaxOn_iff.2 fun y _ => ?_⟩, fun i => ?_⟩
  · beta_reduce
    rw [hprice]
    linarith
  · simp only [profit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hprice]
    ring

end Domains.Economics.IndustrialOrganization.ImitationOfTheMostProfitable

end
