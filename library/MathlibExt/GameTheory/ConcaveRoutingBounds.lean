/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PigouPriceOfAnarchy
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-!
# Nonatomic routing with concave delays

The two-link Pigou comparison controls the aggregate cost in a finite routing instance. Here the
class of delays is concave on nonnegative loads, with no polynomial or differentiability hypothesis.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Pigou

open scoped NNReal ENNReal

private theorem chord {c : Latency} (hc : ConcaveOn ℝ≥0 Set.univ c) {r x : ℝ≥0}
    (hr : 0 < r) (hx : x ≤ r) : (x : ℝ) * c r ≤ (r : ℝ) * c x := by
  let a := x / r
  have ha : a ≤ 1 := (div_le_one hr).mpr hx
  have mix := hc.2 (Set.mem_univ r) (Set.mem_univ (0 : ℝ≥0)) (show 0 ≤ a from zero_le)
    (show 0 ≤ 1 - a from zero_le) (add_tsub_cancel_of_le ha)
  simp only [smul_eq_mul, mul_zero, add_zero] at mix
  have e : a * r = x := div_mul_cancel₀ x hr.ne'
  rw [e] at mix
  have h : a * c r ≤ c x := (le_add_of_nonneg_right (zero_le)).trans mix
  have h' : (x : ℝ) / (r : ℝ) * (c r : ℝ) ≤ c x := by exact_mod_cast h
  have rp : (0 : ℝ) < r := hr
  field_simp [rp.ne'] at h'; linarith

private theorem residual (c : Latency) (r x : ℝ≥0) :
    (r : ℝ) * (4 * splitCost c r x - 3 * equilibriumCost c r) =
      4 * (x : ℝ) * ((r : ℝ) * c x - (x : ℝ) * c r) + ((r : ℝ) - 2 * x) ^ 2 * c r := by
  unfold equilibriumCost splitCost; ring

private theorem split_bound {c : Latency} (hc : ConcaveOn ℝ≥0 Set.univ c) (r x : ℝ≥0) :
    3 * equilibriumCost c r ≤ 4 * splitCost c r x := by
  rcases le_or_gt r x with h | h
  · linarith [equilibriumCost_le_splitCost_of_le c h, splitCost_nonneg c r x]
  · have hr : 0 < r := (show (0 : ℝ≥0) ≤ x from zero_le).trans_lt h
    have rp : (0 : ℝ) < r := hr
    have hn := chord hc hr h.le
    have a := mul_nonneg (show 0 ≤ 4 * (x : ℝ) by positivity) (sub_nonneg.mpr hn)
    have b := mul_nonneg (sq_nonneg ((r : ℝ) - 2 * x)) (c r).property
    have prod := (residual c r x).trans_ge (add_nonneg a b)
    have pos := nonneg_of_mul_nonneg_right prod rp
    linarith

/-- **The sharp Pigou bound for concave edge delays.**
On two parallel routes at any nonnegative demand $r$, take a continuous nondecreasing concave
nonnegative latency $c$ on the nonnegative reals and a constant latency $c(r)$ on the other
route. The supremum over these latencies, demands and splits of the equilibrium-to-split cost
ratio equals $4/3$. A zero-cost split has ratio one. Splits range over all nonnegative $x$,
including algebraic splits beyond the demand.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.1.4, Definition 8.1.13 (p. 155), defines the two-link comparison
at a fixed demand. Exercise 8.2 (p. 166) asks for a $4/3$ upper bound for nonnegative
nondecreasing concave delays. §8.1.2 and Figure 8.4 (pp. 150–151) show that the linear delay
attains $4/3$ (not read; unverified). J. R. Correa, A. S. Schulz and N. E. Stier-Moses,
*Selfish routing in capacitated networks*, Math. Oper. Res. 29(4) (2004), (3.8) with its
convention $0/0=0$, Lemma 4.1 and Corollary 4.3, bound this supremum by $4/3$ for continuous
nondecreasing latencies with $\ell(cx)\ge c\,\ell(x)$ for $c\in[0,1]$, a class that contains
the nonnegative concave ones (not read; unverified). -/
theorem bound_concave : bound {c : Latency | ConcaveOn ℝ≥0 Set.univ c} =
    ENNReal.ofReal (4 / 3) := by
  apply le_antisymm
  · refine iSup_le fun c => iSup_le fun r => iSup_le fun x => ?_
    rw [ratio]; split_ifs with z
    · norm_num
    · apply ENNReal.ofReal_le_ofReal; apply (div_le_iff₀ (lt_of_le_of_ne (splitCost_nonneg _ _ _)
        (Ne.symm z))).mpr; linarith [split_bound c.property r x]
  · let line : Latency := ContinuousOrderHom.id ℝ≥0
    have lin : ConcaveOn ℝ≥0 Set.univ line := concaveOn_id (convex_univ ..)
    have eq : ratio line 2 1 = ENNReal.ofReal (4 / 3) := by
      norm_num [ratio, splitCost, equilibriumCost, line]
    exact eq ▸ ratio_le_bound (C := {c : Latency | ConcaveOn ℝ≥0 Set.univ c}) ⟨line, lin⟩ 2 1

/-- **Equality in the concave-delay comparison.**
With positive demand $r$ and positive latency $c(r)$, suppose that $c$ is nonnegative,
continuous, nondecreasing and concave on the nonnegative reals. For a feasible two-route
split putting $x$ on the variable route, the all-on-that-route equilibrium costs exactly
$4/3$ of the split cost if and only if $x=r/2$ and $c(x)=c(r)/2$. The other route has
constant delay $c(r)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 8.2, p. 166, asks for a $4/3$ upper bound for the concave-delay
class in the two-link comparison. The necessary and sufficient equality conditions at a
positive demand with positive terminal delay are proved here. -/
theorem concave_split_equality_iff {c : Latency} (hc : ConcaveOn ℝ≥0 Set.univ c) {r x : ℝ≥0}
    (hr : 0 < r) (hd : 0 < c r) (hx : x ≤ r) :
    equilibriumCost c r = 4 / 3 * splitCost c r x ↔
      (x : ℝ) = (r : ℝ) / 2 ∧ (c x : ℝ) = (c r : ℝ) / 2 := by
  have rp : (0 : ℝ) < r := hr
  have dp : (0 : ℝ) < c r := hd
  constructor
  · intro eq
    have sum0 := residual c r x
    rw [eq] at sum0
    have a := mul_nonneg (show 0 ≤ 4 * (x : ℝ) by positivity) (sub_nonneg.mpr (chord hc hr hx))
    have s0 : ((r : ℝ) - 2 * x) ^ 2 * c r ≤ 0 := by linarith only [sum0, a]
    have sq := nonpos_of_mul_nonpos_left s0 dp
    have half : (x : ℝ) = (r : ℝ) / 2 := by nlinarith [sq_nonneg ((r : ℝ) - 2 * x)]
    refine ⟨half, ?_⟩; unfold equilibriumCost splitCost at eq; rw [half] at eq
    apply (mul_right_cancel₀ rp.ne' : ∀ {a b : ℝ}, a * (r : ℝ) = b * r → a = b)
    linarith only [eq]
  · rintro ⟨h, k⟩; unfold equilibriumCost splitCost; rw [h, k]; ring

end MathlibExt.GameTheory.Pigou

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open MathlibExt.GameTheory.Pigou
open scoped NNReal ENNReal

/-- **Wardrop costs with concave delays are at most four thirds of feasible costs.**
In a nonatomic routing instance with finitely many edges, paths and commodities, suppose that
all edge delays on nonnegative loads are continuous, nonnegative, nondecreasing and concave.
At a feasible flow where each used path minimizes delay for its commodity, the total edge
load times delay, summed over all edges, is at most $4/3$ of that total at any flow serving
the same demands. The inequality also holds when the comparison cost is zero.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.1.4, Theorem 8.1.15, p. 155, bounds the single-commodity price of
anarchy by a demand-indexed Pigou bound. Exercises 8.2 and 8.4, p. 166, ask respectively
for the concave-class upper bound and a multicommodity extension. The proof of Theorem 3.6 of
J. R. Correa, A. S. Schulz and N. E. Stier-Moses, *Selfish routing in capacitated networks*,
Math. Oper. Res. 29(4) (2004), bounds a user equilibrium's cost against any feasible flow in
product form; with their Corollary 4.3 this gives the factor $4/3$ for these delays (not read;
unverified). -/
theorem IsWardrop.cost_le_of_concave {E I P : Type*} [Fintype E] [Fintype P] [Finite I]
    [DecidableEq E] [DecidableEq I] {N : SelfishRouting.RoutingInstance E I P}
    (hC : ∀ e, ∃ c : Latency, ConcaveOn ℝ≥0 Set.univ c ∧ ∀ x : ℝ≥0, N.latency e x = c x)
    {r : I → ℝ} {f g : P → ℝ} (hW : N.IsWardrop f) (hf : N.IsFeasible r f)
    (hg : N.IsFeasible r g) : N.cost f ≤ 4 / 3 * N.cost g := by
  have h := hW.ofReal_cost_le_bound_mul (C := {c : Latency | ConcaveOn ℝ≥0 Set.univ c}) hC hf hg
  have nn : 0 ≤ N.cost g := by
    apply Finset.sum_nonneg; intro e _; obtain ⟨c, _, he⟩ := hC e
    have ne := N.edgeFlow_nonneg hg.1 e; exact mul_nonneg ((he ⟨_, ne⟩) ▸ (c ⟨_, ne⟩).property) ne
  rw [bound_concave, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
