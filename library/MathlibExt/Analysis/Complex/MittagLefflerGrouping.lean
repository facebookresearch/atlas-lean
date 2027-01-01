/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.MittagLeffler
public import MathlibExt.Analysis.Series.RiemannRearrangement
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Setoid.Partition
import Mathlib.Order.Interval.Finset.Nat

/-!
# Simple principal parts that no grouping can sum

At each positive integer `p` prescribe the simple principal part `P_p(z) = -p / (z - p)`. However
the poles are grouped into finite blocks, the series of the block sums diverges at every real
point: for `p > |x|` the terms are `P_p(x) = p / (p - x) > 1/2`, so the block sums cannot tend
to zero. (At a pole `x = p` the term `P_p(x)` is Lean's junk value `-p / 0 = 0`, which does not
affect the argument.) Corrections to the principal parts, as in the Mittag-Leffler theorem,
cannot be dispensed with.

## Main results

* `principalPart_single_zero_neg`: the principal part at `s` with coefficient `-s` at `(z - s)⁻¹`
  and `0` at the other powers is `z ↦ -s / (z - s)`.
* `not_orderedHasSum_re_sum_principalPart`: for blocks `B j` such that every positive integer
  lies in exactly one set of the range, and any real `x`, the real block sums
  `∑ p ∈ B j, P_p(x)` have no sum in order.
* `not_tendsto_sum_sum_principalPart`: the complex block sums, added in order, converge to no
  complex number.

## Implementation notes

The blocks are given as a map `B : ℕ → Finset ℕ+` such that every positive integer lies in exactly
one set of its range: the covering half of `Setoid.IsPartition`, without its requirement that the
blocks be nonempty (a partition gives this hypothesis by `Setoid.IsPartition.2`). A block may
occur more than once in the enumeration, and empty blocks are allowed. Divergence is
contradicted through `RiemannRearrangementWanted.orderedHasSum_tendsto_zero`.

## References

* [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§9.4)][lebl2026gcca]
-/

open Filter Topology
open MathlibExt.Analysis.Complex.MittagLefflerWanted
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

public section

namespace MathlibExt.Analysis.Complex.MittagLefflerWanted

/-- **A simple principal part.** For $s \in \mathbb{C}$, the principal part at $s$ in which the
coefficient of $(z - s)^{-1}$ is $-s$ and all other coefficients are $0$ is $z \mapsto -s/(z - s)$
(with $-s/0$ read as $0$, both sides vanish at $z = s$).

Source: derived here. -/
theorem principalPart_single_zero_neg (s z : ℂ) :
    principalPart s (Finsupp.single 0 (-s)) z = -s / (z - s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [principalPart]
  · rw [principalPart, Finsupp.support_single _ (neg_ne_zero.2 hs),
      Finset.sum_singleton, Finsupp.single_eq_same, div_eq_mul_inv]
    norm_num

/-- **Simple principal parts that no grouping can sum.** At each positive integer $p$ take the
principal part $P_p(z) = -p/(z - p)$. Let $B_0, B_1, \ldots$ be finite sets of positive integers
such that every positive integer lies in exactly one of the distinct sets $B_j$ (a block may be
listed more than once, and empty blocks are allowed), and let $x$ be a real number. Then the
series of real block sums $\sum_j \sum_{p \in B_j} P_p(x)$ does not converge in order. At a pole
$x = p$ the term $P_p(x)$ is read as $-p/0 = 0$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§9.4,
Example 9.4.3, p. 219)][lebl2026gcca]. Lebl's example, for positive real $x$ that is not an integer
and an enumeration of nonempty disjoint blocks partitioning the positive integers, is a special
case; the statement for every real $x$ and for enumerations that may repeat a block or contain
empty blocks is derived here. -/
theorem not_orderedHasSum_re_sum_principalPart {B : ℕ → Finset ℕ+}
    (hB : ∀ q : ℕ+, ∃! b, b ∈ Set.range (fun j => (B j : Set ℕ+)) ∧ q ∈ b) {x : ℝ} (a : ℝ) :
    ¬ OrderedHasSum (fun j => (∑ p ∈ B j,
      principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) x).re) a := by
  intro h
  -- At a real point the principal parts are the real numbers `p / (p - x)` (both `0` at a pole).
  have hP (p : ℕ+) : (principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) x).re =
      ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - x) := by
    rw [principalPart_single_zero_neg,
      show -((p : ℕ) : ℂ) / ((x : ℂ) - ((p : ℕ) : ℂ)) =
        ((((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - x) : ℝ) : ℂ) by
          push_cast
          rw [← neg_sub, div_neg, neg_div, neg_neg]]
    exact Complex.ofReal_re _
  -- Each block has an index.
  have hidx (q : ℕ+) : ∃ j, q ∈ B j := by
    obtain ⟨b, ⟨⟨j, rfl⟩, hq⟩, -⟩ := hB q
    exact ⟨j, hq⟩
  choose idx hidx using hidx
  -- Two indices whose blocks share an element carry the same block.
  have huniq {q : ℕ+} {j j' : ℕ} (hj : q ∈ B j) (hj' : q ∈ B j') : (B j : Set ℕ+) = B j' :=
    (hB q).unique ⟨⟨j, rfl⟩, hj⟩ ⟨⟨j', rfl⟩, hj'⟩
  -- The terms tend to zero, so from some index on they are below `1/2`.
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((orderedHasSum_tendsto_zero _ a h).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  -- The exceptional poles `q ≤ N` with `N > |x|`, their blocks and the first `J` blocks.
  set N : ℕ := ⌊|x|⌋₊ + 1 with hN
  set T : Finset ℕ+ := ((Finset.range (N + 1)).filter (0 < ·)).attach.biUnion
      (fun n => B (idx ⟨n.1, (Finset.mem_filter.1 n.2).2⟩)) ∪ (Finset.range J).biUnion B with hT
  set p : ℕ+ := ⟨T.sup (fun q => (q : ℕ)) + N + 1, by omega⟩ with hp
  have hTp {q : ℕ+} (hq : q ∈ T) : (q : ℕ) < p := by
    have : (q : ℕ) ≤ T.sup (fun q => (q : ℕ)) := Finset.le_sup (f := fun q : ℕ+ => (q : ℕ)) hq
    simp only [hp, PNat.mk_coe]
    omega
  -- The block of `p` comes after the first `J` blocks and has only poles beyond `N`.
  obtain ⟨j, hpj⟩ : ∃ j, p ∈ B j := ⟨idx p, hidx p⟩
  have hjJ : J ≤ j := by
    by_contra hlt
    exact (hTp (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨j, Finset.mem_range.2 (by omega), hpj⟩))).false
  have hgood (q : ℕ+) (hq : q ∈ B j) : N < (q : ℕ) := by
    by_contra hle
    have hqT : p ∈ T := by
      have hmem : (q : ℕ) ∈ (Finset.range (N + 1)).filter (0 < ·) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), q.pos⟩
      have hblock : (B j : Set ℕ+) = B (idx q) := huniq hq (hidx q)
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨⟨(q : ℕ), hmem⟩, Finset.mem_attach _ _,
        ?_⟩)
      have : (⟨(q : ℕ), (Finset.mem_filter.1 hmem).2⟩ : ℕ+) = q := PNat.eq rfl
      rw [this, ← Finset.mem_coe, ← hblock]
      exact hpj
    exact (hTp hqT).false
  -- Beyond `N > |x|` every term exceeds `1/2`.
  have hhalf (q : ℕ+) (hq : N < (q : ℕ)) : 1 / 2 < ((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - x) := by
    have hxN : |x| < N := by
      rw [hN]; push_cast; exact Nat.lt_floor_add_one |x|
    have hqN : (N : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast hq
    have hpos : 0 < ((q : ℕ) : ℝ) - x := by linarith [le_abs_self x]
    rw [lt_div_iff₀ hpos]
    linarith [neg_abs_le x]
  have hsum : 1 / 2 < (∑ q ∈ B j,
      principalPart ((q : ℕ) : ℂ) (Finsupp.single 0 (-((q : ℕ) : ℂ))) x).re := by
    rw [Complex.re_sum]
    simp only [hP]
    calc (1 / 2 : ℝ) < ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - x) := hhalf p (hgood p hpj)
      _ ≤ ∑ q ∈ B j, ((q : ℕ) : ℝ) / (((q : ℕ) : ℝ) - x) :=
        Finset.single_le_sum (fun q hq => (one_half_pos.trans (hhalf q (hgood q hq))).le) hpj
  exact (hJ j hjJ).not_gt hsum

/-- **Simple principal parts that no grouping can sum, as complex series.** At each positive
integer $p$ take the principal part $P_p(z) = -p/(z - p)$. Let $B_0, B_1, \ldots$ be finite sets of
positive integers such that every positive integer lies in exactly one of the distinct sets $B_j$
(a block may be listed more than once, and empty blocks are allowed), and let $x$ be a real
number. Then the partial sums $\sum_{j < N} \sum_{p \in B_j} P_p(x)$ converge to no complex
number. At a pole $x = p$ the term $P_p(x)$ is read as $-p/0 = 0$.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§9.4,
Example 9.4.3, p. 219)][lebl2026gcca]. Lebl's example, for positive real $x$ that is not an integer
and an enumeration of nonempty disjoint blocks partitioning the positive integers, is a special
case; the statement for every real $x$ and for enumerations that may repeat a block or contain
empty blocks is derived here. -/
theorem not_tendsto_sum_sum_principalPart {B : ℕ → Finset ℕ+}
    (hB : ∀ q : ℕ+, ∃! b, b ∈ Set.range (fun j => (B j : Set ℕ+)) ∧ q ∈ b) {x : ℝ} (c : ℂ) :
    ¬ Tendsto (fun N => ∑ j ∈ Finset.range N, ∑ p ∈ B j,
      principalPart ((p : ℕ) : ℂ) (Finsupp.single 0 (-((p : ℕ) : ℂ))) x) atTop (𝓝 c) := by
  intro h
  refine not_orderedHasSum_re_sum_principalPart hB (x := x) c.re
    (((Complex.continuous_re.tendsto c).comp h).congr fun N => ?_)
  simp only [Function.comp_apply, Complex.re_sum]

end MathlibExt.Analysis.Complex.MittagLefflerWanted
