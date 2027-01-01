/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible

/-!
# Maximin share allocations need not exist (wanted)

Two results on the existence of allocations that give every agent at least her maximin share,
for nonnegative additive valuations, stated as wanted: Feige, Sapir and Tauber's existence with
at most five more goods than agents, and their instances whose gap is at least `n⁻⁴`.
`MaximinShareNonexistence` proves their three-agent instance with nine goods and the existence
for at most two agents. `MaximinShareNonexistenceGeneral` proves nonexistence examples for every
number of agents from three on.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Maximin share allocations exist with at most five more goods than agents.** Let a nonempty
finite set of $n$ agents value the goods of a finite set of $m \le n + 5$ goods additively, at
$v_i(S) = \sum_{g \in S} v_i(g)$ with $v_i(g) \ge 0$. Then some allocation of the goods gives every
agent $i$ at least her maximin share $\mu_i$: the maximum, over all allocations, of the smallest
value $v_i(S)$ of a bundle $S$ of the allocation.

Source: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
355–372, Section 1.1, Theorem 2, proved in Section 4 (numbering of arXiv:2104.04977v2, the version
read). -/
theorem_wanted exists_maximinShare_allocation_of_card_le_add_five {ι γ : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] (v : ι → γ → ℝ)
    (hv : ∀ i g, 0 ≤ v i g) (hm : Fintype.card γ ≤ Fintype.card ι + 5) :
    ∃ A : γ → ι, ∀ i, maximinShare v i ≤ value v A i

/-- **Maximin share gaps of at least $n^{-4}$.** For every $n \ge 4$ there are $m \le 3n + 3$ goods
and nonnegative additive valuations of $n$ agents, valuing each set $S$ of goods at
$v_i(S) = \sum_{g \in S} v_i(g)$, each agent with a positive maximin share $\mu_i$ (the maximum,
over all allocations, of the smallest value $v_i(S)$ of a bundle $S$ of the allocation), for which
every allocation of the goods gives some agent $i$ at most $(1 - n^{-4}) \mu_i$.

Source's version: Feige, Sapir and Tauber state the fraction $1 - n^{-4}$ (Theorem 4). In their
instances every agent's maximin share is positive (Section 3, Theorem 14 and its proof).

Source: U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
355–372, Section 1.1, Theorem 4, and Section 3, Theorem 14 and its proof (numbering of
arXiv:2104.04977v2, the version read). -/
theorem_wanted exists_maximinShare_gap_inv_pow_four (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∃ m ≤ 3 * n + 3, ∃ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) ∧
      (∀ i, 0 < maximinShare v i) ∧
      ∀ A : Fin m → Fin n, ∃ i, value v A i ≤ (1 - 1 / (n : ℝ) ^ 4) * maximinShare v i

end MathlibExt.GameTheory.FairDivision.Indivisible
