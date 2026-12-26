/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Linear Ramsey numbers of degenerate graphs (Erdős Problem 163)

Erdős Problem 163 (the Burr-Erdős conjecture): for every `d ≥ 1`, if every nonempty subgraph of
`H` has a vertex of degree at most `d`, then `R(H) ≪_d n`, where `n` is the number of vertices.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Degeneracy
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey

import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.DegenerateLayers
import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.Embedding
import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GeometricPools
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.GraphTheory.DegenerateGraphRamseyErdosProblem163Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #163, https://www.erdosproblems.com/163 (status
PROVED). UnsolvedMath record UM-30006745 (`EP-163`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Degeneracy is MathlibExt's `SimpleGraph.IsDegenerate`, checked on vertex subsets (induced
subgraphs), which is equivalent. `R(H)` is MathlibExt's `SimpleGraph.diagonalGraphRamsey H`, the
least `N` such that every graph on `N` vertices or its complement contains a copy of `H` (not
necessarily induced; the set is nonempty by Ramsey's theorem). Compared with the formal-conjectures
statement `ErdosProblems/163.lean` (equivalent; no code imported).

The proof gives a constant depending only on the degeneracy. The sharper dependence
on the chromatic number in the historical account below is not needed here.
-/

/-- Erdős Problem 163 (Burr-Erdős conjecture): for every `d ≥ 1` there is `C` such that every
`d`-degenerate graph `H` on `n` vertices (`SimpleGraph.IsDegenerate`: every nonempty vertex set has
a vertex with at most `d` neighbours in it) has diagonal Ramsey number
`SimpleGraph.diagonalGraphRamsey H ≤ C n`. -/
def degenerateGraphsLinearRamsey : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsDegenerate d →
    (SimpleGraph.diagonalGraphRamsey H : ℝ) ≤ C * n

/--
Resolved true: Lee proved that every `d`-degenerate graph `H` has `R(H) ≤ 2^{2^{O(d)}} |V(H)|` (more
precisely `2^{d 2^{O(χ(H))}} |V(H)|`, and `χ(H) ≤ d + 1`), solving the Burr-Erdős conjecture;
erdosproblems.com/163 lists the problem as proved. Source: T. F. Bloom, Erdős Problems, Problem
#163, https://www.erdosproblems.com/163 (status PROVED); resolution: C. Lee, Ramsey numbers of
degenerate graphs, Ann. of Math. (2) 185 (2017), 791-829, abstract (arXiv:1505.04773): R(H) ≤ 2^{d
2^{c r}} |V(H)| for d-degenerate H of chromatic number r; erdosproblems.com/163,
https://arxiv.org/abs/1505.04773.
-/
public theorem degenerateGraphsLinearRamsey_holds : degenerateGraphsLinearRamsey := by
  intro d hd
  obtain ⟨R, c, hc, dense⟩ :=
    Combinatorics.SimpleGraph.DegenerateEmbedding.seed_density (Fin (d + 1)) (2 ^ (8 * d))
  let K := Combinatorics.SimpleGraph.DegenerateEmbedding.multiplier (8 * d)
  have hk : 0 ≤ K := by
    unfold K Combinatorics.SimpleGraph.DegenerateEmbedding.multiplier
    positivity
  obtain ⟨b, hb⟩ := exists_nat_gt (K * 4 / c)
  let B := b + R + 1
  have hB : 0 < B := by unfold B; omega
  have small : K * (4 / (B : ℝ)) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm c]
    exact (div_lt_iff₀ hc).mp (hb.trans_le (by exact_mod_cast (show b ≤ B by unfold B; omega)))
  refine ⟨((8 * (d + 1) * B : ℕ) : ℝ), ?_⟩
  intro n H h
  suffices H.diagonalGraphRamsey ≤ 8 * (d + 1) * B * n by exact_mod_cast this
  unfold SimpleGraph.diagonalGraphRamsey
  rw [SimpleGraph.graphPairRamsey_eq_sInf]
  by_cases hn : n = 0
  · subst n
    rw [Nat.mul_zero]
    apply Nat.sInf_le
    intro G
    exact Or.inl ⟨⟨⟨id, fun {v} => Fin.elim0 v⟩, Function.injective_id⟩⟩
  let T := Nat.clog 4 n
  have top : 4 ^ T ≤ 4 * n := by
    cases he : T with
    | zero => simp; omega
    | succ t =>
      have ht : t < T := by omega
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_lt_of_lt_clog ht).le
  obtain ⟨l, a, size, ha, par⟩ := Combinatorics.SimpleGraph.DegenerateEmbedding.layers
    (T := T) hd h (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) n)
  obtain ⟨N, lower, upper, pool, hp, sep, total⟩ :=
    Combinatorics.SimpleGraph.DegenerateEmbedding.pools hB size a
  have hN : N ≤ 8 * (d + 1) * B * n := by
    apply upper.trans
    apply (Nat.mul_le_mul_left _ top).trans
    exact le_of_eq (by ring)
  refine le_trans (Nat.sInf_le ?_) hN
  intro G
  let : Nonempty (Fin N) := ⟨⟨0, hB.trans_le lower⟩⟩
  have hr (v u) (e : H.Adj v u) : toLex (l v, a v) ≠ toLex (l u, a u) :=
    fun he => ha v u e (congrArg Prod.snd (toLex.injective he))
  have costBound := (mul_le_mul_of_nonneg_left total hk).trans_lt small
  have enough : R ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact le_trans (by unfold B; omega) lower
  rcases dense enough G with hG | hG
  · exact Or.inl (Combinatorics.SimpleGraph.DegenerateEmbedding.embed_of_density
      hr ha hp sep par (costBound.trans_le hG))
  · exact Or.inr (Combinatorics.SimpleGraph.DegenerateEmbedding.embed_of_density
      hr ha hp sep par (costBound.trans_le hG))

end MathlibExt.GraphTheory.DegenerateGraphRamseyErdosProblem163Wanted
