/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1022.lean` (google-deepmind/formal-conjectures, commit
d84b4526a3216805f21a76456e93d47badb13a00):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
Adapted portions: the statements of `mainPositive`, `disprovedMain` and `constantBelowTwo`.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.Combinatorics.SetFamily.SparsePropertyB
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.NormNum

/-!
# Sparse set families without property B (Erdős Problem 1022)

For every `t` there is a finite family of finite sets with at least `t` elements that does not have
property B, although every nonempty finite set `X` contains fewer than `2 * |X|` of its members. So
a sparsity constant that forces property B is less than `2`, whatever the least size `t` is
(`constantBelowTwo_holds`), and no sparsity constants tending to infinity force property B
(`mainPositive_refuted`).

A finite set `A` of natural numbers has the code `∑ i ∈ A, 2 ^ i`, which is larger than each element
of `A`. The vertex `v = pair a b` gets two edges: `v` with the set of code `a`, and `v` with the set
of code `b`. So each vertex is the maximum of at most two edges, and a nonempty set `X` contains
fewer than `2 * |X|` edges (`sparse`). In a 2-colouring let `A` have `t + 1` elements of one colour
`c`, and code `a`. All `pair a m` have the other colour. Let `B` consist of `t + 1` of them, with
code `b`. Then `pair a b` has no possible colour (`not_colourable`).

The theorem is due to D. R. Wood.

## References

* D. R. Wood, *Hypergraph colouring and degeneracy*,
  [arXiv:1310.2972](https://arxiv.org/abs/1310.2972).
* T. F. Bloom, Erdős Problems, Problem #1022, https://www.erdosproblems.com/1022.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem1022Wanted

/-- The historical positive claim: some diverging sparsity constant forces
property B (disproved). -/
def mainPositive : Prop :=
  ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
    ∀ t : ℕ, SparseImpliesPropertyB t (c t)

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ mainPositive

/-- Every sparsity constant forcing property B is below `2` (established). -/
def constantBelowTwo : Prop :=
  ∀ (t : ℕ) (c : ℝ), SparseImpliesPropertyB t c → c < 2

open Finset Nat

/-- The finite set with code `n`: the positions of the ones in the binary expansion of `n`. -/
private def D (n : ℕ) : Finset ℕ := equivBitIndices n

private lemma lt_of_mem {x n : ℕ} (h : x ∈ D n) : x < n :=
  x.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit (by simpa [D] using h))

/-- The two edges with maximum `v = pair a b` are `D a ∪ {v}` and `D b ∪ {v}`. -/
private def edge (p : ℕ × Bool) : Finset ℕ :=
  insert p.1 (D (bif p.2 then p.1.unpair.1 else p.1.unpair.2))

private lemma lt_of_mem_edge {p : ℕ × Bool} {x : ℕ}
    (h : x ∈ D (bif p.2 then p.1.unpair.1 else p.1.unpair.2)) : x < p.1 := by
  grind [lt_of_mem h, p.1.unpair_left_le, p.1.unpair_right_le]

/-- The edges with maximum less than `N` and at least `t + 2` elements. -/
private def F (t N : ℕ) : Finset (Finset ℕ) := {E ∈ (range N ×ˢ univ).image edge | t + 2 ≤ #E}

private lemma sparse (t N : ℕ) {X : Finset ℕ} (hX : X.Nonempty) :
    #{E ∈ F t N | E ⊆ X} < 2 * #X := by
  have h : {E ∈ F t N | E ⊆ X} ⊆ (X.erase (X.min' hX) ×ˢ univ).image edge := fun E hE ↦ by
    obtain ⟨⟨⟨p, -, rfl⟩, hc⟩, hs⟩ := by simpa only [F, mem_filter, mem_image] using hE
    obtain ⟨x, hx, hne⟩ := exists_mem_ne (by omega : 1 < #(edge p)) p.1
    have := X.min'_le x (hs hx)
    have := lt_of_mem_edge (mem_of_mem_insert_of_ne hx hne)
    exact mem_image_of_mem _ (by simp [hs (mem_insert_self _ _)]; omega)
  have := (card_le_card h).trans card_image_le
  rw [card_product, card_erase_of_mem (X.min'_mem hX), Finset.card_univ, Fintype.card_bool] at this
  grind [hX.card_pos]

private lemma not_colourable (t : ℕ) :
    ∃ N, ¬ ∃ f : ℕ → Fin 2, ∀ E ∈ F t N, ∃ x ∈ E, ∃ y ∈ E, f x ≠ f y := by
  set M := 2 ^ (2 * t + 1)
  set K := 2 ^ (M ^ 2)
  have htM : 2 * t + 1 < M := Nat.lt_two_pow_self
  have hMK : M < K := (Nat.le_self_pow two_ne_zero M).trans_lt Nat.lt_two_pow_self
  have sq {a b L : ℕ} (ha : a < L) (hb : b < L) : pair a b < L ^ 2 :=
    (pair_lt_max_add_one_sq a b).trans_le (by gcongr; omega)
  refine ⟨K ^ 2, fun ⟨f, hf⟩ ↦ ?_⟩
  have key {a b : ℕ} (ha : a < K) (hb : b < K) (i : Bool) (h : t < #(D (bif i then a else b))) :
      ∃ x ∈ edge (pair a b, i), ∃ y ∈ edge (pair a b, i), f x ≠ f y := by
    refine hf _ (mem_filter.2 ⟨mem_image_of_mem _ (by simp [sq ha hb]), ?_⟩)
    rw [edge, card_insert_of_notMem fun h ↦ (lt_of_mem_edge h).false]
    simpa using h
  have code {A : Finset ℕ} {n : ℕ} (h : A ⊆ range n) : ∃ a < 2 ^ n, D a = A :=
    ⟨∑ i ∈ A, 2 ^ i, geomSum_lt le_rfl fun i hi ↦ mem_range.1 (h hi),
      equivBitIndices.apply_symm_apply A⟩
  obtain ⟨c, -, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := range (2 * t + 1))
    (t := univ) (f := f) (n := t) (by simp) (by simp)
  obtain ⟨a, ha, hA⟩ := code (filter_subset (f · = c) (range (2 * t + 1)))
  have h1 {m : ℕ} (hm : m < K) : f (pair a m) ≠ c := fun h ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := key (ha.trans hMK) hm true (by simpa [hA] using hc)
    simp only [edge, unpair_pair, Bool.cond_true, hA] at hx hy
    grind
  obtain ⟨b, hb, hB⟩ := code (A := (range (t + 1)).image (pair a)) (n := M ^ 2) fun x hx ↦ by
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (sq ha (by grind))
  obtain ⟨x, hx, y, hy, hxy⟩ := key (ha.trans hMK) hb false (by
    simp [hB, card_image_of_injective _ fun _ _ h ↦ (pair_eq_pair.1 h).2])
  have h2 {z} (hz : z ∈ edge (pair a b, false)) : f z ≠ c := by
    simp only [edge, unpair_pair, Bool.cond_false, hB, mem_insert, mem_image] at hz
    obtain rfl | ⟨m, hm, rfl⟩ := hz
    · exact h1 hb
    · exact h1 (by grind)
  grind [h2 hx, h2 hy]

/--
Resolved false: Answered negatively per erdosproblems.com/1022: 'This is false, and c_t < 2 for
all t': Wood [Wo13b] constructs, for any r ≥ 2, a triangle-free 2-degenerate r-uniform
hypergraph with chromatic number 3. The registered mainPositive is refuted; the companion
targets constantBelowTwo (c_t < 2 for every t) and pairsOptimumOne (c_2 = 1, which Erdős reports
in [Er71] was proved by Lovász) hold. This target holds: The page states c_t<2 for all t, from
Wood's 2-degenerate r-uniform hypergraphs of chromatic number 3 for every r≥2 [Wo13b]; this is
the target, stated in formal-conjectures as erdos_1022.variants.lt_two (category research
solved). Source: Wood [Wo13b] (triangle-free 2-degenerate r-uniform hypergraphs with chromatic
number 3; formalized in Lean), per erdosproblems.com/1022, https://www.erdosproblems.com/1022;
Lovasz (c_2 = 1, reported by Erdos in [Er71]), per erdosproblems.com/1022,
https://www.erdosproblems.com/1022. Moved from `OpenConjectures/GraphTheory/ErdosProblem1022`.
-/
theorem constantBelowTwo_holds : constantBelowTwo := by
  intro t c h
  by_contra! hc
  obtain ⟨N, hN⟩ := not_colourable t
  refine hN (h _ (by grind [F]) fun X hX ↦ ?_)
  exact (show _ < 2 * (#X : ℝ) from mod_cast sparse t N hX).trans_le (by gcongr)

/--
Resolved false: Answered negatively per erdosproblems.com/1022: 'This is false, and c_t < 2 for
all t': Wood [Wo13b] constructs, for any r ≥ 2, a triangle-free 2-degenerate r-uniform
hypergraph with chromatic number 3. The registered mainPositive is refuted; the companion
targets constantBelowTwo (c_t < 2 for every t) and pairsOptimumOne (c_2 = 1, which Erdős reports
in [Er71] was proved by Lovász) hold. This target is refuted: The page: 'This is false, and
c_t<2 for all t' (Wood [Wo13b]), so no sparsity constant tending to infinity forces property B;
formal-conjectures erdos_1022 states exactly this negation (category research solved), proved in
Lean as not_erdos_1022 (plby/lean-proofs ErdosProblems/Erdos1022.lean). Source: Wood [Wo13b]
(triangle-free 2-degenerate r-uniform hypergraphs with chromatic number 3; formalized in Lean),
per erdosproblems.com/1022, https://www.erdosproblems.com/1022; Lovasz (c_2 = 1, reported by
Erdos in [Er71]), per erdosproblems.com/1022, https://www.erdosproblems.com/1022. Moved from
`OpenConjectures/GraphTheory/ErdosProblem1022`.
-/
theorem mainPositive_refuted : ¬ mainPositive := fun ⟨_, hc, h⟩ ↦
  let ⟨t, ht⟩ := (hc.eventually_ge_atTop 2).exists
  (constantBelowTwo_holds t _ (h t)).not_ge ht

end MathlibExt.GraphTheory.ErdosProblem1022Wanted
