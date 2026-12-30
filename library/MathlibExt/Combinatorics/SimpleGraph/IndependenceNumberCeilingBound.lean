/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/WrittenOnTheWallII/GraphConjecture100.lean` (Formal Conjectures):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Tactic.IntervalCases
public import MathlibExt.Combinatorics.SimpleGraph.DegreeL2Norm
public import MathlibExt.Combinatorics.SimpleGraph.NeighborhoodIndependence
import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-!
# Written on the Wall II, Conjecture 100

For a finite simple connected graph `G` on at least two vertices,
`α(G) ≤ ⌈(max_v l(v) + ½ · length(Gᶜ)) / 2⌉`, where `α(G)` is the independence
number, `l(v)` is the independence number of the neighbourhood of `v`, and
`length(H)` is the Euclidean norm of the degree sequence of `H`.

The proof takes a maximum independent set `S`, writes `T` for its complement,
double counts the edges between `S` and `T` to get `|S| ≤ |T| · max_v l(v)`,
bounds the complement degrees of the vertices of `S` and of `T` from below, and
feeds the resulting sum-of-squares bound into Cauchy–Schwarz.

## Source and provenance

The statement of `conjecture100` is copied verbatim from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture100.lean` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
which transcribes
[WOWII Conjecture 100](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj100)
of E. DeLaVina's *Written on the Wall II*. It carried the Formal Conjectures
attribute `@[category research open, AMS 5]` at the revision this development was
written against; at commit `d8d031d4998c78575159ccab9a7a9e95ce043883` upstream records it as
`research solved` with an independent
Lean proof. The Formal Conjectures attributes are dropped here because this
repository does not depend on `FormalConjecturesUtil`; nothing else in the
statement is changed. `SimpleGraph.indepNeighborsCard` and
`SimpleGraph.degreeL2Norm` are the Formal Conjectures definitions, ported in
`MathlibExt.Combinatorics.SimpleGraph.NeighborhoodIndependence` and
`MathlibExt.Combinatorics.SimpleGraph.DegreeL2Norm`.

## Main results

- `WrittenOnTheWallII.GraphConjecture100.conjecture100`: the ceiling bound.
-/

namespace WrittenOnTheWallII.GraphConjecture100

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]












set_option maxHeartbeats 1000000 in
-- The proof's real-number estimates take about 470000 heartbeats.
/--
**Written on the Wall II, Conjecture 100.** For a simple connected graph `G` on a
nontrivial finite vertex type,
`α(G) ≤ ⌈(max_v l(v) + ½ · length(Gᶜ)) / 2⌉`, where `α(G) = G.indepNum`,
`l(v) = indepNeighborsCard G v` is the independence number of the neighbourhood of
`v`, and `length(Gᶜ) = degreeL2Norm Gᶜ` is the Euclidean norm of the degree
sequence of the complement.

Statement copied verbatim from
`FormalConjectures/WrittenOnTheWallII/GraphConjecture100.lean`
(`WrittenOnTheWallII.GraphConjecture100.conjecture100`).
-/
theorem conjecture100 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxL := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
    (G.indepNum : ℝ) ≤ ⌈((maxL : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ := by
  classical
  let m := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
  change (G.indepNum : ℝ) ≤
    (⌈((m : ℝ) + (1 / 2) * (degreeL2Norm Gᶜ : ℝ)) / 2⌉ : ℤ)
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  let T := Finset.univ \ S
  have hScard : S.card = G.indepNum := hS.card_eq
  have hind_le (v : α) : indepNeighborsCard G v ≤ G.indepNum := by
    obtain ⟨U, hU⟩ :=
      (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
    let V : Finset α := U.image Subtype.val
    have hV : G.IsIndepSet (V : Set α) := by
      intro x hx y hy hxy
      simp only [V, Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', heq⟩ := hy
      subst heq
      exact hU.isIndepSet hx' hy' (by
        intro e
        exact hxy (congrArg Subtype.val e))
    have hc : V.card = U.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [indepNeighborsCard, ← hU.card_eq, ← hc]
    exact hV.card_le_indepNum
  have hm_le : m ≤ G.indepNum := by
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (by simp : (Finset.univ.image (indepNeighborsCard G)).Nonempty))
    simpa [m, ← hv] using hind_le v
  have hinter (v : α) : (S.filter (G.Adj v)).card ≤ m := by
    let U : Finset (G.neighborSet v) :=
      S.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
    have hU : (G.induce (G.neighborSet v)).IsIndepSet
        (U : Set (G.neighborSet v)) := by
      intro x hx y hy hxy
      apply hS.isIndepSet
      · simpa [U] using hx
      · simpa [U] using hy
      · exact Subtype.coe_ne_coe.mpr hxy
    have hc : U.card = (S.filter (G.Adj v)).card := by
      rw [Finset.card_preimage]
      congr 1
      ext x
      simp [SimpleGraph.mem_neighborSet]
    rw [← hc]
    calc
      U.card ≤ indepNeighborsCard G v := hU.card_le_indepNum
      _ ≤ m := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  have hcover : S.card ≤ T.card * m := by
    rw [← mul_one S.card]
    refine Finset.card_mul_le_card_mul' G.Adj ?_ fun v _ => hinter v
    intro s hs
    obtain ⟨v, hadj⟩ := h.preconnected.exists_adj_of_nontrivial s
    have hvS : v ∉ S := fun hv => hS.isIndepSet hs hv hadj.ne hadj
    exact Finset.card_pos.mpr ⟨v, by simp [T, hvS, hadj.symm]⟩
  have hkpos : 0 < S.card := by
    let x : α := Classical.choice (inferInstance : Nonempty α)
    have hsingle : G.IsIndepSet (({x} : Finset α) : Set α) := by simp
    have hone : ({x} : Finset α).card ≤ G.indepNum := hsingle.card_le_indepNum
    have h1 : 1 ≤ G.indepNum := by simpa using hone
    omega
  have hmpos : 0 < m := by
    nlinarith
  let dComplS (v : α) := (S.bipartiteAbove Gᶜ.Adj v).card
  have hnon (v : α) (hv : v ∈ T) : S.card - m ≤ dComplS v := by
    have heq : S.bipartiteAbove Gᶜ.Adj v = S.filter (fun s => ¬ G.Adj v s) := by
      refine Finset.filter_congr fun s hs => ?_
      have hne : v ≠ s := fun e => (Finset.mem_sdiff.mp hv).2 (e.symm ▸ hs)
      simp [compl_adj, hne]
    unfold dComplS
    rw [heq]
    have hp := Finset.card_filter_add_card_filter_not (s := S) (p := G.Adj v)
    have ha := hinter v
    omega
  have hdeg_sum :
      S.card * (S.card - 1) + T.card * (S.card - m)
        ≤ ∑ s ∈ S, Gᶜ.degree s := by
    have hinside (s : α) (hs : s ∈ S) : S.card - 1 ≤ dComplS s := by
      rw [← Finset.card_erase_of_mem hs]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
      exact (Finset.mem_bipartiteAbove _).mpr
        ⟨hvS, (G.isClique_compl.mpr hS.isIndepSet) hs hvS hne.symm⟩
    calc
      _ ≤ (∑ s ∈ S, dComplS s) + ∑ v ∈ T, dComplS v :=
        Nat.add_le_add (S.card_nsmul_le_sum dComplS _ hinside) (T.card_nsmul_le_sum dComplS _ hnon)
      _ = ∑ v, dComplS v := Finset.sum_add_sum_compl S dComplS
      _ = ∑ s ∈ S, (Finset.univ.bipartiteBelow Gᶜ.Adj s).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Gᶜ.Adj
      _ = ∑ s ∈ S, Gᶜ.degree s := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Gᶜ.card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [Gᶜ.adj_comm]
  have houtside (v : α) (hv : v ∈ T) : S.card - m ≤ Gᶜ.degree v := by
    rw [degree, neighborFinset_eq_filter]
    exact (hnon v hv).trans <| Finset.card_le_card <|
      Finset.filter_subset_filter _ (Finset.subset_univ S)
  have hnorm_nonneg : 0 ≤ degreeL2Norm Gᶜ := by
    simp [degreeL2Norm]
  have hnorm_sq : (degreeL2Norm Gᶜ) ^ 2 =
      ∑ v, ((Gᶜ.degree v : ℝ) ^ 2) := by
    rw [degreeL2Norm, Real.sq_sqrt]
    positivity
  have hquant :
      ((S.card * (S.card - 1) + T.card * (S.card - m) : ℕ) : ℝ) ^ 2 +
          (S.card : ℝ) * (T.card : ℝ) * ((S.card - m : ℕ) : ℝ) ^ 2
        ≤ (S.card : ℝ) * (degreeL2Norm Gᶜ) ^ 2 := by
    let dS : ℝ := ∑ s ∈ S, (Gᶜ.degree s : ℝ)
    let qS : ℝ := ∑ s ∈ S, (Gᶜ.degree s : ℝ) ^ 2
    let qT : ℝ := ∑ v ∈ T, (Gᶜ.degree v : ℝ) ^ 2
    let A : ℕ := S.card * (S.card - 1) + T.card * (S.card - m)
    have hA : (A : ℝ) ≤ dS := by
      dsimp [A, dS]
      exact_mod_cast hdeg_sum
    have hdS : 0 ≤ dS := by
      dsimp [dS]
      positivity
    have hcs : dS ^ 2 ≤ (S.card : ℝ) * qS := by
      simpa [dS, qS] using
        (sq_sum_le_card_mul_sum_sq
          (s := S) (f := fun s => (Gᶜ.degree s : ℝ)))
    have hAcs : (A : ℝ) ^ 2 ≤ (S.card : ℝ) * qS := by
      apply le_trans _ hcs
      nlinarith [sq_nonneg (dS - (A : ℝ))]
    have hTq : (T.card : ℝ) * ((S.card - m : ℕ) : ℝ) ^ 2 ≤ qT := by
      calc
        (T.card : ℝ) * ((S.card - m : ℕ) : ℝ) ^ 2 =
            ∑ v ∈ T, ((S.card - m : ℕ) : ℝ) ^ 2 := by simp
        _ ≤ ∑ v ∈ T, (Gᶜ.degree v : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro v hv
          have hh : ((S.card - m : ℕ) : ℝ) ≤ (Gᶜ.degree v : ℝ) := by
            exact_mod_cast houtside v hv
          have hn : 0 ≤ ((S.card - m : ℕ) : ℝ) := by positivity
          nlinarith [sq_nonneg ((Gᶜ.degree v : ℝ) - (S.card - m : ℕ))]
        _ = qT := rfl
    have hall : qS + qT = ∑ v, (Gᶜ.degree v : ℝ) ^ 2 := by
      have hs := Finset.sum_sdiff (f := fun v => (Gᶜ.degree v : ℝ) ^ 2)
        (Finset.subset_univ S)
      change qT + qS = _ at hs
      rw [add_comm]
      exact hs
    rw [hnorm_sq, ← hall]
    change (A : ℝ) ^ 2 + (S.card : ℝ) * (T.card : ℝ) *
      ((S.card - m : ℕ) : ℝ) ^ 2 ≤
        (S.card : ℝ) * (qS + qT)
    nlinarith
  have hmain :
      (G.indepNum : ℝ) - 1 <
        ((m : ℝ) + (1 / 2) * degreeL2Norm Gᶜ) / 2 := by
    rw [← hScard]
    have hmS : m ≤ S.card := by simpa [hScard] using hm_le
    have honeS : 1 ≤ S.card := by omega
    have hcoverR : (S.card : ℝ) ≤ (T.card : ℝ) * (m : ℝ) := by
      exact_mod_cast hcover
    push_cast [Nat.cast_sub hmS, Nat.cast_sub honeS] at hquant
    by_contra hcontra
    push Not at hcontra
    by_cases hlarge : 16 ≤ S.card
    · have hmSR : (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hmS
      have hlargeR : (16 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlarge
      have hdiff : 0 ≤ (S.card : ℝ) - (m : ℝ) := by linarith
      have hextra : 0 ≤ (T.card : ℝ) * ((S.card : ℝ) - (m : ℝ)) :=
        mul_nonneg (by positivity) hdiff
      have hbase : (S.card : ℝ) * ((S.card : ℝ) - 1) ≤
          ((S.card : ℝ) * ((S.card : ℝ) - 1) +
            (T.card : ℝ) * ((S.card : ℝ) - (m : ℝ))) := by
        linarith
      have hsnonneg : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast honeS
        positivity
      have hsqbase :
          ((S.card : ℝ) * ((S.card : ℝ) - 1)) ^ 2 ≤
            ((S.card : ℝ) * ((S.card : ℝ) - 1) +
              (T.card : ℝ) * ((S.card : ℝ) - (m : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg ((T.card : ℝ) * ((S.card : ℝ) - (m : ℝ)))]
      have hterm : 0 ≤ (S.card : ℝ) * (T.card : ℝ) *
          ((S.card : ℝ) - (m : ℝ)) ^ 2 := by positivity
      have hDsquare :
          (4 * ((S.card : ℝ) - 1)) ^ 2 ≤ (degreeL2Norm Gᶜ) ^ 2 := by
        nlinarith [sq_nonneg ((S.card : ℝ) - 1)]
      have hD : 4 * ((S.card : ℝ) - 1) ≤ degreeL2Norm Gᶜ := by
        nlinarith [sq_nonneg (degreeL2Norm Gᶜ - 4 * ((S.card : ℝ) - 1))]
      have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
      linarith
    · have hsmall : S.card ≤ 15 := by omega
      have hqpoly : 0 ≤
          ((T.card : ℝ) * (m : ℝ) - (S.card : ℝ)) ^ 2 := sq_nonneg _
      have hDpoly : 0 ≤ (degreeL2Norm Gᶜ -
          (4 * ((S.card : ℝ) - 1) - 2 * (m : ℝ))) ^ 2 := sq_nonneg _
      generalize hq : (T.card : ℝ) = q at hquant hcoverR hqpoly
      generalize hD : degreeL2Norm Gᶜ = D at hquant hnorm_nonneg hDpoly hcontra
      interval_cases S.card <;> interval_cases m <;>
        norm_num at hquant hcoverR hmpos hkpos hmS hqpoly hDpoly hcontra ⊢ <;>
        nlinarith only [hquant, hcoverR, hnorm_nonneg, hqpoly, hDpoly, hcontra]
  have hzlt : (G.indepNum : ℤ) - 1 <
      ⌈((m : ℝ) + (1 / 2) * degreeL2Norm Gᶜ) / 2⌉ := by
    apply (Int.lt_ceil).2
    norm_num
    exact hmain
  have hz : (G.indepNum : ℤ) ≤
      ⌈((m : ℝ) + (1 / 2) * degreeL2Norm Gᶜ) / 2⌉ := by omega
  exact_mod_cast hz
end WrittenOnTheWallII.GraphConjecture100
