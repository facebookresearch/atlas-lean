/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ModularSubgroupLimit
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Local agreement of the full modular cocycle for the limit subgroup -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted Filter

private theorem root_reaches {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {o : V}
    {r : ℕ} (x : {y // G.dist o y ≤ r}) : (ball G o r).Reachable ⟨o, by simp⟩ x := by
  classical
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist o x.val
  exact ⟨w.induce {y | G.dist o y ≤ r} (fun z hz =>
    ((G.dist_le (w.takeUntil z hz)).trans (w.length_takeUntil_le_length hz)).trans
      (hw.trans_le x.property))⟩

private theorem ratio_self {V Γ : Type*} [Group Γ] [MulAction Γ V]
    (hf : ∀ x y : V, (suborbit Γ x y).Finite) (x : V) : modularRatio Γ x x = 1 :=
  div_self (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (hf _ _)))

private theorem extend_weights {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Γ Λ : Type*} [Group Γ] [Group Λ] [MulAction Γ V] [MulAction Λ W] (hc : G.Connected)
    (hf : ∀ x y : V, (suborbit Γ x y).Finite) (hf' : ∀ x y : W, (suborbit Λ x y).Finite)
    {o : V} {p : W} {r : ℕ} (e : ball G o r ≃g ball H p r)
    (he : ∀ x y, (ball G o r).Adj x y →
      modularRatio Γ x.val y.val = modularRatio Λ (e x).val (e y).val)
    (x y : {z // G.dist o z ≤ r}) :
    modularRatio Γ x.val y.val = modularRatio Λ (e x).val (e y).val := by
  obtain ⟨w⟩ := (root_reaches hc x).symm.trans (root_reaches hc y)
  induction w with
  | nil => rw [ratio_self hf, ratio_self hf']
  | cons hab _ ih =>
    rw [← modularRatio_mul Γ hf _ _ _, ← modularRatio_mul Λ hf' _ _ _, he _ _ hab, ih]

/-- **Subgroup locality of the modular cocycle.** For a locally converging sequence of connected,
bounded-degree, locally finite graphs with transitive nonunimodular groups of mark-preserving
automorphisms, and a connected countable locally finite limit, a subsequence admits rooted ball
isomorphisms preserving the modular function $\Delta(x,y)$ on all vertex pairs. The group used on
the limit is transitive and nonunimodular and preserves a finite-alphabet marking; it need not be
the full automorphism group of the unmarked graph.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_locally_matching_modularRatios {V : ℕ → Type*} {W B : Type*} [Countable W]
    {Gs : ∀ n, SimpleGraph (V n)} [∀ n, (Gs n).LocallyFinite] {G : SimpleGraph W} [G.LocallyFinite]
    (hc : G.Connected) (hconn : ∀ n, (Gs n).Connected) (hloc : ConvergesLocally Gs G)
    (base : ∀ n, V n) (o : W) (b : ∀ n, V n → V n → B) (ht : ∀ n, MarkTransitive (Gs n) (b n))
    {d : ℕ} (hd : ∀ n x, (Gs n).degree x ≤ d)
    (hn : ∀ n, ∃ x y : V n, modularRatio (markedAut (Gs n) (b n)) x y ≠ 1) :
    ∃ (m : W → W → Option {t // t ∈ ratioAlphabet d}) (s : ℕ → ℕ), StrictMono s ∧
      MarkTransitive G m ∧ (∃ y, G.Adj o y ∧ modularRatio (markedAut G m) o y ≠ 1) ∧
      ∀ r : ℕ, ∀ᶠ k in atTop, ∃ e : ball (Gs (s k)) (base (s k)) r ≃g ball G o r,
        (e ⟨base (s k), by simp⟩ : W) = o ∧ ∀ x y,
        modularRatio (markedAut (Gs (s k)) (b (s k))) x.val y.val =
          modularRatio (markedAut G m) (e x).val (e y).val := by
  classical
  obtain ⟨m, s, hs, hmt, hne, hlabel, hmatch⟩ := exists_modular_subgroup_limit
    hc hconn hloc base o b ht hd hn
  refine ⟨m, s, hs, hmt, hne, fun r => ?_⟩
  filter_upwards [hmatch r] with k hk
  obtain ⟨e, he, hem⟩ := hk
  refine ⟨e, he, extend_weights (hconn _) (finite_markedAut_suborbit _ _ (hconn _))
    (finite_markedAut_suborbit _ m hc) e (fun x y hxy => ?_)⟩
  have hsrc : (Gs (s k)).Adj x.val y.val := hxy
  have hdst : G.Adj (e x).val (e y).val := e.map_rel_iff.mpr hxy
  obtain ⟨a, ha, har⟩ := hlabel _ _ hdst
  have ht := hem x y
  rw [modularEdgeMark, dite_eq_left hsrc, ha, Option.some.injEq] at ht
  exact (congrArg Subtype.val ht).trans har

end MathlibExt.Probability.PercolationLocality
