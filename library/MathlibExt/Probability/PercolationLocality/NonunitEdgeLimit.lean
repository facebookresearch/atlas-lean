/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ModularEdgeMark
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Persistence of a nonunit modular edge label along a marked subsequence -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open Filter ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

/-- **Nontrivial modular ratios occur at every root.** For a connected, locally finite,
mark-transitive graph, if the mark-preserving group's modular ratio differs from $1$ anywhere,
every root has a neighbour to which the modular ratio differs from one.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_adj_modularRatio_ne_one {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V) :
    ∃ y, G.Adj o y ∧ modularRatio (markedAut G m) o y ≠ 1 := by
  by_contra! h
  let Γ := markedAut G m
  have hf := finite_markedAut_suborbit G m hc
  have hedge {a b : V} (hab : G.Adj a b) : modularRatio Γ a b = 1 := by
    obtain ⟨g, hg⟩ := exists_markedAut_smul G m ht a o
    have ha : G.Adj (g • a) (g • b) := (markedAutIso G m g).map_rel_iff.mpr hab
    rw [← modularRatio_smul Γ g a b, hg]
    exact h _ (hg ▸ ha)
  have hwalk {x y : V} (w : G.Walk x y) : modularRatio Γ x y = 1 := by
    induction w with
    | nil =>
      exact div_self (Nat.cast_ne_zero.mpr
        (Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (hf _ _)))
    | cons hab _ ih => rw [← modularRatio_mul Γ hf _ _ _, hedge hab, ih, one_mul]
  obtain ⟨x, y, hxy⟩ := hn
  exact hxy (hwalk (hc x y).some)

/-- **Nonunit edge marks persist.** A locally convergent, uniformly bounded-degree sequence of
connected locally finite graphs whose marked automorphism groups are transitive and nonunimodular
has a subsequence with a transitive edge marking on the connected countable locally finite limit
graph. At the chosen limit root, some neighbour has a mark different from $1$. The statement
concerns the limiting marks, not ratios for the full unmarked automorphism group.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_nonunit_modular_edge_limit {V : ℕ → Type*} {W A : Type*} [Countable W]
    {Gs : ∀ n, SimpleGraph (V n)} [∀ n, (Gs n).LocallyFinite] {G : SimpleGraph W} [G.LocallyFinite]
    (hc : G.Connected) (hconn : ∀ n, (Gs n).Connected) (hloc : ConvergesLocally Gs G)
    (base : ∀ n, V n) (o : W) (ms : ∀ n, V n → V n → A) (ht : ∀ n, MarkTransitive (Gs n) (ms n))
    {d : ℕ} (hd : ∀ n x, (Gs n).degree x ≤ d)
    (hn : ∀ n, ∃ x y : V n, modularRatio (markedAut (Gs n) (ms n)) x y ≠ 1) :
    ∃ (m : W → W → Option {t // t ∈ ratioAlphabet d}) (s : ℕ → ℕ), StrictMono s ∧
      MarkTransitive G m ∧ (∃ y a, G.Adj o y ∧ m o y = some a ∧ a.val ≠ 1) ∧
      ∀ r : ℕ, ∀ᶠ k in atTop, MarkedBallMatch (Gs (s k)) G
        (modularEdgeMark (Gs (s k)) (ms (s k)) (hd (s k))) m (base (s k)) o r := by
  classical
  let M n := modularEdgeMark (Gs n) (ms n) (hd n)
  have hM n : MarkTransitive (Gs n) (M n) := markTransitive_modularEdgeMark _ _ _ (ht n)
  obtain ⟨m, s, hs, hmt, hmatch⟩ := exists_transitive_marked_subsequence hconn hc hloc base o M hM
  refine ⟨m, s, hs, hmt, ?_, hmatch⟩
  obtain ⟨k, e, he, hm⟩ := (hmatch 1).exists
  obtain ⟨v, hv, hne⟩ := exists_adj_modularRatio_ne_one _ _ (hconn _) (ht _) (hn _) (base (s k))
  let X : {x // (Gs (s k)).dist (base (s k)) x ≤ 1} := ⟨base (s k), by simp⟩
  let Y : {x // (Gs (s k)).dist (base (s k)) x ≤ 1} :=
    ⟨v, by simpa using (Gs (s k)).dist_le hv.toWalk⟩
  have him : G.Adj (e X).val (e Y).val := e.map_rel_iff.mpr hv
  have hlabel := hm X Y
  change modularEdgeMark _ _ _ (base (s k)) v = m (e X) (e Y) at hlabel
  have hroot : (e X).val = o := he
  rw [hroot, modularEdgeMark, dite_eq_left hv] at hlabel
  rw [hroot] at him
  exact ⟨(e Y).val, _, him, hlabel.symm, hne⟩

end MathlibExt.Probability.PercolationLocality
