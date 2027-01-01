/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.MarkedBallMatch
public import MathlibExt.Probability.PercolationLocality.MarkedGluing
public import MathlibExt.Probability.PercolationLocality.MarkedSubsequence
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Transitivity of the mark-preserving automorphisms of a local limit -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open Filter ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

/-- **Transitivity with marks.** A marked graph is transitive if for each pair $u,v$ there is
a graph automorphism sending $u$ to $v$ and preserving the mark of every ordered pair.

Source: Local definition for local limits with modular edge labels; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def MarkTransitive {V A : Type*} (G : SimpleGraph V) (m : V → V → A) : Prop :=
  ∀ u v, ∃ e : G ≃g G, e u = v ∧ ∀ x y, m x y = m (e x) (e y)

/-- **Marked transitivity passes to the limit.** Let $G$ be connected and locally finite.
If each ball about one root agrees, including its ordered-pair marks, with a ball of a
connected mark-transitive graph, then $G$ itself is mark-transitive.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem markTransitive_of_ball_matches {V : ℕ → Type*} {W A : Type*}
    {Gs : ∀ n, SimpleGraph (V n)} {G : SimpleGraph W} [G.LocallyFinite]
    {m : W → W → A} {ms : ∀ n, V n → V n → A} {base : ∀ n, V n} {o : W}
    (hc : G.Connected) (hn : ∀ n, (Gs n).Connected) (hm : ∀ n, MarkTransitive (Gs n) (ms n))
    (h : ∀ R, ∃ n, MarkedBallMatch G (Gs n) m (ms n) o (base n) R) : MarkTransitive G m := by
  intro u v
  suffices hballs : ∀ r, MarkedBallMatch G G m m u v r by
    obtain ⟨e, he, _, hme⟩ := marked_iso_of_all_balls hc hc m m (fun _ _ => True) (fun r => by
      obtain ⟨f, hf, hmf⟩ := hballs r
      exact ⟨f, hf, fun _ => trivial, hmf⟩)
    exact ⟨e, he, hme⟩
  intro r
  let R := max (G.dist o u) (G.dist o v) + r
  have hu : G.dist o u + r ≤ R := Nat.add_le_add_right (le_max_left _ _) r
  have hv : G.dist o v + r ≤ R := Nat.add_le_add_right (le_max_right _ _) r
  let U : {x // G.dist o x ≤ R} := ⟨u, (Nat.le_add_right _ _).trans hu⟩
  let V' : {x // G.dist o x ≤ R} := ⟨v, (Nat.le_add_right _ _).trans hv⟩
  obtain ⟨n, e, he, hme⟩ := h R
  obtain ⟨a, ha, hma⟩ := hm n (e U).val (e V').val
  exact (recentered_match hc (hn n) e he hme U hu).trans
    ((markedBallMatch_of_iso a ha hma r).trans (recentered_match hc (hn n) e he hme V' hv).symm)

/-- **Subsequential marked transitive limit.** For a locally convergent sequence of connected
graphs with transitive finite-alphabet markings, and a connected countable locally finite limit,
a subsequence converges to a transitive marking of the underlying limit graph $G$.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_transitive_marked_subsequence {V : ℕ → Type*} {W A : Type*} [Countable W] [Finite A]
    {Gs : ∀ n, SimpleGraph (V n)} {G : SimpleGraph W} [G.LocallyFinite]
    (hconn : ∀ n, (Gs n).Connected) (hc : G.Connected) (hloc : ConvergesLocally Gs G)
    (base : ∀ n, V n) (o : W) (ms : ∀ n, V n → V n → A) (hm : ∀ n, MarkTransitive (Gs n) (ms n)) :
    ∃ (m : W → W → A) (s : ℕ → ℕ), StrictMono s ∧ MarkTransitive G m ∧ ∀ r : ℕ, ∀ᶠ k in atTop,
      MarkedBallMatch (Gs (s k)) G (ms (s k)) m (base (s k)) o r := by
  obtain ⟨m, s, hs, hmatch⟩ := exists_marked_subsequence hconn hc hloc base o ms
  refine ⟨m, s, hs, markTransitive_of_ball_matches (base := base) (o := o) hc hconn hm
    (fun r => ?_), hmatch⟩
  obtain ⟨k, hk⟩ := (hmatch r).exists
  exact ⟨s k, (show MarkedBallMatch _ _ _ _ _ _ r from hk).symm⟩

end MathlibExt.Probability.PercolationLocality
