/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.IdentifyModularRatio
public import MathlibExt.Probability.PercolationLocality.NonunitEdgeLimit
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Modular edge weights for the transitive group preserving the limiting marks -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open Filter ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped ENNReal

/-- **Balance characterizes edge scores in a marked local limit.** Let a connected, locally
finite mark-transitive graph have every rooted marked ball matched by a ball of a connected
locally finite graph. Suppose each approximant has a transitive group preserving the marks and
their scores on edges are that group's modular ratios. Then the edge scores in the limit are
exactly the modular ratio $\Delta$s for the group preserving its limit marks.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem score_eq_of_marked_limit {V : ℕ → Type*} {W A B : Type*} {Gs : ∀ n, SimpleGraph (V n)}
    [∀ n, (Gs n).LocallyFinite] {G : SimpleGraph W} [G.LocallyFinite]
    {m : W → W → A} {ms : ∀ n, V n → V n → A} (groupMarks : ∀ n, V n → V n → B)
    (hc : G.Connected) (hconn : ∀ n, (Gs n).Connected) (ht : MarkTransitive G m)
    (htn : ∀ n, MarkTransitive (Gs n) (groupMarks n)) (score : A → ℝ≥0∞)
    (hinv : ∀ n (g : markedAut (Gs n) (groupMarks n)) x y, ms n (g • x) (g • y) = ms n x y)
    (hscore : ∀ n x y, (Gs n).Adj x y → score (ms n x y) =
      ENNReal.ofReal (modularRatio (markedAut (Gs n) (groupMarks n)) x y))
    {o : W} {base : ∀ n, V n}
    (hmatch : ∀ R, ∃ n, MarkedBallMatch G (Gs n) m (ms n) o (base n) R)
    {x y : W} (hxy : G.Adj x y) :
    score (m x y) = ENNReal.ofReal (modularRatio (markedAut G m) x y) := by
  apply score_eq_modularRatio hc m ht score hxy
  intro r
  obtain ⟨n, h⟩ := hmatch (r + 1)
  obtain ⟨a, ha, hma⟩ := ht x o
  have h' := (markedBallMatch_of_iso a ha hma (r + 1)).trans h
  apply typeBalance_of_match hc (hconn n) h' score G m x y
  exact typeBalance_of_modular (hconn n) (groupMarks n) (htn n) _ score
    (hinv n) (hscore n) (base n) G m x y r

private theorem mark_invariant {V B : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (b : V → V → B) {d : ℕ} (hd : ∀ x, G.degree x ≤ d) (g : markedAut G b) (x y : V) :
    modularEdgeMark G b hd (g • x) (g • y) = modularEdgeMark G b hd x y := by
  classical
  have hadj : G.Adj (g • x) (g • y) ↔ G.Adj x y := (markedAutIso G b g).map_rel_iff
  by_cases h : G.Adj x y
  · simp only [modularEdgeMark, dite_eq_left (hadj.mpr h), dite_eq_left h, modularRatio_smul]
  · simp only [modularEdgeMark, dite_eq_right (mt hadj.mp h), dite_eq_right h]

/-- **The modular marking of the limit subgroup.** For a locally converging sequence with a
uniform degree bound, connected countable locally finite limit, and connected nonunimodular
mark-transitive approximants, pass to a subsequence on which the modular edge labels agree
locally. At every limit edge the label equals the modular ratio $\Delta$ of the transitive group
preserving the limit labels, and that group is nonunimodular.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_modular_subgroup_limit {V : ℕ → Type*} {W B : Type*} [Countable W]
    {Gs : ∀ n, SimpleGraph (V n)} [∀ n, (Gs n).LocallyFinite] {G : SimpleGraph W} [G.LocallyFinite]
    (hc : G.Connected) (hconn : ∀ n, (Gs n).Connected) (hloc : ConvergesLocally Gs G)
    (base : ∀ n, V n) (o : W) (b : ∀ n, V n → V n → B) (ht : ∀ n, MarkTransitive (Gs n) (b n))
    {d : ℕ} (hd : ∀ n x, (Gs n).degree x ≤ d)
    (hn : ∀ n, ∃ x y : V n, modularRatio (markedAut (Gs n) (b n)) x y ≠ 1) :
    ∃ (m : W → W → Option {t // t ∈ ratioAlphabet d}) (s : ℕ → ℕ), StrictMono s ∧
      MarkTransitive G m ∧ (∃ y, G.Adj o y ∧ modularRatio (markedAut G m) o y ≠ 1) ∧
      (∀ x y, G.Adj x y → ∃ a, m x y = some a ∧ a.val = modularRatio (markedAut G m) x y) ∧
      ∀ r : ℕ, ∀ᶠ k in atTop, MarkedBallMatch (Gs (s k)) G
        (modularEdgeMark (Gs (s k)) (b (s k)) (hd (s k))) m (base (s k)) o r := by
  classical
  obtain ⟨m, s, hs, hmt, ⟨v, t, hov, hval, hne⟩, hmatch⟩ :=
    exists_nonunit_modular_edge_limit hc hconn hloc base o b ht hd hn
  let M n := modularEdgeMark (Gs n) (b n) (hd n)
  let val : Option {t // t ∈ ratioAlphabet d} → ℝ := fun z => z.elim 0 Subtype.val
  let score := fun z => ENNReal.ofReal (val z)
  have ha n (x y : V n) (h : (Gs n).Adj x y) :
      score (M n x y) = ENNReal.ofReal (modularRatio (markedAut (Gs n) (b n)) x y) := by
    simp only [score, val, M, modularEdgeMark, dite_eq_left h, Option.elim_some]
  have hR (R : ℕ) : ∃ n, MarkedBallMatch G (Gs n) m (M n) o (base n) R := by
    obtain ⟨k, hk⟩ := (hmatch R).exists
    exact ⟨s k, hk.symm⟩
  have he (x y : W) (hxy : G.Adj x y) :
      ∃ a, m x y = some a ∧ a.val = modularRatio (markedAut G m) x y := by
    have hr := score_eq_of_marked_limit b hc hconn hmt ht score
      (fun n => mark_invariant _ _ (hd n)) ha hR hxy
    have hpos (u v : W) : 0 < ((suborbit (markedAut G m) u v).ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos (finite_markedAut_suborbit G m hc u v)).mpr
        ⟨v, MulAction.mem_orbit_self _⟩)
    have hp : 0 < modularRatio (markedAut G m) x y := div_pos (hpos y x) (hpos x y)
    have hr' := congrArg ENNReal.toReal hr
    rw [ENNReal.toReal_ofReal hp.le] at hr'
    cases h : m x y with
    | none =>
      have hz : 0 = modularRatio (markedAut G m) x y := by simpa [score, val, h] using hr'
      exact (hp.ne hz).elim
    | some a =>
      obtain ⟨⟨i, j⟩, _, heq⟩ := Finset.mem_image.mp a.property
      have hnonneg : 0 ≤ a.val := heq ▸ div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg j)
      exact ⟨a, rfl, by simpa [score, val, h, ENNReal.toReal_ofReal hnonneg] using hr'⟩
  refine ⟨m, s, hs, hmt, ⟨v, hov, ?_⟩, he, hmatch⟩
  obtain ⟨a, hopt, hratio⟩ := he o v hov
  rw [hval, Option.some.injEq] at hopt
  simpa only [hopt, hratio] using hne

end MathlibExt.Probability.PercolationLocality
