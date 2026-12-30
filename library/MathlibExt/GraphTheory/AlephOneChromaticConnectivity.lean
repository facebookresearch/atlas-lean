/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Infinitely connected subgraphs of `ℵ₁`-chromatic graphs (Erdős Problem 1067)

Erdős Problem 1067 (Erdős and Hajnal): does every graph with chromatic number `ℵ₁` contain an
infinitely connected subgraph with chromatic number `ℵ₁`?

We construct a counterexample directly. A vertex is a sequence of countable ordinal length,
with each entry a finite set of countable ordinals. A sequence is adjacent to a proper prefix
if every entry beyond the prefix contains the prefix's length. Length gives an `ℵ₁`-colouring.
To rule out countable colourings, we extend a sequence once for each colour and take its union,
keeping all previously chosen lengths in each new entry. Conversely, a single entry limits the
prefixes through which a path can leave a cone, forcing an infinitely connected subgraph to
use only countably many lengths.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.SetTheory.Cardinal.Aleph
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

namespace MathlibExt.GraphTheory.AlephOneChromaticInfinitelyConnectedErdosProblem1067Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1067, https://www.erdosproblems.com/1067 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30007151 (`EP-1067`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Chromatic number `ℵ₁` is `MathlibExt`'s `SimpleGraph.chromaticCardinal G = ℵ₁` (the least
cardinality of a color type of a proper coloring). Infinitely connected means any two distinct
vertices are joined by infinitely many distinct paths that share only their ends, as on the page.
Subgraphs are taken induced, which is equivalent (see the target). Vertex types are in `Type`.
Compared with the formal-conjectures statement `ErdosProblems/1067.lean` (equivalent; no code
imported).
-/

/-- `G` is infinitely connected: any two distinct vertices are joined by infinitely many distinct
paths, any two of which share no vertex other than the two ends. -/
def IsInfinitelyConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ P : ℕ → G.Walk u v, Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
    ∀ i j, i ≠ j → ∀ w ∈ (P i).support, w ∈ (P j).support → w = u ∨ w = v

/-- Erdős Problem 1067 (Erdős and Hajnal): every graph with chromatic number `ℵ₁` has an infinitely
connected subgraph with chromatic number `ℵ₁`. Induced subgraphs suffice: adding the remaining
edges between its vertices keeps such a subgraph infinitely connected and of chromatic number
`ℵ₁`. -/
def alephOneChromaticHasInfinitelyConnectedSubgraph : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = Cardinal.aleph 1 →
    ∃ W : Set V, (G.induce W).chromaticCardinal = Cardinal.aleph 1 ∧
      IsInfinitelyConnected (G.induce W)

open Cardinal Ordinal Set

private abbrev Level := (ω₁ : Ordinal.{0}).ToType

@[ext] private structure Node where
  ht : Level
  mark : Level → Finset Level
  stop : ∀ i, ht ≤ i → mark i = ∅

-- An edge to a prefix of height `a` requires its height to remain marked from `a` on.
private def Up (x y : Node) : Prop :=
  x.ht < y.ht ∧ (∀ i < x.ht, x.mark i = y.mark i) ∧
    ∀ i, x.ht ≤ i → i < y.ht → x.ht ∈ y.mark i

private def treeGraph : SimpleGraph Node where
  Adj x y := Up x y ∨ Up y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => lt_irrefl _ e.1) (fun e => lt_irrefl _ e.1)⟩

private lemma card_level : #Level = ℵ₁ := (mk_toType _).trans (card_omega 1)

private lemma countable_initial (i : Level) : (Iic i).Countable := by
  rw [← insert_Iio]
  apply Set.Countable.insert
  rw [← countable_coe_iff, ← mk_le_aleph0_iff, ← lt_aleph_one_iff, ← card_type (· < ·),
    type_Iio_lt, ← lt_omega_iff_card_lt]
  exact typein_lt_self i

private lemma above (f : ℕ → Level) : ∃ b, ∀ n, f n < b := by
  by_contra! h
  have hc : (univ : Set Level).Countable := by
    apply (countable_iUnion fun n => countable_initial (f n)).mono
    exact fun i _ => mem_iUnion.mpr (h i)
  have : #Level ≤ ℵ₀ := mk_le_aleph0_iff.mpr (countable_univ_iff.mp hc)
  exact aleph0_lt_aleph_one.not_ge (card_level ▸ this)

private lemma ht_ne {x y : Node} (e : treeGraph.Adj x y) : x.ht ≠ y.ht :=
  e.elim (fun h => h.1.ne) (fun h => h.1.ne')

-- At each stage keep the heights of all vertices chosen so far. Require every new
-- mark to contain these heights, so all later choices will be adjacent to this one.
private structure Stage where
  node : Node
  keep : Finset Level
  mem : node.ht ∈ keep

private def Follows (p : Stage) (y : Node) : Prop :=
  p.node.ht < y.ht ∧ (∀ i < p.node.ht, p.node.mark i = y.mark i) ∧
    ∀ i, p.node.ht ≤ i → i < y.ht → p.keep ⊆ y.mark i

private def Step (p q : Stage) : Prop := Follows p q.node ∧ p.keep ⊆ q.keep

private lemma step_trans {p q r : Stage} (hp : Step p q) (hq : Step q r) : Step p r := by
  refine ⟨⟨hp.1.1.trans hq.1.1, fun i hi => (hp.1.2.1 i hi).trans
    (hq.1.2.1 i (hi.trans hp.1.1)), ?_⟩, hp.2.trans hq.2⟩
  intro i hi hir
  rcases lt_or_ge i q.node.ht with h | h
  · rw [← hq.1.2.1 i h]
    exact hp.1.2.2 i hi h
  · exact hp.2.trans (hq.1.2.2 i h hir)

private lemma exists_follower (p : Stage) : ∃ y, Follows p y := by
  obtain ⟨b, hb⟩ := above fun _ => p.node.ht
  let m (i : Level) := if i < p.node.ht then p.node.mark i else if i < b then p.keep else ∅
  refine ⟨⟨b, m, ?_⟩, hb 0, ?_, ?_⟩
  · intro i hi
    simp [m, not_lt.mpr hi, not_lt.mpr ((hb 0).le.trans hi)]
  · intro i hi
    simp [m, hi]
  · intro i hi hib
    change i < b at hib
    simp [m, not_lt.mpr hi, hib]

-- The least strict upper bound lets us read every mark from a finite stage. In particular
-- the union node does not itself need a finite set containing all chosen heights.
private lemma common_follower (p : ℕ → Stage) (h : ∀ n, Step (p n) (p (n + 1))) :
    ∃ y, ∀ n, Follows (p n) y := by
  let _ : IsTrans Stage Step := ⟨fun _ _ _ => step_trans⟩
  have hs := Nat.rel_of_forall_rel_succ_of_lt Step h
  obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min {b | ∀ n, (p n).node.ht < b}
    (above fun n => (p n).node.ht)
  change ∀ n, (p n).node.ht < b at hb
  have hcover : ∀ i < b, ∃ n, i < (p n).node.ht := by
    intro i hi
    by_contra! hn
    exact hmin i (fun n => (h n).1.1.trans_le (hn (n + 1))) hi
  choose! k hk using hcover
  let m (i : Level) := if i < b then (p (k i)).node.mark i else ∅
  have hm (n : ℕ) (i : Level) (hi : i < (p n).node.ht) : (p n).node.mark i = m i := by
    have hib := hi.trans (hb n)
    rw [show m i = (p (k i)).node.mark i from ite_eq_left hib]
    rcases lt_trichotomy n (k i) with hn | hn | hn
    · exact (hs hn).1.2.1 i hi
    · rw [hn]
    · exact ((hs hn).1.2.1 i (hk i hib)).symm
  refine ⟨⟨b, m, fun i hi => ite_eq_right (not_lt.mpr hi)⟩, fun n => ⟨hb n, hm n, ?_⟩⟩
  intro i hi hib
  have hik := hk i hib
  have hnk : n < k i := by
    rcases lt_trichotomy n (k i) with hn | hn | hn
    · exact hn
    · rw [← hn] at hik
      exact (hik.not_ge hi).elim
    · exact ((hs hn).1.1.not_ge (hi.trans hik.le)).elim
  change (p n).keep ⊆ m i
  rw [← hm (k i) i hik]
  exact (hs hnk).1.2.2 i hi hik

-- Try colour `n` at step `n`. The colour of the union was available at its own step.
private lemma no_nat_coloring (c : treeGraph.Coloring ℕ) : False := by
  classical
  have pick (n : ℕ) (p : Stage) : ∃ q, Step p q ∧
      ((∃ y, Follows p y ∧ c y = n) → c q.node = n) := by
    obtain ⟨y, hy, h⟩ : ∃ y, Follows p y ∧ ((∃ z, Follows p z ∧ c z = n) → c y = n) := by
      by_cases he : ∃ z, Follows p z ∧ c z = n
      · obtain ⟨z, hz, hc⟩ := he
        exact ⟨z, hz, fun _ => hc⟩
      · obtain ⟨z, hz⟩ := exists_follower p
        exact ⟨z, hz, fun e => (he e).elim⟩
    exact ⟨⟨y, insert y.ht p.keep, Finset.mem_insert_self ..⟩,
      ⟨hy, Finset.subset_insert ..⟩, h⟩
  choose next hn using pick
  obtain ⟨i⟩ : Nonempty Level := Cardinal.mk_ne_zero_iff.mp (card_level.trans_ne (aleph_pos 1).ne')
  let init : Stage := ⟨⟨i, fun _ => ∅, fun _ _ => rfl⟩, {i}, Finset.mem_singleton_self i⟩
  let p : ℕ → Stage := Nat.rec init next
  obtain ⟨y, hy⟩ := common_follower p fun n => (hn n (p n)).1
  have he : c (p (c y + 1)).node = c y := (hn (c y) (p (c y))).2 ⟨y, hy _, rfl⟩
  obtain ⟨hlt, hpref, hkeep⟩ := hy (c y + 1)
  exact c.valid (Or.inl ⟨hlt, hpref, fun j hj hj' => hkeep j hj hj' (p (c y + 1)).mem⟩) he

private lemma chromatic_treeGraph : treeGraph.chromaticCardinal = ℵ₁ := by
  let c : treeGraph.Coloring Level := .mk Node.ht fun e => ht_ne e
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) ⟨Level, card_level, ⟨c⟩⟩
  · refine le_csInf ⟨_, Level, rfl, ⟨c⟩⟩ ?_
    rintro κ ⟨C, rfl, ⟨d⟩⟩
    by_contra! h
    have : Countable C := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h)
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
    exact no_nat_coloring (treeGraph.recolorOfEmbedding ⟨f, hf⟩ d)

private def Cone (x : Node) (k : Level) (z : Node) : Prop :=
  k < z.ht ∧ ∀ i ≤ k, z.mark i = x.mark i

-- Any edge leaving the cone goes down to one of finitely many prefixes of x.
private lemma leaving_cone {x z w : Node} {k : Level} (hz : Cone x k z)
    (hw : ¬ Cone x k w) (e : treeGraph.Adj z w) :
    w.ht ∈ x.mark k ∧ ∀ i < w.ht, w.mark i = x.mark i := by
  rcases e with h | h
  · exact (hw ⟨hz.1.trans h.1, fun i hi =>
      (h.2.1 i (hi.trans_lt hz.1)).symm.trans (hz.2 i hi)⟩).elim
  have hk : w.ht ≤ k := le_of_not_gt fun hkw =>
    hw ⟨hkw, fun i hi => (h.2.1 i (hi.trans_lt hkw)).trans (hz.2 i hi)⟩
  rw [← hz.2 k le_rfl]
  exact ⟨h.2.2 k hk hz.1, fun i hi => (h.2.1 i hi).trans (hz.2 i (hi.le.trans hk))⟩

private lemma marked_of_connected {W : Set Node} (hc : IsInfinitelyConnected (treeGraph.induce W))
    (x y : W) (k : Level) (hx : k < x.val.ht) (hy : y.val.ht ≤ k) : y.val.ht ∈ x.val.mark k := by
  by_contra hmiss
  let S : Set W := {z | Cone x.val k z.val}
  have hxs : x ∈ S := ⟨hx, fun _ _ => rfl⟩
  have hys : y ∉ S := fun h => hy.not_gt h.1
  obtain ⟨P, _, _, disj⟩ := hc x y (fun he => hys (he ▸ hxs))
  choose d hd hin hout using fun n => (P n).exists_boundary_dart S hxs hys
  have hcut (n : ℕ) := leaving_cone (x := x.val) (k := k) (z := (d n).fst.val)
    (w := (d n).snd.val) (hin n) (hout n) (d n).adj
  let f (n : ℕ) : ↥(x.val.mark k) := ⟨(d n).snd.val.ht, (hcut n).1⟩
  refine Infinite.not_finite (Finite.of_injective f ?_)
  intro i j he
  have hht : (d i).snd.val.ht = (d j).snd.val.ht := congrArg Subtype.val he
  have heq : (d i).snd = (d j).snd := by
    refine Subtype.ext (Node.ext hht (funext fun a => ?_))
    rcases lt_or_ge a (d i).snd.val.ht with h | h
    · exact ((hcut i).2 a h).trans ((hcut j).2 a (h.trans_eq hht)).symm
    · exact ((d i).snd.val.stop a h).trans ((d j).snd.val.stop a (hht ▸ h)).symm
  by_contra hij
  have hmem (n : ℕ) := (P n).dart_snd_mem_support_of_mem_darts (hd n)
  rcases disj i j hij (d i).snd (hmem i) (heq.symm ▸ hmem j) with h | h
  · exact hout i (h.symm ▸ hxs)
  · exact hmiss (h ▸ (hcut i).1)

-- If the heights in W were uncountable, take countably many distinct ones below k
-- and a vertex above k. Its single finite mark at k would have to contain them all.
private lemma connected_chromatic_le (W : Set Node)
    (hc : IsInfinitelyConnected (treeGraph.induce W)) :
    (treeGraph.induce W).chromaticCardinal ≤ ℵ₀ := by
  let R := Set.range fun x : W => x.val.ht
  have hR : R.Countable := by
    by_contra hu
    have hi : R.Infinite := fun h => hu h.countable
    let f := hi.natEmbedding R
    obtain ⟨k, hk⟩ := above fun n => (f n).val
    obtain ⟨x, hx⟩ : ∃ x : W, k < x.val.ht := by
      by_contra! h
      exact hu ((countable_initial k).mono (range_subset_iff.mpr h))
    have hm (n : ℕ) : (f n).val ∈ x.val.mark k := by
      obtain ⟨y, hy⟩ := (f n).property
      exact hy ▸ marked_of_connected hc x y k hx (hy.le.trans (hk n).le)
    let g (n : ℕ) : ↥(x.val.mark k) := ⟨_, hm n⟩
    apply Infinite.not_finite (α := ℕ)
    refine Finite.of_injective g fun i j h => f.injective (Subtype.ext ?_)
    exact congrArg (fun z : ↥(x.val.mark k) => z.val) h
  let c : (treeGraph.induce W).Coloring R :=
    .mk (fun x => ⟨x.val.ht, mem_range_self x⟩) fun e h => ht_ne e (congrArg Subtype.val h)
  refine le_trans (b := #R) ?_ (mk_le_aleph0_iff.mpr (countable_coe_iff.mpr hR))
  exact csInf_le (OrderBot.bddBelow _) ⟨R, rfl, ⟨c⟩⟩

/--
Resolved false: Soukup constructed in ZFC a graph of chromatic number `ℵ₁` with no infinitely
connected subgraph of chromatic number `ℵ₁` (after Komjáth's consistency result); Bowler and Pitz
gave an elementary uncountably chromatic graph without uncountable infinitely connected subgraphs.
erdosproblems.com/1067 lists the problem as disproved (Lean). Source: T. F. Bloom, Erdős Problems,
Problem #1067, https://www.erdosproblems.com/1067 (status DISPROVED (LEAN)); resolution: D. T.
Soukup, Trees, ladders and graphs, J. Combin. Theory Ser. B (2015), 96-116; N. Bowler and M. Pitz, A
note on uncountably chromatic graphs, arXiv:2402.05984 (2024), Soukup: a ZFC counterexample;
Bowler-Pitz: an elementary uncountably chromatic graph without uncountable infinitely connected
subgraphs (erdosproblems.com/1067), https://arxiv.org/abs/2402.05984.
-/
theorem alephOneChromaticHasInfinitelyConnectedSubgraph_refuted :
    ¬ alephOneChromaticHasInfinitelyConnectedSubgraph := by
  intro h
  obtain ⟨W, hw, hc⟩ := h Node treeGraph chromatic_treeGraph
  exact aleph0_lt_aleph_one.not_ge (hw ▸ connected_chromatic_le W hc)

end MathlibExt.GraphTheory.AlephOneChromaticInfinitelyConnectedErdosProblem1067Wanted
