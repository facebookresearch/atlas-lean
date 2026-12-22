/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LocallySparseColoring
public import MathlibExt.Combinatorics.LinearHypergraph.EFLStatements.LargeEdges

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Theorem 6.4 of the Erdős–Faber–Lovász proof

`thm_6_4` proves the statement `Thm64ConstStatement (1 / 10 ^ 9) 3` used by the proof of the
Erdős–Faber–Lovász theorem (D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof
of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Theorem 6.4) from
`MathlibExt.Combinatorics.SimpleGraph.LocallySparse.chromaticNumber_le_of_locallySparse`. The
statement counts the edges spanned by a neighbourhood as unordered pairs of neighbours that are
edges and concludes colourability; the two lemmas below translate both.
-/

@[expose] public section

open Finset Filter
open MathlibExt.Combinatorics.SimpleGraph.LocallySparse

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

variable {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- Twice the number of unordered pairs of neighbours of $v$ that are edges is the number of
ordered pairs $(a, b)$ of neighbours of $v$ with $a \sim b$. -/
private theorem two_mul_card_sym2_filter_edgeFinset (v : W) :
    2 * ((G.neighborFinset v).sym2.filter fun z => z ∈ G.edgeFinset).card =
      ((G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p => G.Adj p.1 p.2).card := by
  set s := G.neighborFinset v
  set P := (s ×ˢ s).filter fun p : W × W => G.Adj p.1 p.2 with hP
  have hmaps : ∀ p ∈ P, s(p.1, p.2) ∈ s.sym2.filter fun z => z ∈ G.edgeFinset := by
    rintro ⟨a, b⟩ hp
    simp only [hP, mem_filter, mem_product] at hp
    simp only [mem_filter, mem_sym2_iff, Sym2.mem_iff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    refine ⟨?_, hp.2⟩
    rintro c (rfl | rfl)
    exacts [hp.1.1, hp.1.2]
  rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  induction z using Sym2.ind with
  | h a b =>
    simp only [mem_filter, mem_sym2_iff, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet] at hz
    obtain ⟨hs, hab⟩ := hz
    have ha : a ∈ s := hs a (Sym2.mem_mk_left a b)
    have hb : b ∈ s := hs b (Sym2.mem_mk_right a b)
    have hne : a ≠ b := G.ne_of_adj hab
    have hfib : P.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [hP, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, card_pair]
    intro h
    exact hne (Prod.mk.inj h).1

/-- The number of unordered pairs of neighbours of $v$ that are edges equals the number of edges
of the graph induced on the neighbourhood of $v$. -/
private theorem card_sym2_filter_edgeFinset_eq_card_edgeFinset_induce (v : W) :
    ((G.neighborFinset v).sym2.filter fun z => z ∈ G.edgeFinset).card =
      (G.induce (G.neighborSet v)).edgeFinset.card := by
  have hNE : nonAdjPairs G v =
      (G.neighborFinset v).offDiag.filter fun p => ¬G.Adj p.1 p.2 := by
    ext p
    simp [nonAdjPairs, mem_offDiag, and_assoc]
  have hP' : ((G.neighborFinset v ×ˢ G.neighborFinset v).filter fun p => G.Adj p.1 p.2) =
      (G.neighborFinset v).offDiag.filter fun p => G.Adj p.1 p.2 := by
    ext p
    simp only [mem_filter, mem_product, mem_offDiag]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2, G.ne_of_adj h3⟩, h3⟩
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hsplit := card_filter_add_card_filter_not (s := (G.neighborFinset v).offDiag)
    (fun p : W × W => G.Adj p.1 p.2)
  rw [← hP', ← hNE, offDiag_card, G.card_neighborFinset_eq_degree] at hsplit
  have h2 := two_mul_card_sym2_filter_edgeFinset (G := G) v
  have h3 := card_nonAdjPairs_add_two_mul_card_edgeFinset (G := G) v
  rw [Nat.mul_sub_one] at h3
  omega

omit [Fintype W] [DecidableEq W] [DecidableRel G.Adj] in
/-- A graph has chromatic number at most $k$ exactly when it is $k$-colourable. -/
private theorem chromaticNumber_le_iff_colorable' {k : ℕ} : G.chromaticNumber ≤ k ↔ G.Colorable k :=
  SimpleGraph.chromaticNumber_le_iff_colorable

/-- **Molloy–Reed theorem with $c = 10^{-9}$ and $k = 3$** (Kang–Kelly–Kühn–Methuku–Osthus,
Theorem 6.4). For every real $\zeta \in (0, 1]$ there is $\Delta_0$ such that for every integer
$\Delta \ge \Delta_0$, every finite simple graph $G$ with maximum degree at most $\Delta$ in which,
for every vertex $v$, the neighbourhood $N(v)$ spans at most $(1 - \zeta) \binom{\Delta}{2}$ edges
has a proper vertex colouring with $\lfloor (1 - \zeta^3 / 10^9) \Delta \rfloor$ colours. The
paper's Theorem 6.4 (M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method*,
Theorem 10.5) gives $(1 - \zeta/e^6) \Delta$ colours; this version has a weaker constant.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Theorem 6.4)][kang2023efl]. -/
theorem thm_6_4 : Thm64ConstStatement (1 / 10 ^ 9) 3 := by
  intro ζ hζ hζ1
  filter_upwards [chromaticNumber_le_of_locallySparse.{0} ζ hζ hζ1] with Δ hΔ
  intro W _ _ G _ hmax hsp
  refine chromaticNumber_le_iff_colorable'.mp (hΔ W G hmax fun v => ?_)
  rw [← card_sym2_filter_edgeFinset_eq_card_edgeFinset_induce]
  exact hsp v

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
