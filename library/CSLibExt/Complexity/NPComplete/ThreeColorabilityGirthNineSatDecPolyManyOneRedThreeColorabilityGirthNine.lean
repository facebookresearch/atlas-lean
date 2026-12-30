/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY;
M. Kamiński and V. V. Lozin, "Coloring edges and vertices of graphs without short or long
cycles", Contributions to Discrete Mathematics 2 (2007), 61-66, doi:10.55016/ojs/cdm.v2i1.61890,
Theorem 2.3;
T. Emden-Weinert, S. Hougardy and B. Kreuter, "Uniquely colourable graphs and the hardness of
colouring graphs of large girth", Combinatorics, Probability and Computing 7 (1998), 375-386,
doi:10.1017/S0963548398003678;
P. A. Golovach, M. Johnson, D. Paulusma and J. Song, "A survey on the computational complexity of
coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
doi:10.1002/jgt.22028, Section 2.1 and Theorem 4 (arXiv:1407.1482v8);
ISGCI (Information System on Graph Classes and their Inclusions), class girth >=9 (gc_1225),
problem 3-Colourability: NP-complete.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9 is NP-complete

INSTANCE: a finite simple undirected graph `G = (V, E)` of girth at least 9, that is, with no
cycle on fewer than 9 vertices.
QUESTION: is `G` 3-colorable, that is, is there a map `c : V → {1, 2, 3}` with `c(u) ≠ c(v)`
for every edge `uv`?

This is GRAPH K-COLORABILITY (`GraphColoringWanted`, Garey and Johnson [GT4]) with `K = 3`,
restricted to graphs of girth at least 9 (ISGCI: "A graph has girth >=9 if it has no cycles with
less than 9 vertices"). The girth is Mathlib's extended girth `SimpleGraph.egirth`, the least
length of a cycle, which is `⊤` for an acyclic graph; a cycle has as many vertices as edges, so
`9 ≤ (Graph i).egirth` says exactly that every cycle has at least 9 vertices. Kamiński and Lozin,
Theorem 2.3: "For every natural k, g ≥ 3, vertex k-colorability is NP-hard in the class of graphs
of girth at least g"; Emden-Weinert, Hougardy and Kreuter had proved the stronger statement with
the maximum degree also bounded (Golovach, Johnson, Paulusma and Song, Theorem 4, record both).
The case `k = 3`, `g = 9` is this problem; membership in NP is immediate (a coloring is a
certificate).

The instance, the graph and the question are those of `GraphColoringWanted`, reused unchanged:
vertex count, edge list on `Fin n` and number of colors `K`, with `GraphColoring.WellFormed`,
`GraphColoring.Graph` and `GraphColoring.GraphColoringFeasible` (`(Graph i).Colorable K`). The
restriction adds `K = 3` and girth at least 9 to well-formedness.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the reduction half of NP-completeness described in `WantedExt/README.md`:
a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). The definitions are in
`CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineDefs`, and the proof of membership in
NP is in `CSLibExt.Complexity.NPComplete.ThreeColorabilityGirthNineMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine

open BitstringEncoding ComplexityTheory Combinatorics
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameMap FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize)
open GraphColoring (GraphColoringInstance)

/-! ### Odd cycles whose vertices each avoid one color -/

private theorem fin3_alt (a x y z : Fin 3) (h1 : x ≠ a) (h2 : y ≠ a) (h3 : z ≠ a) (h4 : x ≠ y)
    (h5 : y ≠ z) : z = x := by
  rw [ne_eq, Fin.ext_iff] at h1 h2 h3 h4 h5
  rw [Fin.ext_iff]
  have := a.isLt; have := x.isLt; have := y.isLt; have := z.isLt
  omega

-- A 9-cycle whose vertices all avoid the color `a` has no proper coloring.
private theorem no_two_coloring (a : Fin 3) (b : Fin 9 → Fin 3) (ha : ∀ j, b j ≠ a)
    (hb : ∀ j, b j ≠ b (j + 1)) : False := by
  have h : ∀ j, b (j + 1 + 1) = b j := fun j =>
    fin3_alt a _ _ _ (ha j) (ha _) (ha _) (hb j) (hb _)
  have e8 := h 6
  have e6 := h 4
  have e4 := h 2
  have e2 := h 0
  have e1 := h 8
  rw [show (6 : Fin 9) + 1 + 1 = 8 by decide] at e8
  rw [show (4 : Fin 9) + 1 + 1 = 6 by decide] at e6
  rw [show (2 : Fin 9) + 1 + 1 = 4 by decide] at e4
  rw [show (0 : Fin 9) + 1 + 1 = 2 by decide] at e2
  rw [show (8 : Fin 9) + 1 + 1 = 1 by decide] at e1
  apply hb 0
  rw [show (0 : Fin 9) + 1 = 1 by decide, e1, e8, e6, e4, e2]

private def pick (x y : Fin 3) : Fin 3 :=
  if 0 ≠ x ∧ 0 ≠ y then 0 else if 1 ≠ x ∧ 1 ≠ y then 1 else 2

private theorem pick_ne (x y : Fin 3) : pick x y ≠ x ∧ pick x y ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem extend_of_ne (a : Fin 9 → Fin 3) (h8 : a 8 ≠ a 0) :
    ∃ b : Fin 9 → Fin 3, ∀ j, b j ≠ a j ∧ b j ≠ b (j + 1) := by
  let c7 := pick (a 7) (a 0)
  let c6 := pick (a 6) c7
  let c5 := pick (a 5) c6
  let c4 := pick (a 4) c5
  let c3 := pick (a 3) c4
  let c2 := pick (a 2) c3
  let c1 := pick (a 1) c2
  let c0 := pick (a 0) c1
  refine ⟨![c0, c1, c2, c3, c4, c5, c6, c7, a 0], fun j => ?_⟩
  fin_cases j
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact pick_ne _ _
  · exact ⟨fun h => h8 h.symm, fun h => (pick_ne (a 0) c1).1 h.symm⟩

-- If the colors to avoid are not all equal, the 9-cycle has a proper coloring avoiding them.
private theorem extend (a : Fin 9 → Fin 3) (ha : ¬ ∀ j, a j = a 0) :
    ∃ b : Fin 9 → Fin 3, ∀ j, b j ≠ a j ∧ b j ≠ b (j + 1) := by
  obtain ⟨i, hi⟩ : ∃ i, a (i + 1) ≠ a i := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply ha
    have key : ∀ n (hn : n < 9), a ⟨n, hn⟩ = a 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [show (⟨n + 1, hn⟩ : Fin 9) = ⟨n, by omega⟩ + 1 by
          rw [Fin.ext_iff, Fin.val_add]; simp only [Fin.val_one]; omega, hc, ih]
    intro j
    exact key j.val j.isLt
  obtain ⟨b, hb⟩ := extend_of_ne (fun j => a (j + (i + 1))) (by
    rw [show (8 : Fin 9) + (i + 1) = i by
      rw [add_comm, add_assoc, show (1 : Fin 9) + 8 = 0 by decide, add_zero]]
    simpa using hi.symm)
  refine ⟨fun j => b (j - (i + 1)), fun j => ⟨?_, ?_⟩⟩
  · have := (hb (j - (i + 1))).1
    simpa using this
  · have := (hb (j - (i + 1))).2
    simpa [sub_add_eq_add_sub] using this

/-! ### Short cycles in graphs of 9-cycles attached to points -/

-- Points are joined only to cycle vertices: the vertex `j` of block `i` is joined to the point
-- `pt i j`, and the blocks that `act` selects each form a 9-cycle. Distinct selected blocks share
-- at most one point.

section Blocks

variable {P I : Type*}

private def BAdj (act : I → Prop) (pt : I → Fin 9 → P) :
    P ⊕ I × Fin 9 → P ⊕ I × Fin 9 → Prop
  | .inl p, .inr b => act b.1 ∧ pt b.1 b.2 = p
  | .inr b, .inl p => act b.1 ∧ pt b.1 b.2 = p
  | .inr b, .inr b' => act b.1 ∧ b.1 = b'.1 ∧ (b'.2 = b.2 + 1 ∨ b.2 = b'.2 + 1)
  | .inl _, .inl _ => False

private theorem fin9_ne_succ : ∀ j : Fin 9, j ≠ j + 1 := by decide

private def blockGraph (act : I → Prop) (pt : I → Fin 9 → P) : SimpleGraph (P ⊕ I × Fin 9) where
  Adj := BAdj act pt
  symm := ⟨by
    rintro (p | ⟨i, j⟩) (q | ⟨i', j'⟩) h
    · simp [BAdj] at h
    · exact h
    · exact h
    · obtain ⟨ha, rfl, h⟩ := h
      exact ⟨ha, rfl, h.symm⟩⟩
  loopless := ⟨by
    rintro (p | ⟨i, j⟩) h
    · simp [BAdj] at h
    · obtain ⟨-, -, h | h⟩ := h <;> exact fin9_ne_succ j h⟩

-- A cyclic sequence of adjacent vertices, injective on one period, has period at least 9.
private theorem nine_le {act : I → Prop} {pt : I → Fin 9 → P}
    (hinj : ∀ i, act i → Function.Injective (pt i))
    (hlin : ∀ i i', act i → act i' → i ≠ i' → ∀ j j' k k',
      pt i j = pt i' j' → pt i k = pt i' k' → j = k)
    (x : ℕ → P ⊕ I × Fin 9) (L : ℕ) (hL : 3 ≤ L) (hper : ∀ t, x (t + L) = x t)
    (hadj : ∀ t, BAdj act pt (x t) (x (t + 1)))
    (hx : ∀ t t', t < L → t' < L → x t = x t' → t = t') : 9 ≤ L := by
  classical
  have hperk : ∀ k t, x (t + L * k) = x t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro t; rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
  have hmod : ∀ t, x t = x (t % L) := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t L]
    exact hperk _ _
  have hne : ∀ t d, 0 < d → d < L → x (t + d) ≠ x t := by
    intro t d hd hdL h
    rw [hmod (t + d), hmod t] at h
    have h3 := hx _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h
    have h4 : t + d ≡ t + 0 [MOD L] := by simpa [Nat.ModEq] using h3
    have h5 := Nat.ModEq.add_left_cancel' t h4
    unfold Nat.ModEq at h5
    rw [Nat.mod_eq_of_lt hdL, Nat.zero_mod] at h5
    omega
  -- shapes
  have hA : ∀ t p, x t = .inl p → ∃ b, x (t + 1) = .inr b ∧ act b.1 ∧ pt b.1 b.2 = p := by
    intro t p hp
    have h := hadj t
    rw [hp] at h
    cases hy : x (t + 1) with
    | inl q => rw [hy] at h; exact h.elim
    | inr b => rw [hy] at h; exact ⟨b, rfl, h⟩
  have hA' : ∀ t p, x (t + 1) = .inl p → ∃ b, x t = .inr b ∧ act b.1 ∧ pt b.1 b.2 = p := by
    intro t p hp
    have h := hadj t
    rw [hp] at h
    cases hy : x t with
    | inl q => rw [hy] at h; exact h.elim
    | inr b => rw [hy] at h; exact ⟨b, rfl, h⟩
  have hB : ∀ t b b', x t = .inr b → x (t + 1) = .inr b' → act b.1 ∧ b.1 = b'.1 := by
    intro t b b' hb hb'
    have h := hadj t
    rw [hb, hb'] at h
    exact ⟨h.1, h.2.1⟩
  have hC : ∀ t p, x t = .inl p → ∃ b, x (t + 2) = .inr b := by
    intro t p hp
    obtain ⟨b, hb, -, hbp⟩ := hA t p hp
    cases hy : x (t + 2) with
    | inr b' => exact ⟨b', rfl⟩
    | inl q =>
      exfalso
      obtain ⟨b'', hb'', -, hq⟩ := hA' (t + 1) q hy
      rw [hb] at hb''
      cases hb''
      apply hne t 2 (by omega) (by omega)
      rw [hy, hp, ← hbp, hq]
  -- the stretch lemma
  have stretch : ∀ t k b, x (t + 1) = .inr b →
      (∀ s, 1 ≤ s → s ≤ k → ∀ q, x (t + s) ≠ .inl q) →
      ∀ s, 1 ≤ s → s ≤ k → ∃ j, x (t + s) = .inr (b.1, j) := by
    intro t k b hb hk s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; exact ⟨b.2, hb⟩
    | succ s hs ih =>
      intro hsk
      obtain ⟨j, hj⟩ := ih (by omega)
      cases hy : x (t + (s + 1)) with
      | inl q => exact absurd hy (hk (s + 1) (by omega) hsk q)
      | inr b' =>
        have := hB (t + s) _ _ hj (by rw [← hy]; rfl)
        exact ⟨b'.2, congrArg Sum.inr (Prod.ext this.2.symm rfl)⟩
  by_cases hpt : ∃ t p, x t = .inl p
  · obtain ⟨t1, p, hp⟩ := hpt
    -- spacing between points
    have hsp : ∀ t t' p p', x t = .inl p → x t' = .inl p' → t < t' → t + 3 ≤ t' := by
      intro t t' p p' h h' htt'
      obtain ⟨b, hb, -⟩ := hA t p h
      obtain ⟨b', hb'⟩ := hC t p h
      by_contra hc
      have : t' = t + 1 ∨ t' = t + 2 := by omega
      rcases this with rfl | rfl
      · rw [hb] at h'; cases h'
      · rw [hb'] at h'; cases h'
    let Q : ℕ → Prop := fun t => ∃ q, x t = .inl q
    have hex2 : ∃ t, t1 < t ∧ Q t := ⟨t1 + L, by omega, p, by rw [hper]; exact hp⟩
    obtain ⟨t2, ⟨ht12, q, hq⟩, ht2min, ht2le⟩ : ∃ t2, (t1 < t2 ∧ Q t2) ∧
        (∀ t, t1 < t → t < t2 → ∀ r, x t ≠ .inl r) ∧ t2 ≤ t1 + L :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun t h1 h2 r hr => Nat.find_min hex2 h2 ⟨h1, r, hr⟩,
        Nat.find_le ⟨by omega, p, by rw [hper]; exact hp⟩⟩
    have h13 := hsp t1 t2 p q hp hq ht12
    -- the two neighbours of the point at `t1`
    obtain ⟨b1, hb1, ha1, hb1p⟩ := hA t1 p hp
    obtain ⟨c1, hc1, -, hc1p⟩ := hA' (t1 + L - 1) p (by
      rw [show t1 + L - 1 + 1 = t1 + L by omega, hper]; exact hp)
    have hfar : x (t1 + 1) ≠ x (t1 + L - 1) := by
      have := hne (t1 + 1) (L - 2) (by omega) (by omega)
      rw [show t1 + 1 + (L - 2) = t1 + L - 1 by omega] at this
      exact fun h => this h.symm
    rcases Nat.lt_or_ge t2 (t1 + L) with hlt | hge
    · -- a second point at `t2 < t1 + L`
      have hex3 : ∃ t, t2 < t ∧ Q t := ⟨t1 + L, hlt, p, by rw [hper]; exact hp⟩
      obtain ⟨t3, ⟨ht23, r, hr⟩, ht3min, ht3le⟩ : ∃ t3, (t2 < t3 ∧ Q t3) ∧
          (∀ t, t2 < t → t < t3 → ∀ r, x t ≠ .inl r) ∧ t3 ≤ t1 + L :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun t h1 h2 r hr => Nat.find_min hex3 h2 ⟨h1, r, hr⟩,
          Nat.find_le ⟨hlt, p, by rw [hper]; exact hp⟩⟩
      have h23 := hsp t2 t3 q r hq hr ht23
      rcases Nat.lt_or_ge t3 (t1 + L) with hlt3 | hge3
      · have h31 := hsp t3 (t1 + L) r p hr (by rw [hper]; exact hp) hlt3
        omega
      · have ht3 : t3 = t1 + L := le_antisymm ht3le hge3
        -- the stretch from `t1` to `t2`
        obtain ⟨j1', hj1'⟩ := stretch t1 (t2 - t1 - 1) b1 hb1
          (fun s hs1 hs2 r hr => ht2min (t1 + s) (by omega) (by omega) r hr)
          (t2 - t1 - 1) (by omega) le_rfl
        obtain ⟨d1, hd1, -, hd1q⟩ := hA' (t2 - 1) q (by
          rw [show t2 - 1 + 1 = t2 by omega]; exact hq)
        rw [show t1 + (t2 - t1 - 1) = t2 - 1 by omega, hd1] at hj1'
        cases hj1'
        -- the stretch from `t2` to `t1 + L`
        obtain ⟨b2, hb2, ha2, hb2q⟩ := hA t2 q hq
        obtain ⟨j2', hj2'⟩ := stretch t2 (t1 + L - t2 - 1) b2 hb2
          (fun s hs1 hs2 r hr => ht3min (t2 + s) (by omega) (by omega) r hr)
          (t1 + L - t2 - 1) (by omega) le_rfl
        rw [show t2 + (t1 + L - t2 - 1) = t1 + L - 1 by omega, hc1] at hj2'
        cases hj2'
        have hpq : p ≠ q := by
          intro hpq
          apply hne t1 (t2 - t1) (by omega) (by omega)
          rw [show t1 + (t2 - t1) = t2 by omega, hq, hp, hpq]
        by_cases hi : b1.1 = b2.1
        · exfalso
          apply hfar
          rw [hb1, hc1]
          congr 1
          refine Prod.ext hi ?_
          apply hinj b1.1 ha1
          rw [hb1p, hi]
          exact hc1p.symm
        · have h1 : pt b1.1 b1.2 = pt b2.1 j2' := hb1p.trans hc1p.symm
          have h2 : pt b1.1 j1' = pt b2.1 b2.2 := hd1q.trans hb2q.symm
          have := hlin b1.1 b2.1 ha1 ha2 hi b1.2 j2' j1' b2.2 h1 h2
          exact absurd (hb1p.symm.trans ((congrArg (pt b1.1) this).trans hd1q)) hpq
    · -- a single point per period
      have ht2 : t2 = t1 + L := le_antisymm ht2le hge
      obtain ⟨j', hj'⟩ := stretch t1 (L - 1) b1 hb1
        (fun s hs1 hs2 r hr => ht2min (t1 + s) (by omega) (by omega) r hr)
        (L - 1) (by omega) le_rfl
      rw [show t1 + (L - 1) = t1 + L - 1 by omega, hc1] at hj'
      cases hj'
      exfalso
      apply hfar
      rw [hb1, hc1]
      congr 1
      refine Prod.ext rfl ?_
      exact hinj b1.1 ha1 (hb1p.trans hc1p.symm)
  · simp only [not_exists] at hpt
    -- every vertex lies in one block, which the cycle winds around
    have hall : ∀ t, ∃ b, x t = .inr b := by
      intro t
      cases hy : x t with
      | inl p => exact absurd hy (hpt t p)
      | inr b => exact ⟨b, rfl⟩
    obtain ⟨b0, hb0⟩ := hall 0
    have hblk : ∀ t, ∃ j, x t = .inr (b0.1, j) := by
      intro t
      induction t with
      | zero => exact ⟨b0.2, hb0⟩
      | succ t ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨b, hb⟩ := hall (t + 1)
        have := hB t _ _ hj hb
        exact ⟨b.2, by rw [hb]; exact congrArg Sum.inr (Prod.ext this.2.symm rfl)⟩
    choose y hy using hblk
    have hstep : ∀ t, y (t + 1) = y t + 1 ∨ y t = y (t + 1) + 1 := by
      intro t
      have h := hadj t
      rw [hy t, hy (t + 1)] at h
      exact h.2.2
    have hback : ∀ t, y (t + 2) ≠ y t := by
      intro t h
      apply hne t 2 (by omega) (by omega)
      rw [hy, hy, h]
    have hback' : ∀ t, ¬ (y (t + 1) = y t + 1 ∧ y (t + 1) = y (t + 2) + 1) ∧
        ¬ (y t = y (t + 1) + 1 ∧ y (t + 2) = y (t + 1) + 1) := by
      intro t
      constructor
      · rintro ⟨h1, h2⟩
        exact hback t (add_right_cancel (h2.symm.trans h1))
      · rintro ⟨h1, h2⟩
        exact hback t (h2.trans h1.symm)
    have hcl : y L = y 0 := by
      have h := hper 0
      rw [Nat.zero_add, hy, hy] at h
      exact (Sum.inr_injective h |> congrArg Prod.snd)
    rcases hstep 0 with h0 | h0
    · have hfwd : ∀ t, y (t + 1) = y t + 1 := by
        intro t
        induction t with
        | zero => exact h0
        | succ t ih =>
          rcases hstep (t + 1) with h | h
          · exact h
          · exact absurd ⟨ih, h⟩ (hback' t).1
      have hv : ∀ t, (y t).val = ((y 0).val + t) % 9 := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt (y 0).isLt]
        | succ t ih =>
          rw [hfwd t, Fin.val_add, ih]
          simp only [Fin.val_one]
          omega
      have := hv L
      rw [hcl] at this
      have := (y 0).isLt
      omega
    · have hbwd : ∀ t, y t = y (t + 1) + 1 := by
        intro t
        induction t with
        | zero => exact h0
        | succ t ih =>
          rcases hstep (t + 1) with h | h
          · exact absurd ⟨ih, h⟩ (hback' t).2
          · exact h
      have hv : ∀ t, (y t).val = ((y 0).val + 8 * t) % 9 := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt (y 0).isLt]
        | succ t ih =>
          have h1 := congrArg Fin.val (hbwd t)
          rw [Fin.val_add, ih] at h1
          simp only [Fin.val_one] at h1
          have := (y (t + 1)).isLt
          omega
      have := hv L
      rw [hcl] at this
      have := (y 0).isLt
      omega

private theorem blockGraph_egirth {act : I → Prop} {pt : I → Fin 9 → P}
    (hinj : ∀ i, act i → Function.Injective (pt i))
    (hlin : ∀ i i', act i → act i' → i ≠ i' → ∀ j j' k k',
      pt i j = pt i' j' → pt i k = pt i' k' → j = k) :
    9 ≤ (blockGraph act pt).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a w hw
  have hL := hw.three_le_length
  have key := nine_le hinj hlin (fun t => w.getVert (t % w.length)) w.length hL
    (fun t => by simp only [Nat.add_mod_right]) (fun t => ?_) (fun t t' ht ht' h => ?_)
  · exact_mod_cast key
  · have hlt := Nat.mod_lt t (show 0 < w.length by omega)
    by_cases h' : t % w.length + 1 < w.length
    · have e : (t + 1) % w.length = t % w.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w.length by omega), Nat.mod_eq_of_lt h']
      rw [e]
      exact w.adj_getVert_succ hlt
    · have e : t % w.length = w.length - 1 := by omega
      have e' : (t + 1) % w.length = 0 := by
        rw [Nat.add_mod, e, Nat.mod_eq_of_lt (show 1 < w.length by omega),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [e', e, SimpleGraph.Walk.getVert_zero]
      have := w.adj_getVert_succ (show w.length - 1 < w.length by omega)
      rwa [Nat.sub_add_cancel (by omega), SimpleGraph.Walk.getVert_length] at this
  · simp only [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h
    exact hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h

end Blocks


/-! ### An inequality gadget from the Hales–Jewett theorem -/

-- A gadget has points `0, …, nq - 1`, two terminals and blocks of nine points. A weak coloring
-- leaves no block monochromatic. In a good gadget every weak 3-coloring separates the terminals,
-- some weak 3-coloring exists, distinct blocks share at most one point, and no block holds both
-- terminals.

private structure Gadget where
  nq : ℕ
  t0 : ℕ
  t1 : ℕ
  bl : List (Fin 9 → ℕ)

private def Weak (bl : List (Fin 9 → ℕ)) (c : ℕ → Fin 3) : Prop := ∀ b ∈ bl, ∃ j, c (b j) ≠ c (b 0)

private structure Gadget.Good (g : Gadget) : Prop where
  lt : ∀ b ∈ g.bl, ∀ j, b j < g.nq
  inj : ∀ b ∈ g.bl, Function.Injective b
  lin : g.bl.Pairwise fun b b' => ∀ j j' k k', b j = b' j' → b k = b' k' → j = k
  term : ∀ b ∈ g.bl, ∀ j k, b j = g.t0 → b k = g.t1 → False
  forced : ∀ c, Weak g.bl c → c g.t0 ≠ c g.t1
  colorable : ∃ c, Weak g.bl c ∧ c g.t0 ≠ c g.t1

private theorem line_inj {ι : Type*} (l : Line (Fin 9) ι) : Function.Injective l := by
  intro x y h
  obtain ⟨i, hi⟩ := l.proper
  have := congrFun h i
  simpa [Line.coe_apply, hi] using this

private theorem line_lin {ι : Type*} {l m : Line (Fin 9) ι} {x y x' y' : Fin 9} (hxx : x ≠ x')
    (h1 : l x = m y) (h2 : l x' = m y') : l = m := by
  obtain ⟨i0, hi0⟩ := l.proper
  have e1 := congrFun h1 i0
  have e2 := congrFun h2 i0
  simp only [Line.coe_apply, hi0, Option.getD_none] at e1 e2
  cases hm : m.idxFun i0 with
  | some b =>
    rw [hm, Option.getD_some] at e1 e2
    exact absurd (e1.trans e2.symm) hxx
  | none =>
    rw [hm, Option.getD_none] at e1 e2
    subst e1 e2
    apply Line.ext
    funext i
    have f1 := congrFun h1 i
    have f2 := congrFun h2 i
    simp only [Line.coe_apply] at f1 f2
    cases hl : l.idxFun i <;> cases hm' : m.idxFun i <;>
      simp only [hl, hm', Option.getD_none, Option.getD_some] at f1 f2
    · rfl
    · exact absurd (f1.trans f2.symm) hxx
    · exact absurd (f1.symm.trans f2) hxx
    · rw [f1]

private theorem isMono_iff {ι : Type*} (C : (ι → Fin 9) → Fin 3) (l : Line (Fin 9) ι) :
    l.IsMono C ↔ ∀ j, C (l j) = C (l 0) :=
  ⟨fun ⟨_, ha⟩ j => (ha j).trans (ha 0).symm, fun h => ⟨_, h⟩⟩

private theorem fin3_succ_ne : ∀ a : Fin 3, a + 1 ≠ a := by decide

-- Minimal sets of combinatorial lines with no weak 3-coloring give good gadgets.
private theorem exists_good : ∃ g : Gadget, g.Good := by
  classical
  obtain ⟨ι, hι, hHJ⟩ := Line.exists_mono_in_high_dimension (Fin 9) (Fin 3)
  have : Finite (Line (Fin 9) ι) :=
    Finite.of_injective (fun l => l.idxFun) (fun l m h => Line.ext h)
  let _ : Fintype (Line (Fin 9) ι) := Fintype.ofFinite _
  let e := Fintype.equivFin (ι → Fin 9)
  let M := Fintype.card (ι → Fin 9)
  let Pr : Finset (Line (Fin 9) ι) → Prop :=
    fun F => ∀ C : (ι → Fin 9) → Fin 3, ∃ l ∈ F, l.IsMono C
  have hex : ∃ n, ∃ F, Pr F ∧ F.card = n :=
    ⟨_, Finset.univ, fun C => (hHJ C).imp fun l hl => ⟨Finset.mem_univ _, hl⟩, rfl⟩
  obtain ⟨F, hF, hFc⟩ := Nat.find_spec hex
  have hmin : ∀ F', Pr F' → F.card ≤ F'.card := fun F' hF' =>
    hFc ▸ Nat.find_min' hex ⟨F', hF', rfl⟩
  obtain ⟨l0, hl0, -⟩ := hF (fun _ => 0)
  obtain ⟨C0, hC0⟩ : ∃ C, ∀ l ∈ F.erase l0, ¬ l.IsMono C := by
    by_contra hc
    have h : Pr (F.erase l0) := by
      intro C
      by_contra h'
      exact hc ⟨C, fun l hl hm => h' ⟨l, hl, hm⟩⟩
    have h1 := hmin _ h
    rw [Finset.card_erase_of_mem hl0] at h1
    have h2 := Finset.card_pos.mpr ⟨l0, hl0⟩
    omega
  have hforce : ∀ C : (ι → Fin 9) → Fin 3, (∀ l ∈ F.erase l0, ¬ l.IsMono C) → l0.IsMono C := by
    intro C hC
    obtain ⟨l, hl, hm⟩ := hF C
    by_cases h : l = l0
    · exact h ▸ hm
    · exact absurd hm (hC l (Finset.mem_erase.mpr ⟨h, hl⟩))
  let blk : Line (Fin 9) ι → Fin 9 → ℕ := fun l j => (e (l j)).val
  let f : Fin 9 → ℕ := fun j => if j = 0 then M else (e (l0 j)).val
  have hblk_lt : ∀ l j, blk l j < M := fun l j => (e (l j)).isLt
  have hblk_inj : ∀ l m j k, blk l j = blk m k → l j = m k := fun l m j k h =>
    e.injective (Fin.val_injective h)
  have hf0 : f 0 = M := by simp [f]
  have hf : ∀ j, j ≠ 0 → f j = blk l0 j := fun j hj => by simp [f, hj, blk]
  have hnodup := Finset.nodup_toList (F.erase l0)
  refine ⟨⟨M + 1, blk l0 0, M, f :: (F.erase l0).toList.map blk⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- bounds
    intro b hb j
    change b j < M + 1
    rcases List.mem_cons.mp hb with rfl | hb
    · by_cases hj : j = 0
      · rw [hj, hf0]; omega
      · rw [hf j hj]; exact (hblk_lt _ _).trans (by omega)
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hb
      exact (hblk_lt _ _).trans (by omega)
  · -- injectivity
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · intro j k h
      by_cases hj : j = 0 <;> by_cases hk : k = 0
      · rw [hj, hk]
      · rw [hj, hf0, hf k hk] at h; exact absurd h (hblk_lt _ _).ne'
      · rw [hk, hf0, hf j hj] at h; exact absurd h (hblk_lt _ _).ne
      · rw [hf j hj, hf k hk] at h; exact line_inj l0 (hblk_inj _ _ _ _ h)
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hb
      intro j k h
      exact line_inj l (hblk_inj _ _ _ _ h)
  · -- linearity
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro b hb j j' k k' h1 h2
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
      have hl0' : l ≠ l0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hl)).1
      have hj : j ≠ 0 := fun hj => by rw [hj, hf0] at h1; exact (hblk_lt _ _).ne' h1
      have hk : k ≠ 0 := fun hk => by rw [hk, hf0] at h2; exact (hblk_lt _ _).ne' h2
      rw [hf j hj] at h1
      rw [hf k hk] at h2
      by_contra hjk
      exact hl0' (line_lin hjk (hblk_inj _ _ _ _ h1) (hblk_inj _ _ _ _ h2)).symm
    · rw [List.pairwise_map]
      refine hnodup.pairwise_of_forall_ne fun l _ m _ hlm j j' k k' h1 h2 => ?_
      by_contra hjk
      exact hlm (line_lin hjk (hblk_inj _ _ _ _ h1) (hblk_inj _ _ _ _ h2))
  · -- no block holds both terminals
    intro b hb j k h1 h2
    rcases List.mem_cons.mp hb with rfl | hb
    · have hj : j ≠ 0 := fun hj => by rw [hj, hf0] at h1; exact (hblk_lt _ _).ne' h1
      rw [hf j hj] at h1
      exact hj (line_inj l0 (hblk_inj _ _ _ _ h1))
    · obtain ⟨l, -, rfl⟩ := List.mem_map.mp hb
      exact (hblk_lt _ _).ne h2
  · -- the terminals are forced apart
    intro c hc
    let C : (ι → Fin 9) → Fin 3 := fun p => c (e p).val
    have hnm : ∀ l ∈ F.erase l0, ¬ l.IsMono C := by
      intro l hl hm
      obtain ⟨j, hj⟩ := hc (blk l) (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl, rfl⟩))
      exact hj ((isMono_iff C l).mp hm j)
    have hm0 := (isMono_iff C l0).mp (hforce C hnm)
    obtain ⟨j, hj⟩ := hc f List.mem_cons_self
    have hj0 : j ≠ 0 := fun h => hj (by rw [h])
    rw [hf j hj0, hf0] at hj
    intro h
    apply hj
    change C (l0 j) = c M
    rw [hm0 j]
    exact h
  · -- a coloring with distinct terminals
    obtain ⟨a, ha⟩ := hforce C0 hC0
    let c : ℕ → Fin 3 := fun m => if h : m < M then C0 (e.symm ⟨m, h⟩) else a + 1
    have hcb : ∀ l j, c (blk l j) = C0 (l j) := by
      intro l j
      simp only [c, blk, show (e (l j)).val < M from (e (l j)).isLt, dite_true, Fin.eta,
        Equiv.symm_apply_apply]
    have hcM : c M = a + 1 := by simp [c]
    refine ⟨c, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨1, ?_⟩
        rw [hf 1 (by decide), hf0, hcb, hcM, ha]
        exact (fin3_succ_ne a).symm
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
        have := hC0 l (Finset.mem_toList.mp hl)
        rw [isMono_iff] at this
        simp only [not_forall] at this
        obtain ⟨j, hj⟩ := this
        exact ⟨j, by rw [hcb, hcb]; exact hj⟩
    · rw [hcb, hcM, ha]
      exact (fin3_succ_ne a).symm

private noncomputable def gadget : Gadget := Classical.choose exists_good

private theorem gadget_good : gadget.Good := Classical.choose_spec exists_good


/-! ### The output graph -/

-- Every source edge `(u, v)` gets its own copy of the gadget, with the two terminals at `u` and
-- `v`: each block becomes a 9-cycle whose vertex `j` is joined to the point at position `j` of the
-- block.

-- Points are the source vertices and the gadget points of each copy; vertices are the points and
-- the cycle vertices of each block of each copy.
private abbrev Pt := ℕ ⊕ ℕ × ℕ × ℕ
private abbrev Vx := Pt ⊕ (ℕ × ℕ × ℕ) × Fin 9

-- Endpoint templates: the two terminals, a gadget point and a cycle vertex.
private abbrev Tpl := (Bool ⊕ ℕ) ⊕ ℕ × Fin 9

private def inst (u v : ℕ) : Tpl → Vx
  | .inl (.inl false) => .inl (.inl u)
  | .inl (.inl true) => .inl (.inl v)
  | .inl (.inr q) => .inl (.inr (u, v, q))
  | .inr (k, j) => .inr ((u, v, k), j)

private def pntT (g : Gadget) (q : ℕ) : Tpl :=
  if q = g.t0 then .inl (.inl false) else if q = g.t1 then .inl (.inl true) else .inl (.inr q)

private def pnt (g : Gadget) (u v q : ℕ) : Pt :=
  if q = g.t0 then .inl u else if q = g.t1 then .inl v else .inr (u, v, q)

private theorem inst_pntT (g : Gadget) (u v q : ℕ) :
    inst u v (pntT g q) = .inl (pnt g u v q) := by
  unfold pntT pnt
  split_ifs <;> rfl

private def blockAt (g : Gadget) (k : ℕ) : Fin 9 → ℕ := g.bl.getD k fun _ => 0

private def tplOf (g : Gadget) : ℕ × Fin 9 × Bool → Tpl × Tpl
  | (k, j, false) => (.inr (k, j), .inr (k, j + 1))
  | (k, j, true) => (pntT g (blockAt g k j), .inr (k, j))

private def idx (g : Gadget) : List (ℕ × Fin 9 × Bool) :=
  List.range g.bl.length ×ˢ (List.finRange 9 ×ˢ [false, true])

private def instE (e : ℕ × ℕ) (τ : Tpl × Tpl) : Vx × Vx := (inst e.1 e.2 τ.1, inst e.1 e.2 τ.2)

private def outE (g : Gadget) (es : List (ℕ × ℕ)) : List (Vx × Vx) :=
  (es ×ˢ idx g).map fun x => instE x.1 (tplOf g x.2)

private theorem mem_outE {g : Gadget} {es : List (ℕ × ℕ)} {x : Vx × Vx} :
    x ∈ outE g es ↔ ∃ e ∈ es, ∃ k < g.bl.length, ∃ j : Fin 9,
      x = (.inr ((e.1, e.2, k), j), .inr ((e.1, e.2, k), j + 1)) ∨
      x = (.inl (pnt g e.1 e.2 (blockAt g k j)), .inr ((e.1, e.2, k), j)) := by
  unfold outE idx
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨e, k, j, t⟩, hm, rfl⟩
    simp only [List.mem_product, List.mem_range, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    obtain ⟨he, hk, ht⟩ := hm
    refine ⟨e, he, k, hk, j, ?_⟩
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [show instE e (tplOf g (k, j, true)) = (inst e.1 e.2 (pntT g (blockAt g k j)),
        inst e.1 e.2 (.inr (k, j))) from rfl, inst_pntT]
      rfl
  · rintro ⟨e, he, k, hk, j, rfl | rfl⟩
    · exact ⟨(e, k, j, false), by simp [List.mem_product, he, hk], rfl⟩
    · refine ⟨(e, k, j, true), by simp [List.mem_product, he, hk], ?_⟩
      rw [show instE e (tplOf g (k, j, true)) = (inst e.1 e.2 (pntT g (blockAt g k j)),
        inst e.1 e.2 (.inr (k, j))) from rfl, inst_pntT]
      rfl

private theorem fin9_succ_succ_ne : ∀ j : Fin 9, j + 1 + 1 ≠ j := by decide

private theorem outE_nodup (g : Gadget) {es : List (ℕ × ℕ)} (hes : es.Nodup) :
    (outE g es).Nodup := by
  refine List.Nodup.map ?_ (hes.product (List.nodup_range.product
    ((List.nodup_finRange 9).product (by decide))))
  rintro ⟨⟨u, v⟩, k, j, t⟩ ⟨⟨u', v'⟩, k', j', t'⟩ h
  cases t <;> cases t' <;> simp only [instE, tplOf, inst_pntT, Prod.mk.injEq] at h <;>
    simp_all [inst]

/-! #### Facts about a good gadget -/

private theorem blockAt_mem {g : Gadget} {k : ℕ} (hk : k < g.bl.length) : blockAt g k ∈ g.bl := by
  rw [blockAt, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

private theorem mem_bl {g : Gadget} {b : Fin 9 → ℕ} (hb : b ∈ g.bl) :
    ∃ k < g.bl.length, blockAt g k = b := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨k, hk, by rw [blockAt, List.getD_eq_getElem _ _ hk]⟩

private theorem pnt_t0 (g : Gadget) (u v : ℕ) : pnt g u v g.t0 = .inl u := by simp [pnt]

private theorem pnt_eq_inr {g : Gadget} {u v q u' v' q' : ℕ}
    (h : pnt g u v q = .inr (u', v', q')) : u' = u ∧ v' = v ∧ q' = q := by
  unfold pnt at h
  split_ifs at h
  simp_all

private theorem pnt_terminal {g : Gadget} {u v q : ℕ} {w : ℕ} (h : pnt g u v q = .inl w) :
    q = g.t0 ∨ q = g.t1 := by
  unfold pnt at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2

private def act (g : Gadget) (b : ℕ × ℕ × ℕ) : Prop := b.1 ≠ b.2.1 ∧ b.2.2 < g.bl.length

private def ptB (g : Gadget) (b : ℕ × ℕ × ℕ) (j : Fin 9) : Pt :=
  pnt g b.1 b.2.1 (blockAt g b.2.2 j)

private theorem outE_adj {g : Gadget} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 ≠ e.2)
    {x : Vx × Vx} (hx : x ∈ outE g es) : (blockGraph (act g) (ptB g)).Adj x.1 x.2 := by
  obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx
  · exact ⟨⟨hes e he, hk⟩, rfl, Or.inl rfl⟩
  · exact ⟨⟨hes e he, hk⟩, rfl⟩


private theorem perm_exists (a b a' b' : Fin 3) (hab : a ≠ b) (hab' : a' ≠ b') :
    ∃ σ : Equiv.Perm (Fin 3), σ a = a' ∧ σ b = b' := by
  refine ⟨(Equiv.swap a a').trans (Equiv.swap (Equiv.swap a a' b) b'), ?_, ?_⟩
  · have h1 : Equiv.swap a a' b ≠ a' := by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      exact hab.symm
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm hab'
  · simp

section Good

variable {g : Gadget} (hg : g.Good)
include hg

private theorem t0_ne_t1 : g.t0 ≠ g.t1 := by
  obtain ⟨c, -, hc⟩ := hg.colorable
  exact fun h => hc (by rw [h])

private theorem blockAt_lt {k : ℕ} (hk : k < g.bl.length) (j : Fin 9) : blockAt g k j < g.nq :=
  hg.lt _ (blockAt_mem hk) j

private theorem pnt_t1 (u v : ℕ) : pnt g u v g.t1 = .inl v := by
  simp [pnt, (t0_ne_t1 hg).symm]

private theorem pnt_inj {u v : ℕ} (huv : u ≠ v) : Function.Injective (pnt g u v) := by
  have h01 := t0_ne_t1 hg
  intro q q' h
  unfold pnt at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;> simp_all

private theorem lin_idx {k k' : ℕ} (hkk : k ≠ k') (hk : k < g.bl.length)
    (hk' : k' < g.bl.length) {j j' m m' : Fin 9} (h1 : blockAt g k j = blockAt g k' j')
    (h2 : blockAt g k m = blockAt g k' m') : j = m := by
  have hp := List.pairwise_iff_getElem.mp hg.lin
  simp only [blockAt, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h1 h2
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · exact hp k k' hk hk' h j j' m m' h1 h2
  · have := hp k' k hk' hk h j' j m' m h1.symm h2.symm
    apply hg.inj _ (List.getElem_mem hk)
    rw [h1, h2, this]


private theorem act_inj : ∀ b, act g b → Function.Injective (ptB g b) := by
  rintro ⟨u, v, k⟩ ⟨huv, hk⟩ j j' h
  exact hg.inj _ (blockAt_mem hk) (pnt_inj hg huv h)

private theorem act_lin : ∀ b b', act g b → act g b' → b ≠ b' → ∀ j j' m m',
    ptB g b j = ptB g b' j' → ptB g b m = ptB g b' m' → j = m := by
  rintro ⟨u, v, k⟩ ⟨u', v', k'⟩ ⟨huv, hk⟩ ⟨huv', hk'⟩ hne j j' m m' h1 h2
  simp only [ptB] at h1 h2
  by_cases he : u = u' ∧ v = v'
  · obtain ⟨rfl, rfl⟩ := he
    have hkk : k ≠ k' := fun h => hne (by rw [h])
    exact lin_idx hg hkk hk hk' (pnt_inj hg huv h1) (pnt_inj hg huv h2)
  · -- the common points are source vertices, hence terminals of the block
    have term : ∀ a a', pnt g u v (blockAt g k a) = pnt g u' v' (blockAt g k' a') →
        blockAt g k a = g.t0 ∨ blockAt g k a = g.t1 := by
      intro a a' h
      cases hp : pnt g u v (blockAt g k a) with
      | inl w => exact pnt_terminal hp
      | inr t =>
        obtain ⟨u1, v1, q1⟩ := t
        rw [hp] at h
        obtain ⟨e1, e2, -⟩ := pnt_eq_inr hp
        obtain ⟨e3, e4, -⟩ := pnt_eq_inr h.symm
        exact absurd ⟨by omega, by omega⟩ he
    by_contra hjm
    have hne' : blockAt g k j ≠ blockAt g k m := fun h =>
      hjm (hg.inj _ (blockAt_mem hk) h)
    rcases term j j' h1 with ha | ha <;> rcases term m m' h2 with hb | hb
    · exact hne' (ha.trans hb.symm)
    · exact hg.term _ (blockAt_mem hk) j m ha hb
    · exact hg.term _ (blockAt_mem hk) m j hb ha
    · exact hne' (ha.trans hb.symm)

/-! #### The graph of the copies has girth at least 9 -/

private theorem girth_blocks : 9 ≤ (blockGraph (act g) (ptB g)).egirth :=
  blockGraph_egirth (act_inj hg) (act_lin hg)


/-! #### Colorings -/

-- A proper coloring of the copies separates the two ends of every source edge.
private theorem forward {es : List (ℕ × ℕ)} (c : Vx → Fin 3)
    (hc : ∀ x ∈ outE g es, c x.1 ≠ c x.2) {e : ℕ × ℕ} (he : e ∈ es) :
    c (.inl (.inl e.1)) ≠ c (.inl (.inl e.2)) := by
  let cq : ℕ → Fin 3 := fun q => c (.inl (pnt g e.1 e.2 q))
  have hw : Weak g.bl cq := by
    intro b hb
    obtain ⟨k, hk, rfl⟩ := mem_bl hb
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine no_two_coloring (cq (blockAt g k 0)) (fun j => c (.inr ((e.1, e.2, k), j)))
      (fun j h => ?_) (fun j => ?_)
    · apply hc _ (mem_outE.mpr ⟨e, he, k, hk, j, Or.inr rfl⟩)
      rw [← hall j] at h
      exact h.symm
    · exact hc _ (mem_outE.mpr ⟨e, he, k, hk, j, Or.inl rfl⟩)
  have := hg.forced cq hw
  simpa [cq, pnt_t0 g, pnt_t1 hg] using this


-- A proper coloring of the source graph extends to the copies.
private theorem backward {es : List (ℕ × ℕ)} (f : ℕ → Fin 3) (hf : ∀ e ∈ es, f e.1 ≠ f e.2) :
    ∃ c : Vx → Fin 3, ∀ x ∈ outE g es, c x.1 ≠ c x.2 := by
  classical
  obtain ⟨c0, hc0w, hc0t⟩ := hg.colorable
  let σ : ℕ → ℕ → Equiv.Perm (Fin 3) := fun u v =>
    if h : f u ≠ f v then Classical.choose (perm_exists _ _ _ _ hc0t h) else 1
  have hσ : ∀ u v, f u ≠ f v → σ u v (c0 g.t0) = f u ∧ σ u v (c0 g.t1) = f v := by
    intro u v h
    simp only [σ, h, ne_eq, not_false_eq_true, dite_true]
    exact Classical.choose_spec (perm_exists _ _ _ _ hc0t h)
  let cp : Pt → Fin 3
    | .inl u => f u
    | .inr (u, v, q) => σ u v (c0 q)
  let ext3 : (Fin 9 → Fin 3) → Fin 9 → Fin 3 := fun a =>
    if h : ¬ ∀ j, a j = a 0 then Classical.choose (extend a h) else fun _ => 0
  have hext : ∀ a, (¬ ∀ j, a j = a 0) → ∀ j, ext3 a j ≠ a j ∧ ext3 a j ≠ ext3 a (j + 1) := by
    intro a h
    simp only [ext3, h, not_false_eq_true, dite_true]
    exact Classical.choose_spec (extend a h)
  let c : Vx → Fin 3
    | .inl p => cp p
    | .inr ((u, v, k), j) => ext3 (fun j => cp (pnt g u v (blockAt g k j))) j
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx
  all_goals
    have key : ∀ q, cp (pnt g e.1 e.2 q) = σ e.1 e.2 (c0 q) := by
      intro q
      by_cases h0 : q = g.t0
      · rw [h0, pnt_t0 g]; exact (hσ _ _ (hf e he)).1.symm
      · by_cases h1 : q = g.t1
        · rw [h1, pnt_t1 hg]; exact (hσ _ _ (hf e he)).2.symm
        · simp [pnt, h0, h1, cp]
    have hne : ¬ ∀ j, cp (pnt g e.1 e.2 (blockAt g k j)) = cp (pnt g e.1 e.2 (blockAt g k 0)) := by
      intro hall
      obtain ⟨j', hj'⟩ := hc0w _ (blockAt_mem hk)
      apply hj'
      have := hall j'
      rw [key, key] at this
      exact (σ e.1 e.2).injective this
  · exact (hext _ hne j).2
  · exact fun h => (hext _ hne j).1 h.symm

end Good

/-! ### Numbering the vertices -/

-- A vertex is named by two binary fields and two unary fields, read as a binary number.

private def zeros (n : ℕ) : Bits := List.replicate n false

private def lab4 (a b c d : ℕ) : Bits :=
  delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (zeros c) ++ (zeros d ++ [true])))

private def fields : Vx → ℕ × ℕ × ℕ × ℕ
  | .inl (.inl u) => (u, 0, 0, 0)
  | .inl (.inr (u, v, q)) => (u, v, 1, q)
  | .inr ((u, v, k), j) => (u, v, k + 2, j.val)

private def label (x : Vx) : Bits :=
  lab4 (fields x).1 (fields x).2.1 (fields x).2.2.1 (fields x).2.2.2

private def code (x : Vx) : ℕ := TM2Recursive.bitsVal (label x)

private theorem encode_code (x : Vx) : bitEncode (code x) = label x :=
  EmitSS.encodeNat_bitsVal _ (by simp [label, lab4])

private theorem bitEncode_nat_inj {a b : ℕ} (h : bitEncode a = bitEncode b) : a = b :=
  Option.some.inj (by rw [← bitDecode_bitEncode a, h, bitDecode_bitEncode])

private theorem lab4_inj {a b c d a' b' c' d' : ℕ} (h : lab4 a b c d = lab4 a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have h1 := congrArg firstFrame h
  have h2 := congrArg (fun s => firstFrame (afterFrame s)) h
  have h3 := congrArg (fun s => (firstFrame (afterFrame (afterFrame s))).length) h
  have h4 := congrArg (fun s => (afterFrame (afterFrame (afterFrame s))).length) h
  simp only [lab4, firstFrame_delimit, afterFrame_delimit, zeros, List.length_replicate,
    List.length_append, List.length_cons, List.length_nil] at h1 h2 h3 h4
  exact ⟨bitEncode_nat_inj h1, bitEncode_nat_inj h2, h3, by omega⟩

private theorem fields_inj : Function.Injective fields := by
  rintro ((u | ⟨u, v, q⟩) | ⟨⟨u, v, k⟩, j⟩) ((u' | ⟨u', v', q'⟩) | ⟨⟨u', v', k'⟩, j'⟩) h <;>
    simp only [fields, Prod.mk.injEq] at h <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] <;> omega

private theorem code_inj : Function.Injective code := by
  intro x y h
  have e := congrArg bitEncode h
  rw [encode_code, encode_code] at e
  obtain ⟨h1, h2, h3, h4⟩ := lab4_inj e
  exact fields_inj (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))

private theorem code_lt (x : Vx) : code x < 2 ^ (label x).length := by
  rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, encode_code]

private theorem length_lab4 (a b c d : ℕ) :
    (lab4 a b c d).length =
      2 * (bitEncode a).length + 2 * (bitEncode b).length + 2 * c + d + 4 := by
  simp only [lab4, zeros, List.length_append, length_delimit, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

/-! ### The output instance -/

private def cst (g : Gadget) : ℕ := 2 * g.bl.length + g.nq + 20

private def outI (g : Gadget) (L : ℕ) (es : List (ℕ × ℕ)) : GraphColoringInstance :=
  (2 ^ (2 * L + cst g), (outE g es).map (Prod.map code code), 3)

section Good

variable {g : Gadget} (hg : g.Good)
include hg

private theorem label_le {es : List (ℕ × ℕ)} {L : ℕ}
    (hL : ∀ e ∈ es, (bitEncode e.1).length + (bitEncode e.2).length ≤ L) {x : Vx × Vx}
    (hx : x ∈ outE g es) : (label x.1).length ≤ 2 * L + cst g ∧
      (label x.2).length ≤ 2 * L + cst g := by
  have h0 : (bitEncode (0 : ℕ)).length = 0 := rfl
  obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx
  all_goals
    have hLe := hL e he
    have hj := j.isLt
    have hq := blockAt_lt hg hk j
  · simp only [label, fields, length_lab4, cst]
    omega
  · refine ⟨?_, ?_⟩
    · unfold pnt
      split_ifs <;> simp only [label, fields, length_lab4, cst, h0] <;> omega
    · simp only [label, fields, length_lab4, cst]
      omega

private theorem used_lt {es : List (ℕ × ℕ)} {x : Vx × Vx} (hx : x ∈ outE g es) {u v q : ℕ}
    (h : x.1 = .inl (.inr (u, v, q)) ∨ x.2 = .inl (.inr (u, v, q))) : q < g.nq := by
  obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx
  · simp at h
  · simp only [reduceCtorEq, or_false, Sum.inl.injEq] at h
    obtain ⟨-, -, rfl⟩ := pnt_eq_inr h
    exact blockAt_lt hg hk j

private theorem outI_spec {N K : ℕ} {es : List (ℕ × ℕ)}
    (hw : GraphColoring.WellFormed (N, es, K)) {L : ℕ}
    (hL : ∀ e ∈ es, (bitEncode e.1).length + (bitEncode e.2).length ≤ L) :
    WellFormed (outI g L es) ∧
      ((GraphColoring.Graph (outI g L es)).Colorable 3 ↔ (edgeGraph N es).Colorable 3) := by
  classical
  have hes : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hne : ∀ e ∈ es, e.1 ≠ e.2 := fun e he => (hes e he).2.2
  have hrange : ∀ y ∈ (outE g es).map (Prod.map code code),
      y.1 < 2 ^ (2 * L + cst g) ∧ y.2 < 2 ^ (2 * L + cst g) ∧ y.1 ≠ y.2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, h2⟩ := label_le hg hL hx
    refine ⟨(code_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) h1),
      (code_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) h2), fun h => ?_⟩
    have h' := code_inj h
    obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx
    · exact fin9_ne_succ j (congrArg Prod.snd (Sum.inr_injective h'))
    · exact Sum.inl_ne_inr h'
  have hnodup : ((outE g es).map (Prod.map code code)).Nodup :=
    (outE_nodup g hw.1).map (Prod.map_injective.mpr ⟨code_inj, code_inj⟩)
  have hrev : ∀ y ∈ (outE g es).map (Prod.map code code),
      (y.2, y.1) ∉ (outE g es).map (Prod.map code code) := by
    intro y hy hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨x', hx', e'⟩ := List.mem_map.mp hr
    have h1 : x'.1 = x.2 := code_inj (congrArg Prod.fst e')
    have h2 : x'.2 = x.1 := code_inj (congrArg Prod.snd e')
    obtain ⟨e, he, k, hk, j, rfl | rfl⟩ := mem_outE.mp hx <;>
      obtain ⟨f, hf, k', hk', j', rfl | rfl⟩ := mem_outE.mp hx'
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h1 h2
      exact fin9_succ_succ_ne j (by rw [← h1.2, h2.2])
    · simp at h1
    · simp at h2
    · simp at h1
  have hcopy : (GraphColoring.Graph (outI g L es)).IsContained (blockGraph (act g) (ptB g)) := by
    let Used : Vx → Prop := fun w => ∃ x ∈ outE g es, x.1 = w ∨ x.2 = w
    let ψ : Fin (outI g L es).1 → Vx := fun a =>
      if h : ∃ w, code w = a.val ∧ Used w then Classical.choose h
      else .inl (.inr (0, 0, g.nq + a.val))
    have hψ : ∀ w, Used w → ∀ a : Fin (outI g L es).1, code w = a.val → ψ a = w := by
      intro w hw' a ha
      have h : ∃ w, code w = a.val ∧ Used w := ⟨w, ha, hw'⟩
      simp only [ψ, h, dite_true]
      exact code_inj ((Classical.choose_spec h).1.trans ha.symm)
    refine ⟨⟨⟨ψ, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩⟩
    · change a ≠ b ∧ ((a.val, b.val) ∈ (outE g es).map (Prod.map code code) ∨
        (b.val, a.val) ∈ (outE g es).map (Prod.map code code)) at hab
      rcases hab.2 with h | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        simp only [Prod.map, Prod.mk.injEq] at e
        rw [hψ x.1 ⟨x, hx, Or.inl rfl⟩ a e.1, hψ x.2 ⟨x, hx, Or.inr rfl⟩ b e.2]
        exact outE_adj hne hx
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        simp only [Prod.map, Prod.mk.injEq] at e
        rw [hψ x.1 ⟨x, hx, Or.inl rfl⟩ b e.1, hψ x.2 ⟨x, hx, Or.inr rfl⟩ a e.2]
        exact (outE_adj hne hx).symm
    · change ψ a = ψ b at hab
      by_cases ha : ∃ w, code w = a.val ∧ Used w <;>
        by_cases hb : ∃ w, code w = b.val ∧ Used w
      · simp only [ψ, ha, hb, dite_true] at hab
        exact Fin.ext ((Classical.choose_spec ha).1.symm.trans
          ((congrArg code hab).trans (Classical.choose_spec hb).1))
      · simp only [ψ, ha, hb, dite_true, dite_false] at hab
        obtain ⟨x, hx, hx'⟩ := (Classical.choose_spec ha).2
        rw [hab] at hx'
        have := used_lt hg hx hx'
        omega
      · simp only [ψ, ha, hb, dite_true, dite_false] at hab
        obtain ⟨x, hx, hx'⟩ := (Classical.choose_spec hb).2
        rw [← hab] at hx'
        have := used_lt hg hx hx'
        omega
      · simp only [ψ, ha, hb, dite_false, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hab
        exact Fin.ext (by omega)
  refine ⟨⟨⟨hnodup, fun y hy => ⟨(hrange y hy).1, (hrange y hy).2.1, (hrange y hy).2.2,
    hrev y hy⟩⟩, rfl, (girth_blocks hg).trans (SimpleGraph.IsContained.egirth_le hcopy)⟩, ?_⟩
  change (edgeGraph (2 ^ (2 * L + cst g)) ((outE g es).map (Prod.map code code))).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper hrange, colorable_iff_exists_colProper hes]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun u => c (code (.inl (.inl u))), fun e he =>
      forward hg (c ∘ code) (fun x hx => hc _ (List.mem_map_of_mem hx)) he⟩
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := backward hg f hf
    refine ⟨Function.extend code c (fun _ => 0), fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    change Function.extend code c (fun _ => 0) (code x.1) ≠
      Function.extend code c (fun _ => 0) (code x.2)
    rw [code_inj.extend_apply, code_inj.extend_apply]
    exact hc x hx

end Good

/-! ### The transducer -/

-- The transducer reads the canonical encoding of a graph, writes the gadget copy of the `i`-th
-- edge for every `i` below the input length, and bounds the vertex names by the input length.

private def labBits (p : Bits) : Tpl → Bits
  | .inl (.inl false) => delimit (firstFrame p) ++
      (delimit (bitEncode (0 : ℕ)) ++ (delimit (zeros 0) ++ (zeros 0 ++ [true])))
  | .inl (.inl true) => delimit (afterFrame p) ++
      (delimit (bitEncode (0 : ℕ)) ++ (delimit (zeros 0) ++ (zeros 0 ++ [true])))
  | .inl (.inr q) => delimit (firstFrame p) ++
      (delimit (afterFrame p) ++ (delimit (zeros 1) ++ (zeros q ++ [true])))
  | .inr (k, j) => delimit (firstFrame p) ++
      (delimit (afterFrame p) ++ (delimit (zeros (k + 2)) ++ (zeros j.val ++ [true])))

private theorem labBits_encode (u v : ℕ) (τ : Tpl) :
    labBits (bitEncode (u, v)) τ = label (inst u v τ) := by
  have h : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  rcases τ with ((_ | _) | q) | ⟨k, j⟩ <;> simp [labBits, label, inst, fields, lab4, h]

private def copyBits (g : Gadget) (p : Bits) : Bits :=
  (idx g).flatMap fun r => delimit (delimit (labBits p (tplOf g r).1) ++ labBits p (tplOf g r).2)

private def body (g : Gadget) (x : Bits) (i : ℕ) : Bits :=
  if frameLt (bitEncode i) (firstFrame (afterFrame x)) then
    copyBits g (frameAt (bitEncode i) (firstFrame (afterFrame x)))
  else []

private def convT (g : Gadget) (x : Bits) : Bits :=
  delimit (bitEncode (2 ^ (2 * x.length + cst g) : ℕ)) ++
    (delimit ((List.range x.length).flatMap (body g x)) ++ bitEncode (3 : ℕ))

private theorem polyLab {p : Bits → Bits} (hp : IsPolyTime p) (τ : Tpl) :
    IsPolyTime fun s => labBits (p s) τ := by
  rcases τ with ((_ | _) | q) | ⟨k, j⟩
  · exact polyPack (hp.comp polyFirstFrame) (polyConst _)
  · exact polyPack (hp.comp polyAfterFrame) (polyConst _)
  · exact polyPack (hp.comp polyFirstFrame) (polyPack (hp.comp polyAfterFrame) (polyConst _))
  · exact polyPack (hp.comp polyFirstFrame) (polyPack (hp.comp polyAfterFrame) (polyConst _))

private theorem polyCopy (g : Gadget) {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun s => copyBits g (p s) := by
  unfold copyBits
  generalize idx g = l
  induction l with
  | nil => exact polyConst []
  | cons r l ih =>
    simp only [List.flatMap_cons]
    exact polyAppend ((polyPack (polyLab hp _) (polyLab hp _)).comp polyDelimit) ih

private theorem polyConvT (g : Gadget) : IsPolyTime (convT g) := by
  have hn : IsPolyTime fun x : Bits => bitEncode (2 ^ (2 * x.length + cst g) : ℕ) := by
    simp only [BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
    have h := polySize (Polynomial.C 2 * Polynomial.X + Polynomial.C (cst g))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at h
    exact polyAppend h (polyConst [true])
  have hidx : IsPolyTime fun s : Bits => bitEncode (firstFrame s).length :=
    PolyCount.binary (PolyCount.length polyFirstFrame)
  have hE : IsPolyTime fun s : Bits => firstFrame (afterFrame (afterFrame s)) :=
    (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hb : IsPolyTime fun s => body g (afterFrame s) (firstFrame s).length :=
    polyIte (polyFrameLt hidx hE) (polyCopy g (polyFrameAt hidx hE)) (polyConst [])
  have hr := Cslib.Complexity.PolynomialEncoding.FrameLoop.polyFlatMapRange
    (n := fun x : Bits => x.length) (f := body g)
    (by simpa [Function.comp_def] using polySize Polynomial.X) hb
  exact polyPack hn (polyPack hr (polyConst _))

private theorem length_le_flatMap {α β : Type*} (f : α → List β) {l : List α} {a : α}
    (h : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

private theorem length_le_encode (N K : ℕ) (es : List (ℕ × ℕ)) :
    es.length ≤ (bitEncode ((N, es, K) : GraphColoringInstance)).length ∧
      ∀ e ∈ es, (bitEncode e.1).length + (bitEncode e.2).length ≤
        (bitEncode ((N, es, K) : GraphColoringInstance)).length := by
  have hx : bitEncode ((N, es, K) : GraphColoringInstance) =
      delimit (bitEncode N) ++ (delimit (bitEncode es) ++ bitEncode K) := rfl
  have hE := Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap es
  have hlen : (bitEncode es).length ≤ (bitEncode ((N, es, K) : GraphColoringInstance)).length := by
    rw [hx]
    simp only [List.length_append, length_delimit]
    omega
  refine ⟨le_trans ?_ hlen, fun e he => le_trans ?_ hlen⟩
  · rw [hE]
    clear hE hlen hx
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, length_delimit, List.length_cons]
      omega
  · rw [hE]
    refine le_trans ?_ (length_le_flatMap (fun e => delimit (bitEncode e)) he)
    have : bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := rfl
    simp only [this, length_delimit, List.length_append]
    omega

private theorem range_flatMap {α : Type*} (F : α → Bits) :
    ∀ (l : List α) (L : ℕ), l.length ≤ L →
      (List.range L).flatMap (fun i => (l[i]?).elim [] F) = l.flatMap F
  | [], L, _ => by simp
  | a :: t, L, hL => by
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by simp at hL; omega⟩
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ]
    rw [range_flatMap F t n (by simp at hL; omega)]

private theorem frameAt_encode' (es : List (ℕ × ℕ)) (i : ℕ) :
    frameAt (bitEncode i) (bitEncode es) = (es[i]?).elim [] bitEncode := by
  have h : bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl
  rw [h, frameAt, undelimitBlocks_flatten_delimit]
  simp only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat]
  by_cases hi : i < es.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem?_eq_getElem hi, Option.elim_some]
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getElem?_eq_none (by omega),
      Option.elim_none]

private theorem convT_spec (g : Gadget) (N K : ℕ) (es : List (ℕ × ℕ)) :
    convT g (bitEncode ((N, es, K) : GraphColoringInstance)) =
      bitEncode (outI g (bitEncode ((N, es, K) : GraphColoringInstance)).length es) := by
  set x := bitEncode ((N, es, K) : GraphColoringInstance) with hxdef
  have hx : x = delimit (bitEncode N) ++ (delimit (bitEncode es) ++ bitEncode K) := rfl
  have hE : firstFrame (afterFrame x) = bitEncode es := by
    rw [hx, afterFrame_delimit, firstFrame_delimit]
  have hlen := (length_le_encode N K es).1
  rw [← hxdef] at hlen
  unfold convT outI
  rw [show bitEncode ((2 ^ (2 * x.length + cst g), (outE g es).map (Prod.map code code), 3) :
      GraphColoringInstance) = delimit (bitEncode (2 ^ (2 * x.length + cst g) : ℕ)) ++
      (delimit (bitEncode ((outE g es).map (Prod.map code code))) ++ bitEncode (3 : ℕ)) from rfl]
  congr 3
  have hbody : ∀ i, body g x i = (es[i]?).elim [] (fun e => copyBits g (bitEncode e)) := by
    intro i
    have hdec : bitDecode (α := List (ℕ × ℕ)) (bitEncode es) = some es := bitDecode_bitEncode es
    unfold body
    rw [hE, frameLt_decode hdec, frameAt_encode']
    simp only [BinaryNatEncoding.bitEncode_nat, Computability.decode_encodeNat,
      decide_eq_true_eq]
    by_cases hi : i < es.length
    · simp only [hi, ↓reduceIte, List.getElem?_eq_getElem hi, Option.elim_some]
    · simp only [hi, ↓reduceIte, List.getElem?_eq_none (by omega : es.length ≤ i),
        Option.elim_none]
  rw [List.flatMap_congr (fun i _ => hbody i), range_flatMap _ es x.length hlen,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  simp only [outE, List.flatMap_map, SProd.sprod, List.product, List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  obtain ⟨u, v⟩ := e
  simp only [copyBits, labBits_encode]
  refine List.flatMap_congr fun r _ => ?_
  change delimit (delimit (label _) ++ label _) = delimit (delimit (bitEncode (code _)) ++
    bitEncode (code _))
  rw [encode_code, encode_code]


/-- **SAT reduces to 3-COLORABILITY OF GRAPHS OF GIRTH AT LEAST 9.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Kamiński and Lozin (2007),
Theorem 2.3; Emden-Weinert, Hougardy and Kreuter (1998). -/
public theorem satDec_polyManyOneRed_threeColorabilityGirthNine :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityGirthNineDec := by
  classical
  have key : ∀ (N K : ℕ) (E : List (ℕ × ℕ)), GraphColoring.WellFormed (N, E, K) →
      threeColorabilityGirthNineDec (convT gadget (bitEncode ((N, E, K) : GraphColoringInstance))) =
        decide ((edgeGraph N E).Colorable 3) := by
    intro N K E hw
    rw [convT_spec]
    obtain ⟨hwf, hcol⟩ := outI_spec gadget_good hw (length_le_encode N K E).2
    simp only [threeColorabilityGirthNineDec, bitDecode_bitEncode]
    rw [decide_eq_decide]
    exact ⟨fun h => hcol.mp h.2, fun h => ⟨hwf, hcol.mpr h⟩⟩
  refine ⟨convT gadget ∘ GraphColoring.Transducer.convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp GraphColoring.Transducer.isPolyTime_convF).comp
      (polyConvT gadget), fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := GraphColoring.Hardness.wellFormed_target hb'
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he,
    GraphColoring.Hardness.convF_encodeE]
  unfold GraphColoring.Hardness.target at hw ⊢
  rw [key _ _ _ hw]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, decide_eq_true_eq]
  change _ ↔ (GraphColoring.Graph (GraphColoring.Hardness.target n es)).Colorable 3
  rw [GraphColoring.Hardness.colorable_target_iff hb]
  exact ⟨fun h => h.2, fun h => ⟨hb', h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityGirthNine
