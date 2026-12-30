/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricDimensionSplitGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.Internal.GraphFrames
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Tactic.Linarith

/-!
# METRIC DIMENSION for split graphs belongs to NP

This module proves `metricDimensionSplitGraphs_mem_NP`. Every connected split graph has diameter at
most `3`: any vertex outside the clique has a neighbor in the clique (for `n = 1` the whole vertex
set is a clique), so any two vertices are joined by a walk of length at most `3`. Distances in a
connected split graph therefore take values in `{0, 1, 2, 3}`, determined by equality, adjacency,
and existence of a common neighbor. Connectedness also bounds the vertex count by `|E| + 1`, so
enumerating the vertices takes polynomial space in the input length even though `n` is encoded in
binary.

For an instance `(n, E, K)`, the certificate supplies:

* a sparse GRAPH COLORING witness for `(n, E, n)` to check that `E` is a well-formed simple edge
  list on `Fin n` (`GraphColoring.Verification.gcCheck`);
* the positive vertex list `[1, ..., n - 1]`, checked with prepended `0` and appended `n` to be
  strictly increasing of length `n`, enumerating `Fin n`;
* a list of clique vertices `C` witnessing that the graph is a connected split graph (clique on
  `C`, independent set on `Cᶜ`, and a neighbor for every vertex outside `C`);
* a list of resolving vertices `S` of length at most `K` with all entries below `n`, checked on all
  pairs of distinct vertices using the `{0, 1, 2, 3}` distance characterization.

Source: derived here. For the problem statement: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT61]
METRIC DIMENSION (not read; unverified); L. Epstein, A. Levin and G. J. Woeginger, "The (weighted)
metric dimension of graphs: hard and easy cases", Algorithmica 72 (2015), 1130-1171,
doi:10.1007/s00453-014-9896-2 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp (edgeGraph)
open GraphColoring.Verification (gcCheck graphColoringDec_iff eval_witnessBound)
open MetaMathlibExt.Complexity.NPComplete.Internal.GraphFrames
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Connected split graphs have diameter at most 3 -/

private theorem connected_split_edist_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : G.IsClique (C : Set (Fin n)))
    (hI : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)))
    (hconn : ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v) (u v : Fin n) :
    G.edist u v ≤ 3 := by
  have clique_le_one : ∀ a ∈ C, ∀ b ∈ C, G.edist a b ≤ 1 := by
    intro a ha b hb
    rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
    by_cases hab : a = b
    · exact Or.inr hab
    · exact Or.inl (hC ha hb hab)
  have nbr_in_C : ∀ x : Fin n, x ∉ C → ∃ c ∈ C, G.Adj x c := by
    intro x hx
    obtain ⟨c, hxc⟩ := hconn x hx
    by_cases hc : c ∈ C
    · exact ⟨c, hc, hxc⟩
    · exfalso
      have hx' : x ∈ ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by simp [hx]
      have hc' : c ∈ ((Cᶜ : Finset (Fin n)) : Set (Fin n)) := by simp [hc]
      exact hI hx' hc' hxc.ne hxc
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · exact (clique_le_one u hu v hv).trans (by decide)
  · obtain ⟨c, hc, hvc⟩ := nbr_in_C v hv
    calc G.edist u v ≤ G.edist u c + G.edist c v := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (clique_le_one u hu c hc)
        (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hvc.symm))
      _ ≤ 3 := by decide
  · obtain ⟨c, hc, huc⟩ := nbr_in_C u hu
    calc G.edist u v ≤ G.edist u c + G.edist c v := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huc))
        (clique_le_one c hc v hv)
      _ ≤ 3 := by decide
  · obtain ⟨c₁, hc₁, huc₁⟩ := nbr_in_C u hu
    obtain ⟨c₂, hc₂, hvc₂⟩ := nbr_in_C v hv
    calc G.edist u v ≤ G.edist u c₁ + G.edist c₁ v := SimpleGraph.edist_triangle
      _ ≤ G.edist u c₁ + (G.edist c₁ c₂ + G.edist c₂ v) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (1 + 1) := add_le_add (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huc₁))
        (add_le_add (clique_le_one c₁ hc₁ c₂ hc₂)
          (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hvc₂.symm)))
      _ = 3 := by decide

private theorem connected_of_split {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : G.IsClique (C : Set (Fin n)))
    (hI : G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)))
    (hconn : ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v) : G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v => SimpleGraph.reachable_of_edist_ne_top ?_⟩
  exact ne_of_lt (lt_of_le_of_lt (connected_split_edist_le_three hC hI hconn u v) (by decide))

private theorem dist_eq_iff_of_edist_le_three {n : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (hd : ∀ x y : Fin n, G.edist x y ≤ 3) (u w v : Fin n) :
    G.dist u w = G.dist w v ↔
      ((u = w ↔ w = v) ∧ (G.Adj u w ↔ G.Adj w v) ∧
        ((u ≠ w ∧ ¬ G.Adj u w ∧ ∃ z, G.Adj u z ∧ G.Adj z w) ↔
          (w ≠ v ∧ ¬ G.Adj w v ∧ ∃ z, G.Adj w z ∧ G.Adj z v))) := by
  have char (x y : Fin n) :
      G.dist x y ≤ 3 ∧ (G.dist x y = 0 ↔ x = y) ∧ (G.dist x y = 1 ↔ G.Adj x y) ∧
        (G.dist x y = 2 ↔ x ≠ y ∧ ¬ G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj z y) := by
    have hc : (G.dist x y : ℕ∞) = G.edist x y := (hconn x y).coe_dist_eq_edist
    refine ⟨?_, ?_, SimpleGraph.dist_eq_one_iff_adj, ?_⟩
    · exact_mod_cast hc.le.trans (hd x y)
    · rw [← Nat.cast_inj (R := ℕ∞), hc, Nat.cast_zero, SimpleGraph.edist_eq_zero_iff]
    · rw [← Nat.cast_inj (R := ℕ∞), hc, show ((2 : ℕ) : ℕ∞) = 2 from rfl,
        SimpleGraph.edist_eq_two_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨z, hz⟩
        rw [SimpleGraph.mem_commonNeighbors] at hz
        exact ⟨z, hz.1, hz.2.symm⟩
      · rintro ⟨z, hxz, hzy⟩
        exact ⟨z, by rw [SimpleGraph.mem_commonNeighbors]; exact ⟨hxz, hzy.symm⟩⟩
  obtain ⟨hle₁, h0₁, h1₁, h2₁⟩ := char u w
  obtain ⟨hle₂, h0₂, h1₂, h2₂⟩ := char w v
  rw [← h2₁, ← h2₂, ← h0₁, ← h0₂, ← h1₁, ← h1₂]
  omega

private theorem split_connected_witness {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (hsplit : DominatingSetSplitGraphs.IsSplitGraph G) :
    ∃ C : Finset (Fin n), G.IsClique (C : Set (Fin n)) ∧
      G.IsIndepSet ((Cᶜ : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ u : Fin n, u ∉ C → ∃ v : Fin n, G.Adj u v := by
  by_cases hn : n = 1
  · subst hn
    refine ⟨Finset.univ, ?_, ?_, fun u hu => (hu (Finset.mem_univ u)).elim⟩
    · intro x _ y _ hxy
      exact (hxy (Subsingleton.elim x y)).elim
    · intro x hx
      exact ((Finset.mem_compl.mp (Finset.mem_coe.mp hx)) (Finset.mem_univ x)).elim
  · obtain ⟨C, hC, hI⟩ := hsplit
    refine ⟨C, hC, hI, fun u _ => ?_⟩
    have hpos : 0 < n := Fin.pos u
    have h2 : 2 ≤ n := by omega
    let other : Fin n := if u.val = 0 then ⟨1, by omega⟩ else ⟨0, hpos⟩
    have hne : u ≠ other := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [other] at hv
      split_ifs at hv with h0
      · simp only at hv; omega
      · simp only at hv; omega
    exact (hconn u other).nonempty_neighborSet_left hne

/-! ### Raw bit-string checks on the supplied vertex list -/

private def inList (L x : List Bool) : Bool :=
  anyF (fun a b => decide (decodeNat a = decodeNat b)) x L

private theorem inList_congr (L : List Bool) {x y : List Bool} (h : decodeNat x = decodeNat y) :
    inList L x = inList L y := by
  simp only [inList, anyF, h]

private theorem inList_decode {L x : List Bool} {ls : List ℕ}
    (hL : bitDecode (α := List ℕ) L = some ls) :
    inList L x = true ↔ decodeNat x ∈ ls := by
  rw [inList, anyF_decode (Q := fun b => decide (decodeNat x = b)) hL (fun b a hb => by
    simp only [Option.some.inj hb]), List.any_eq_true]
  simp

private def splitPair (c v : List Bool) : Bool :=
  let E := firstFrame c
  let C := firstFrame (afterFrame c)
  let u := afterFrame (afterFrame c)
  let cu := inList C u
  let cv := inList C v
  (!(cu && cv && !decide (decodeNat u = decodeNat v)) || hasAdj E u v) &&
    (!(!cu && !cv) || !hasAdj E u v)

private def splitRow (gC u : List Bool) : Bool :=
  let g := firstFrame gC
  let E := firstFrame g
  let V := afterFrame g
  let C := afterFrame gC
  (inList C u || anyF (fun c w => hasAdj (firstFrame c) (afterFrame c) w) (delimit E ++ u) V) &&
    allF splitPair (delimit E ++ (delimit C ++ u)) V

private def splitCheck (g C : List Bool) : Bool :=
  allF splitRow (delimit g ++ C) (afterFrame g)

private theorem splitCheck_iff {E V C : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    {n : ℕ} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n) :
    splitCheck (delimit E ++ V) C = true ↔
      (edgeGraph n es).IsClique
          ((Finset.univ.filter fun u : Fin n =>
            inList C (encodeNat u.val) = true : Finset (Fin n)) : Set (Fin n)) ∧
        (edgeGraph n es).IsIndepSet
          (((Finset.univ.filter fun u : Fin n =>
            inList C (encodeNat u.val) = true : Finset (Fin n))ᶜ : Finset (Fin n)) : Set (Fin n)) ∧
        ∀ u : Fin n,
          u ∉ (Finset.univ.filter fun u : Fin n => inList C (encodeNat u.val) = true) →
          ∃ v : Fin n, (edgeGraph n es).Adj u v := by
  let G := edgeGraph n es
  let Cset : Finset (Fin n) := Finset.univ.filter fun u => inList C (encodeNat u.val) = true
  change splitCheck (delimit E ++ V) C = true ↔
    G.IsClique (Cset : Set (Fin n)) ∧ G.IsIndepSet ((Csetᶜ : Finset (Fin n)) : Set (Fin n)) ∧
      ∀ u : Fin n, u ∉ Cset → ∃ v : Fin n, G.Adj u v
  have hmem (x : List Bool) (u : Fin n) (hx : decodeNat x = u.val) :
      inList C x = true ↔ u ∈ Cset := by
    simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inList_congr C (hx.trans (decode_encodeNat u.val).symm)]
  simp only [splitCheck, splitRow, splitPair, allF, anyF, firstFrame_delimit, afterFrame_delimit,
    hV, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro u hu v hv huv
      obtain ⟨x, hx, hxu⟩ := List.mem_map.mp ((hvs u.val).mpr u.isLt)
      obtain ⟨y, hy, hyv⟩ := List.mem_map.mp ((hvs v.val).mpr v.isLt)
      have hpair := ((h x hx).2 y hy).1
      have hcx : inList C x = true := (hmem x u hxu).mpr hu
      have hcy : inList C y = true := (hmem y v hyv).mpr hv
      have hne : decodeNat x ≠ decodeNat y := by rw [hxu, hyv]; exact fun e => huv (Fin.ext e)
      rcases hpair with ((hc | hc) | heq) | hadj
      · exact absurd hcx (by simp [hc])
      · exact absurd hcy (by simp [hc])
      · exact absurd heq hne
      · exact (hasAdj_iff hE hxu hyv).mp hadj
    · intro u hu v hv _ hadj
      obtain ⟨x, hx, hxu⟩ := List.mem_map.mp ((hvs u.val).mpr u.isLt)
      obtain ⟨y, hy, hyv⟩ := List.mem_map.mp ((hvs v.val).mpr v.isLt)
      have hpair := ((h x hx).2 y hy).2
      have hcx : inList C x = false :=
        Bool.eq_false_iff.mpr (mt (hmem x u hxu).mp (by simpa using hu))
      have hcy : inList C y = false :=
        Bool.eq_false_iff.mpr (mt (hmem y v hyv).mp (by simpa using hv))
      have ha : hasAdj E x y = true := (hasAdj_iff hE hxu hyv).mpr hadj
      rcases hpair with (hc | hc) | hna
      · exact absurd hcx (by simp [hc])
      · exact absurd hcy (by simp [hc])
      · exact absurd ha (by simp [hna])
    · intro u hu
      obtain ⟨x, hx, hxu⟩ := List.mem_map.mp ((hvs u.val).mpr u.isLt)
      rcases (h x hx).1 with hc | ⟨y, hy, hadj⟩
      · exact (hu ((hmem x u hxu).mp hc)).elim
      · let v : Fin n := ⟨decodeNat y, (hvs _).mp (List.mem_map_of_mem hy)⟩
        exact ⟨v, (hasAdj_iff (u := u) (v := v) hE hxu rfl).mp hadj⟩
  · rintro ⟨hC, hI, hconn⟩ x hx
    let u : Fin n := ⟨decodeNat x, (hvs _).mp (List.mem_map_of_mem hx)⟩
    constructor
    · by_cases hu : u ∈ Cset
      · exact Or.inl ((hmem x u rfl).mpr hu)
      · obtain ⟨v, huv⟩ := hconn u hu
        obtain ⟨y, hy, hyv⟩ := List.mem_map.mp ((hvs v.val).mpr v.isLt)
        exact Or.inr ⟨y, hy, (hasAdj_iff (u := u) (v := v) hE rfl hyv).mpr huv⟩
    · intro y hy
      let v : Fin n := ⟨decodeNat y, (hvs _).mp (List.mem_map_of_mem hy)⟩
      constructor
      · by_cases hcx : inList C x = true
        · by_cases hcy : inList C y = true
          · by_cases huv : u = v
            · exact Or.inl (Or.inr (congrArg Fin.val huv))
            · exact Or.inr ((hasAdj_iff (u := u) (v := v) hE rfl rfl).mpr
                (hC ((hmem x u rfl).mp hcx) ((hmem y v rfl).mp hcy) huv))
          · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr hcy)))
        · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hcx)))
      · by_cases hcx : inList C x = true
        · exact Or.inl (Or.inl hcx)
        · by_cases hcy : inList C y = true
          · exact Or.inl (Or.inr hcy)
          · right
            refine Bool.eq_false_iff.mpr fun ha => ?_
            have hadj := (hasAdj_iff (u := u) (v := v) hE rfl rfl).mp ha
            have hu' : u ∈ ((Csetᶜ : Finset (Fin n)) : Set (Fin n)) := by
              simp [← hmem x u rfl, hcx]
            have hv' : v ∈ ((Csetᶜ : Finset (Fin n)) : Set (Fin n)) := by
              simp [← hmem y v rfl, hcy]
            exact hI hu' hv' hadj.ne hadj

private def hasCommon (g x y : List Bool) : Bool :=
  anyF (fun c z => hasAdj (firstFrame (firstFrame c)) (firstFrame (afterFrame c)) z &&
      hasAdj (firstFrame (firstFrame c)) z (afterFrame (afterFrame c)))
    (delimit g ++ (delimit x ++ y)) (afterFrame g)

private theorem hasCommon_iff {E V x y : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    {n : ℕ} {u v : Fin n} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n) (hx : decodeNat x = u.val)
    (hy : decodeNat y = v.val) :
    hasCommon (delimit E ++ V) x y = true ↔
      ∃ z : Fin n, (edgeGraph n es).Adj u z ∧ (edgeGraph n es).Adj z v := by
  simp only [hasCommon, anyF, firstFrame_delimit, afterFrame_delimit, hV, List.any_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    let w : Fin n := ⟨decodeNat z, (hvs _).mp (List.mem_map_of_mem hz)⟩
    exact ⟨w, (hasAdj_iff (u := u) (v := w) hE hx rfl).mp h1,
      (hasAdj_iff (u := w) (v := v) hE rfl hy).mp h2⟩
  · rintro ⟨w, h1, h2⟩
    obtain ⟨z, hz, hzw⟩ := List.mem_map.mp ((hvs w.val).mpr w.isLt)
    exact ⟨z, hz, (hasAdj_iff hE hx hzw).mpr h1, (hasAdj_iff hE hzw hy).mpr h2⟩

private def isDist2 (g x y : List Bool) : Bool :=
  !decide (decodeNat x = decodeNat y) && !hasAdj (firstFrame g) x y && hasCommon g x y

private def sameDist (g u v w : List Bool) : Bool :=
  (decide (decodeNat u = decodeNat w) == decide (decodeNat w = decodeNat v)) &&
    (hasAdj (firstFrame g) u w == hasAdj (firstFrame g) w v) &&
    (isDist2 g u w == isDist2 g w v)

private theorem sameDist_iff {E V u v w : List Bool} {es : List (ℕ × ℕ)} {vs : List (List Bool)}
    {n : ℕ} {a b c : Fin n} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n)
    (hconn : (edgeGraph n es).Connected) (hd : ∀ x y : Fin n, (edgeGraph n es).edist x y ≤ 3)
    (hu : decodeNat u = a.val) (hv : decodeNat v = b.val) (hw : decodeNat w = c.val) :
    sameDist (delimit E ++ V) u v w = true ↔
      (edgeGraph n es).dist a c = (edgeGraph n es).dist c b := by
  have heq₁ : decide (decodeNat u = decodeNat w) = true ↔ a = c := by
    rw [decide_eq_true_eq, hu, hw, Fin.ext_iff]
  have heq₂ : decide (decodeNat w = decodeNat v) = true ↔ c = b := by
    rw [decide_eq_true_eq, hw, hv, Fin.ext_iff]
  have hadj₁ : hasAdj E u w = true ↔ (edgeGraph n es).Adj a c := hasAdj_iff hE hu hw
  have hadj₂ : hasAdj E w v = true ↔ (edgeGraph n es).Adj c b := hasAdj_iff hE hw hv
  have hd2₁ : isDist2 (delimit E ++ V) u w = true ↔
      a ≠ c ∧ ¬ (edgeGraph n es).Adj a c ∧
        ∃ z : Fin n, (edgeGraph n es).Adj a z ∧ (edgeGraph n es).Adj z c := by
    simp only [isDist2, firstFrame_delimit, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, heq₁, hadj₁, hasCommon_iff hE hV hvs hu hw, and_assoc]
  have hd2₂ : isDist2 (delimit E ++ V) w v = true ↔
      c ≠ b ∧ ¬ (edgeGraph n es).Adj c b ∧
        ∃ z : Fin n, (edgeGraph n es).Adj c z ∧ (edgeGraph n es).Adj z b := by
    simp only [isDist2, firstFrame_delimit, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, heq₂, hadj₂, hasCommon_iff hE hV hvs hw hv, and_assoc]
  rw [dist_eq_iff_of_edist_le_three hconn hd a c b]
  simp only [sameDist, firstFrame_delimit, Bool.and_eq_true, beq_iff_eq]
  rw [and_assoc]
  refine and_congr (by rw [Bool.eq_iff_iff, heq₁, heq₂])
    (and_congr (by rw [Bool.eq_iff_iff, hadj₁, hadj₂])
      (by rw [Bool.eq_iff_iff, hd2₁, hd2₂]))

private def resolvesPair (g S u v : List Bool) : Bool :=
  decide (decodeNat u = decodeNat v) ||
    anyF (fun c w => !sameDist (firstFrame c) (firstFrame (afterFrame c))
      (afterFrame (afterFrame c)) w) (delimit g ++ (delimit u ++ v)) S

private def resolvesRow (gS u : List Bool) : Bool :=
  allF (fun c v => resolvesPair (firstFrame (firstFrame c)) (afterFrame (firstFrame c))
    (afterFrame c) v) (delimit gS ++ u) (afterFrame (firstFrame gS))

private def resolvesAll (g S : List Bool) : Bool :=
  allF resolvesRow (delimit g ++ S) (afterFrame g)

private theorem resolvesAll_iff {E V S : List Bool} {es : List (ℕ × ℕ)} {vs ss : List (List Bool)}
    {n : ℕ} (hE : bitDecode E = some es) (hV : undelimitBlocks V = some vs)
    (hS : undelimitBlocks S = some ss) (hvs : ∀ i, i ∈ vs.map decodeNat ↔ i < n)
    (hss : ∀ b ∈ ss, decodeNat b < n)
    (hconn : (edgeGraph n es).Connected) (hd : ∀ x y : Fin n, (edgeGraph n es).edist x y ≤ 3) :
    resolvesAll (delimit E ++ V) S = true ↔
      ∀ u v : Fin n, u ≠ v → ∃ w ∈ ss.map decodeNat, ∃ hw : w < n,
        (edgeGraph n es).dist u ⟨w, hw⟩ ≠ (edgeGraph n es).dist ⟨w, hw⟩ v := by
  simp only [resolvesAll, resolvesRow, resolvesPair, allF, anyF, firstFrame_delimit,
    afterFrame_delimit, hV, hS, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro h u v huv
    obtain ⟨x, hx, hxu⟩ := List.mem_map.mp ((hvs u.val).mpr u.isLt)
    obtain ⟨y, hy, hyv⟩ := List.mem_map.mp ((hvs v.val).mpr v.isLt)
    rcases h x hx y hy with heq | ⟨b, hb, hneq⟩
    · exact (huv (Fin.ext (hxu.symm.trans (heq.trans hyv)))).elim
    · have hbn : decodeNat b < n := hss b hb
      refine ⟨decodeNat b, List.mem_map_of_mem hb, hbn, ?_⟩
      intro hdist
      exact hneq ((sameDist_iff (a := u) (b := v) (c := ⟨decodeNat b, hbn⟩)
        hE hV hvs hconn hd hxu hyv rfl).mpr hdist)
  · intro h x hx y hy
    let u : Fin n := ⟨decodeNat x, (hvs _).mp (List.mem_map_of_mem hx)⟩
    let v : Fin n := ⟨decodeNat y, (hvs _).mp (List.mem_map_of_mem hy)⟩
    by_cases huv : u = v
    · exact Or.inl (congrArg Fin.val huv)
    · right
      obtain ⟨w, hwmem, hwn, hdist⟩ := h u v huv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hwmem
      refine ⟨b, hb, ?_⟩
      intro hsame
      exact hdist ((sameDist_iff (a := u) (b := v) (c := ⟨decodeNat b, hwn⟩)
        hE hV hvs hconn hd rfl rfl rfl).mp hsame)

/-! ### Polynomial running time -/

private theorem polyInList {L x : List Bool → List Bool} (hL : IsPolyTime L) (hx : IsPolyTime x) :
    IsPolyTime fun s => inList (L s) (x s) :=
  polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) hx hL

private theorem polySplitCheck {g C : List Bool → List Bool} (hg : IsPolyTime g)
    (hC : IsPolyTime C) : IsPolyTime fun s => splitCheck (g s) (C s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hPair : IsPolyTime fun s => splitPair (firstFrame s) (afterFrame s) := by
    have hE := f.comp f
    have hC' := (f.comp a).comp f
    have hu := (f.comp a).comp a
    have hv := a
    have hcu := polyInList hC' hu
    have hcv := polyInList hC' hv
    have hadj := polyHasAdj hE hu hv
    exact combine Bool.and
      (combine Bool.or
        (polyNotB (combine Bool.and (combine Bool.and hcu hcv) (polyNotB (polyNatEq hu hv))))
        hadj)
      (combine Bool.or (polyNotB (combine Bool.and (polyNotB hcu) (polyNotB hcv))) (polyNotB hadj))
  have hNbr : IsPolyTime fun s =>
      anyF (fun c w => hasAdj (firstFrame c) (afterFrame c) w)
        (delimit (firstFrame (firstFrame (firstFrame s))) ++ afterFrame s)
        (afterFrame (firstFrame (firstFrame s))) :=
    polyAnyF (P := fun c w => hasAdj (firstFrame c) (afterFrame c) w)
      (polyHasAdj (f.comp f) (f.comp a) a)
      (polyPack ((f.comp f).comp f) a) ((f.comp f).comp a)
  have hRow : IsPolyTime fun s => splitRow (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyInList (f.comp a) a) hNbr)
      (polyAllF hPair (polyPack ((f.comp f).comp f) (polyPack (f.comp a) a)) ((f.comp f).comp a))
  exact polyAllF hRow (polyPack hg hC) (hg.comp a)

private theorem polyHasCommon {g x y : List Bool → List Bool} (hg : IsPolyTime g)
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => hasCommon (g s) (x s) (y s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hStep : IsPolyTime fun s =>
      hasAdj (firstFrame (firstFrame (firstFrame s))) (firstFrame (afterFrame (firstFrame s)))
        (afterFrame s) &&
      hasAdj (firstFrame (firstFrame (firstFrame s))) (afterFrame s)
        (afterFrame (afterFrame (firstFrame s))) :=
    combine Bool.and
      (polyHasAdj ((f.comp f).comp f) ((f.comp a).comp f) a)
      (polyHasAdj ((f.comp f).comp f) a ((f.comp a).comp a))
  exact polyAnyF hStep (polyPack hg (polyPack hx hy)) (hg.comp a)

private theorem polyIsDist2 {g x y : List Bool → List Bool} (hg : IsPolyTime g)
    (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => isDist2 (g s) (x s) (y s) :=
  combine Bool.and
    (combine Bool.and (polyNotB (polyNatEq hx hy))
      (polyNotB (polyHasAdj (hg.comp polyFirstFrame) hx hy)))
    (polyHasCommon hg hx hy)

private theorem polySameDist {g u v w : List Bool → List Bool} (hg : IsPolyTime g)
    (hu : IsPolyTime u) (hv : IsPolyTime v) (hw : IsPolyTime w) :
    IsPolyTime fun s => sameDist (g s) (u s) (v s) (w s) :=
  combine Bool.and
    (combine Bool.and
      (combine (· == ·) (polyNatEq hu hw) (polyNatEq hw hv))
      (combine (· == ·) (polyHasAdj (hg.comp polyFirstFrame) hu hw)
        (polyHasAdj (hg.comp polyFirstFrame) hw hv)))
    (combine (· == ·) (polyIsDist2 hg hu hw) (polyIsDist2 hg hw hv))

private theorem polyResolvesAll {g S : List Bool → List Bool} (hg : IsPolyTime g)
    (hS : IsPolyTime S) : IsPolyTime fun s => resolvesAll (g s) (S s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hDiff : IsPolyTime fun s =>
      !sameDist (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
        (afterFrame (afterFrame (firstFrame s))) (afterFrame s) :=
    polyNotB (polySameDist (f.comp f) ((f.comp a).comp f) ((f.comp a).comp a) a)
  have hPair : IsPolyTime fun s =>
      resolvesPair (firstFrame (firstFrame (firstFrame s))) (afterFrame (firstFrame (firstFrame s)))
        (afterFrame (firstFrame s)) (afterFrame s) :=
    combine Bool.or (polyNatEq (f.comp a) a)
      (polyAnyF hDiff (polyPack ((f.comp f).comp f) (polyPack (f.comp a) a)) ((f.comp f).comp a))
  have hRow : IsPolyTime fun s => resolvesRow (firstFrame s) (afterFrame s) :=
    polyAllF hPair (polyPack f a) ((f.comp f).comp a)
  exact polyAllF hRow (polyPack hg hS) (hg.comp a)

/-! ### The bit-string verifier -/

private def verify (q : List Bool × List Bool) : Bool :=
  let N := firstFrame q.1
  let E := firstFrame (afterFrame q.1)
  let K := afterFrame (afterFrame q.1)
  let wgc := firstFrame q.2
  let Vpos := firstFrame (afterFrame q.2)
  let C := firstFrame (afterFrame (afterFrame q.2))
  let S := afterFrame (afterFrame (afterFrame q.2))
  let g := delimit E ++ (delimit [] ++ Vpos)
  (bitDecode (α := MetricDimension.MetricDimensionInstance) q.1).isSome &&
    gcCheck (delimit N ++ (delimit E ++ N)) wgc &&
    decide (0 < decodeNat K) && !decide (decodeNat N < decodeNat K) &&
    enumTest N Vpos && splitCheck g C &&
    allF (fun n w => decide (decodeNat w < decodeNat n)) N S && !frameLt K S &&
    resolvesAll g S

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hN := hx.comp polyFirstFrame
  have hE := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hK := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hwgc := hw.comp polyFirstFrame
  have hVpos := (hw.comp polyAfterFrame).comp polyFirstFrame
  have hC := ((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hS := ((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hg := polyPack hE (polyPack (polyConst []) hVpos)
  have hi : PolyDecodable MetricDimension.MetricDimensionInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)
  have hgc := (polyPair (polyPack hN (polyPack hE hN)) hwgc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hbounds := combine Bool.and (polyNatLt (polyConst []) hK) (polyNotB (polyNatLt hN hK))
  have hSin := polyAllF (P := fun n w => decide (decodeNat w < decodeNat n))
    (polyNatLt polyAfterFrame polyFirstFrame) hN hS
  have hraw := combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and
              (combine Bool.and (hi _ hx) hgc)
              hbounds)
            (polyEnumTest hN hVpos))
          (polySplitCheck hg hC))
        hSin)
      (polyNotB (polyFrameLt hK hS)))
    (polyResolvesAll hg hS)
  refine polyFromRaw hraw fun ⟨x, w⟩ => ?_
  have hpair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hpair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, Bool.and_assoc]
  rfl

/-! ### Soundness and completeness -/

private theorem verify_sound {x w : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hv : verify (x, w) = true) :
    WellFormed (n, es, K) ∧ MetricDimension.MetricDimensionFeasible (n, es, K) := by
  obtain ⟨hN, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hrest
  have hNv : decodeNat (firstFrame x) = n := Option.some.inj hN
  have hKv : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hgc, hKpos⟩, hKn⟩, henum⟩, hsplit⟩, hSlt⟩, hSlen⟩, hres⟩ := hv
  rw [hNv] at hKn
  rw [hKv] at hKpos hKn
  have hKn' : K ≤ n := Nat.le_of_not_lt hKn
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hKpos hKn'
  have hgraphWf : es.Nodup ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
    have hgcDec : bitDecode (α := GraphColoring.GraphColoringInstance)
        (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
        some (n, es, n) := by
      simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hN, hE]
    rw [gcCheck, hgcDec] at hgc
    cases hc : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
    | none => simp [hc] at hgc
    | some cs =>
      rw [hc] at hgc
      exact (GraphColoring.Verification.sound hgc).1
  cases hVpos : undelimitBlocks (firstFrame (afterFrame w)) with
  | none =>
    simp [enumTest, frameCountEq, blocks_delimit, hVpos] at henum
  | some vs =>
    obtain ⟨hlen, hsorted⟩ := (enumTest_iff hVpos).mp henum
    have hV : undelimitBlocks (delimit [] ++ firstFrame (afterFrame w)) = some ([] :: vs) := by
      rw [blocks_delimit, hVpos]; rfl
    have hvs : ∀ i, i ∈ ([] :: vs).map decodeNat ↔ i < n := by
      rw [← hNv]
      exact enum_covers hlen hsorted
    obtain ⟨hC, hI, hCconn⟩ := (splitCheck_iff hE hV hvs).mp hsplit
    have hconn : (edgeGraph n es).Connected := connected_of_split hnPos hC hI hCconn
    have hd : ∀ u v : Fin n, (edgeGraph n es).edist u v ≤ 3 :=
      connected_split_edist_le_three hC hI hCconn
    cases hS : undelimitBlocks (afterFrame (afterFrame (afterFrame w))) with
    | none => simp [allF, hS] at hSlt
    | some ss =>
      have hssLt : ∀ b ∈ ss, decodeNat b < n := by
        simp only [allF, hS, List.all_eq_true, decide_eq_true_eq, hNv] at hSlt
        exact hSlt
      have hssLen : ss.length ≤ K := by
        simp only [frameLt, hS, decide_eq_false_iff_not, hKv] at hSlen
        exact Nat.le_of_not_lt hSlen
      have hres' := (resolvesAll_iff hE hV hS hvs hssLt hconn hd).mp hres
      refine ⟨⟨⟨hgraphWf, hconn, hKpos, hKn'⟩, ⟨_, hC, hI⟩⟩, ?_⟩
      let Sset : Finset (Fin n) := Finset.univ.filter fun u => u.val ∈ ss.map decodeNat
      refine ⟨Sset, ?_, ?_⟩
      · have himg : Sset.image Fin.val ⊆ (ss.map decodeNat).toFinset := by
          intro a ha
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
        calc Sset.card = (Sset.image Fin.val).card :=
              (Finset.card_image_of_injective Sset Fin.val_injective).symm
          _ ≤ (ss.map decodeNat).toFinset.card := Finset.card_le_card himg
          _ ≤ (ss.map decodeNat).length := List.toFinset_card_le _
          _ = ss.length := List.length_map _
          _ ≤ K := hssLen
      · intro u v huv
        obtain ⟨a, ha, han, hdist⟩ := hres' u v huv
        exact ⟨⟨a, han⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hdist⟩

private theorem verify_complete {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, K)) (hw : WellFormed (n, es, K))
    (hf : MetricDimension.MetricDimensionFeasible (n, es, K)) :
    ∃ w : List Bool, w.length ≤ 170 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨⟨hgraphWf, hconn, hKpos, hKn⟩, hsplit⟩ := hw
  obtain ⟨Sset, hScard, hSres⟩ := hf
  obtain ⟨Cset, hC, hI, hCconn⟩ := split_connected_witness hconn hsplit
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hKpos hKn
  obtain ⟨N, rest, rfl, hN, hrest⟩ := decoded_pair_parts hx
  obtain ⟨E, Kbits, rfl, hE, hK⟩ := decoded_pair_parts hrest
  have hNv : decodeNat N = n := Option.some.inj hN
  have hKv : decodeNat Kbits = K := Option.some.inj hK
  -- Build the GRAPH COLORING witness for `(n, es, n)`.
  let ygc := delimit N ++ (delimit E ++ N)
  have hgcTrue : GraphColoring.graphColoringDec ygc = true := by
    have hgcDec : bitDecode (α := GraphColoring.GraphColoringInstance) ygc = some (n, es, n) := by
      simp [ygc, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hN, hE]
    simp only [GraphColoring.graphColoringDec, hgcDec, decide_eq_true_eq]
    refine ⟨hgraphWf, ?_⟩
    simpa [GraphColoring.GraphColoringFeasible] using
      (GraphColoring.Graph (n, es, n)).colorable_of_fintype
  obtain ⟨wgc, hwgcLen, hwgcOk⟩ := (graphColoringDec_iff ygc).mp hgcTrue
  rw [eval_witnessBound] at hwgcLen
  -- Build the vertex enumeration, clique list, and resolving-set list.
  let vposList : List ℕ := (List.range n).tail
  let cList : List ℕ := Cset.toList.map Fin.val
  let sList : List ℕ := Sset.toList.map Fin.val
  let Vpos := bitEncode vposList
  let Cbits := bitEncode cList
  let Sbits := bitEncode sList
  refine ⟨delimit wgc ++ (delimit Vpos ++ (delimit Cbits ++ Sbits)), ?_, ?_⟩
  · -- Polynomial length bound in `x.length`.
    let X := (delimit N ++ (delimit E ++ Kbits)).length
    have hEsLen : es.length ≤ X := decoded_middle_list_length_le hx
    have hnBound : n ≤ es.length + 1 := vertices_le_of_connected hconn
    have hyLen : ygc.length + 1 ≤ 2 * (X + 1) := by
      simp only [X, ygc, List.length_append, length_delimit]
      omega
    have hwgc' : wgc.length ≤ 60 * (X + 1) ^ 2 := by
      have h1 := hwgcLen.trans (Nat.mul_le_mul_left 15 (Nat.pow_le_pow_left hyLen 2))
      nlinarith
    have hVlen : Vpos.length ≤ n * (2 * n + 1) :=
      bounded_nat_list_encode_length_le vposList n (by simp [vposList])
        (fun i hi => List.mem_range.mp (List.mem_of_mem_tail hi))
    have hClen : Cbits.length ≤ n * (2 * n + 1) :=
      bounded_nat_list_encode_length_le cList n
        (by
          rw [List.length_map, Finset.length_toList]
          exact (Finset.card_le_univ _).trans (by simp))
        (by intro a ha; obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha; exact u.isLt)
    have hSlen : Sbits.length ≤ n * (2 * n + 1) :=
      bounded_nat_list_encode_length_le sList n
        (by
          rw [List.length_map, Finset.length_toList]
          exact (Finset.card_le_univ _).trans (by simp))
        (by intro a ha; obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha; exact u.isLt)
    have hQuad : n * (2 * n + 1) ≤ 9 * (X + 1) ^ 2 := by nlinarith
    change (delimit wgc ++ (delimit Vpos ++ (delimit Cbits ++ Sbits))).length ≤ 170 * (X + 1) ^ 2
    simp only [List.length_append, length_delimit]
    nlinarith
  · -- Soundness of each check on the constructed certificate.
    have henum : enumTest N Vpos = true := by
      simpa only [Vpos, vposList, hNv] using enumTest_complete (N := N) (by rw [hNv]; exact hnPos)
    have hVdec := bitDecode_bitEncode vposList
    rw [decode_list_nat] at hVdec
    obtain ⟨vs, hVpos, hvsMap⟩ := Option.map_eq_some_iff.mp hVdec
    have hV : undelimitBlocks (delimit [] ++ Vpos) = some ([] :: vs) := by
      rw [blocks_delimit, hVpos]; rfl
    have hvs : ∀ i, i ∈ ([] :: vs).map decodeNat ↔ i < n := by
      rw [← hNv]
      exact enum_covers ((enumTest_iff hVpos).mp henum).1 ((enumTest_iff hVpos).mp henum).2
    have hCeq :
        Finset.univ.filter (fun u : Fin n => inList Cbits (encodeNat u.val) = true) = Cset := by
      ext u
      simp only [Cbits, Finset.mem_filter, Finset.mem_univ, true_and,
        inList_decode (bitDecode_bitEncode cList), decode_encodeNat, cList, List.mem_map,
        Finset.mem_toList]
      exact ⟨fun ⟨v, hv, hvu⟩ => (Fin.ext hvu) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
    have hSplitOk : splitCheck (delimit E ++ (delimit [] ++ Vpos)) Cbits = true := by
      rw [splitCheck_iff hE hV hvs, hCeq]
      exact ⟨hC, hI, hCconn⟩
    have hSdec := bitDecode_bitEncode sList
    rw [decode_list_nat] at hSdec
    obtain ⟨ss, hSblocks, hssMap⟩ := Option.map_eq_some_iff.mp hSdec
    have hssLt : ∀ b ∈ ss, decodeNat b < n := by
      intro b hb
      have hm : decodeNat b ∈ sList := hssMap ▸ List.mem_map_of_mem hb
      obtain ⟨u, -, hu⟩ := List.mem_map.mp hm
      exact hu ▸ u.isLt
    have hSinOk : allF (fun n w => decide (decodeNat w < decodeNat n)) N Sbits = true := by
      simp only [Sbits, allF, hSblocks, List.all_eq_true, decide_eq_true_eq, hNv]
      exact hssLt
    have hSlenOk : frameLt Kbits Sbits = false := by
      have hslen : ss.length = Sset.card := by
        have := congrArg List.length hssMap
        simpa [sList] using this
      have hScard' : Sset.card ≤ K := hScard
      simp only [Sbits, frameLt, hSblocks, decide_eq_false_iff_not, hKv, hslen]
      omega
    have hd : ∀ u v : Fin n, (edgeGraph n es).edist u v ≤ 3 :=
      connected_split_edist_le_three hC hI hCconn
    have hResOk : resolvesAll (delimit E ++ (delimit [] ++ Vpos)) Sbits = true := by
      rw [resolvesAll_iff hE hV hSblocks hvs hssLt hconn hd]
      intro u v huv
      obtain ⟨w, hwS, hdist⟩ := hSres u v huv
      exact ⟨w.val, hssMap.symm ▸ List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hwS, rfl⟩,
        w.isLt, hdist⟩
    simp only [verify, firstFrame_delimit, afterFrame_delimit, hx, Option.isSome_some,
      show gcCheck (delimit N ++ (delimit E ++ N)) wgc = true from hwgcOk,
      hKv, hNv, hKpos, decide_true, Nat.not_lt.mpr hKn, decide_false, Bool.not_false,
      henum, hSplitOk, hSinOk, hSlenOk, hResOk, Bool.and_self]

/-! ### Membership in NP -/

/-- **METRIC DIMENSION for split graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricDimensionSplitGraphs_mem_NP :
    metricDimensionSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 170 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MetricDimension.MetricDimensionInstance) x with
  | none => simp [metricDimensionSplitGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [metricDimensionSplitGraphsDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    exact ⟨fun ⟨hw, hf⟩ => verify_complete hx hw hf, fun ⟨_, _, hv⟩ => verify_sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.MetricDimensionSplitGraphs
