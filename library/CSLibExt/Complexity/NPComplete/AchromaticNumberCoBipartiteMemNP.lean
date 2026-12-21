/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# ACHROMATIC NUMBER of complements of bipartite graphs belongs to NP

A certificate for an instance `(n, E, K)` is a triple `(q, C, V)`: the number `q` of colors, the
colors `C` of the two endpoints of each edge, in the format of the sparse GRAPH COLORING verifier,
and a table `V` of pairs `(v, s)` giving each vertex `v < n` a side `s < 2` in the complement.

The proofs are in `sound` (an accepted certificate gives a yes-instance), `vertex_bound`
(`n ≤ 2 |E| + 2` when the complement is bipartite) and `certificate_exists` (every yes-instance
has an accepted certificate of polynomial length).
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  pairEqRaw inListRaw keyLtRaw decode_shift)
open GraphColoring.Verification (recs ok single_iff colorOf colorOf_rec colorOf_lt map_recs)
open Cslib.Complexity.Karp (edgeGraph)

/-- A certificate `(q, C, V)`: the number of colors, the color pairs and the side table. -/
private abbrev Certificate := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-! ## The check on decoded data -/

/-- Rows `a` and `b` may share a side only if they name the same vertex or adjacent vertices. -/
private def sideOk (E : List (ℕ × ℕ)) (a b : ℕ × ℕ) : Bool :=
  decide (a.1 = b.1) || !decide (a.2 = b.2) || E.any (fun f => decide ((a.1, b.1) = f)) ||
    E.any (fun f => decide ((b.1, a.1) = f))

/-- Keys `a.1` and `b.1` below `q`, read as colors, are equal or the colors of some edge. -/
private def colorsMeet (q : ℕ) (C : List (ℕ × ℕ)) (a b : ℕ × ℕ) : Bool :=
  !decide (a.1 < q) || !decide (b.1 < q) || decide (a.1 = b.1) ||
    C.any (fun c => decide ((a.1, b.1) = c)) || C.any (fun c => decide ((b.1, a.1) = c))

/-- The conditions on one row of the table, against every row. -/
private def rowOk (E : List (ℕ × ℕ)) (q : ℕ) (C V : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  decide (a.2 < 2) && V.all fun b => sideOk E a b && colorsMeet q C a b

/-- The check of a certificate `(q, C, V)` against an instance `(n, E, K)`. -/
private def check (i : AchromaticNumberInstance) (c : Certificate) : Bool :=
  decide (0 < i.2.2) && !decide (c.1 < i.2.2) && !decide (i.1 < c.1) &&
    ok i.1 c.1 i.2.1 c.2.1 && decide (c.2.2.length = i.1) &&
    ascending Prod.fst c.2.2 (i.1, 0) && c.2.2.all (rowOk i.2.1 c.1 c.2.1 c.2.2)

/-- With as many color pairs as edges, the color pairs of the records are the given ones. -/
private theorem colors_recs {es cs : List (ℕ × ℕ)} (h : es.length = cs.length) :
    (recs es cs).map (fun r => r.2.2) = cs := by
  induction es generalizing cs with
  | nil => cases cs <;> simp_all [recs]
  | cons e es ih =>
    cases cs with
    | nil => simp at h
    | cons c cs => simpa [recs, List.zipWith_cons_cons] using ih (by simpa using h)

private theorem sound {n K q : ℕ} {es cs vs : List (ℕ × ℕ)}
    (h : check (n, es, K) (q, cs, vs) = true) :
    WellFormed (n, es, K) ∧ AchromaticNumberFeasible (n, es, K) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hK, hKq⟩, hqn⟩, hg⟩, hlen⟩, hasc⟩, hrows⟩ := h
  have hwf : AchromaticNumber.WellFormed (n, es, K) := (GraphColoring.Verification.sound hg).1
  simp only [rowOk, sideOk, colorsMeet, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true] at hrows
  have key (v : ℕ) (hv : v < n) : ∃ s, (v, s) ∈ vs := by
    obtain ⟨-, hinc, hb⟩ := ascending_iff.mp hasc
    obtain ⟨⟨u, s⟩, hs, he⟩ := List.mem_map.mp
      (mem_of_pairwise hinc (n := n) (by simpa using hb) (by simp [hlen]) hv)
    exact ⟨s, (show u = v from he) ▸ hs⟩
  -- The table splits the vertices into two cliques.
  have hbip : (edgeGraph n es)ᶜ.IsBipartite := by
    choose s hs using fun u : Fin n => key u.val u.isLt
    refine ⟨SimpleGraph.Coloring.mk (fun u => ⟨s u, (hrows _ (hs u)).1⟩) ?_⟩
    intro u v huv hc
    have hd : u.val ≠ v.val := fun h' => huv.1 (Fin.ext h')
    have hsv : s u = s v := congrArg Fin.val hc
    apply huv.2
    refine ⟨huv.1, ?_⟩
    rcases ((hrows _ (hs u)).2 _ (hs v)).1 with ((h' | h') | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩
    · exact absurd h' hd
    · exact absurd hsv h'
    · exact Or.inl hf
    · exact Or.inr hf
  refine ⟨⟨hwf, hbip, hK, hKq.trans hqn⟩, ?_⟩
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
    List.all_eq_true] at hg
  obtain ⟨⟨⟨hl, -⟩, hr⟩, hp⟩ := hg
  have hq : 0 < q := lt_of_lt_of_le hK hKq
  let f := colorOf (recs es cs)
  -- Every color pair of the certificate is the pair of colors of an edge.
  have hedge (c : ℕ × ℕ) (hc : c ∈ cs) : ∃ e ∈ es, f e.1 = c.1 ∧ f e.2 = c.2 := by
    rw [← colors_recs hl] at hc
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h₁, h₂⟩ := colorOf_rec hr hp hmem
    refine ⟨(r.1, r.2.1), ?_, h₁, h₂⟩
    rw [← map_recs es cs hl]
    exact List.mem_map_of_mem hmem
  -- As `q ≤ n`, the keys below `q` list the colors, so every two distinct colors meet on an edge.
  have meet (a : ℕ) (ha : a < q) (b : ℕ) (hb : b < q) (hab : a ≠ b) :
      ∃ e ∈ es, (f e.1 = a ∧ f e.2 = b) ∨ (f e.1 = b ∧ f e.2 = a) := by
    obtain ⟨s, hs⟩ := key a (ha.trans_le hqn)
    obtain ⟨t, ht⟩ := key b (hb.trans_le hqn)
    rcases ((hrows _ hs).2 _ ht).2 with (((h' | h') | h') | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
    · exact absurd ha h'
    · exact absurd hb h'
    · exact absurd h' hab
    · obtain ⟨e, he, h₁, h₂⟩ := hedge _ hc
      exact ⟨e, he, Or.inl ⟨h₁, h₂⟩⟩
    · obtain ⟨e, he, h₁, h₂⟩ := hedge _ hc
      exact ⟨e, he, Or.inr ⟨h₁, h₂⟩⟩
  have hget (v : ℕ) (hv : v < n) : ((List.range n).map f).getD v 0 = f v := by
    simp [hv]
  refine ⟨q, hKq, (List.range n).map f, by simp, fun v hv => ?_, fun c hc => ?_, fun e he => ?_,
    fun a ha b hb hab => ?_⟩
  · rw [hget v hv]
    exact colorOf_lt hr hq v
  -- Every color is used: with one color vertex `0` has it, and otherwise the color meets another
  -- one on an edge.
  · by_cases h1 : q = 1
    · refine ⟨0, by omega, ?_⟩
      have := colorOf_lt hr hq 0
      rw [hget 0 (by omega)]
      change colorOf (recs es cs) 0 = c
      omega
    · obtain ⟨e, he, hc'⟩ := meet c hc (if c = 0 then 1 else 0) (by split_ifs <;> omega)
        (by split_ifs <;> omega)
      obtain ⟨hu, hv, -⟩ := hwf.2 e he
      rcases hc' with ⟨h', -⟩ | ⟨-, h'⟩
      · exact ⟨e.1, hu, (hget _ hu).trans h'⟩
      · exact ⟨e.2, hv, (hget _ hv).trans h'⟩
  · obtain ⟨hu, hv, -⟩ := hwf.2 e he
    obtain ⟨r, hmem, h₁, h₂⟩ := GraphColoring.Verification.mem_es hl he
    obtain ⟨c₁, c₂⟩ := colorOf_rec hr hp hmem
    rw [hget _ hu, hget _ hv, ← h₁, ← h₂]
    change colorOf (recs es cs) r.1 ≠ colorOf (recs es cs) r.2.1
    rw [c₁, c₂]
    exact ((single_iff ..).mp (hr r hmem)).2.2.2.2.2
  · obtain ⟨e, he, h'⟩ := meet a ha b hb hab
    obtain ⟨hu, hv, -⟩ := hwf.2 e he
    exact ⟨e, he, by rwa [hget _ hu, hget _ hv]⟩

/-! ## A short certificate -/

/-- If the complement of the graph of an edge list on `n` vertices is bipartite, then
`n ≤ 2 |E| + 2`. -/
private theorem vertex_bound {n : ℕ} {es : List (ℕ × ℕ)} (h : (edgeGraph n es)ᶜ.IsBipartite) :
    n ≤ 2 * es.length + 2 := by
  -- Outside the endpoints of the edges the complement is complete, so its two-coloring is
  -- injective there and at most two such vertices exist.
  obtain ⟨c⟩ := h
  let ends : Finset ℕ := (es.flatMap fun e => [e.1, e.2]).toFinset
  have hends : ends.card ≤ 2 * es.length :=
    (List.toFinset_card_le _).trans (by simp [List.length_flatMap, Nat.mul_comm])
  let g (u : ℕ) : Fin 2 := if hu : u < n then c ⟨u, hu⟩ else 0
  have hrest : (Finset.range n \ ends).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
    intro u hu v hv huv
    obtain ⟨hu₀, hu₁⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hv₀, -⟩ := Finset.mem_sdiff.mp hv
    rw [Finset.mem_range] at hu₀ hv₀
    simp only [g, hu₀, hv₀, ↓reduceDIte] at huv
    by_contra hne
    refine c.valid ⟨fun h' => hne (congrArg Fin.val h'), fun hadj => hu₁ ?_⟩ huv
    simp only [ends, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases hadj.2 with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  have htot := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := ends)
  rw [Finset.card_range] at htot
  omega

private theorem certificate_exists {x : List Bool} {n K : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((n, es, K) : AchromaticNumberInstance))
    (hw : WellFormed (n, es, K)) (h : AchromaticNumberFeasible (n, es, K)) :
    ∃ d : Certificate, check (n, es, K) d = true ∧
      (bitEncode d).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨hwf, hbip, hK, -⟩ := hw
  obtain ⟨q, hKq, col, -, hlt, hused, hprop, hcomp⟩ := h
  change 0 < K at hK
  change K ≤ q at hKq
  let f (v : ℕ) : ℕ := col.getD v 0
  have hqn : q ≤ n := by
    have hsub : Finset.range q ⊆ (Finset.range n).image f := by
      intro c hc
      obtain ⟨v, hv, hfv⟩ := hused c (Finset.mem_range.mp hc)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, hfv⟩
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  -- The side table has `n ≤ 2 |E| + 2` rows, so it is short although `n` is written in binary.
  have hnb : n ≤ 2 * es.length + 2 := vertex_bound hbip
  obtain ⟨side⟩ := hbip
  let g (e : ℕ × ℕ) : ℕ × ℕ := (f e.1, f e.2)
  let V : List (ℕ × ℕ) := (List.finRange n).map fun v => (v.val, (side v).val)
  have hkeys : V.map Prod.fst = List.range n := by
    simp only [V, List.map_map, Function.comp_def, List.map_coe_finRange_eq_range]
  have hn : 0 < n := by omega
  have hok : ok n q es (es.map g) = true := by
    simp only [ok, List.length_map, beq_self_eq_true, true_and, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
      GraphColoring.Verification.recs_map, List.forall_mem_map,
      GraphColoring.Verification.allPairs_iff, List.pairwise_map]
    refine ⟨⟨Or.inr (by omega), fun e he => ?_⟩, hwf.1.imp_of_mem fun {e d} he _ hne => ?_⟩
    · obtain ⟨hu, hv, hd, -⟩ := hwf.2 e he
      exact (single_iff ..).mpr ⟨hu, hv, hlt _ hu, hlt _ hv, hd, hprop e he⟩
    · rw [GraphColoring.Verification.pairOk_iff]
      exact ⟨fun h' => hne (Prod.ext h'.1 h'.2),
        fun h' => (hwf.2 e he).2.2.2 (by rwa [show (e.2, e.1) = d from Prod.ext h'.2 h'.1]),
        congrArg f, congrArg f, congrArg f, congrArg f⟩
  refine ⟨(q, es.map g, V), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hK, hKq⟩, hqn⟩, hok⟩, by simp [V]⟩, ?_⟩, ?_⟩
    · refine ascending_iff.mpr ⟨?_, hkeys ▸ List.pairwise_lt_range, fun a ha => ?_⟩
      · simpa [V] using Nat.pos_iff_ne_zero.mp hn
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
        exact v.isLt
    · intro a ha
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
      simp only [rowOk, sideOk, colorsMeet, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
        List.any_eq_true, List.mem_map, not_lt]
      refine ⟨(side u).isLt, fun b hb => ⟨?_, ?_⟩⟩
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
        by_cases huv : u.val = v.val
        · exact Or.inl (Or.inl (Or.inl huv))
        by_cases hs : (side u).val = (side v).val
        · have hadj : (edgeGraph n es).Adj u v := by
            by_contra h'
            exact side.valid ⟨fun h'' => huv (congrArg Fin.val h''), h'⟩ (Fin.ext hs)
          rcases hadj.2 with he | he
          · exact Or.inl (Or.inr ⟨_, he, rfl⟩)
          · exact Or.inr ⟨_, he, rfl⟩
        · exact Or.inl (Or.inl (Or.inr hs))
      · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hb
        by_cases hu : q ≤ u.val
        · exact Or.inl (Or.inl (Or.inl (Or.inl hu)))
        by_cases hv : q ≤ v.val
        · exact Or.inl (Or.inl (Or.inl (Or.inr hv)))
        by_cases huv : u.val = v.val
        · exact Or.inl (Or.inl (Or.inr huv))
        obtain ⟨e, he, h'⟩ := hcomp u.val (by omega) v.val (by omega) huv
        rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl (Or.inr ⟨_, ⟨e, he, rfl⟩, Prod.ext h₁.symm h₂.symm⟩)
        · exact Or.inr ⟨_, ⟨e, he, rfl⟩, Prod.ext h₁.symm h₂.symm⟩
  · have hel : es.length ≤ x.length := decoded_middle_list_length_le hx
    have hsize (a : ℕ) (ha : a ≤ n) : a.size ≤ n :=
      Nat.size_le.mpr (ha.trans_lt Nat.lt_two_pow_self)
    have hq := hsize q hqn
    have hC := GraphColoring.Verification.witness_length_le (es.map g) n fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hu, hv, -⟩ := hwf.2 e he
      exact ⟨(hlt _ hu).trans_le hqn, (hlt _ hv).trans_le hqn⟩
    have hV : (bitEncode V).length ≤ V.length * (2 * (2 * n + 3) + 1) := by
      apply length_encode_list_le
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ := hsize v.val v.isLt.le
      have h₂ : (side v).val.size ≤ 2 :=
        Nat.size_le.mpr ((side v).isLt.trans_le (by norm_num))
      dsimp only
      omega
    simp only [List.length_map, V, List.length_finRange] at hC hV
    change (delimit (bitEncode q) ++ (delimit (bitEncode (es.map g)) ++ bitEncode V)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have h₁ := Nat.mul_le_mul hel (show 6 * n + 3 ≤ 12 * x.length + 15 by omega)
    have h₂ := Nat.mul_le_mul (show n ≤ 2 * x.length + 2 by omega)
      (show 2 * (2 * n + 3) + 1 ≤ 8 * x.length + 15 by omega)
    nlinarith

/-! ## Checking the raw bit strings -/

/-- One pair of rows, read on `delimit (delimit a ++ (delimit E ++ (delimit C ++ D))) ++ b`. -/
private def pairRowsRaw (s b : List Bool) : Bool :=
  let a := firstFrame s
  let E := firstFrame (afterFrame s)
  let C := firstFrame (afterFrame (afterFrame s))
  let D := afterFrame (afterFrame (afterFrame s))
  (decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      !decide (decodeNat (afterFrame a) = decodeNat (afterFrame b)) ||
      inListRaw E (delimit (firstFrame a) ++ firstFrame b) ||
      inListRaw E (delimit (firstFrame b) ++ firstFrame a)) &&
    (!decide (decodeNat (firstFrame a) < decodeNat D) ||
      !decide (decodeNat (firstFrame b) < decodeNat D) ||
      decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
      inListRaw C (delimit (firstFrame a) ++ firstFrame b) ||
      inListRaw C (delimit (firstFrame b) ++ firstFrame a))

/-- One row against the table, read on `delimit (delimit V ++ r) ++ a`, where `r` holds the
edges, the color pairs and the number of colors. -/
private def rowRaw (s a : List Bool) : Bool :=
  decide (decodeNat (afterFrame a) < 2) &&
    allF pairRowsRaw (delimit a ++ afterFrame s) (firstFrame s)

/-- The check on the raw fields `N`, `E`, `K` of an instance and `D`, `C`, `V` of a
certificate. -/
private def fields (N E K D C V : List Bool) : Bool :=
  decide (decodeNat [] < decodeNat K) && !decide (decodeNat D < decodeNat K) &&
    !decide (decodeNat N < decodeNat D) &&
    GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ D)) C &&
    frameCountEq N V && all2 keyLtRaw [] V (afterFrame V ++ delimit (delimit N)) &&
    allF rowRaw (delimit V ++ (delimit E ++ (delimit C ++ D))) V

/-- The verifier on an instance `p.1` and a certificate `p.2`: both decode and the raw fields
pass the check. -/
private def checkBits (p : List Bool × List Bool) : Bool :=
  (bitDecode (α := AchromaticNumberInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome &&
    fields (firstFrame p.1) (firstFrame (afterFrame p.1)) (afterFrame (afterFrame p.1))
      (firstFrame p.2) (firstFrame (afterFrame p.2)) (afterFrame (afterFrame p.2))

private theorem inListRaw_eq {E u v : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es) :
    inListRaw E (delimit u ++ v) = es.any fun f => decide ((decodeNat u, decodeNat v) = f) := by
  unfold inListRaw
  refine anyF_decode hE fun f e hf => ?_
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hf
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂, Prod.ext_iff, Bool.decide_and]

private theorem rows_eq {E C V D : List Bool} {es cs vs : List (ℕ × ℕ)} {q : ℕ}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (hV : bitDecode V = some vs)
    (hD : bitDecode (α := ℕ) D = some q) :
    allF rowRaw (delimit V ++ (delimit E ++ (delimit C ++ D))) V =
      vs.all (rowOk es q cs vs) := by
  refine allF_decode hV fun a p ha => ?_
  obtain ⟨ha₁, ha₂⟩ := decode_pair_fields ha
  simp only [rowRaw, rowOk, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha₂]
  congr 1
  refine allF_decode hV fun b r hb => ?_
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  simp only [pairRowsRaw, sideOk, colorsMeet, firstFrame_delimit, afterFrame_delimit,
    inListRaw_eq hE, inListRaw_eq hC, Option.some.inj ha₁, Option.some.inj ha₂,
    Option.some.inj hb₁, Option.some.inj hb₂, Option.some.inj hD]

private theorem checkBits_eq {x w : List Bool} {i : AchromaticNumberInstance} {d : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some d) : checkBits (x, w) = check i d := by
  simp only [checkBits, hx, hw, Option.isSome_some, Bool.true_and]
  obtain ⟨n, es, K⟩ := i
  obtain ⟨q, cs, vs⟩ := d
  obtain ⟨N, t, rfl, hn, ht⟩ := decoded_pair_parts hx
  obtain ⟨E, A, rfl, he, ha⟩ := decoded_pair_parts ht
  obtain ⟨D, u, rfl, hd, hu⟩ := decoded_pair_parts hw
  obtain ⟨C, V, rfl, hc, hv⟩ := decoded_pair_parts hu
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit N ++ (delimit E ++ D)) = some (n, es, q) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, hd, Option.map_some]
  have hs : bitDecode (α := ℕ × ℕ) (delimit N) = some (decodeNat N, 0) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      show undelimit (delimit N) = some (N, []) by simpa using undelimit_delimit N []]
    rfl
  have hasc : all2 keyLtRaw [] V (afterFrame V ++ delimit (delimit N)) =
      ascending Prod.fst vs (decodeNat N, 0) := by
    unfold ascending
    refine all2_decode (Q := fun a b => decide (a.1 < b.1)) hv (decode_shift hv hs)
      fun ρ σ a b hρ hσ => ?_
    simp only [keyLtRaw, Option.some.inj (decode_pair_fields hρ).1,
      Option.some.inj (decode_pair_fields hσ).1]
  simp only [firstFrame_delimit, afterFrame_delimit, fields, check,
    GraphColoring.Verification.gcCheck, hg, hc, frameCountEq_decode hv, hasc, rows_eq he hc hv hd,
    Option.some.inj hd, Option.some.inj ha, Option.some.inj hn]
  rfl

/-! ## Polynomial running time and membership -/

-- The verifier iterates over the supplied lists only, never up to the binary number `n`.

private theorem polyPairRowsRaw :
    IsPolyTime fun s => pairRowsRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hF.comp hF) (hA.comp hF)) (polyNatEq (hF.comp hA) (hA.comp hA))
  have ha := hF.comp hF
  have hE := (hF.comp hA).comp hF
  have hC := ((hF.comp hA).comp hA).comp hF
  have hD := ((hF.comp hA).comp hA).comp hA
  have hu := ha.comp hF
  have hv := hA.comp hF
  have hin {L : List Bool → List Bool} (hL : IsPolyTime L) {p r : List Bool → List Bool}
      (hp : IsPolyTime p) (hr : IsPolyTime r) :
      IsPolyTime fun s => inListRaw (L s) (delimit (p s) ++ r s) :=
    polyAnyF hPair (polyPack hp hr) hL
  exact combine Bool.and
    (combine Bool.or (combine Bool.or (combine Bool.or (polyNatEq hu hv)
      (polyNotB (polyNatEq (ha.comp hA) (hA.comp hA)))) (hin hE hu hv)) (hin hE hv hu))
    (combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNotB (polyNatLt hu hD)) (polyNotB (polyNatLt hv hD))) (polyNatEq hu hv))
      (hin hC hu hv)) (hin hC hv hu))

private theorem polyRowRaw : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and
    (polyNatLt (hA.comp hA)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode (2 : ℕ))))
    (polyAllF polyPairRowsRaw (polyPack hA (hF.comp hA)) (hF.comp hF))

private theorem polyFields {N E K D C V : List Bool → List Bool}
    (hn : IsPolyTime N) (he : IsPolyTime E) (hk : IsPolyTime K)
    (hd : IsPolyTime D) (hc : IsPolyTime C) (hv : IsPolyTime V) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (D s) (C s) (V s) := by
  have hconst := @MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hg := (polyPair (polyPack hn (polyPack he hd)) hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hkey : IsPolyTime fun s => keyLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hsort := polyAll2 hkey (hconst []) hv
    (polyAppend (hv.comp polyAfterFrame) ((hn.comp polyDelimit).comp polyDelimit))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (polyNatLt (hconst []) hk)
      (polyNotB (polyNatLt hd hk))) (polyNotB (polyNatLt hn hd))) hg)
      (polyFrameCountEq hn hv)) hsort)
    (polyAllF polyRowRaw (polyPack hv (polyPack he (polyPack hc hd))) hv)

private theorem polyCheckBits : IsPolyTime checkBits := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have ht := hx.comp polyAfterFrame
  have hu' := hw.comp polyAfterFrame
  have hraw : IsPolyTime fun s =>
      fields (firstFrame (unframeBits (firstFrame s)))
        (firstFrame (afterFrame (unframeBits (firstFrame s))))
        (afterFrame (afterFrame (unframeBits (firstFrame s))))
        (firstFrame (unframeBits (afterFrame s)))
        (firstFrame (afterFrame (unframeBits (afterFrame s))))
        (afterFrame (afterFrame (unframeBits (afterFrame s)))) :=
    polyFields (hx.comp polyFirstFrame) (ht.comp polyFirstFrame) (ht.comp polyAfterFrame)
      (hw.comp polyFirstFrame) (hu'.comp polyFirstFrame) (hu'.comp polyAfterFrame)
  have hp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hi : PolyDecodable AchromaticNumberInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp polyDecodable_nat)
  have hd : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hp hp)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hd _ hw)) hraw
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    checkBits]

/-- **ACHROMATIC NUMBER belongs to NP for complements of bipartite graphs.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem achromaticNumberCoBipartite_mem_NP :
    achromaticNumberCoBipartiteDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, checkBits, polyCheckBits, fun x => ?_⟩
  cases hx : bitDecode (α := AchromaticNumberInstance) x with
  | none => simp [achromaticNumberCoBipartiteDec, hx, checkBits]
  | some i =>
    obtain ⟨n, es, K⟩ := i
    simp only [achromaticNumberCoBipartiteDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨d, hd, hl⟩ := certificate_exists hx hw hf
      exact ⟨bitEncode d, by simpa using hl, (checkBits_eq hx (bitDecode_bitEncode d)).trans hd⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [checkBits, hw] at hv
      | some d =>
        obtain ⟨q, cs, vs⟩ := d
        apply sound (q := q) (cs := cs) (vs := vs)
        exact (checkBits_eq hx hw).symm.trans hv

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
