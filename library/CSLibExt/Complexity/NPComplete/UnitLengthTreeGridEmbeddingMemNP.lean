/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitLengthTreeGridEmbeddingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Combinatorics.SimpleGraph.Lattice.PlanarTopology
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# UNIT-LENGTH TREE EMBEDDING IN THE GRID belongs to NP

A MAXIMUM LEAF SPANNING TREE certificate with leaf threshold zero checks connectivity and
edge-list validity. Requiring exactly one fewer edge than vertices then checks treeness.

The rest of the certificate gives a grid point for each vertex, in vertex order. Compare the
endpoints of every two edges to check injectivity: in a connected graph with more than one
vertex every vertex occurs on some edge. This avoids iterating up to a binary vertex count.
Translating an embedding by a constant puts both coordinates in `[0, 2n)` since simple paths
have fewer than `n` edges. Thus a short table suffices even for an unbounded target grid.
-/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open StatMech.Lattice

namespace MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding

/-! ### Recognising the input tree -/

private theorem edgeCount {n : ℕ} {es : List (ℕ × ℕ)}
    (h : GraphColoring.WellFormed (n, es, n)) :
    Nat.card (Graph (n, es)).edgeSet = es.length := by
  let a (i : Fin es.length) : Fin n := ⟨(es.get i).1, (h.2 _ (List.get_mem es i)).1⟩
  let b (i : Fin es.length) : Fin n := ⟨(es.get i).2, (h.2 _ (List.get_mem es i)).2.1⟩
  let f (i : Fin es.length) : (Graph (n, es)).edgeSet := ⟨s(a i, b i), by
    rw [SimpleGraph.mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun he => (h.2 _ (List.get_mem es i)).2.2.1 (congrArg Fin.val he),
      Or.inl (List.get_mem es i)⟩⟩
  suffices Function.Bijective f by
    rw [← Nat.card_eq_of_bijective f this, Nat.card_fin]
  constructor
  · intro i j hij
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h.1.get_inj_iff.mp (Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂))
    · have he : ((es.get i).2, (es.get i).1) = es.get j :=
        Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
      exact ((h.2 _ (List.get_mem es i)).2.2.2 (he.symm ▸ List.get_mem es j)).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, Graph, Cslib.Complexity.Karp.edgeGraph,
        SimpleGraph.fromRel_adj] at he
      rcases he.2 with he | he <;> obtain ⟨i, hi⟩ := List.mem_iff_get.mp he
      · refine ⟨i, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ?_))⟩
        exact ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩
      · refine ⟨i, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ?_))⟩
        exact ⟨Fin.ext (congrArg Prod.fst hi), Fin.ext (congrArg Prod.snd hi)⟩

private def treeWord (x : Bits) : Bits := delimit (firstFrame x) ++ delimit (afterFrame x)

private theorem tree_iff {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) :
    WellFormed (n, es) ↔ MaximumLeafSpanningTree.maximumLeafSpanningTreeDec (treeWord x) = true ∧
      es.length + 1 = n := by
  classical
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hd : bitDecode (α := MaximumLeafSpanningTree.MaximumLeafSpanningTreeInstance)
      (treeWord x) = some (n, es, 0) := by
    have hz : bitDecode (α := ℕ) [] = some 0 := rfl
    unfold treeWord
    rw [← List.append_nil (delimit (afterFrame x))]
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, hz, Option.map_some]
  simp only [MaximumLeafSpanningTree.maximumLeafSpanningTreeDec, hd, decide_eq_true_eq]
  simp only [MaximumLeafSpanningTree.WellFormed,
    MaximumLeafSpanningTree.MaximumLeafSpanningTreeFeasible,
    WellFormed, SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin]
  constructor
  · rintro ⟨hw, hc, hcard⟩
    rw [edgeCount (n := n) hw] at hcard
    exact ⟨⟨⟨by omega, hw⟩, es, List.Sublist.refl _, hw.1, by omega, hc, ∅, by simp⟩, hcard⟩
  · rintro ⟨⟨⟨_, hw⟩, T, hT, _, hl, hc, _⟩, hlen⟩
    have heq : T = es := hT.eq_of_length_le (by omega)
    subst T
    exact ⟨hw, hc, by rw [edgeCount (n := n) hw, hlen]⟩

/-! ### A finite table of grid points -/

private def site (a : ℕ × ℕ) : Site 2 := ![(a.1 : ℤ), (a.2 : ℤ)]

private theorem boundedPlacement {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : UnitLengthTreeGridEmbeddingFeasible (n, es)) :
    ∃ p : Fin n → ℕ × ℕ, (∀ v, (p v).1 < 2 * n ∧ (p v).2 < 2 * n) ∧
      Function.Injective p ∧ ∀ u v, (Graph (n, es)).Adj u v →
        (hypercubicLattice 2).Adj (site (p u)) (site (p v)) := by
  obtain ⟨f⟩ := hf
  obtain ⟨r⟩ := hw.2.connected.nonempty
  let q (v : Fin n) (k : Fin 2) := f v k - f r k + (n : ℤ)
  have hq (v : Fin n) (k : Fin 2) : 0 ≤ q v k ∧ q v k < 2 * (n : ℤ) := by
    obtain ⟨w, hp, _⟩ := hw.2.connected.exists_path_of_dist v r
    have hl : w.length < n := by simpa using hp.length_lt
    have hd := l1dist_le_walk_length 2 (w.map f.toHom)
    rw [SimpleGraph.Walk.length_map, f.toHom_apply, f.toHom_apply] at hd
    have hk : (f v k - f r k).natAbs ≤ w.length :=
      (Finset.single_le_sum (f := fun i => (f v i - f r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hd
    unfold q
    omega
  let p (v : Fin n) := ((q v 0).toNat, (q v 1).toNat)
  have hsite (v : Fin n) (k : Fin 2) : site (p v) k = q v k := by
    fin_cases k
    · exact Int.toNat_of_nonneg (hq v 0).1
    · exact Int.toNat_of_nonneg (hq v 1).1
  refine ⟨p, fun v => ?_, ?_, fun u v huv => ?_⟩
  · have := hq v 0
    have := hq v 1
    dsimp only [p]
    omega
  · intro u v he
    apply f.injective
    funext k
    have h : q u k = q v k := by rw [← hsite, ← hsite, he]
    change f u k = f v k
    unfold q at h
    omega
  · have ha := f.toHom.map_adj huv
    rw [hypercubicLattice_adj, f.toHom_apply, f.toHom_apply] at ha
    rw [hypercubicLattice_adj, ← ha]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsite, hsite]
    unfold q
    congr 1
    ring

/-! ### Checking adjacency and injectivity at edge endpoints -/

private def step (x y : ℕ) := decide (x + 1 = y) || decide (y + 1 = x)

private def near (a b : ℕ × ℕ) :=
  (step a.1 b.1 && decide (a.2 = b.2)) || (decide (a.1 = b.1) && step a.2 b.2)

private theorem near_iff (a b : ℕ × ℕ) :
    near a b = true ↔ (hypercubicLattice 2).Adj (site a) (site b) := by
  rw [hypercubicLattice_adj, Fin.sum_univ_two]
  simp [near, step, site]
  omega

private def separate (p : ℕ → ℕ × ℕ) (i j : ℕ) : Bool :=
  decide (i = j) || !(decide ((p i).1 = (p j).1) && decide ((p i).2 = (p j).2))

private theorem separate_iff {p : ℕ → ℕ × ℕ} {i j : ℕ} :
    separate p i j = true ↔ (p i = p j → i = j) := by
  simp only [separate, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.ext_iff]
  tauto

private def cross (p : ℕ → ℕ × ℕ) (e f : ℕ × ℕ) : Bool :=
  separate p e.1 f.1 && separate p e.1 f.2 && separate p e.2 f.1 && separate p e.2 f.2

private def edgesOK (p : ℕ → ℕ × ℕ) (es : List (ℕ × ℕ)) : Bool :=
  es.all fun e => near (p e.1) (p e.2) && es.all (cross p e)

private theorem edges_sound {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {p : ℕ → ℕ × ℕ} (h : edgesOK p es = true) : UnitLengthTreeGridEmbeddingFeasible (n, es) := by
  simp only [edgesOK, List.all_eq_true, Bool.and_eq_true, near_iff, cross, separate_iff] at h
  have endpoint (u v : Fin n) (huv : u ≠ v) : ∃ e ∈ es, e.1 = u.val ∨ e.2 = u.val := by
    obtain ⟨w, hw'⟩ := (hw.2.connected u v).nonempty_neighborSet_left huv
    change (Graph (n, es)).Adj u w at hw'
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hw'
    rcases hw'.2 with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  refine ⟨⟨⟨fun v => site (p v.val), fun {u v} huv => ?_⟩, fun u v he => ?_⟩⟩
  · rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with he | he
    · exact (h _ he).1
    · exact (h _ he).1.symm
  · by_contra huv
    have hp : p u.val = p v.val := by
      have hx : ((p u.val).1 : ℤ) = (p v.val).1 := congrFun he 0
      have hy : ((p u.val).2 : ℤ) = (p v.val).2 := congrFun he 1
      exact Prod.ext (Int.ofNat_inj.mp hx) (Int.ofNat_inj.mp hy)
    obtain ⟨e, he', hu⟩ := endpoint u v huv
    obtain ⟨f, hf, hv⟩ := endpoint v u (Ne.symm huv)
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := (h _ he').2 _ hf
    apply huv
    apply Fin.ext
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [← hu, ← hv] at hp ⊢
    · exact h₁ hp
    · exact h₂ hp
    · exact h₃ hp
    · exact h₄ hp

private theorem edges_complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {p : Fin n → ℕ × ℕ} (hi : Function.Injective p)
    (ha : ∀ u v, (Graph (n, es)).Adj u v → (hypercubicLattice 2).Adj (site (p u)) (site (p v)))
    {q : ℕ → ℕ × ℕ} (hq : ∀ v : Fin n, q v.val = p v) : edgesOK q es = true := by
  have inj {i j : ℕ} (hu : i < n) (hv : j < n) (he : q i = q j) : i = j := by
    exact congrArg Fin.val (hi ((hq ⟨i, hu⟩).symm.trans (he.trans (hq ⟨j, hv⟩))))
  simp only [edgesOK, List.all_eq_true, Bool.and_eq_true, near_iff, cross, separate_iff]
  intro e he
  obtain ⟨hu, hv, hne, _⟩ := hw.1.2 e he
  constructor
  · rw [show q e.1 = p ⟨e.1, hu⟩ from hq ⟨e.1, hu⟩,
      show q e.2 = p ⟨e.2, hv⟩ from hq ⟨e.2, hv⟩]
    apply ha
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
  · intro f hf
    obtain ⟨ha, hb, _⟩ := hw.1.2 f hf
    exact ⟨⟨⟨inj hu ha, inj hu hb⟩, inj hv ha⟩, inj hv hb⟩

/-! ### Checking raw bit strings -/

private def pair (b : Bits) : ℕ × ℕ := (decodeNat (firstFrame b), decodeNat (afterFrame b))

private theorem pair_eq {b : Bits} {a : ℕ × ℕ} (h : bitDecode b = some a) : pair b = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

-- Total even for malformed tables: any result gives a site, and we test the sites themselves.
private def table (s : Bits) (i : ℕ) : ℕ × ℕ := pair (frameAt (encodeNat i) s)

private theorem table_ofFn {n : ℕ} (p : Fin n → ℕ × ℕ) (v : Fin n) :
    table (bitEncode (List.ofFn p)) v.val = p v := by
  have hv : decodeNat (encodeNat v.val) < (List.ofFn p).length := by simp
  simpa [table] using pair_eq (frameAt_decode (bitDecode_bitEncode (List.ofFn p)) hv)

private def inner (c f : Bits) : Bool :=
  cross (table (firstFrame c)) (pair (afterFrame c)) (pair f)

private def outer (c e : Bits) : Bool :=
  let p := table (firstFrame c)
  near (p (pair e).1) (p (pair e).2) && allF inner (delimit (firstFrame c) ++ e) (afterFrame c)

private def gridCheck (x s : Bits) : Bool :=
  (bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x).isSome &&
    frameCountEq (firstFrame x) (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ afterFrame x) &&
    allF outer (delimit s ++ afterFrame x) (afterFrame x)

private theorem gridCheck_iff {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (s : Bits) :
    gridCheck x s = true ↔ es.length + 1 = n ∧ edgesOK (table s) es = true := by
  obtain ⟨hn, he⟩ := decode_pair_fields hx
  have hp : bitDecode (delimit (bitEncode ((0, 0) : ℕ × ℕ)) ++ afterFrame x) =
      some ((0, 0) :: es) := by simp [decode_list_delimit, bitDecode_bitEncode, he]
  have hall : allF outer (delimit s ++ afterFrame x) (afterFrame x) = edgesOK (table s) es := by
    refine allF_decode he fun e a ha => ?_
    simp only [outer, firstFrame_delimit, afterFrame_delimit, pair_eq ha]
    congr 1
    refine allF_decode he fun f b hb => ?_
    simp only [inner, firstFrame_delimit, afterFrame_delimit, pair_eq ha, pair_eq hb]
  simp only [gridCheck, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    frameCountEq_decode hp, List.length_cons, Option.some.inj hn, decide_eq_true_eq, hall]

/-! ### Polynomial-time implementation -/

private theorem polyStep {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun t => step (decodeNat (a t)) (decodeNat (b t)) :=
  combine Bool.or (ResourceConstrainedScheduling.polyAddEq ha (polyConst [true]) hb)
    (ResourceConstrainedScheduling.polyAddEq hb (polyConst [true]) ha)

private theorem polyLookup {s i : Bits → Bits} (hs : IsPolyTime s) (hi : IsPolyTime i) :
    IsPolyTime fun t => frameAt (encodeNat (decodeNat (i t))) (s t) := by
  simpa only [frameAt, decode_encodeNat] using polyFrameAt hi hs

private theorem polySeparate {s i j : Bits → Bits} (hs : IsPolyTime s) (hi : IsPolyTime i)
    (hj : IsPolyTime j) :
    IsPolyTime fun t => separate (table (s t)) (decodeNat (i t)) (decodeNat (j t)) := by
  have hu := polyLookup hs hi
  have hv := polyLookup hs hj
  exact combine Bool.or (polyNatEq hi hj) (polyNotB (combine Bool.and
    (polyNatEq (hu.comp polyFirstFrame) (hv.comp polyFirstFrame))
    (polyNatEq (hu.comp polyAfterFrame) (hv.comp polyAfterFrame))))

private theorem polyInner : IsPolyTime fun t => inner (firstFrame t) (afterFrame t) := by
  have hs := polyFirstFrame.comp polyFirstFrame
  have he := polyFirstFrame.comp polyAfterFrame
  have hu := he.comp polyFirstFrame
  have hv := he.comp polyAfterFrame
  have hw := polyAfterFrame.comp polyFirstFrame
  have hz := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polySeparate hs hu hw) (polySeparate hs hu hz)) (polySeparate hs hv hw))
    (polySeparate hs hv hz)

private theorem polyOuter : IsPolyTime fun t => outer (firstFrame t) (afterFrame t) := by
  have hs := polyFirstFrame.comp polyFirstFrame
  have hu := polyLookup hs (polyAfterFrame.comp polyFirstFrame)
  have hv := polyLookup hs (polyAfterFrame.comp polyAfterFrame)
  have hx := hu.comp polyFirstFrame
  have hy := hu.comp polyAfterFrame
  have hx' := hv.comp polyFirstFrame
  have hy' := hv.comp polyAfterFrame
  exact combine Bool.and (combine Bool.or
    (combine Bool.and (polyStep hx hx') (polyNatEq hy hy'))
    (combine Bool.and (polyNatEq hx hx') (polyStep hy hy')))
    (polyAllF (P := inner) polyInner (polyPack hs polyAfterFrame)
      (polyFirstFrame.comp polyAfterFrame))

private theorem polyGridCheck {x s : Bits → Bits} (hx : IsPolyTime x) (hs : IsPolyTime s) :
    IsPolyTime fun t => gridCheck (x t) (s t) := by
  have he := hx.comp polyAfterFrame
  have hd : PolyDecodable UnitLengthTreeGridEmbeddingInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  exact combine Bool.and (combine Bool.and (hd _ hx) (polyFrameCountEq (hx.comp polyFirstFrame)
    (polyPack (polyConst (bitEncode ((0, 0) : ℕ × ℕ))) he)))
    (polyAllF (P := outer) polyOuter (polyPack hs he) he)

-- The first frame is a certificate for the tree subproblem. Its own bound still applies,
-- independently of the allowance for the table in the rest of the certificate.
private def verify (p : Polynomial ℕ) (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  decide ((firstFrame q.2).length ≤ p.eval q.1.length) && V (q.1, firstFrame q.2) &&
    gridCheck q.1 (afterFrame q.2)

private theorem polyVerify (p : Polynomial ℕ) {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (verify p V) := by
  have hd : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hd
  have hw := polyAfterFrame.comp hd
  have ht := hw.comp polyFirstFrame
  have hb := (polyPair (hx.comp (polySize p)) ht).comp polyLengthLe
  have h := combine Bool.and (combine Bool.and hb ((polyPair hx ht).comp hV))
    (polyGridCheck hx (hw.comp polyAfterFrame))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, List.length_replicate, verify]

/-- **UNIT-LENGTH TREE EMBEDDING IN THE GRID belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem unitLengthTreeGridEmbedding_mem_NP :
    unitLengthTreeGridEmbeddingDec ∈ Cslib.Complexity.NP := by
  classical
  have ht : IsPolyTime treeWord := polyPack polyFirstFrame (polyAfterFrame.comp polyDelimit)
  obtain ⟨p, V, hV, htree⟩ :=
    comp_mem_NP MaximumLeafSpanningTree.maximumLeafSpanningTree_mem_NP ht
  refine ⟨Polynomial.C 2 * p + 1 + Polynomial.C 15 * (Polynomial.X + 1) ^ 2,
    verify p V, polyVerify p hV, fun x => ?_⟩
  cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none => simp [unitLengthTreeGridEmbeddingDec, hx, verify, gridCheck]
  | some i =>
    obtain ⟨n, es⟩ := i
    simp only [unitLengthTreeGridEmbeddingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨htree', hlen⟩ := (tree_iff hx).mp hw
      obtain ⟨t, htl, htv⟩ := (htree x).mp htree'
      obtain ⟨f, hb, hi, ha⟩ := boundedPlacement hw hf
      refine ⟨delimit t ++ bitEncode (List.ofFn f), ?_, ?_⟩
      · have hsize := GraphColoring.Verification.witness_length_le (List.ofFn f) (2 * n)
          (List.forall_mem_ofFn_iff.mpr hb)
        rw [List.length_ofFn] at hsize
        have hes := decoded_snd_list_length_le hx
        have hn : n ≤ x.length + 1 := by omega
        have hb' : n * (6 * (2 * n) + 3) ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        omega
      · simp only [verify, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
          decide_eq_true_eq, gridCheck_iff hx]
        exact ⟨⟨htl, htv⟩, hlen, edges_complete hw hi ha (table_ofFn f)⟩
    · rintro ⟨w, _, hw⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, gridCheck_iff hx] at hw
      obtain ⟨⟨hl, hv⟩, hlen, he⟩ := hw
      have h := (tree_iff hx).mpr ⟨(htree x).mpr ⟨_, hl, hv⟩, hlen⟩
      exact ⟨h, edges_sound h he⟩

end MetaMathlibExt.Complexity.NPComplete.UnitLengthTreeGridEmbedding
