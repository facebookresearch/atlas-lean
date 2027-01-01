/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH K-COLORABILITY ON (2K₂, NET)-FREE GRAPHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC
NUMBER), the problem restricted here;
D. Schindl, "Some new hereditary classes where graph coloring remains NP-hard", Discrete
Mathematics 295 (2005), 197-202, doi:10.1016/j.disc.2005.03.003;
P. A. Golovach, M. Johnson, D. Paulusma, and J. Song, "A survey on the computational complexity
of coloring graphs with forbidden subgraphs", Journal of Graph Theory 84 (2017), 331-363,
doi:10.1002/jgt.22028, arXiv:1407.1482, Theorem 17 (Schindl's theorem).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# GRAPH K-COLORABILITY ON (2K₂, NET)-FREE GRAPHS is NP-complete

INSTANCE: a graph `G = (V, E)` (finite, simple, undirected) with no induced subgraph isomorphic
to `2K₂` and none isomorphic to the net, and a positive integer `K ≤ |V|`.
QUESTION: is `G` `K`-colorable, i.e. is there a map `c : V → {1, …, K}` with `c(u) ≠ c(v)` for
every edge `uv`?

This is GRAPH K-COLORABILITY restricted to the class of `(2K₂, net)`-free graphs (ISGCI class
`gc_927`). Schindl proves that GRAPH COLORING remains NP-hard on `(H₁, …, H_p)`-free graphs
whenever the complement of each `Hᵢ` has a connected component that is neither a path nor the
line graph of a subdivided claw; the complement of `2K₂` is `C₄` and the complement of the net is
the 3-sun, so this applies, as Golovach, Johnson, Paulusma, and Song record (Theorem 17). Membership
in NP is immediate (a coloring is a certificate).

The instance, the graph and the question are those of `GraphColoringDefs`, reused unchanged:
vertex count, edge list on `Fin n` and number of colors `K`, with `GraphColoring.WellFormed`,
`GraphColoring.Graph` and `GraphColoring.GraphColoringFeasible` (`(Graph i).Colorable i.2.2`). The
restriction adds `0 < K ≤ |V|` (the bound of Garey and Johnson's [GT4]) and the two forbidden
induced subgraphs. `2K₂` (two disjoint edges) is `SimpleGraph.pathGraph 2 ⊕g SimpleGraph.pathGraph
2`; the net is a triangle with one pendant vertex attached to each of its vertices (ISGCI `net =
S₃`). Induced subgraphs are Mathlib's `SimpleGraph.IsIndContained` (an embedding that preserves
adjacency and non-adjacency), as in `ChromaticNumberHFreeGraphsWanted`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). The restricted problem is defined in
`CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeDefs`. Its membership in
`Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DensestKSubgraph.Internal Cslib.Complexity.Karp CliqueCorrect
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open GraphColoring (GraphColoringInstance Graph)

/-! ### The graph -/

-- The vertices `3 * i`, `3 * i + 1` and `3 * i + 2` belong to the `i`-th edge of a source graph,
-- and `u` sends the outer two to the ends of that edge.
private def Near (u : ℕ → ℕ) (x y : ℕ) : Prop :=
  x / 3 = y / 3 ∧ (x + 1 = y ∨ y + 1 = x) ∨ x % 3 ≠ 1 ∧ y % 3 ≠ 1 ∧ u x = u y

private instance instDecidableNear (u : ℕ → ℕ) (x y : ℕ) : Decidable (Near u x y) := by
  unfold Near; infer_instance

-- The instance for `m` source edges and vertex covers of size at most `k`.
private def target (m : ℕ) (u : ℕ → ℕ) (k : ℕ) : GraphColoringInstance :=
  (3 * m, (List.range (3 * m) ×ˢ List.range (3 * m)).filter
    fun p => p.1 < p.2 ∧ ¬ Near u p.1 p.2, k + m)

variable {k m : ℕ} {u : ℕ → ℕ}

section
variable {w x y z : ℕ}

private theorem Near.symm (h : Near u x y) : Near u y x :=
  h.imp (fun a => ⟨a.1.symm, a.2.symm⟩) fun a => ⟨a.2.1, a.1, a.2.2.symm⟩

private theorem Near.end_eq (h : Near u x y) (hx : x % 3 ≠ 1) (hy : y % 3 ≠ 1) : u x = u y :=
  h.elim (fun a => by omega) fun a => a.2.2

end

private theorem adj_iff {x y : Fin (3 * m)} :
    (Graph (target m u k)).Adj x y ↔ x ≠ y ∧ ¬ Near u x y := by
  have hc : Near u y x ↔ Near u x y := ⟨Near.symm, Near.symm⟩
  simp only [Graph, target, edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter, List.mem_product,
    List.mem_range, x.isLt, y.isLt, decide_eq_true_eq, hc, true_and, ← or_and_right]
  exact and_congr_right fun h => and_iff_right (lt_or_gt_of_ne (Fin.val_ne_of_ne h))

/-! ### The forbidden induced subgraphs -/

section
variable (hu : ∀ i < m, u (3 * i) ≠ u (3 * i + 2)) {w x y z : ℕ}
include hu

private theorem outer_of_common (hx : x < 3 * m) (hxy : Near u x y) (hxz : Near u x z)
    (hwy : Near u w y) (hwz : Near u w z) (hyz : y ≠ z) (hwx : w ≠ x) : x % 3 ≠ 1 := by
  intro h
  have key : (y = 3 * (x / 3) ∧ z = 3 * (x / 3) + 2) ∨
      (z = 3 * (x / 3) ∧ y = 3 * (x / 3) + 2) := by
    unfold Near at hxy hxz
    omega
  have hw : w % 3 ≠ 1 := by
    unfold Near at hwy hwz
    omega
  have e := (hwy.end_eq hw (by omega)).symm.trans (hwz.end_eq hw (by omega))
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hu _ (by omega) e
  · exact hu _ (by omega) e.symm

private theorem near_of_common (hx : x < 3 * m) (hy : y < 3 * m) (hw : w < 3 * m)
    (hxy : Near u x y) (hxz : Near u x z) (hwy : Near u w y) (hwz : Near u w z)
    (hyz : y ≠ z) (hwx : w ≠ x) : Near u x w := by
  have ox := outer_of_common hu hx hxy hxz hwy hwz hyz hwx
  have ow := outer_of_common hu hw hwy hwz hxy hxz hyz hwx.symm
  have oy := outer_of_common hu hy hxy.symm hwy.symm hxz.symm hwz.symm hwx.symm hyz.symm
  exact .inr ⟨ox, ow, (hxy.end_eq ox oy).trans (hwy.end_eq ow oy).symm⟩

-- An edge `a b` of the pattern and two vertices `c`, `d` adjacent to neither end rule it out.
private theorem not_isIndContained {V : Type*} {H : SimpleGraph V} {a b c d : V}
    (hab : H.Adj a b) (hcd : c ≠ d)
    (hn : ∀ s, s = a ∨ s = b → ∀ t, t = c ∨ t = d → s ≠ t ∧ ¬ H.Adj s t) :
    ¬ H.IsIndContained (Graph (target m u k)) := by
  rintro ⟨f⟩
  have near {s t : V} (hs : s = a ∨ s = b) (ht : t = c ∨ t = d) : Near u (f s) (f t) := by
    by_contra h
    exact (hn s hs t ht).2 (f.map_adj_iff.mp (adj_iff.mpr ⟨f.injective.ne (hn s hs t ht).1, h⟩))
  obtain ⟨hne, h⟩ := adj_iff.mp (f.map_adj_iff.mpr hab)
  exact h (near_of_common hu (f a).isLt (f c).isLt (f b).isLt (near (.inl rfl) (.inl rfl))
    (near (.inl rfl) (.inr rfl)) (near (.inr rfl) (.inl rfl)) (near (.inr rfl) (.inr rfl))
    (Fin.val_ne_of_ne (f.injective.ne hcd)) (Fin.val_ne_of_ne hne.symm))

private theorem wellFormed_target (hk : k < m) : WellFormed (target m u k) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩ h
    simp only [target, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2.1.ne, fun h' => h.2.1.not_gt h'.2.1⟩
  · exact Nat.add_pos_right k (by omega)
  · change k + m ≤ 3 * m
    omega
  · refine not_isIndContained hu (a := .inl 0) (b := .inl 1) (c := .inr 0) (d := .inr 1)
      ?_ (by decide) ?_
    · simp [SimpleGraph.pathGraph_adj]
    · rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
  · refine not_isIndContained hu (a := 0) (b := 3) (c := 4) (d := 5) ?_ (by decide) ?_ <;>
      simp only [net, edgeGraph, SimpleGraph.fromRel_adj] <;> decide

/-! ### Colorings and vertex covers -/

private theorem cover_of_colorable (hc : (Graph (target m u k)).Colorable (k + m)) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ i < m, u (3 * i) ∈ S ∨ u (3 * i + 2) ∈ S := by
  classical
  obtain ⟨c⟩ := hc
  have near {x y : Fin (3 * m)} (e : c x = c y) (hne : x ≠ y) : Near u x y := by
    by_contra h
    exact c.valid (adj_iff.mpr ⟨hne, h⟩) e
  let mid (i : Fin m) : Fin (3 * m) := ⟨3 * i + 1, by omega⟩
  have hmid {x : Fin (3 * m)} {i : Fin m} (e : c (mid i) = c x) : x.val / 3 = i := by
    by_contra hne
    have := near e fun h => hne (by rw [← h]; simp only [mid]; omega)
    simp only [Near, mid] at this
    omega
  let M := Finset.univ.image fun i => c (mid i)
  have hM : M.card = m := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j e
    have := hmid e
    simp only [mid] at this
    omega
  let T := Finset.univ.filter fun x : Fin (3 * m) => x.val % 3 ≠ 1 ∧ c x ∉ M
  refine ⟨T.image fun x : Fin (3 * m) => u x, ?_, fun i hi => ?_⟩
  · calc
      _ ≤ Mᶜ.card := by
        refine Finset.card_le_card_of_forall_subsingleton
          (fun s b => ∃ x ∈ T, u x = s ∧ c x = b) ?_ ?_
        · intro s hs
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
          exact ⟨c x, Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2.2, x, hx, rfl, rfl⟩
        · rintro b - _ ⟨-, x, hx, rfl, rfl⟩ _ ⟨-, y, hy, rfl, e⟩
          by_cases hxy : x = y
          · rw [hxy]
          · exact (near e.symm hxy).end_eq (Finset.mem_filter.mp hx).2.1
              (Finset.mem_filter.mp hy).2.1
      _ = k := by rw [Finset.card_compl, hM, Fintype.card_fin, Nat.add_sub_cancel]
  · by_contra! hn
    have out (x : Fin (3 * m)) (hi : x.val / 3 = i) (hx : x.val % 3 ≠ 1)
        (h : u x ∉ T.image fun x : Fin (3 * m) => u x) : c x = c (mid ⟨i, by omega⟩) := by
      have hc : c x ∈ M := by
        by_contra hc
        exact h (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hc⟩, rfl⟩)
      obtain ⟨j, -, e⟩ := Finset.mem_image.mp hc
      rw [← e, show j = ⟨i, by omega⟩ from Fin.ext ((hmid e).symm.trans hi)]
    have e := (out ⟨3 * i, by omega⟩ (by simp) (by simp) hn.1).trans
      (out ⟨3 * i + 2, by omega⟩ (by simp only; omega) (by simp only; omega) hn.2).symm
    exact hu i hi ((near e (by simp)).end_eq (by simp) (by simp only; omega))

omit hu in
private theorem colorable_of_cover {S : Finset ℕ} (hS : S.card ≤ k)
    (hc : ∀ i < m, u (3 * i) ∈ S ∨ u (3 * i + 2) ∈ S) :
    (Graph (target m u k)).Colorable (k + m) := by
  classical
  let P (x : ℕ) := u x ∈ S ∧ (x % 3 = 0 ∨ x % 3 = 2 ∧ u (x - 2) ∉ S)
  have hP (i : ℕ) (hi : i < m) : P (3 * i) ∨ P (3 * i + 2) := by
    by_cases h : u (3 * i) ∈ S
    · exact .inl ⟨h, .inl (by omega)⟩
    · exact .inr ⟨(hc i hi).resolve_left h, .inr ⟨by omega, h⟩⟩
  let f (x : Fin (3 * m)) : S ⊕ Fin m :=
    if hx : P x then .inl ⟨u x, hx.1⟩ else .inr ⟨x / 3, by omega⟩
  refine (SimpleGraph.Coloring.mk f ?_).colorable.mono (by simpa using hS)
  intro x y ha e
  obtain ⟨hne, h⟩ := adj_iff.mp ha
  have hne' := Fin.val_ne_of_ne hne
  by_cases hx : P x <;> by_cases hy : P y <;>
    simp only [f, hx, hy, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
      Fin.mk.injEq, reduceCtorEq] at e
  · exact h (.inr ⟨by have := hx.2; omega, by have := hy.2; omega, e⟩)
  · have key : (x.val + 1 = y ∨ y.val + 1 = x) ∨
        (x.val = 3 * (x / 3) ∧ y.val = 3 * (x / 3) + 2) ∨
        (y.val = 3 * (x / 3) ∧ x.val = 3 * (x / 3) + 2) := by omega
    rcases key with key | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact h (.inl ⟨e, key⟩)
    · exact (hP (x / 3) (by omega)).elim (h₁ ▸ hx) (h₂ ▸ hy)
    · exact (hP (x / 3) (by omega)).elim (h₁ ▸ hy) (h₂ ▸ hx)

private theorem dec_target (hk : k < m) :
    graphColoringTwoKTwoNetFreeDec (bitEncode (target m u k)) = true ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ i < m, u (3 * i) ∈ S ∨ u (3 * i + 2) ∈ S := by
  simp only [graphColoringTwoKTwoNetFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (and_iff_right (wellFormed_target hu hk)).trans
    ⟨cover_of_colorable hu, fun ⟨_, hS, hc⟩ => colorable_of_cover hS hc⟩

end

private theorem cover_iff {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      k ≤ n ∧ ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ S ∨ e.2 ∈ S := by
  constructor
  · rintro ⟨s, rfl, hc⟩
    refine ⟨card_finset_fin_le s, s.map Fin.valEmbedding, (s.card_map _).le, fun e he => ?_⟩
    obtain ⟨hlt, hn⟩ := edge_increasing he
    have ha : (toGraph n bits).Adj ⟨e.1, hlt.trans hn⟩ ⟨e.2, hn⟩ :=
      ⟨Fin.ne_of_lt hlt, (mem_edges hb hlt hn).mp he⟩
    exact (hc ha).imp (Finset.mem_map_of_mem Fin.valEmbedding)
      (Finset.mem_map_of_mem Fin.valEmbedding)
  · rintro ⟨hk, S, hS, hc⟩
    have hle := (Finset.card_preimage S Fin.val (Fin.val_injective (n := n)).injOn).trans_le
      ((S.card_filter_le _).trans hS)
    obtain ⟨s, hs, hcard⟩ := Finset.exists_superset_card_eq hle (by simpa using hk)
    have mem {v : Fin n} (hv : v.val ∈ S) : v ∈ s := hs (Finset.mem_preimage.mpr hv)
    refine ⟨s, hcard, fun v w ha => ?_⟩
    rcases Fin.lt_or_lt_of_ne ha.1 with h | h
    · exact (hc _ ((mem_edges hb h w.isLt).mpr ha.2)).imp mem mem
    · exact (hc _ ((mem_edges hb h v.isLt).mpr ha.symm.2)).symm.imp mem mem

/-! ### Writing the instance in polynomial time -/

private def PolyNat (a : Bits → ℕ) : Prop := IsPolyTime fun s => encodeNat (a s)

-- The end stored for `x` in the code `es` of the list of source edges.
private def endAt (es : Bits) (x : ℕ) : ℕ :=
  decodeNat ((if x % 3 = 0 then firstFrame else afterFrame) (frameAt (encodeNat (x / 3)) es))

private def edgeCode (es : Bits) (N : ℕ) : Bits :=
  (List.range N).flatMap fun x => (List.range N).flatMap fun y =>
    if x < y ∧ ¬ Near (endAt es) x y then delimit (delimit (encodeNat x) ++ encodeNat y) else []

section
variable {a b : Bits → ℕ} {es : Bits → Bits}

private theorem PolyNat.decode (hs : IsPolyTime es) : PolyNat fun s => decodeNat (es s) :=
  polyEncodeAdd hs (polyConst [])

private theorem PolyNat.add (ha : PolyNat a) (hb : PolyNat b) : PolyNat fun s => a s + b s := by
  simpa only [PolyNat, decode_encodeNat] using polyEncodeAdd ha hb

private theorem PolyNat.divMod (ha : PolyNat a) (d : ℕ) :
    PolyNat (fun s => a s / d) ∧ PolyNat fun s => a s % d := by
  have h := polyPack ha (polyConst (encodeNat d))
  have read {F : Bits → Bits} {g : Bits → ℕ} (hF : IsPolyTime F)
      (e : ∀ s, F (delimit (encodeNat (a s)) ++ encodeNat d) = encodeNat (g s)) : PolyNat g := by
    simp only [PolyNat, ← e]
    exact h.comp hF
  obtain ⟨D, hD, eD⟩ := BinaryNatArith.natDiv_raw
  obtain ⟨R, hR, eR⟩ := BinaryNatArith.natMod_raw
  exact ⟨read hD fun s => eD (a s, d), read hR fun s => eR (a s, d)⟩

private theorem poly_endAt (hs : IsPolyTime es) (ha : PolyNat a) :
    PolyNat fun s => endAt (es s) (a s) := by
  have h := polyFrameAt (ha.divMod 3).1 hs
  simpa only [endAt, ite_apply, decode_encodeNat, decide_eq_true_eq, Function.comp_apply] using
    PolyNat.decode (polyIte (polyNatEq (ha.divMod 3).2 (polyConst (encodeNat 0)))
      (h.comp polyFirstFrame) (h.comp polyAfterFrame))

private theorem poly_near (hs : IsPolyTime es) (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime fun s => decide (Near (endAt (es s)) (a s) (b s)) := by
  have one : PolyNat fun _ => 1 := polyConst _
  have block := IsPolyTime.combine Bool.and (polyNatEq (ha.divMod 3).1 (hb.divMod 3).1)
    (IsPolyTime.combine Bool.or (polyNatEq (ha.add one) hb) (polyNatEq (hb.add one) ha))
  have outer := IsPolyTime.combine Bool.and (polyNotB (polyNatEq (ha.divMod 3).2 one))
    (IsPolyTime.combine Bool.and (polyNotB (polyNatEq (hb.divMod 3).2 one))
      (polyNatEq (poly_endAt hs ha) (poly_endAt hs hb)))
  simpa only [Near, Bool.decide_and, Bool.decide_or, ne_eq, decide_not, decode_encodeNat] using
    IsPolyTime.combine Bool.or block outer

private theorem poly_edgeCode {N : Bits → ℕ} (hs : IsPolyTime es) (hN : PolyCount N) :
    IsPolyTime fun s => edgeCode (es s) (N s) := by
  have hx : PolyNat fun s => (firstFrame (afterFrame s)).length :=
    (PolyCount.length (polyAfterFrame.comp polyFirstFrame)).binary
  have hy : PolyNat fun s => (firstFrame s).length := (PolyCount.length polyFirstFrame).binary
  have h := polyIte (IsPolyTime.combine Bool.and (polyNatLt hx hy)
      (polyNotB (poly_near ((polyAfterFrame.comp polyAfterFrame).comp hs) hx hy)))
    ((polyPack hx hy).comp polyDelimit) (polyConst [])
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    decode_encodeNat, Function.comp_apply] at h
  exact polyFlatMapRange hN (polyFlatMapRange (n := N ∘ afterFrame) (polyAfterFrame.comp hN) h)

end

private theorem edgeCode_eq (es : Bits) :
    edgeCode es (3 * m) = bitEncode (target m (endAt es) k).2.1 := by
  have hf (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool) (f : ℕ × ℕ → Bits) :
      (l.filter p).flatMap f = l.flatMap fun a => if p a then f a else [] := by
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : p a <;> simp [h, ih]
  rw [target, bitEncode_eq_flatMap, hf]
  simp only [SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map, decide_eq_true_eq]
  rfl

/-! ### The reduction -/

private theorem endAt_bitEncode {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < es.length) :
    endAt (bitEncode es) (3 * i) = es[i].1 ∧ endAt (bitEncode es) (3 * i + 2) = es[i].2 := by
  have h := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat i) (by simpa using hi)
  simp only [decode_encodeNat] at h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have e₁ : 3 * i / 3 = i := by omega
  have e₂ : (3 * i + 2) / 3 = i := by omega
  have e₃ : (3 * i + 2) % 3 ≠ 0 := by omega
  exact ⟨by simpa [endAt, e₁] using Option.some.inj h₁,
    by simpa [endAt, e₂, e₃] using Option.some.inj h₂⟩

private theorem dec_bitEncode {es : List (ℕ × ℕ)} (he : ∀ e ∈ es, e.1 ≠ e.2)
    (hk : k < es.length) :
    graphColoringTwoKTwoNetFreeDec
        (bitEncode (target es.length (endAt (bitEncode es)) k)) = true ↔
      ∃ S : Finset ℕ, S.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ S ∨ e.2 ∈ S := by
  rw [dec_target _ hk]
  · refine exists_congr fun S => and_congr_right fun _ => ?_
    rw [List.forall_mem_iff_getElem]
    exact forall₂_congr fun i hi => by rw [(endAt_bitEncode hi).1, (endAt_bitEncode hi).2]
  · intro i hi
    rw [(endAt_bitEncode hi).1, (endAt_bitEncode hi).2]
    exact he _ (List.getElem_mem hi)

-- A fixed yes-instance, for graphs with at most as many edges as the cover may have vertices.
private def yes : Bits := bitEncode (target 2 (endAt (bitEncode [(0, 1), (0, 1)])) 1)

-- The input is the code of `(n, es, k, _)`, or empty when the vertex cover input is malformed.
private def convert (s : Bits) : Bits :=
  let es := firstFrame (afterFrame s)
  let k := decodeNat (firstFrame (afterFrame (afterFrame s)))
  let m := (frameMarks es).length
  if s.isEmpty then [] else if decodeNat (firstFrame s) < k then [] else if k < m then
    delimit (encodeNat (3 * m)) ++ (delimit (edgeCode es (3 * m)) ++ encodeNat (k + m))
  else yes

private theorem poly_convert : IsPolyTime convert := by
  have hs := polyAfterFrame.comp polyFirstFrame
  have hk := PolyNat.decode ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hm := PolyCount.length (hs.comp (polyScan marksStep (fun _ => []) false))
  have hN := (PolyCount.const 3).mul hm
  have h := polyIte polyIsEmpty (polyConst []) (polyIte (polyNatLt polyFirstFrame hk)
    (polyConst []) (polyIte (polyNatLt hk hm.binary) (polyPack hN.binary
      (polyPack (poly_edgeCode hs hN) (hk.add hm.binary))) (polyConst yes)))
  simp only [decide_eq_true_eq, decode_encodeNat, BinaryNatEncoding.bitEncode_nat] at h
  exact h

private theorem convert_bitEncode (n k c : ℕ) (es : List (ℕ × ℕ)) :
    convert (bitEncode (n, es, k, c)) = if n < k then [] else if k < es.length then
      bitEncode (target es.length (endAt (bitEncode es)) k) else yes := by
  have e : bitEncode (n, es, k, c) = delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat c)) := rfl
  have hne (s t : Bits) : (delimit s ++ t).isEmpty = false := by cases s <;> rfl
  have hm : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  simp only [convert, e, hne, firstFrame_delimit, afterFrame_delimit, decode_encodeNat, hm,
    Bool.false_eq_true, ite_false, edgeCode_eq (k := k)]
  rfl

private theorem vertexCoverDec_eq (x : Bits) :
    vertexCoverDec x = graphColoringTwoKTwoNetFreeDec (convert (cliqueToDensest x)) := by
  have hnil : graphColoringTwoKTwoNetFreeDec [] = false := rfl
  unfold cliqueToDensest
  split
  next k n bits hx =>
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    split
    next hb =>
      rw [and_iff_right hb, cover_iff hb, convert_bitEncode]
      split_ifs with h₁ h₂
      · simp [hnil, h₁]
      · rw [dec_bitEncode (fun e he => (edge_increasing he).1.ne) h₂, and_iff_right (not_lt.mp h₁)]
      · refine iff_of_true ⟨not_lt.mp h₁, ((edgesOfBits n bits).map Prod.fst).toFinset, ?_, ?_⟩
          ((dec_bitEncode (es := [(0, 1), (0, 1)]) (by simp) (by simp)).mpr ⟨{0}, by simp⟩)
        · exact (List.toFinset_card_le _).trans (by simpa using not_lt.mp h₂)
        · exact fun e he => .inl (List.mem_toFinset.mpr (List.mem_map_of_mem he))
    next hb => exact iff_of_false (fun h => hb h.1) (by simp [convert, hnil])
  next hx => exact kgDec_of_decodeKG_eq_none hx

/-- **SAT reduces to GRAPH K-COLORABILITY ON (2K₂, NET)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Schindl (2005); Golovach,
Johnson, Paulusma, and Song (2017), Theorem 17. -/
public theorem satDec_polyManyOneRed_graphColoringTwoKTwoNetFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphColoringTwoKTwoNetFreeDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, CliqueReduction.isPolyTime_cliqueToDensest.comp poly_convert, vertexCoverDec_eq⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoringTwoKTwoNetFree
