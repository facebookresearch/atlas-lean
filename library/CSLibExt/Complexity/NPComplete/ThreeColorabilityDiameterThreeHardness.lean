/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3 is NP-complete

Source:
G. B. Mertzios and P. G. Spirakis, "Algorithms and almost tight results for 3-colorability of
small diameter graphs", Algorithmica 74(1) (2016), 385-414, doi:10.1007/s00453-014-9949-6
(Theorem 6: 3-coloring is NP-complete on triangle-free graphs with diameter 3 and radius 2).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3

INSTANCE: a finite simple undirected graph `G = (V, E)`, with at least one vertex, of diameter at
most 3. QUESTION: is `G` properly 3-colorable?

This is GRAPH COLORING (`GraphColoringWanted`) with the bound fixed to `K = 3`, restricted to
graphs of diameter at most 3. The diameter is Mathlib's `SimpleGraph.ediam`, the supremum of the
path distances `d(u, v)`, as in the source (`diam(G) = max {d(u, v) : u, v ∈ V}`); it is `⊤`
for a disconnected graph, so the graphs of the instance class are connected. The source's
maximum over vertex pairs needs a vertex, and Mathlib's `ediam` of the graph on `Fin 0` is `0`,
so `WellFormed` asks for `n ≥ 1`. Mertzios and
Spirakis (Theorem 6) prove 3-coloring NP-complete already on triangle-free graphs of diameter
exactly 3 and radius 2, a subclass of the instance class here; membership in NP holds for all
graphs.

The instance type is a vertex count and an edge list; `withThreeColors` pairs it with the bound
`3` to reuse GRAPH COLORING's graph (`Graph`, a simple graph on `Fin n`), well-formedness
(simple edge list) and question (`Colorable 3`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ThreeColorabilityDiameterThreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree

open BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open GraphColoring (GraphColoringInstance Graph graphColoringDec)
open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private abbrev Edges := List (ℕ × ℕ)

/-! ### The graph

Its vertices form three layers, each an array with `m` rows and `m` columns. -/

-- The number of the vertex in layer `t`, row `i` and column `j`.
private def code (m t i j : ℕ) : ℕ := (t * m + i) * m + j

private theorem code_fields {m i j : ℕ} (t : ℕ) (hi : i < m) (hj : j < m) :
    code m t i j / m / m = t ∧ code m t i j / m % m = i ∧ code m t i j % m = j := by
  have split {a b : ℕ} (hb : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b :=
    (Nat.div_mod_unique (by omega)).mpr ⟨by ring, hb⟩
  rw [code, (split hj).1, (split hj).2]
  exact ⟨(split hi).1, (split hi).2, rfl⟩

private theorem code_lt {m t i j : ℕ} (ht : t < 3) (hi : i < m) (hj : j < m) :
    code m t i j < 3 * m * m := by
  have h : t * m + i + 1 ≤ 3 * m := by nlinarith
  have := Nat.mul_le_mul_right m h
  unfold code
  nlinarith

private def triples (m : ℕ) : List (ℕ × ℕ × ℕ) :=
  List.range m ×ˢ List.range m ×ˢ List.range m

-- For `p = (i, j, k)`, two edges in column `j`, from row `k` of layer 0 to row `i` of layers 1
-- and 2, and one edge in row `i`, from column `j` of layer 1 to column `k` of layer 2.
private def links (m : ℕ) (p : ℕ × ℕ × ℕ) : Edges :=
  [(code m 0 p.2.2 p.2.1, code m 1 p.1 p.2.1), (code m 0 p.2.2 p.2.1, code m 2 p.1 p.2.1),
    (code m 1 p.1 p.2.1, code m 2 p.1 p.2.2)]

-- The edges between layers.
private def frame (m : ℕ) : Edges := (triples m).flatMap (links m)

-- A copy of the graph with edge list `es` on the diagonal of layer 1.
private def diagonal (m : ℕ) (es : Edges) : Edges :=
  es.map fun e => (code m 1 e.1 e.1, code m 1 e.2 e.2)

private def inst (m : ℕ) (es : Edges) : ThreeColorabilityDiameterThreeInstance :=
  (3 * m * m, frame m ++ diagonal m es)

private theorem mem_triples {m : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ triples m ↔ p.1 < m ∧ p.2.1 < m ∧ p.2.2 < m := by
  obtain ⟨i, j, k⟩ := p
  simp [triples]

/-! ### The edge list is well formed -/

-- An edge between layers goes from a lower layer to a higher one, and determines its parameters.
private theorem links_fields {m : ℕ} {p : ℕ × ℕ × ℕ} {e : ℕ × ℕ} (hp : p ∈ triples m)
    (he : e ∈ links m p) :
    (e.1 / m / m < e.2 / m / m ∧ e.1 < 3 * m * m ∧ e.2 < 3 * m * m) ∧
      p = (e.2 / m % m, e.1 % m, if e.1 / m / m = 0 then e.1 / m % m else e.2 % m) := by
  obtain ⟨i, j, k⟩ := p
  obtain ⟨hi, hj, hk⟩ := mem_triples.mp hp
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp [code_fields, code_lt, hi, hj, hk]

private theorem frame_fields {m : ℕ} {e : ℕ × ℕ} (he : e ∈ frame m) :
    e.1 / m / m < e.2 / m / m ∧ e.1 < 3 * m * m ∧ e.2 < 3 * m * m := by
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
  exact (links_fields hp he).1

private theorem frame_nodup (m : ℕ) : (frame m).Nodup := by
  have ht : (triples m).Nodup :=
    List.nodup_range.product (List.nodup_range.product List.nodup_range)
  refine List.nodup_flatMap.mpr ⟨fun p hp => ?_, ht.pairwise_of_forall_ne fun p hp q hq hpq => ?_⟩
  · obtain ⟨hi, hj, hk⟩ := mem_triples.mp hp
    exact .of_map (fun e : ℕ × ℕ => (e.1 / m / m, e.2 / m / m))
      (by simp [links, code_fields, hi, hj, hk])
  · exact fun e h h' => hpq ((links_fields hp h).2.trans (links_fields hq h').2.symm)

private theorem diagonal_fields {m : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m)
    {e : ℕ × ℕ} (he : e ∈ diagonal m es) :
    e.1 / m / m = e.2 / m / m ∧ e.1 < 3 * m * m ∧ e.2 < 3 * m * m ∧ (e.1 % m, e.2 % m) ∈ es := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
  obtain ⟨ha, hb⟩ : a < m ∧ b < m := hb _ hab
  simp [code_fields, code_lt, ha, hb, hab]

private theorem simple_inst {n m : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m)
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    GraphColoring.WellFormed (withThreeColors (inst m es)) := by
  refine ⟨List.nodup_append.mpr ⟨frame_nodup m, hw.1.map_on fun a ha b hb' h => ?_, ?_⟩,
    fun e he => ?_⟩
  · have := congrArg (fun e : ℕ × ℕ => (e.1 % m, e.2 % m)) h
    simpa [code_fields, hb _ ha, hb _ hb'] using this
  · rintro e he _ he' rfl
    exact (frame_fields he).1.ne (diagonal_fields hb he').1
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨h, h₁, h₂⟩ := frame_fields he
      refine ⟨h₁, h₂, fun h' => h.ne (by rw [h']), fun he' => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact h.asymm (frame_fields he').1
      · exact h.ne (diagonal_fields hb he').1.symm
    · obtain ⟨h, h₁, h₂, h₃⟩ := diagonal_fields hb he
      refine ⟨h₁, h₂, fun h' => (hw.2 _ h₃).2.2.1 (by rw [h']), fun he' => ?_⟩
      rcases List.mem_append.mp he' with he' | he'
      · exact (frame_fields he').1.ne h.symm
      · exact (hw.2 _ h₃).2.2.2 (diagonal_fields hb he').2.2.2

/-! ### Distances -/

private theorem ediam_le_three {V ι : Type*} {G : SimpleGraph V} (pt : Fin 3 → ι → ι → V)
    (hs : ∀ v, ∃ t i j, pt t i j = v) (h₀₁ : ∀ i j k, G.Adj (pt 0 k j) (pt 1 i j))
    (h₀₂ : ∀ i j k, G.Adj (pt 0 k j) (pt 2 i j)) (h₁₂ : ∀ i j k, G.Adj (pt 1 i j) (pt 2 i k)) :
    G.ediam ≤ 3 := by
  have two {a b c : V} (h : G.Adj a b) (h' : G.Adj b c) : G.edist a c ≤ 3 :=
    (SimpleGraph.Walk.cons h (.cons h' .nil)).edist_le.trans (by norm_num)
  have three {a b c d : V} (h : G.Adj a b) (h' : G.Adj b c) (h'' : G.Adj c d) :
      G.edist a d ≤ 3 :=
    (SimpleGraph.Walk.cons h (.cons h' (.cons h'' .nil))).edist_le.trans (by norm_num)
  refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
  obtain ⟨t, i, j, rfl⟩ := hs u
  obtain ⟨t', i', j', rfl⟩ := hs v
  fin_cases t <;> fin_cases t'
  · exact three (h₀₁ i j i) (h₁₂ i j j') (h₀₂ i j' i').symm
  · exact two (h₀₂ i' j i) (h₁₂ i' j' j).symm
  · exact two (h₀₁ i' j i) (h₁₂ i' j j')
  · exact two (h₁₂ i j j') (h₀₂ i j' i').symm
  · exact three (h₀₁ i j i).symm (h₀₂ i' j i) (h₁₂ i' j' j).symm
  · exact three (h₀₁ i j i).symm (h₀₁ i' j i) (h₁₂ i' j j')
  · exact two (h₁₂ i j' j).symm (h₀₁ i j' i').symm
  · exact three (h₀₂ i j i).symm (h₀₂ i' j i) (h₁₂ i' j' j).symm
  · exact three (h₀₂ i j i).symm (h₀₁ i' j i) (h₁₂ i' j j')

private theorem ediam_inst (m : ℕ) (es : Edges) :
    (Graph (withThreeColors (inst m es))).ediam ≤ 3 := by
  let pt (t : Fin 3) (i j : Fin m) : Fin (3 * m * m) :=
    ⟨code m t i j, code_lt t.isLt i.isLt j.isLt⟩
  have adj (i j k : Fin m) {a b : Fin (3 * m * m)} (h : (a.val, b.val) ∈ links m (i, j, k)) :
      (Graph (withThreeColors (inst m es))).Adj a b := by
    have hf : (a.val, b.val) ∈ frame m :=
      List.mem_flatMap.mpr ⟨_, mem_triples.mpr ⟨i.isLt, j.isLt, k.isLt⟩, h⟩
    exact ⟨fun h => (frame_fields hf).1.ne (by rw [h]), .inl (List.mem_append_left _ hf)⟩
  refine ediam_le_three pt (fun v => ?_) (fun i j k => adj i j k ?_) (fun i j k => adj i j k ?_)
    (fun i j k => adj i j k ?_)
  · have hv : v.val < 3 * m * m := v.isLt
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
    exact ⟨⟨v / m / m, Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (by linarith))⟩,
      ⟨v / m % m, Nat.mod_lt _ hm⟩, ⟨v % m, Nat.mod_lt _ hm⟩,
      Fin.ext (by simp only [pt, code, Nat.div_add_mod'])⟩
  all_goals simp [links, pt]

/-! ### Colorings -/

-- The color `f` gives to `j`, or `1` if that color is `0`.
private def shade (f : ℕ → Fin 3) (j : ℕ) : Fin 3 := if f j = 0 then 1 else f j

-- In column `j`, layer 0 has color `-shade f j`. In row `i`, one of the layers 1 and 2 has color
-- `0`, layer 1 exactly when `f i = 0`, and column `j` of the other one has color `shade f j`.
private def paint (m : ℕ) (f : ℕ → Fin 3) (a : ℕ) : Fin 3 :=
  if a / m / m = 0 then -shade f (a % m)
  else if a / m / m = 1 then (if f (a / m % m) = 0 then 0 else shade f (a % m))
  else (if f (a / m % m) = 0 then shade f (a % m) else 0)

private theorem exists_colProper_inst {m : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m) :
    (∃ g, ColProper g (frame m ++ diagonal m es)) ↔ ∃ f, ColProper f es := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun v => g (code m 1 v v), fun e he =>
      hg _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))⟩
  · rintro ⟨f, hf⟩
    refine ⟨paint m f, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨⟨i, j, k⟩, hp, he⟩ := List.mem_flatMap.mp he
      obtain ⟨hi, hj, hk⟩ := mem_triples.mp hp
      have hs (j : ℕ) : shade f j ≠ 0 ∧ -shade f j ≠ 0 ∧ -shade f j ≠ shade f j := by
        unfold shade
        generalize f j = x
        decide +revert
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> by_cases h : f i = 0 <;>
        simp [paint, code_fields, hi, hj, hk, h, hs, (hs _).1.symm]
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
      obtain ⟨ha, hb⟩ : a < m ∧ b < m := hb _ hab
      have h (x : Fin 3) : (if x = 0 then 0 else if x = 0 then 1 else x) = x := by decide +revert
      simpa [paint, shade, code_fields, ha, hb, h] using hf _ hab

private theorem dec_inst {n m : ℕ} {es : Edges} (hm : 0 < m) (hn : n ≤ m)
    (hw : GraphColoring.WellFormed (n, es, 3)) :
    threeColorabilityDiameterThreeDec (bitEncode (inst m es)) =
      graphColoringDec (bitEncode ((n, es, 3) : GraphColoringInstance)) := by
  have edges {n : ℕ} {es : Edges} (hw : GraphColoring.WellFormed (n, es, 3)) :
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m := fun e he =>
    ⟨(edges hw e he).1.trans_le hn, (edges hw e he).2.1.trans_le hn⟩
  have hs := simple_inst hb hw
  have hi : WellFormed (inst m es) :=
    ⟨hs, by change 0 < 3 * m * m; positivity, ediam_inst m es⟩
  apply Bool.eq_iff_iff.mpr
  simp only [threeColorabilityDiameterThreeDec, graphColoringDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right hi, and_iff_right hw]
  exact (colorable_iff_exists_colProper (edges hs)).trans
    ((exists_colProper_inst hb).trans (colorable_iff_exists_colProper (edges hw)).symm)

/-! ### Polynomial time -/

private theorem polyRaw_code {α : Type} [BitstringEncoding α] {m t i j : α → ℕ} (hm : PolyRaw m)
    (ht : PolyRaw t) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => code (m a) (t a) (i a) (j a)) :=
  .natAdd (.natMul (.natAdd (.natMul ht hm) hi) hm) hj

private theorem polyRaw_product {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a ×ˢ g a) :=
  .listFlatMap hf (.listMap (.comp .fst hg) (.pair (.comp .fst .snd) .snd))

-- The size of the array, in unary, and the given graph.
private abbrev Input := List Bool × GraphColoringInstance

private theorem polyRaw_inst : PolyRaw (fun p : Input => inst p.1.length p.2.2.1) := by
  have hm : PolyRaw (fun p : Input => p.1.length) := .comp .fst .length
  have hr : PolyRaw (fun p : Input => List.range p.1.length) :=
    .comp (g := fun l : List Bool => List.range l.length) .fst .rangeLength
  have hf : PolyRaw (fun p : Input => frame p.1.length) := by
    refine .listFlatMap (polyRaw_product hr (polyRaw_product hr hr)) ?_
    have hm : PolyRaw (fun q : Input × ℕ × ℕ × ℕ => q.1.1.length) := .comp (.comp .fst .fst) .length
    have hj : PolyRaw (fun q : Input × ℕ × ℕ × ℕ => q.2.2.1) := .comp .snd_snd .fst
    have hk : PolyRaw (fun q : Input × ℕ × ℕ × ℕ => q.2.2.2) := .comp .snd_snd .snd
    have h₀ := polyRaw_code hm (.const 0) hk hj
    have h₁ := polyRaw_code hm (.const 1) .snd_fst hj
    exact .cons (.pair h₀ h₁) (.cons (.pair h₀ (polyRaw_code hm (.const 2) .snd_fst hj))
      (.singleton (.pair h₁ (polyRaw_code hm (.const 2) .snd_fst hk))))
  have hd : PolyRaw (fun p : Input => diagonal p.1.length p.2.2.1) := by
    refine .listMap (.comp .snd_snd .fst) ?_
    have hm : PolyRaw (fun q : Input × ℕ × ℕ => q.1.1.length) := .comp (.comp .fst .fst) .length
    exact .pair (polyRaw_code hm (.const 1) .snd_fst .snd_fst)
      (polyRaw_code hm (.const 1) .snd_snd .snd_snd)
  exact .pair (polyRaw_code hm (.const 3) (.const 0) (.const 0)) (.append hf hd)

/-! ### The reduction -/

-- The unary encoding of a loop-free graph is long enough to be the size of the array.
private theorem lt_length_encodeE {n : ℕ} {es : Edges} (h : ∀ e ∈ es, e.1 ≠ e.2) :
    n + 3 * es.length < (encodeE n es).length := by
  induction es with
  | nil => simp [encodeE]
  | cons e es ih =>
    have h₁ := h e List.mem_cons_self
    have h₂ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil] at h₂ ⊢
    omega

/-- **SAT reduces to 3-COLORABILITY OF GRAPHS OF DIAMETER AT MOST 3.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Mertzios and Spirakis (2016), Theorem 6. -/
public theorem satDec_polyManyOneRed_threeColorabilityDiameterThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityDiameterThreeDec := by
  obtain ⟨F, hF, hFe⟩ := polyRaw_inst
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    isPolyTime_reduceCol.comp ((polyPack polyEncode isPolyTime_convF).comp hF), fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hn := lt_length_encodeE (n := n) fun e he => (hb e he).2.2
  have hw := wellFormed_target fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  simp only [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← graphColoringDec_target hb]
  exact (dec_inst (m := (encodeE n es).length) (by omega) hn.le hw).symm.trans
    (congrArg _ (hFe (encodeE n es, target n es)).symm)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityDiameterThree
