/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicChromaticIndexMemNP
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CubicChromaticIndexHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Enum
import Mathlib.Data.List.Sigma

/-!
# Line graphs of edge lists

The line graph of a graph given by an edge list has a simple edge list on the positions of that
list (`linePairs`), which a polynomial-time map writes down. To reduce SAT to a problem, it suffices
to answer correctly on the nonempty cubic graphs (`satDec_polyManyOneRed_of_cubic`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.CookLevin (satDec)
open Cslib.Complexity.PolynomialEncoding

/-! ### The line graph of an edge list -/

/-- The pairs `i < j` of positions of `es` whose entries share an endpoint. -/
@[expose] public def linePairs (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.flatMap fun p => es.zipIdx.flatMap fun q =>
    if p.2 < q.2 ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2) then
      [(p.2, q.2)] else []

private theorem mem_linePairs {es : List (ℕ × ℕ)} {i j : ℕ} : (i, j) ∈ linePairs es ↔
    i < j ∧ ∃ (hi : i < es.length) (hj : j < es.length),
      es[i].1 = es[j].1 ∨ es[i].1 = es[j].2 ∨ es[i].2 = es[j].1 ∨ es[i].2 = es[j].2 := by
  simp only [linePairs, List.mem_flatMap, List.exists_mem_zipIdx']
  grind

/-- The list `linePairs es` is a simple edge list on the positions of `es`. -/
public theorem linePairs_wellFormed (es : List (ℕ × ℕ)) (K : ℕ) :
    GraphColoring.WellFormed (es.length, linePairs es, K) := by
  have h : es.zipIdx.Pairwise fun p q => p.2 ≠ q.2 :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd es)
  refine ⟨List.nodup_flatMap.mpr ⟨fun p _ => List.nodup_flatMap.mpr ⟨fun q _ => ?_, ?_⟩, ?_⟩, ?_⟩
  · split <;> simp
  · exact h.imp fun hne => by simp only [Function.onFun, List.disjoint_left]; grind
  · exact h.imp fun hne => by
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap]; grind
  · rintro ⟨i, j⟩ hm
    obtain ⟨hij, hi, hj, -⟩ := mem_linePairs.mp hm
    exact ⟨hi, hj, hij.ne, fun hm' => hij.not_gt (mem_linePairs.mp hm').1⟩

/-- The graph of `linePairs es` joins distinct positions whose entries share an endpoint. -/
public theorem linePairs_adj (es : List (ℕ × ℕ)) (i j : Fin es.length) :
    (edgeGraph es.length (linePairs es)).Adj i j ↔ i ≠ j ∧
      (es[i].1 = es[j].1 ∨ es[i].1 = es[j].2 ∨ es[i].2 = es[j].1 ∨ es[i].2 = es[j].2) := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_linePairs]
  refine and_congr_right fun hne => ?_
  have := Fin.val_ne_of_ne hne
  grind

/-- For a simple edge list `es`, the graph of `linePairs es` is isomorphic to the line graph of the
graph of `es`, by sending each position to the edge listed there. -/
public theorem exists_linePairs_iso {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (h : GraphColoring.WellFormed (n, es, K)) :
    ∃ φ : edgeGraph es.length (linePairs es) ≃g (edgeGraph n es).lineGraph,
      ∀ i, (φ i).val.map Fin.val = s(es[i].1, es[i].2) := by
  obtain ⟨hd, he⟩ := h
  have hm (i : Fin es.length) := he _ (List.getElem_mem i.isLt)
  let f (i : Fin es.length) : (edgeGraph n es).edgeSet :=
    ⟨s(⟨es[i].1, (hm i).1⟩, ⟨es[i].2, (hm i).2.1⟩), fun h => (hm i).2.2.1 (congrArg Fin.val h),
      .inl (List.getElem_mem i.isLt)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have hs := (hm j).2.2.2
      have hi := List.getElem_mem i.isLt
      have hij' : i.val = j.val ↔ es[i] = es[j] := hd.getElem_inj_iff.symm
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simp only [Fin.mk.injEq] at h₁ h₂ <;> grind
    · rintro ⟨e, he⟩
      induction e with | _ a b
      rcases he.2 with h | h <;> obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
      · exact ⟨⟨i, hi⟩, Subtype.ext (by simp [f, h])⟩
      · exact ⟨⟨i, hi⟩, Subtype.ext (by simp [f, h, Sym2.eq_swap])⟩
  refine ⟨⟨.ofBijective f hf, fun {i j} => ?_⟩, fun i => rfl⟩
  rw [linePairs_adj, SimpleGraph.lineGraph_adj_iff_exists]
  refine and_congr hf.1.ne_iff ?_
  simp [f, or_and_right, exists_or, or_assoc]

/-- For a simple edge list `es`, the graph of `linePairs es` can be colored with `c` colors exactly
when the line graph of the graph of `es` can. -/
public theorem linePairs_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (h : GraphColoring.WellFormed (n, es, K)) (c : ℕ) :
    GraphColoring.GraphColoringFeasible (es.length, linePairs es, c) ↔
      (edgeGraph n es).lineGraph.Colorable c := by
  obtain ⟨φ, -⟩ := exists_linePairs_iso h
  change (edgeGraph es.length (linePairs es)).Colorable c ↔ _
  exact ⟨fun h => h.of_hom φ.symm, fun h => h.of_hom φ⟩

/-! ### Polynomial-time tests -/

section Poly

open PolyRaw

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp natLt

private theorem polyAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∧ q a) :=
  (boolOp (· && ·) hp hq).congr fun _ => (Bool.decide_and _ _).symm

private theorem polyOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : PolyRaw fun a => decide (p a)) (hq : PolyRaw fun a => decide (q a)) :
    PolyRaw fun a => decide (p a ∨ q a) :=
  (boolOp (· || ·) hp hq).congr fun _ => (Bool.decide_or _ _).symm

private theorem polyCountP {l : α → List δ} {p : α → δ → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun a : α × δ => p a.1 a.2) : PolyRaw fun a => (l a).countP (p a) := by
  refine ((listFlatMap (f := fun a d => if p a d then [d] else []) hl
    (hp.ite snd.singleton nil)).comp length).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons d l ih => cases h : p a d <;> simp [h, ih]

/-- The map `linePairs` is computable in polynomial time. -/
public theorem polyRaw_linePairs : PolyRaw linePairs := by
  let t (p q : (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
    if p.2 < q.2 ∧ (p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 ∨ p.1.2 = q.1.1 ∨ p.1.2 = q.1.2) then
      [(p.2, q.2)] else []
  have ht : PolyRaw fun a : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => t a.1 a.2 := by
    have h₁ := (fst (α := (ℕ × ℕ) × ℕ) (β := (ℕ × ℕ) × ℕ)).comp fst
    have h₂ := (snd (α := (ℕ × ℕ) × ℕ) (β := (ℕ × ℕ) × ℕ)).comp fst
    have h₃ := (fst (α := (ℕ × ℕ) × ℕ) (β := (ℕ × ℕ) × ℕ)).comp snd
    have h₄ := (snd (α := (ℕ × ℕ) × ℕ) (β := (ℕ × ℕ) × ℕ)).comp snd
    exact (ite (polyAnd (polyLt h₃ h₄) (polyOr (polyEq (h₁.comp fst) (h₂.comp fst))
      (polyOr (polyEq (h₁.comp fst) (h₂.comp snd)) (polyOr (polyEq (h₁.comp snd) (h₂.comp fst))
        (polyEq (h₁.comp snd) (h₂.comp snd)))))) (h₃.pair h₄).singleton nil).congr
      fun _ => by simp only [decide_eq_true_eq, t]
  exact listFlatMap (f := fun es p => es.zipIdx.flatMap (t p)) zipIdx
    (listFlatMap (h := fun a : List (ℕ × ℕ) × (ℕ × ℕ) × ℕ => a.1.zipIdx) (f := fun a => t a.2)
      (fst.comp zipIdx) (((fst.comp snd).pair snd).comp ht))

end Poly

/-! ### Reductions from cubic graphs -/

-- The number of entries of `es` with the endpoint `v`.
private def valence (es : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  es.countP fun f => decide (f.1 = v ∨ f.2 = v)

-- The number of entries of `es` equal to `(u, v)`.
private def copies (es : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  es.countP fun f => decide (f.1 = u ∧ f.2 = v)

-- The edge list describes a cubic graph on the given number of vertices. By the handshaking lemma,
-- the first condition leaves no vertex without an edge.
private def isCubic (i : ℕ × List (ℕ × ℕ)) : Bool :=
  decide (2 * i.2.length = 3 * i.1 ∧ i.2.countP (fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧
    copies i.2 e.1 e.2 = 1 ∧ copies i.2 e.2 e.1 = 0 ∧ valence i.2 e.1 = 3 ∧ valence i.2 e.2 = 3)) =
      i.2.length)

private theorem degree_eq_valence {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (h : GraphColoring.WellFormed (n, es, K)) (v : Fin n)
    [Fintype ((edgeGraph n es).neighborSet v)] :
    (edgeGraph n es).degree v = valence es v := by
  obtain ⟨hd, he⟩ := h
  let o (f : ℕ × ℕ) : ℕ := if f.1 = v then f.2 else f.1
  have ho : ((es.filter fun f => decide (f.1 = v.val ∨ f.2 = v.val)).map o).Nodup := by
    refine List.Nodup.map_on (fun e h₁ f h₂ h => ?_) (hd.filter _)
    have h₃ := he e (List.mem_filter.mp h₁).1
    have h₄ := he f (List.mem_filter.mp h₂).1
    grind
  rw [← SimpleGraph.card_neighborFinset_eq_degree, valence, List.countP_eq_length_filter,
    ← List.length_map o, ← List.toFinset_card_of_nodup ho, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext w
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, List.mem_toFinset, List.mem_map,
    List.mem_filter, Fin.valEmbedding_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨hne, h | h⟩, rfl⟩
    · exact ⟨_, ⟨h, .inl rfl⟩, by simp [o]⟩
    · exact ⟨_, ⟨h, .inr rfl⟩, by simp [o]; grind⟩
  · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
    have hf' := he f hf
    by_cases h : f.1 = v
    · exact ⟨⟨f.2, hf'.2.1⟩, ⟨fun e => hf'.2.2.1 (h.trans (congrArg Fin.val e)),
        .inl (by simpa [← h] using hf)⟩, by simp [o, h]⟩
    · exact ⟨⟨f.1, hf'.1⟩, ⟨fun e => h (congrArg Fin.val e).symm,
        .inr (by simpa [← hv.resolve_left h] using hf)⟩, by simp [o, h]⟩

private theorem isCubic_iff {i : ℕ × List (ℕ × ℕ)} :
    isCubic i = true ↔ CubicChromaticIndex.WellFormed i := by
  classical
  obtain ⟨n, es⟩ := i
  have hcop (u v : ℕ) : copies es u v = es.count (u, v) := by
    rw [copies, List.count_eq_countP]
    exact List.countP_congr fun f _ => by simp [Prod.ext_iff]
  have hsum (h : GraphColoring.WellFormed (n, es, 0)) :
      ∑ v, (edgeGraph n es).degree v = 2 * es.length := by
    obtain ⟨φ, -⟩ := exists_linePairs_iso h
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card,
      ← Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  simp only [isCubic, decide_eq_true_eq, List.countP_eq_length, hcop]
  constructor
  · rintro ⟨hs, he⟩
    have h : GraphColoring.WellFormed (n, es, 0) := by
      refine ⟨List.nodup_iff_count_eq_one.mpr fun e hm => (he e hm).2.2.1, fun e hm => ?_⟩
      have hn := List.count_eq_zero.mp (he e hm).2.2.2.1
      exact ⟨(he e hm).1, (he e hm).2.1, fun h =>
        hn (by rwa [show (e.2, e.1) = e from Prod.ext h.symm h]), hn⟩
    refine ⟨h, ?_⟩
    have hle (v : Fin n) (_ : v ∈ Finset.univ) : (edgeGraph n es).degree v ≤ 3 := by
      rw [degree_eq_valence h]
      by_contra hv
      obtain ⟨f, hf, hfv⟩ := List.countP_pos_iff.mp (show 0 < valence es v by omega)
      rcases of_decide_eq_true hfv with h' | h' <;> rw [← h'] at hv <;> have := he f hf <;> omega
    have := (Finset.sum_eq_sum_iff_of_le hle).mp (by simp [hsum h, hs, mul_comm])
    exact fun v => this v (Finset.mem_univ v)
  · rintro ⟨h, hr⟩
    have hd (v : Fin n) : (edgeGraph n es).degree v = 3 := hr v
    have hv (v : ℕ) (hv : v < n) : valence es v = 3 :=
      (degree_eq_valence (K := 0) h ⟨v, hv⟩).symm.trans (hd _)
    refine ⟨by simp [← hsum h, hd, mul_comm], fun e hm => ?_⟩
    obtain ⟨h₁, h₂, -, h₃⟩ := h.2 e hm
    exact ⟨h₁, h₂, List.nodup_iff_count_eq_one.mp h.1 e hm, List.count_eq_zero.mpr h₃, hv _ h₁,
      hv _ h₂⟩

private theorem polyIsCubic : PolyRaw isCubic := by
  have hn : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := PolyRaw.fst.comp .fst
  have hl : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.2 := PolyRaw.fst.comp .snd
  have hu : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.2.1 := PolyRaw.snd.comp .fst
  have hv : PolyRaw fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.2.2 := PolyRaw.snd.comp .snd
  have hc : PolyRaw fun i : ℕ × List (ℕ × ℕ) => i.2.length := PolyRaw.snd.comp .length
  have hval {g : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ → ℕ} (hg : PolyRaw g) :
      PolyRaw fun a => valence a.1.2 (g a) :=
    polyCountP hl (polyOr (polyEq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hg))
      (polyEq (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hg)))
  have hcop {g h : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ → ℕ} (hg : PolyRaw g) (hh : PolyRaw h) :
      PolyRaw fun a => copies a.1.2 (g a) (h a) :=
    polyCountP hl (polyAnd (polyEq (PolyRaw.snd.comp .fst) (PolyRaw.fst.comp hg))
      (polyEq (PolyRaw.snd.comp .snd) (PolyRaw.fst.comp hh)))
  exact polyAnd (polyEq (((PolyRaw.const 2).pair hc).comp BinaryNatArith.natMul_raw)
    (((PolyRaw.const 3).pair .fst).comp BinaryNatArith.natMul_raw)) (polyEq (polyCountP .snd
      (polyAnd (polyLt hu hn) (polyAnd (polyLt hv hn) (polyAnd (polyEq (hcop hu hv) (.const 1))
        (polyAnd (polyEq (hcop hv hu) (.const 0)) (polyAnd (polyEq (hval hu) (.const 3))
          (polyEq (hval hv) (.const 3)))))))) hc)

/-- For a polynomial-time map `g` on edge lists, a polynomial-time map sends every bit string `x`
either to `g` of a nonempty cubic graph whose edges can be colored with three colors exactly when
`x` is a yes-instance of SAT, or to `y` for some yes-instances and to `z` for some no-instances. -/
public theorem exists_polyRaw_of_cubic {β : Type} [BitstringEncoding β]
    {g : ℕ × List (ℕ × ℕ) → β} (hg : PolyRaw g) (y z : β) :
    ∃ F : List Bool → β, PolyRaw F ∧ ∀ x,
      (satDec x = true ∧ F x = y) ∨ (satDec x = false ∧ F x = z) ∨
        ∃ n es, 0 < n ∧ 2 * es.length = 3 * n ∧ CubicChromaticIndex.WellFormed (n, es) ∧
          F x = g (n, es) ∧ (satDec x = true ↔ (edgeGraph n es).lineGraph.Colorable 3) := by
  obtain ⟨f, hf, hs⟩ := CubicChromaticIndex.satDec_polyManyOneRed_cubicChromaticIndex
  let r (i : ℕ × List (ℕ × ℕ)) : β :=
    if isCubic i then (if decide (i.1 = 0) then y else g i) else z
  have hr : PolyRaw r :=
    polyIsCubic.ite ((polyEq PolyRaw.fst (.const 0)).ite (.const y) hg) (.const z)
  refine ⟨fun x => (bitDecode (f x)).elim z r, (PolyRaw.of_bits hf).comp (.of_bits
    (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) (FrameLoop.polyDecodable_prod
        FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
          FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))) hr z)), fun x => ?_⟩
  rw [hs, CubicChromaticIndex.cubicChromaticIndexDec]
  dsimp only
  cases bitDecode (α := ℕ × List (ℕ × ℕ)) (f x) with
  | none => simp
  | some i =>
    obtain ⟨n, es⟩ := i
    by_cases hw : CubicChromaticIndex.WellFormed (n, es)
    · have hc := isCubic_iff.mpr hw
      rcases n.eq_zero_or_pos with rfl | hn
      · have : IsEmpty (CubicChromaticIndex.Graph (0, es)).edgeSet :=
          ⟨fun ⟨e, _⟩ => e.ind fun a => a.elim0⟩
        have hf : CubicChromaticIndex.CubicChromaticIndexFeasible (0, es) := .of_isEmpty _
        exact .inl ⟨by simp [hw, hf], by simp [r, hc]⟩
      · exact .inr (.inr ⟨n, es, hn, (of_decide_eq_true hc).1, hw, by simp [r, hc, hn.ne'],
          by simp only [hw, true_and, decide_eq_true_eq]; rfl⟩)
    · exact .inr (.inl ⟨by simp [hw], by simp [r, isCubic_iff, hw]⟩)

/-- SAT reduces to `L` if a polynomial-time map sends each nonempty cubic graph to a yes-instance of
`L` exactly when its edges can be colored with three colors, and `L` has a yes-instance `y` and a
no-instance `z`. -/
public theorem satDec_polyManyOneRed_of_cubic {β : Type} [BitstringEncoding β]
    {L : MetaMathlibExt.ComplexityTheory.DecisionProblem} {g : ℕ × List (ℕ × ℕ) → β}
    (hg : PolyRaw g)
    (h : ∀ n es, 0 < n → 2 * es.length = 3 * n → CubicChromaticIndex.WellFormed (n, es) →
      (L (bitEncode (g (n, es))) = true ↔ (edgeGraph n es).lineGraph.Colorable 3))
    {y z : β} (hy : L (bitEncode y) = true) (hz : L (bitEncode z) = false) :
    Cslib.Complexity.PolyManyOneRed satDec L := by
  obtain ⟨F, hF, hF'⟩ := exists_polyRaw_of_cubic hg y z
  refine ⟨fun x => bitEncode (F x), (hF.comp ⟨bitEncode,
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩).isPolyTime,
    fun x => ?_⟩
  rcases hF' x with ⟨hx, h'⟩ | ⟨hx, h'⟩ | ⟨n, es, hn, hs, hw, h', hx⟩ <;> dsimp only <;> rw [h']
  · rw [hx, hy]
  · rw [hx, hz]
  · rw [Bool.eq_iff_iff, hx, h n es hn hs hw]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberLineGraphs
