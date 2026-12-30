/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to 3-COLORABILITY OF C6-FREE GRAPHS

This module proves `satDec_polyManyOneRed_threeColorabilityC6Free`: SAT has a polynomial-time
many-one reduction to 3-COLORABILITY restricted to graphs with no induced cycle on 6 vertices.
The reduction is derived here. The sources of the problem are listed in
`CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs`, and membership in NP is proved in
`CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance Graph)
open GraphColoring.Hardness GraphColoring.Transducer

variable {n : ℕ} {es : List (ℕ × ℕ)}

private theorem gad_eq_flatMap (c : ℕ) (es : List (ℕ × ℕ)) :
    gad c es = es.zipIdx.flatMap fun e => gadget e.1.1 e.1.2 (c + 3 * e.2) := by
  suffices h : ∀ k, gad (c + 3 * k) es =
      (es.zipIdx k).flatMap fun e => gadget e.1.1 e.1.2 (c + 3 * e.2) from h 0
  induction es with
  | nil => exact fun _ => rfl
  | cons e es ih =>
    intro k
    rw [List.zipIdx_cons, List.flatMap_cons, ← ih (k + 1)]
    rfl

/-! ### Induced six-cycles in the gadget graph -/

-- The graph with edge list `gad n es`, on all natural numbers. The edge at position `i` of `es`
-- has the gadget vertices `n + 3 * i`, `n + 3 * i + 1` and `n + 3 * i + 2`.
private def gadGraph (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph ℕ :=
  .fromRel fun x y => (x, y) ∈ gad n es

private theorem adj_iff {x y : ℕ} : (gadGraph n es).Adj x y ↔ x ≠ y ∧
    ∃ i, ∃ h : i < es.length, (x, y) ∈ gadget es[i].1 es[i].2 (n + 3 * i) ∨
      (y, x) ∈ gadget es[i].1 es[i].2 (n + 3 * i) := by
  simp only [gadGraph, SimpleGraph.fromRel_adj, gad_eq_flatMap, List.mem_flatMap, Prod.exists,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
  grind

-- A gadget vertex `y` is adjacent only to one endpoint of its edge and to the other two vertices
-- of its gadget.
private theorem neighbor (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {x y : ℕ}
    (h : (gadGraph n es).Adj x y) (hy : n ≤ y) : ∃ i, ∃ h : i < es.length,
      (y = n + 3 * i ∧ (x = es[i].1 ∨ x = n + 3 * i + 1 ∨ x = n + 3 * i + 2)) ∨
      (y = n + 3 * i + 1 ∧ (x = es[i].1 ∨ x = n + 3 * i ∨ x = n + 3 * i + 2)) ∨
      (y = n + 3 * i + 2 ∧ (x = es[i].2 ∨ x = n + 3 * i ∨ x = n + 3 * i + 1)) := by
  obtain ⟨-, i, hi, h⟩ := adj_iff.mp h
  have := hb _ (List.getElem_mem hi)
  simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  exact ⟨i, hi, by omega⟩

-- On an induced six-cycle, the neighbors of `n + 3 * i` and of `n + 3 * i + 1` are the first
-- endpoint of the edge and `n + 3 * i + 2`. Those of `n + 3 * i + 2` are the second endpoint and
-- one of `n + 3 * i` and `n + 3 * i + 1`.
private theorem passes (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : SimpleGraph.cycleGraph 6 ↪g gadGraph n es) (s : Fin 6) (hs : n ≤ f (s + 1)) :
    ∃ i, ∃ h : i < es.length,
      ((f (s + 1) = n + 3 * i ∨ f (s + 1) = n + 3 * i + 1) ∧
        (f s = es[i].1 ∧ f (s + 2) = n + 3 * i + 2 ∨
          f (s + 2) = es[i].1 ∧ f s = n + 3 * i + 2)) ∨
      (f (s + 1) = n + 3 * i + 2 ∧
        (f s = es[i].2 ∧ (f (s + 2) = n + 3 * i ∨ f (s + 2) = n + 3 * i + 1) ∨
          f (s + 2) = es[i].2 ∧ (f s = n + 3 * i ∨ f s = n + 3 * i + 1))) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ : (SimpleGraph.cycleGraph 6).Adj s (s + 1) ∧
      (SimpleGraph.cycleGraph 6).Adj (s + 2) (s + 1) ∧
      ¬ (SimpleGraph.cycleGraph 6).Adj s (s + 2) ∧ s ≠ s + 2 := by
    clear hs; decide +revert
  rw [← f.map_adj_iff] at h₁ h₂ h₃
  rw [← f.injective.ne_iff] at h₄
  obtain ⟨i, hi, h⟩ := neighbor hb h₁ hs
  obtain ⟨j, hj, h'⟩ := neighbor hb h₂ hs
  obtain rfl : i = j := by omega
  have e := fun h => h₃ (adj_iff.mpr ⟨h₄, i, hi, h⟩)
  simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at e
  refine ⟨i, hi, ?_⟩
  grind (splits := 20)

-- Three steps along an induced six-cycle lead from one endpoint of an edge of `es` to the other,
-- through the vertex `n + 3 * i + 2` of its gadget.
private theorem crosses (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (f : SimpleGraph.cycleGraph 6 ↪g gadGraph n es) (s : Fin 6) (hs : f s < n) :
    ∃ i, ∃ h : i < es.length,
      (f s = es[i].1 ∧ f (s + 2) = n + 3 * i + 2 ∧ f (s + 3) = es[i].2) ∨
      (f s = es[i].2 ∧ f (s + 1) = n + 3 * i + 2 ∧ f (s + 3) = es[i].1) := by
  obtain ⟨h₀, h₁, h₂⟩ : (SimpleGraph.cycleGraph 6).Adj s (s + 1) ∧ s + 1 + 1 = s + 2 ∧
      s + 1 + 2 = s + 3 := by
    clear hs; decide +revert
  have hf : n ≤ f (s + 1) := by
    obtain ⟨-, i, hi, h⟩ := adj_iff.mp (f.map_adj_iff.mpr h₀)
    simp only [gadget, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  obtain ⟨i, hi, h⟩ := passes hb f s hf
  have := hb _ (List.getElem_mem hi)
  obtain ⟨j, hj, h'⟩ := passes hb f (s + 1) (by rw [h₁]; omega)
  rw [h₁, h₂] at h'
  obtain rfl : i = j := by omega
  exact ⟨i, hi, by omega⟩

private theorem not_isIndContained_target (hw : GraphColoring.WellFormed (n, es, 3)) :
    ¬ (SimpleGraph.cycleGraph 6).IsIndContained (Graph (target n es)) := by
  rintro ⟨g⟩
  have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩
  let f : SimpleGraph.cycleGraph 6 ↪g gadGraph n es :=
    ⟨⟨fun s => (g s).val, Fin.val_injective.comp g.injective⟩, fun {s t} => by
      rw [← g.map_adj_iff]
      simp [gadGraph, Graph, edgeGraph, target, Fin.ext_iff]⟩
  obtain ⟨s, hs⟩ : ∃ s, f s < n := by
    by_contra! h
    obtain ⟨i, hi, h'⟩ := passes hb f 0 (h _)
    have := hb _ (List.getElem_mem hi)
    have := h 0
    have := h (0 + 2)
    omega
  obtain ⟨h₀, h₁, h₂⟩ : s + 3 + 3 = s ∧ s + 2 ≠ s + 3 + 1 ∧ s + 1 ≠ s + 3 + 2 := by
    clear hs; decide +revert
  rw [← f.injective.ne_iff] at h₁ h₂
  -- The two halves of the cycle run through the gadgets of two edges with the same endpoints. In a
  -- simple list these are the same edge, whose vertex `n + 3 * i + 2` then occurs twice.
  obtain ⟨i, hi, h⟩ := crosses hb f s hs
  have hi' := hw.2 _ (List.getElem_mem hi)
  obtain ⟨j, hj, h'⟩ := crosses hb f (s + 3) (by omega)
  rw [h₀] at h'
  by_cases hij : es[i] = es[j]
  · obtain rfl := hw.1.getElem_inj_iff.mp hij
    omega
  · rw [Prod.ext_iff] at hij
    have e : es[j] = (es[i].2, es[i].1) := Prod.ext (by omega) (by omega)
    exact hi'.2.2.2 (e ▸ List.getElem_mem hj)

/-! ### Polynomial time -/

open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const singleton cons listFlatMapIdx)

private theorem polyTarget : PolyRaw fun i : GraphColoringInstance => target i.1 i.2.1 := by
  have hgad : PolyRaw fun i : GraphColoringInstance => gad i.1 i.2.1 := by
    refine (listFlatMapIdx (h := fun i : GraphColoringInstance => i.2.1)
      (f := fun i e => gadget e.1.1 e.1.2 (i.1 + 3 * e.2)) snd_fst ?_).congr
        fun i => (gad_eq_flatMap i.1 i.2.1).symm
    have hu : PolyRaw fun p : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => p.2.1.1 :=
      snd_fst.comp fst
    have hv : PolyRaw fun p : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => p.2.1.2 :=
      snd_fst.comp snd
    have hc : PolyRaw fun p : GraphColoringInstance × ((ℕ × ℕ) × ℕ) => p.1.1 + 3 * p.2.2 :=
      natAdd (fst.comp fst) (natMul (const 3) snd_snd)
    have hc₁ := natAdd hc (const 1)
    have hc₂ := natAdd hc (const 2)
    exact cons (pair hu hc) (cons (pair hu hc₁) (cons (pair hc hc₁) (cons (pair hc₂ hc)
      (cons (pair hc₂ hc₁) (singleton (pair hc₂ hv))))))
  exact pair (natAdd fst (natMul (const 3) (snd_fst.comp PolyRaw.length))) (pair hgad (const 3))

/-! ### The reduction -/

private theorem dec_target (hw : GraphColoring.WellFormed (n, es, 3)) :
    threeColorabilityC6FreeDec (bitEncode (target n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  have ht := wellFormed_target fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩
  simp only [threeColorabilityC6FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right ⟨ht, rfl, not_isIndContained_target hw⟩]
  exact colorable_target_iff fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩

/-- **SAT reduces to 3-COLORABILITY OF C6-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Kamiński and Lozin (2007),
Theorem 2.3; Král', Kratochvíl, Tuza and Woeginger (2001). -/
public theorem satDec_polyManyOneRed_threeColorabilityC6Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityC6FreeDec := by
  obtain ⟨F, hF, henc⟩ := polyTarget
  refine ⟨F ∘ convF ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_convF).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  -- The first replacement gives a simple edge list, the second a graph with no induced six-cycle.
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, convF_encodeE,
    henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr]
  exact ((dec_target (wellFormed_target hr)).trans (colorable_target_iff hb)).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
