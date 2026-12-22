/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.NPClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS belongs to NP

This module proves `threeColorabilityK15TriangleFree_mem_NP`.

An instance `(n, E, K)` of the problem is an instance of GRAPH K-COLORABILITY with `K = 3` whose
graph has no triangle and no induced star `K_{1,5}`. On a well-formed edge list `E`, both
conditions are read from the edges alone:

* the graph has a triangle exactly when there are edges `(a, b)`, `e₂` and `e₃` in `E` such that
  `e₂` joins `a` to a vertex `c` and `e₃` joins `b` to `c` (`cliqueFree_iff`);
* a triangle-free graph contains an induced `K_{1,5}` exactly when five distinct edges of `E`
  share an endpoint, since the neighbors of a vertex in a triangle-free graph are pairwise
  non-adjacent (`not_isIndContained_iff`).

Both checks run on the raw input, as nested loops over the frames of the edge list
(`Cslib.Complexity.PolynomialEncoding.FrameLoop`), so their conjunction `classTest` is
polynomial-time on every bit string (`polyClassTest`). The problem is the intersection of
`fixedKColorabilityDec 3`, which belongs to NP (`FixedKColorability.fixedKColorabilityDec_mem_NP`),
with this test (`dec_eq`), so it belongs to NP
(`MetaMathlibExt.ComplexityTheory.inf_mem_NP_of_mem_P`).

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance Graph)

/-! ### The checks on decoded edge lists -/

-- Edges `p₁ = (a, b)`, `p₂` and `p₃` close a triangle: `p₂` joins `a` to some `c`, and `p₃`
-- joins `b` to `c`.
private def tri (p₁ p₂ p₃ : ℕ × ℕ) : Bool :=
  (decide (p₂.1 = p₁.1) && ((decide (p₃.1 = p₁.2) && decide (p₃.2 = p₂.2)) ||
      (decide (p₃.1 = p₂.2) && decide (p₃.2 = p₁.2)))) ||
    (decide (p₂.2 = p₁.1) && ((decide (p₃.1 = p₁.2) && decide (p₃.2 = p₂.1)) ||
      (decide (p₃.1 = p₂.1) && decide (p₃.2 = p₁.2))))

-- Two edges are different pairs.
private def pairNe (p q : ℕ × ℕ) : Bool := !(decide (p.1 = q.1) && decide (p.2 = q.2))

-- An edge has the endpoint `v`.
private def inc (v : ℕ) (p : ℕ × ℕ) : Bool := decide (p.1 = v) || decide (p.2 = v)

-- Five pairwise different edges with a common endpoint, which is an endpoint of the first.
private def star (p₁ p₂ p₃ p₄ p₅ : ℕ × ℕ) : Bool :=
  (pairNe p₁ p₂ && pairNe p₁ p₃ && pairNe p₁ p₄ && pairNe p₁ p₅ && pairNe p₂ p₃ &&
      pairNe p₂ p₄ && pairNe p₂ p₅ && pairNe p₃ p₄ && pairNe p₃ p₅ && pairNe p₄ p₅) &&
    ((inc p₁.1 p₂ && inc p₁.1 p₃ && inc p₁.1 p₄ && inc p₁.1 p₅) ||
      (inc p₁.2 p₂ && inc p₁.2 p₃ && inc p₁.2 p₄ && inc p₁.2 p₅))

/-! ### The checks on raw bit strings -/

-- The edge that the raw pair `e` encodes.
private def edgeOf (e : List Bool) : ℕ × ℕ := (decodeNat (firstFrame e), decodeNat (afterFrame e))

-- The raw edge list of a raw instance `(n, E, K)`.
private def edges (x : List Bool) : List Bool := firstFrame (afterFrame x)

-- Innermost loop of the triangle check, on `c = delimit e₂ ++ delimit e₁ ++ E`.
private def triL3 (c e₃ : List Bool) : Bool :=
  !tri (edgeOf (firstFrame (afterFrame c))) (edgeOf (firstFrame c)) (edgeOf e₃)

-- Middle loop of the triangle check, on `c = delimit e₁ ++ E`.
private def triL2 (c e₂ : List Bool) : Bool := allF triL3 (delimit e₂ ++ c) (afterFrame c)

-- Outer loop of the triangle check, on `c = E`.
private def triL1 (c e₁ : List Bool) : Bool := allF triL2 (delimit e₁ ++ c) c

-- No three edges of the raw edge list close a triangle.
private def triangleTest (x : List Bool) : Bool := allF triL1 (edges x) (edges x)

-- Innermost loop of the star check, on `c = delimit e₄ ++ delimit e₃ ++ delimit e₂ ++
-- delimit e₁ ++ E`.
private def starL5 (c e₅ : List Bool) : Bool :=
  !star (edgeOf (firstFrame (afterFrame (afterFrame (afterFrame c)))))
    (edgeOf (firstFrame (afterFrame (afterFrame c)))) (edgeOf (firstFrame (afterFrame c)))
    (edgeOf (firstFrame c)) (edgeOf e₅)

-- The outer loops of the star check: each puts its edge in front of the edges `c` holds, and
-- loops over the edge list `E` at the end of `c`.
private def starL4 (c e₄ : List Bool) : Bool :=
  allF starL5 (delimit e₄ ++ c) (afterFrame (afterFrame (afterFrame c)))

private def starL3 (c e₃ : List Bool) : Bool :=
  allF starL4 (delimit e₃ ++ c) (afterFrame (afterFrame c))

private def starL2 (c e₂ : List Bool) : Bool := allF starL3 (delimit e₂ ++ c) (afterFrame c)

private def starL1 (c e₁ : List Bool) : Bool := allF starL2 (delimit e₁ ++ c) c

-- No five edges of the raw edge list are pairwise different and share an endpoint.
private def starTest (x : List Bool) : Bool := allF starL1 (edges x) (edges x)

-- The class test: no triangle and no five edges with a common endpoint.
private def classTest (x : List Bool) : Bool := triangleTest x && starTest x

/-! ### The raw checks read the decoded edge list -/

private theorem edgeOf_eq {e : List Bool} {p : ℕ × ℕ} (h : bitDecode e = some p) :
    edgeOf e = p := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem triangleTest_eq {x : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) (edges x) = some es) :
    triangleTest x = es.all fun p₁ => es.all fun p₂ => es.all fun p₃ => !tri p₁ p₂ p₃ := by
  refine allF_decode hE fun e₁ p₁ h₁ => ?_
  refine allF_decode hE fun e₂ p₂ h₂ => ?_
  simp only [triL2, afterFrame_delimit]
  refine allF_decode hE fun e₃ p₃ h₃ => ?_
  simp only [triL3, firstFrame_delimit, afterFrame_delimit, edgeOf_eq h₁, edgeOf_eq h₂,
    edgeOf_eq h₃]

private theorem starTest_eq {x : List Bool} {es : List (ℕ × ℕ)}
    (hE : bitDecode (α := List (ℕ × ℕ)) (edges x) = some es) :
    starTest x = es.all fun p₁ => es.all fun p₂ => es.all fun p₃ => es.all fun p₄ =>
      es.all fun p₅ => !star p₁ p₂ p₃ p₄ p₅ := by
  refine allF_decode hE fun e₁ p₁ h₁ => ?_
  refine allF_decode hE fun e₂ p₂ h₂ => ?_
  simp only [starL2, afterFrame_delimit]
  refine allF_decode hE fun e₃ p₃ h₃ => ?_
  simp only [starL3, afterFrame_delimit]
  refine allF_decode hE fun e₄ p₄ h₄ => ?_
  simp only [starL4, afterFrame_delimit]
  refine allF_decode hE fun e₅ p₅ h₅ => ?_
  simp only [starL5, firstFrame_delimit, afterFrame_delimit, edgeOf_eq h₁, edgeOf_eq h₂,
    edgeOf_eq h₃, edgeOf_eq h₄, edgeOf_eq h₅]

/-! ### The raw checks are polynomial-time -/

private theorem polyTri {f g h : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hh : IsPolyTime h) :
    IsPolyTime fun s => tri (edgeOf (f s)) (edgeOf (g s)) (edgeOf (h s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (hg.comp hF) (hf.comp hF))
      (combine Bool.or
        (combine Bool.and (polyNatEq (hh.comp hF) (hf.comp hA))
          (polyNatEq (hh.comp hA) (hg.comp hA)))
        (combine Bool.and (polyNatEq (hh.comp hF) (hg.comp hA))
          (polyNatEq (hh.comp hA) (hf.comp hA)))))
    (combine Bool.and (polyNatEq (hg.comp hA) (hf.comp hF))
      (combine Bool.or
        (combine Bool.and (polyNatEq (hh.comp hF) (hf.comp hA))
          (polyNatEq (hh.comp hA) (hg.comp hF)))
        (combine Bool.and (polyNatEq (hh.comp hF) (hg.comp hF))
          (polyNatEq (hh.comp hA) (hf.comp hA)))))

private theorem polyPairNe {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun s => pairNe (edgeOf (f s)) (edgeOf (g s)) :=
  polyNotB (combine Bool.and (polyNatEq (hf.comp polyFirstFrame) (hg.comp polyFirstFrame))
    (polyNatEq (hf.comp polyAfterFrame) (hg.comp polyAfterFrame)))

private theorem polyInc {v g : List Bool → List Bool} (hv : IsPolyTime v) (hg : IsPolyTime g) :
    IsPolyTime fun s => inc (decodeNat (v s)) (edgeOf (g s)) :=
  combine Bool.or (polyNatEq (hg.comp polyFirstFrame) hv) (polyNatEq (hg.comp polyAfterFrame) hv)

private theorem polyStar {f₁ f₂ f₃ f₄ f₅ : List Bool → List Bool} (h₁ : IsPolyTime f₁)
    (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) (h₄ : IsPolyTime f₄) (h₅ : IsPolyTime f₅) :
    IsPolyTime fun s =>
      star (edgeOf (f₁ s)) (edgeOf (f₂ s)) (edgeOf (f₃ s)) (edgeOf (f₄ s)) (edgeOf (f₅ s)) := by
  have hu := h₁.comp polyFirstFrame
  have hv := h₁.comp polyAfterFrame
  have d := combine Bool.and (polyPairNe h₁ h₂) (polyPairNe h₁ h₃)
  have d := combine Bool.and d (polyPairNe h₁ h₄)
  have d := combine Bool.and d (polyPairNe h₁ h₅)
  have d := combine Bool.and d (polyPairNe h₂ h₃)
  have d := combine Bool.and d (polyPairNe h₂ h₄)
  have d := combine Bool.and d (polyPairNe h₂ h₅)
  have d := combine Bool.and d (polyPairNe h₃ h₄)
  have d := combine Bool.and d (polyPairNe h₃ h₅)
  have d := combine Bool.and d (polyPairNe h₄ h₅)
  have a := combine Bool.and (polyInc hu h₂) (polyInc hu h₃)
  have a := combine Bool.and a (polyInc hu h₄)
  have a := combine Bool.and a (polyInc hu h₅)
  have b := combine Bool.and (polyInc hv h₂) (polyInc hv h₃)
  have b := combine Bool.and b (polyInc hv h₄)
  have b := combine Bool.and b (polyInc hv h₅)
  exact combine Bool.and d (combine Bool.or a b)

private theorem polyTriangleTest : IsPolyTime triangleTest := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have l3 : IsPolyTime fun s => triL3 (firstFrame s) (afterFrame s) :=
    polyNotB (polyTri ((hF.comp hA).comp hF) (hF.comp hF) hA)
  have l2 : IsPolyTime fun s => triL2 (firstFrame s) (afterFrame s) :=
    polyAllF l3 (polyPack hA hF) (hF.comp hA)
  have l1 : IsPolyTime fun s => triL1 (firstFrame s) (afterFrame s) :=
    polyAllF l2 (polyPack hA hF) hF
  exact polyAllF l1 (hA.comp hF) (hA.comp hF)

private theorem polyStarTest : IsPolyTime starTest := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have l5 : IsPolyTime fun s => starL5 (firstFrame s) (afterFrame s) :=
    polyNotB (polyStar ((((hF.comp hA).comp hA).comp hA).comp hF) (((hF.comp hA).comp hA).comp hF)
      ((hF.comp hA).comp hF) (hF.comp hF) hA)
  have l4 : IsPolyTime fun s => starL4 (firstFrame s) (afterFrame s) :=
    polyAllF l5 (polyPack hA hF) (((hF.comp hA).comp hA).comp hA)
  have l3 : IsPolyTime fun s => starL3 (firstFrame s) (afterFrame s) :=
    polyAllF l4 (polyPack hA hF) ((hF.comp hA).comp hA)
  have l2 : IsPolyTime fun s => starL2 (firstFrame s) (afterFrame s) :=
    polyAllF l3 (polyPack hA hF) (hF.comp hA)
  have l1 : IsPolyTime fun s => starL1 (firstFrame s) (afterFrame s) :=
    polyAllF l2 (polyPack hA hF) hF
  exact polyAllF l1 (hA.comp hF) (hA.comp hF)

private theorem polyClassTest : IsPolyTime classTest :=
  combine Bool.and polyTriangleTest polyStarTest

/-! ### Triangles -/

private theorem adj_iff {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ} {u v : Fin n} :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) :=
  Iff.rfl

private theorem wf_edge {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) {a b : ℕ} (h : (a, b) ∈ es) :
    a < n ∧ b < n ∧ a ≠ b ∧ (b, a) ∉ es :=
  hw.2 _ h

-- Three edges joining three vertices pairwise give a triangle.
private theorem not_cliqueFree_of_edges {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) {a b c : ℕ} (hab : (a, b) ∈ es)
    (hac : (a, c) ∈ es ∨ (c, a) ∈ es) (hbc : (b, c) ∈ es ∨ (c, b) ∈ es) :
    ¬ (Graph (n, es, K)).CliqueFree 3 := by
  obtain ⟨ha, hb, hne, -⟩ := wf_edge hw hab
  have hc : c < n ∧ a ≠ c := by
    rcases hac with h | h
    · exact ⟨(wf_edge hw h).2.1, (wf_edge hw h).2.2.1⟩
    · exact ⟨(wf_edge hw h).1, Ne.symm (wf_edge hw h).2.2.1⟩
  have hbc' : b ≠ c := by
    rcases hbc with h | h
    · exact (wf_edge hw h).2.2.1
    · exact Ne.symm (wf_edge hw h).2.2.1
  intro hcf
  apply hcf {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc.1⟩}
  rw [SimpleGraph.is3Clique_triple_iff]
  refine ⟨adj_iff.2 ⟨?_, Or.inl hab⟩, adj_iff.2 ⟨?_, hac⟩, adj_iff.2 ⟨?_, hbc⟩⟩
  · simpa [Fin.ext_iff] using hne
  · simpa [Fin.ext_iff] using hc.2
  · simpa [Fin.ext_iff] using hbc'

-- On a well-formed instance, the graph is triangle-free exactly when no three edges close a
-- triangle.
private theorem cliqueFree_iff {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) :
    (Graph (n, es, K)).CliqueFree 3 ↔
      ∀ p₁ ∈ es, ∀ p₂ ∈ es, ∀ p₃ ∈ es, tri p₁ p₂ p₃ = false := by
  constructor
  · intro hcf p₁ h₁ p₂ h₂ p₃ h₃
    obtain ⟨a, b⟩ := p₁
    obtain ⟨x₂, y₂⟩ := p₂
    obtain ⟨x₃, y₃⟩ := p₃
    refine Bool.eq_false_iff.2 fun ht => ?_
    simp only [tri, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact not_cliqueFree_of_edges hw h₁ (Or.inl h₂) (Or.inl h₃) hcf
    · exact not_cliqueFree_of_edges hw h₁ (Or.inl h₂) (Or.inr h₃) hcf
    · exact not_cliqueFree_of_edges hw h₁ (Or.inr h₂) (Or.inl h₃) hcf
    · exact not_cliqueFree_of_edges hw h₁ (Or.inr h₂) (Or.inr h₃) hcf
  · intro h t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    have key : ∀ {a b c : ℕ}, (a, b) ∈ es → ((a, c) ∈ es ∨ (c, a) ∈ es) →
        ((b, c) ∈ es ∨ (c, b) ∈ es) → False := by
      intro a b c hab hac hbc
      rcases hac with h₂ | h₂ <;> rcases hbc with h₃ | h₃ <;>
        exact absurd (h _ hab _ h₂ _ h₃) (by simp [tri])
    rcases (adj_iff.1 hxy).2 with h₁ | h₁
    · exact key h₁ (adj_iff.1 hxz).2 (adj_iff.1 hyz).2
    · exact key h₁ (adj_iff.1 hyz).2 (adj_iff.1 hxz).2

/-! ### Induced stars -/

-- A vertex adjacent to five vertices that are pairwise non-adjacent is the center of an induced
-- `K_{1,5}`.
private theorem isIndContained_starGraph {W : Type*} {G : SimpleGraph W} (c : W)
    (g : Fin 5 → W) (hg : Function.Injective g) (hc : ∀ k, g k ≠ c)
    (hadj : ∀ k, G.Adj c (g k)) (hnadj : ∀ j k, ¬ G.Adj (g j) (g k)) :
    (SimpleGraph.starGraph (0 : Fin 6)).IsIndContained G := by
  refine ⟨⟨⟨Fin.cons c g, Fin.cons_injective_of_injective ?_ hg⟩, ?_⟩⟩
  · rintro ⟨k, hk⟩
    exact hc k hk
  · intro a b
    rw [SimpleGraph.starGraph_adj]
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [hadj, hnadj, (hadj _).symm, Fin.succ_ne_zero, eq_comm (a := (0 : Fin 6))]

-- The endpoint of an edge other than `v`.
private def other (v : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 = v then p.2 else p.1

private theorem other_spec {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) {v : ℕ} {p : ℕ × ℕ} (hp : p ∈ es)
    (hv : inc v p = true) :
    (p = (v, other v p) ∨ p = (other v p, v)) ∧ v < n ∧ other v p < n ∧ other v p ≠ v := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb, hab, -⟩ := wf_edge hw hp
  simp only [inc, Bool.or_eq_true, decide_eq_true_eq] at hv
  by_cases h : a = v
  · subst h
    simp [other, ha, hb, Ne.symm hab]
  · obtain rfl : b = v := hv.resolve_left h
    simp [other, h, ha, hb]

private theorem other_ne {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) {v : ℕ} {p q : ℕ × ℕ} (hp : p ∈ es)
    (hq : q ∈ es) (hvp : inc v p = true) (hvq : inc v q = true) (hpq : p ≠ q) :
    other v p ≠ other v q := by
  intro h
  have hp' := (other_spec hw hp hvp).1
  have hq' := (other_spec hw hq hvq).1
  rw [← h] at hq'
  generalize other v p = w at hp' hq'
  rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
  · exact hpq rfl
  · exact (wf_edge hw hp).2.2.2 hq
  · exact (wf_edge hw hp).2.2.2 hq
  · exact hpq rfl

private theorem pairNe_eq_true {p q : ℕ × ℕ} : pairNe p q = true ↔ p ≠ q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [pairNe, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, ne_eq, Prod.mk.injEq]
  tauto

-- Five pairwise different edges with a common endpoint in a triangle-free graph give an induced
-- `K_{1,5}`.
private theorem isIndContained_of_star {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) (hcf : (Graph (n, es, K)).CliqueFree 3)
    {p₁ p₂ p₃ p₄ p₅ : ℕ × ℕ} (h₁ : p₁ ∈ es) (h₂ : p₂ ∈ es) (h₃ : p₃ ∈ es) (h₄ : p₄ ∈ es)
    (h₅ : p₅ ∈ es) (hs : star p₁ p₂ p₃ p₄ p₅ = true) :
    (SimpleGraph.starGraph (0 : Fin 6)).IsIndContained (Graph (n, es, K)) := by
  simp only [star, Bool.and_eq_true, Bool.or_eq_true, pairNe_eq_true, and_assoc] at hs
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45, hinc⟩ := hs
  obtain ⟨v, i₁, i₂, i₃, i₄, i₅⟩ : ∃ v, inc v p₁ = true ∧ inc v p₂ = true ∧ inc v p₃ = true ∧
      inc v p₄ = true ∧ inc v p₅ = true := by
    rcases hinc with ⟨i₂, i₃, i₄, i₅⟩ | ⟨i₂, i₃, i₄, i₅⟩
    · exact ⟨p₁.1, by simp [inc], i₂, i₃, i₄, i₅⟩
    · exact ⟨p₁.2, by simp [inc], i₂, i₃, i₄, i₅⟩
  obtain ⟨o₁, hv, l₁, n₁⟩ := other_spec hw h₁ i₁
  obtain ⟨o₂, -, l₂, n₂⟩ := other_spec hw h₂ i₂
  obtain ⟨o₃, -, l₃, n₃⟩ := other_spec hw h₃ i₃
  obtain ⟨o₄, -, l₄, n₄⟩ := other_spec hw h₄ i₄
  obtain ⟨o₅, -, l₅, n₅⟩ := other_spec hw h₅ i₅
  have e12 := other_ne hw h₁ h₂ i₁ i₂ d12
  have e13 := other_ne hw h₁ h₃ i₁ i₃ d13
  have e14 := other_ne hw h₁ h₄ i₁ i₄ d14
  have e15 := other_ne hw h₁ h₅ i₁ i₅ d15
  have e23 := other_ne hw h₂ h₃ i₂ i₃ d23
  have e24 := other_ne hw h₂ h₄ i₂ i₄ d24
  have e25 := other_ne hw h₂ h₅ i₂ i₅ d25
  have e34 := other_ne hw h₃ h₄ i₃ i₄ d34
  have e35 := other_ne hw h₃ h₅ i₃ i₅ d35
  have e45 := other_ne hw h₄ h₅ i₄ i₅ d45
  -- An edge on `v` is an edge from `v` to its other endpoint.
  have hedge : ∀ {p : ℕ × ℕ}, p ∈ es → (p = (v, other v p) ∨ p = (other v p, v)) →
      (v, other v p) ∈ es ∨ (other v p, v) ∈ es := by
    rintro p hp (h | h)
    · exact Or.inl (h ▸ hp)
    · exact Or.inr (h ▸ hp)
  let c : Fin n := ⟨v, hv⟩
  let g : Fin 5 → Fin n :=
    ![⟨other v p₁, l₁⟩, ⟨other v p₂, l₂⟩, ⟨other v p₃, l₃⟩, ⟨other v p₄, l₄⟩, ⟨other v p₅, l₅⟩]
  have hadj : ∀ k, (Graph (n, es, K)).Adj c (g k) := by
    intro k
    fin_cases k
    · exact adj_iff.2 ⟨by simpa [c, g, Fin.ext_iff] using n₁.symm, hedge h₁ o₁⟩
    · exact adj_iff.2 ⟨by simpa [c, g, Fin.ext_iff] using n₂.symm, hedge h₂ o₂⟩
    · exact adj_iff.2 ⟨by simpa [c, g, Fin.ext_iff] using n₃.symm, hedge h₃ o₃⟩
    · exact adj_iff.2 ⟨by simpa [c, g, Fin.ext_iff] using n₄.symm, hedge h₄ o₄⟩
    · exact adj_iff.2 ⟨by simpa [c, g, Fin.ext_iff] using n₅.symm, hedge h₅ o₅⟩
  refine isIndContained_starGraph c g ?_ ?_ hadj fun j k hjk =>
    hcf {c, g j, g k} (SimpleGraph.is3Clique_triple_iff.2 ⟨hadj j, hadj k, hjk⟩)
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [g, Fin.ext_iff]
  · intro k
    fin_cases k <;> simp_all [c, g, Fin.ext_iff]

-- An induced `K_{1,5}` gives five pairwise different edges with a common endpoint.
private theorem star_of_isIndContained {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (h : (SimpleGraph.starGraph (0 : Fin 6)).IsIndContained (Graph (n, es, K))) :
    ∃ p₁ ∈ es, ∃ p₂ ∈ es, ∃ p₃ ∈ es, ∃ p₄ ∈ es, ∃ p₅ ∈ es, star p₁ p₂ p₃ p₄ p₅ = true := by
  classical
  obtain ⟨f⟩ := h
  -- The center is `f 0` and the leaves are `f k.succ`.
  have hleaf : ∀ k : Fin 5, (Graph (n, es, K)).Adj (f 0) (f k.succ) := fun k =>
    f.map_rel_iff.2 (SimpleGraph.starGraph_adj.2 ⟨(Fin.succ_ne_zero k).symm, Or.inl rfl⟩)
  let v : ℕ := (f 0).val
  let w : Fin 5 → ℕ := fun k => (f k.succ).val
  have hw : ∀ k, w k ≠ v := fun k h => Fin.succ_ne_zero k (f.injective (Fin.ext h))
  have hwinj : ∀ j k, w j = w k → j = k := fun j k h =>
    Fin.succ_injective _ (f.injective (Fin.ext h))
  let q : Fin 5 → ℕ × ℕ := fun k => if (v, w k) ∈ es then (v, w k) else (w k, v)
  have hq : ∀ k, q k ∈ es ∧ (q k = (v, w k) ∨ q k = (w k, v)) := by
    intro k
    have he := (adj_iff.1 (hleaf k)).2
    by_cases h : (v, w k) ∈ es
    · simp [q, h]
    · have h' : (w k, v) ∈ es := he.resolve_left h
      simp [q, h, h']
  have hinc : ∀ k, inc v (q k) = true := by
    intro k
    rcases (hq k).2 with h | h <;> simp [h, inc]
  have hne : ∀ j k, j ≠ k → pairNe (q j) (q k) = true := by
    intro j k hjk
    rw [pairNe_eq_true]
    intro h
    rcases (hq j).2 with hj | hj <;> rcases (hq k).2 with hk | hk <;>
      rw [hj, hk] at h <;> simp only [Prod.mk.injEq] at h
    · exact hjk (hwinj j k h.2)
    · exact hw k h.1.symm
    · exact hw j h.1
    · exact hjk (hwinj j k h.1)
  refine ⟨q 0, (hq 0).1, q 1, (hq 1).1, q 2, (hq 2).1, q 3, (hq 3).1, q 4, (hq 4).1, ?_⟩
  simp only [star, Bool.and_eq_true, Bool.or_eq_true, and_assoc]
  refine ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
    hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 2 3 (by decide),
    hne 2 4 (by decide), hne 3 4 (by decide), ?_⟩
  rcases (hq 0).2 with h | h
  · left
    rw [h]
    exact ⟨hinc 1, hinc 2, hinc 3, hinc 4⟩
  · right
    rw [h]
    exact ⟨hinc 1, hinc 2, hinc 3, hinc 4⟩

-- On a well-formed triangle-free instance, the graph has no induced `K_{1,5}` exactly when no
-- five edges are pairwise different and share an endpoint.
private theorem not_isIndContained_iff {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hw : GraphColoring.WellFormed (n, es, K)) (hcf : (Graph (n, es, K)).CliqueFree 3) :
    ¬ (SimpleGraph.starGraph (0 : Fin 6)).IsIndContained (Graph (n, es, K)) ↔
      ∀ p₁ ∈ es, ∀ p₂ ∈ es, ∀ p₃ ∈ es, ∀ p₄ ∈ es, ∀ p₅ ∈ es, star p₁ p₂ p₃ p₄ p₅ = false := by
  constructor
  · intro h p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ p₅ h₅
    exact Bool.eq_false_iff.2 fun hs => h (isIndContained_of_star hw hcf h₁ h₂ h₃ h₄ h₅ hs)
  · intro h hind
    obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, p₅, h₅, hs⟩ := star_of_isIndContained hind
    rw [h p₁ h₁ p₂ h₂ p₃ h₃ p₄ h₄ p₅ h₅] at hs
    exact Bool.false_ne_true hs

/-! ### The problem is GRAPH 3-COLORABILITY with the class test -/

private theorem classTest_iff {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)} {K : ℕ}
    (hE : bitDecode (α := List (ℕ × ℕ)) (edges x) = some es)
    (hw : GraphColoring.WellFormed (n, es, K)) :
    classTest x = true ↔ (Graph (n, es, K)).CliqueFree 3 ∧
      ¬ (SimpleGraph.starGraph (0 : Fin 6)).IsIndContained (Graph (n, es, K)) := by
  have ht : triangleTest x = true ↔ (Graph (n, es, K)).CliqueFree 3 := by
    rw [triangleTest_eq hE, cliqueFree_iff hw]
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  have hs : starTest x = true ↔ ∀ p₁ ∈ es, ∀ p₂ ∈ es, ∀ p₃ ∈ es, ∀ p₄ ∈ es, ∀ p₅ ∈ es,
      star p₁ p₂ p₃ p₄ p₅ = false := by
    rw [starTest_eq hE]
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [classTest, Bool.and_eq_true, ht, hs]
  constructor
  · rintro ⟨hcf, h⟩
    exact ⟨hcf, (not_isIndContained_iff hw hcf).2 h⟩
  · rintro ⟨hcf, h⟩
    exact ⟨hcf, (not_isIndContained_iff hw hcf).1 h⟩

-- On every input, the problem is GRAPH K-COLORABILITY for three colors together with the class
-- test.
private theorem dec_eq (x : List Bool) :
    threeColorabilityK15TriangleFreeDec x =
      (FixedKColorability.fixedKColorabilityDec 3 x && classTest x) := by
  classical
  delta threeColorabilityK15TriangleFreeDec FixedKColorability.fixedKColorabilityDec
  cases hd : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, es, K⟩ := i
    have hE : bitDecode (α := List (ℕ × ℕ)) (edges x) = some es :=
      (decode_pair_fields (decode_pair_fields hd).2).1
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, WellFormed,
      FixedKColorability.WellFormed]
    constructor
    · rintro ⟨⟨hw, hK, hcf, hind⟩, hfeas⟩
      exact ⟨⟨⟨hw, hK⟩, hfeas⟩, (classTest_iff hE hw).2 ⟨hcf, hind⟩⟩
    · rintro ⟨⟨⟨hw, hK⟩, hfeas⟩, hc⟩
      obtain ⟨hcf, hind⟩ := (classTest_iff hE hw).1 hc
      exact ⟨⟨hw, hK, hcf, hind⟩, hfeas⟩

/-- **3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityK15TriangleFree_mem_NP :
    threeColorabilityK15TriangleFreeDec ∈ Cslib.Complexity.NP := by
  have he : threeColorabilityK15TriangleFreeDec =
      FixedKColorability.fixedKColorabilityDec 3 ⊓ classTest := funext dec_eq
  rw [he]
  exact inf_mem_NP_of_mem_P (FixedKColorability.fixedKColorabilityDec_mem_NP 3) polyClassTest

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree
