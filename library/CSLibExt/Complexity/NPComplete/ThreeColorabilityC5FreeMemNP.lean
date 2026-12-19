/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FixedKColorability
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.FinCases

/-!
# 3-COLORABILITY OF C5-FREE GRAPHS belongs to NP

This module proves `threeColorabilityC5Free_mem_NP`: the decision problem
`threeColorabilityC5FreeDec` belongs to `Cslib.Complexity.NP`.

On every bit string, `threeColorabilityC5FreeDec` is `FixedKColorability.fixedKColorabilityDec 3`
together with a check that the edge-list field contains no induced 5-cycle. Every vertex of an
induced 5-cycle is an endpoint of some edge in `E`, and by reversing the cycle when needed its first
edge `(v₀, v₁)` appears directly in `E`, its opposite edge `{v₂, v₃}` appears in `E` in one of two
orientations, and `v₄` is an endpoint of some edge in `E`. Searching over triples of edges in `E`
avoids enumerating `Fin n`, so the check runs in polynomial time in the binary input length via the
frame loops of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, and joins with the verifier from
`FixedKColorability.fixedKColorabilityDec_mem_NP 3` via `polyCombinePair`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open GraphColoring (GraphColoringInstance Graph)

/-! ### Induced 5-cycle test on decoded edge lists -/

-- Whether `(u, v)` or `(v, u)` occurs in the edge list `E`.
private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.contains (u, v) || E.contains (v, u)

-- Adjacency in the graph of a well-formed instance is `hasEdge`.
private theorem graph_adj_iff_hasEdge {i : GraphColoringInstance}
    (hw : GraphColoring.WellFormed i) (a b : Fin i.1) :
    (Graph i).Adj a b ↔ hasEdge i.2.1 a b = true := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, hasEdge,
    Bool.or_eq_true, List.contains_iff_mem]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with h | h
    · exact fun heq => (hw.2 _ h).2.2.1 (congrArg Fin.val heq)
    · exact fun heq => (hw.2 _ h).2.2.1 (congrArg Fin.val heq.symm)

-- Whether five vertices `(v₀, v₁, v₂, v₃, v₄)` form an induced 5-cycle in `E`.
private def c5At (E : List (ℕ × ℕ)) (v₀ v₁ v₂ v₃ v₄ : ℕ) : Bool :=
  hasEdge E v₀ v₁ && hasEdge E v₁ v₂ && hasEdge E v₂ v₃ && hasEdge E v₃ v₄ && hasEdge E v₄ v₀ &&
    !hasEdge E v₀ v₂ && !hasEdge E v₁ v₃ && !hasEdge E v₂ v₄ && !hasEdge E v₃ v₀ &&
    !hasEdge E v₄ v₁

-- Whether edges `e₁`, `e₂` and an endpoint of `e₃` yield an induced 5-cycle with `e₁ = (v₀, v₁)`.
private def c5Triple (E : List (ℕ × ℕ)) (e₁ e₂ e₃ : ℕ × ℕ) : Bool :=
  c5At E e₁.1 e₁.2 e₂.1 e₂.2 e₃.1 || c5At E e₁.1 e₁.2 e₂.1 e₂.2 e₃.2 ||
    c5At E e₁.1 e₁.2 e₂.2 e₂.1 e₃.1 || c5At E e₁.1 e₁.2 e₂.2 e₂.1 e₃.2

-- Whether `E` contains an induced 5-cycle.
private def hasC5 (E : List (ℕ × ℕ)) : Bool :=
  E.any fun e₁ => E.any fun e₂ => E.any fun e₃ => c5Triple E e₁ e₂ e₃

-- Reflection of `C_5` swapping `0` and `1`.
private def reflect5 : SimpleGraph.cycleGraph 5 ↪g SimpleGraph.cycleGraph 5 where
  toFun k := 1 - k
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> revert h <;> decide
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide

-- Five in-range vertices satisfying `c5At` yield an induced embedding of `C_5`.
private theorem isIndContained_of_c5At {i : GraphColoringInstance}
    (hw : GraphColoring.WellFormed i) {u₀ u₁ u₂ u₃ u₄ : Fin i.1}
    (h : c5At i.2.1 u₀ u₁ u₂ u₃ u₄ = true) :
    (SimpleGraph.cycleGraph 5).IsIndContained (Graph i) := by
  simp only [c5At, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h12⟩, h23⟩, h34⟩, h40⟩, h02⟩, h13⟩, h24⟩, h30⟩, h41⟩ := h
  have hlo : ∀ u : Fin i.1, hasEdge i.2.1 u u = false := fun u =>
    Bool.eq_false_iff.mpr fun hu =>
      (Graph i).loopless.irrefl u ((graph_adj_iff_hasEdge hw u u).mpr hu)
  have hsym : ∀ a b : ℕ, hasEdge i.2.1 a b = hasEdge i.2.1 b a := fun a b =>
    Bool.or_comm _ _
  have h10 : hasEdge i.2.1 u₁ u₀ = true := by rw [hsym]; exact h01
  have h21 : hasEdge i.2.1 u₂ u₁ = true := by rw [hsym]; exact h12
  have h32 : hasEdge i.2.1 u₃ u₂ = true := by rw [hsym]; exact h23
  have h43 : hasEdge i.2.1 u₄ u₃ = true := by rw [hsym]; exact h34
  have h04 : hasEdge i.2.1 u₀ u₄ = true := by rw [hsym]; exact h40
  have h20 : hasEdge i.2.1 u₂ u₀ = false := by rw [hsym]; exact h02
  have h31 : hasEdge i.2.1 u₃ u₁ = false := by rw [hsym]; exact h13
  have h42 : hasEdge i.2.1 u₄ u₂ = false := by rw [hsym]; exact h24
  have h03 : hasEdge i.2.1 u₀ u₃ = false := by rw [hsym]; exact h30
  have h14 : hasEdge i.2.1 u₁ u₄ = false := by rw [hsym]; exact h41
  let f : Fin 5 → Fin i.1
    | 0 => u₀
    | 1 => u₁
    | 2 => u₂
    | 3 => u₃
    | 4 => u₄
  have hmap : ∀ a b : Fin 5, (Graph i).Adj (f a) (f b) ↔ (SimpleGraph.cycleGraph 5).Adj a b := by
    intro a b
    rw [graph_adj_iff_hasEdge hw]
    fin_cases a <;> fin_cases b <;>
      simp only [f, hlo, h01, h10, h12, h21, h23, h32, h34, h43, h40, h04,
        h02, h20, h13, h31, h24, h42, h30, h03, h41, h14] <;>
      decide
  refine ⟨⟨⟨f, ?_⟩, fun {a b} => hmap a b⟩⟩
  have hsep : ∀ a b : Fin 5, a ≠ b → ∃ c : Fin 5,
      ¬ ((SimpleGraph.cycleGraph 5).Adj a c ↔ (SimpleGraph.cycleGraph 5).Adj b c) := by
    decide
  intro a b hab
  by_contra hne
  obtain ⟨c, hc⟩ := hsep a b hne
  exact hc (by rw [← hmap, ← hmap, hab])

-- On a well-formed instance, `hasC5` decides whether `C_5` is an induced subgraph of the graph.
private theorem hasC5_iff {i : GraphColoringInstance} (hw : GraphColoring.WellFormed i) :
    hasC5 i.2.1 = true ↔ (SimpleGraph.cycleGraph 5).IsIndContained (Graph i) := by
  constructor
  · intro h
    simp only [hasC5, List.any_eq_true, c5Triple, Bool.or_eq_true] at h
    obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, hc⟩ := h
    have h₁ := hw.2 e₁ he₁
    have h₂ := hw.2 e₂ he₂
    have h₃ := hw.2 e₃ he₃
    rcases hc with ((hc | hc) | hc) | hc
    · exact isIndContained_of_c5At hw (u₀ := ⟨e₁.1, h₁.1⟩) (u₁ := ⟨e₁.2, h₁.2.1⟩)
        (u₂ := ⟨e₂.1, h₂.1⟩) (u₃ := ⟨e₂.2, h₂.2.1⟩) (u₄ := ⟨e₃.1, h₃.1⟩) hc
    · exact isIndContained_of_c5At hw (u₀ := ⟨e₁.1, h₁.1⟩) (u₁ := ⟨e₁.2, h₁.2.1⟩)
        (u₂ := ⟨e₂.1, h₂.1⟩) (u₃ := ⟨e₂.2, h₂.2.1⟩) (u₄ := ⟨e₃.2, h₃.2.1⟩) hc
    · exact isIndContained_of_c5At hw (u₀ := ⟨e₁.1, h₁.1⟩) (u₁ := ⟨e₁.2, h₁.2.1⟩)
        (u₂ := ⟨e₂.2, h₂.2.1⟩) (u₃ := ⟨e₂.1, h₂.1⟩) (u₄ := ⟨e₃.1, h₃.1⟩) hc
    · exact isIndContained_of_c5At hw (u₀ := ⟨e₁.1, h₁.1⟩) (u₁ := ⟨e₁.2, h₁.2.1⟩)
        (u₂ := ⟨e₂.2, h₂.2.1⟩) (u₃ := ⟨e₂.1, h₂.1⟩) (u₄ := ⟨e₃.2, h₃.2.1⟩) hc
  · rintro ⟨f⟩
    have hf01 : ((f 0 : ℕ), (f 1 : ℕ)) ∈ i.2.1 ∨ ((f 1 : ℕ), (f 0 : ℕ)) ∈ i.2.1 := by
      have hadj : (Graph i).Adj (f 0) (f 1) := f.map_rel_iff.mpr (by decide)
      simpa [hasEdge, Bool.or_eq_true, List.contains_iff_mem] using
        (graph_adj_iff_hasEdge hw (f 0) (f 1)).mp hadj
    obtain ⟨g, hg01⟩ : ∃ g : SimpleGraph.cycleGraph 5 ↪g Graph i,
        ((g 0 : ℕ), (g 1 : ℕ)) ∈ i.2.1 := by
      rcases hf01 with h | h
      · exact ⟨f, h⟩
      · exact ⟨reflect5.trans f, h⟩
    have hgAdj : ∀ a b : Fin 5,
        hasEdge i.2.1 (g a) (g b) = decide ((SimpleGraph.cycleGraph 5).Adj a b) := by
      intro a b
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ← graph_adj_iff_hasEdge hw, g.map_rel_iff]
    have hc5 : c5At i.2.1 (g 0) (g 1) (g 2) (g 3) (g 4) = true := by
      simp only [c5At, hgAdj]
      decide
    have hg23 : ((g 2 : ℕ), (g 3 : ℕ)) ∈ i.2.1 ∨ ((g 3 : ℕ), (g 2 : ℕ)) ∈ i.2.1 := by
      have hadj : (Graph i).Adj (g 2) (g 3) := g.map_rel_iff.mpr (by decide)
      simpa [hasEdge, Bool.or_eq_true, List.contains_iff_mem] using
        (graph_adj_iff_hasEdge hw (g 2) (g 3)).mp hadj
    have hg34 : ((g 3 : ℕ), (g 4 : ℕ)) ∈ i.2.1 ∨ ((g 4 : ℕ), (g 3 : ℕ)) ∈ i.2.1 := by
      have hadj : (Graph i).Adj (g 3) (g 4) := g.map_rel_iff.mpr (by decide)
      simpa [hasEdge, Bool.or_eq_true, List.contains_iff_mem] using
        (graph_adj_iff_hasEdge hw (g 3) (g 4)).mp hadj
    simp only [hasC5, List.any_eq_true, c5Triple, Bool.or_eq_true]
    refine ⟨((g 0 : ℕ), (g 1 : ℕ)), hg01, ?_⟩
    rcases hg23 with h23 | h32 <;> rcases hg34 with h34 | h43
    · exact ⟨_, h23, _, h34, Or.inl (Or.inl (Or.inr hc5))⟩
    · exact ⟨_, h23, _, h43, Or.inl (Or.inl (Or.inl hc5))⟩
    · exact ⟨_, h32, _, h34, Or.inr hc5⟩
    · exact ⟨_, h32, _, h43, Or.inl (Or.inr hc5)⟩

/-! ### The check on raw bit strings -/

-- Whether a raw edge `q` decodes to the same pair of naturals as `k`.
private def edgeEqRaw (k q : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame q) = decodeNat (afterFrame k))

-- Whether `(a, b)` or `(b, a)` occurs in the raw edge list `Er`.
private def hasEdgeRaw (Er a b : List Bool) : Bool :=
  anyF edgeEqRaw (delimit a ++ b) Er || anyF edgeEqRaw (delimit b ++ a) Er

-- Whether raw vertices `v₀, v₁, v₂, v₃, v₄` form an induced 5-cycle in the raw edge list `Er`.
private def c5AtRaw (Er v₀ v₁ v₂ v₃ v₄ : List Bool) : Bool :=
  hasEdgeRaw Er v₀ v₁ && hasEdgeRaw Er v₁ v₂ && hasEdgeRaw Er v₂ v₃ &&
    hasEdgeRaw Er v₃ v₄ && hasEdgeRaw Er v₄ v₀ &&
    !hasEdgeRaw Er v₀ v₂ && !hasEdgeRaw Er v₁ v₃ && !hasEdgeRaw Er v₂ v₄ &&
    !hasEdgeRaw Er v₃ v₀ && !hasEdgeRaw Er v₄ v₁

-- Innermost loop over `e₃`, with context `c = delimit Er ++ (delimit e₁ ++ e₂)`.
private def c5Loop3Raw (c e₃ : List Bool) : Bool :=
  let Er := firstFrame c
  let e₁ := firstFrame (afterFrame c)
  let e₂ := afterFrame (afterFrame c)
  c5AtRaw Er (firstFrame e₁) (afterFrame e₁) (firstFrame e₂) (afterFrame e₂) (firstFrame e₃) ||
    c5AtRaw Er (firstFrame e₁) (afterFrame e₁) (firstFrame e₂) (afterFrame e₂) (afterFrame e₃) ||
    c5AtRaw Er (firstFrame e₁) (afterFrame e₁) (afterFrame e₂) (firstFrame e₂) (firstFrame e₃) ||
    c5AtRaw Er (firstFrame e₁) (afterFrame e₁) (afterFrame e₂) (firstFrame e₂) (afterFrame e₃)

-- Middle loop over `e₂`, with context `c = delimit Er ++ e₁`.
private def c5Loop2Raw (c e₂ : List Bool) : Bool :=
  anyF c5Loop3Raw (delimit (firstFrame c) ++ (delimit (afterFrame c) ++ e₂)) (firstFrame c)

-- Outer loop over `e₁`, with context `Er`.
private def c5Loop1Raw (Er e₁ : List Bool) : Bool :=
  anyF c5Loop2Raw (delimit Er ++ e₁) Er

-- Whether the edge-list field of a raw instance `x` has no induced 5-cycle.
private def c5FreeRaw (x : List Bool) : Bool :=
  !anyF c5Loop1Raw (firstFrame (afterFrame x)) (firstFrame (afterFrame x))

/-! ### The raw check reads the decoded edge list -/

private theorem memEdgeRaw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b : List Bool) :
    anyF edgeEqRaw (delimit a ++ b) Er = E.contains (decodeNat a, decodeNat b) := by
  rw [← List.any_beq', anyF_decode hE]
  intro q e hq
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  rw [edgeEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁,
    Option.some.inj h₂, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]

private theorem hasEdgeRaw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (a b : List Bool) :
    hasEdgeRaw Er a b = hasEdge E (decodeNat a) (decodeNat b) := by
  rw [hasEdgeRaw, hasEdge, memEdgeRaw_eq hE, memEdgeRaw_eq hE]

private theorem c5AtRaw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E)
    (v₀ v₁ v₂ v₃ v₄ : List Bool) :
    c5AtRaw Er v₀ v₁ v₂ v₃ v₄ =
      c5At E (decodeNat v₀) (decodeNat v₁) (decodeNat v₂) (decodeNat v₃) (decodeNat v₄) := by
  simp only [c5AtRaw, c5At, hasEdgeRaw_eq hE]

private theorem hasC5Raw_eq {Er : List Bool} {E : List (ℕ × ℕ)} (hE : bitDecode Er = some E) :
    anyF c5Loop1Raw Er Er = hasC5 E := by
  rw [hasC5, anyF_decode hE]
  intro q₁ e₁ hq₁
  obtain ⟨u₁, v₁⟩ := e₁
  obtain ⟨hu₁, hv₁⟩ := decode_pair_fields hq₁
  rw [c5Loop1Raw, anyF_decode hE]
  intro q₂ e₂ hq₂
  obtain ⟨u₂, v₂⟩ := e₂
  obtain ⟨hu₂, hv₂⟩ := decode_pair_fields hq₂
  rw [c5Loop2Raw, firstFrame_delimit, afterFrame_delimit, anyF_decode hE]
  intro q₃ e₃ hq₃
  obtain ⟨u₃, v₃⟩ := e₃
  obtain ⟨hu₃, hv₃⟩ := decode_pair_fields hq₃
  simp only [c5Loop3Raw, firstFrame_delimit, afterFrame_delimit, c5AtRaw_eq hE, c5Triple,
    Option.some.inj hu₁, Option.some.inj hv₁, Option.some.inj hu₂, Option.some.inj hv₂,
    Option.some.inj hu₃, Option.some.inj hv₃]

/-! ### The raw check is polynomial-time -/

private theorem polyHasEdgeRaw {e a b : List Bool → List Bool} (he : IsPolyTime e)
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => hasEdgeRaw (e s) (a s) (b s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => edgeEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  exact combine Bool.or (polyAnyF hEq (polyPack ha hb) he) (polyAnyF hEq (polyPack hb ha) he)

private theorem polyC5AtRaw {e v₀ v₁ v₂ v₃ v₄ : List Bool → List Bool}
    (he : IsPolyTime e) (h₀ : IsPolyTime v₀) (h₁ : IsPolyTime v₁) (h₂ : IsPolyTime v₂)
    (h₃ : IsPolyTime v₃) (h₄ : IsPolyTime v₄) :
    IsPolyTime fun s => c5AtRaw (e s) (v₀ s) (v₁ s) (v₂ s) (v₃ s) (v₄ s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyHasEdgeRaw he h₀ h₁) (polyHasEdgeRaw he h₁ h₂))
      (polyHasEdgeRaw he h₂ h₃)) (polyHasEdgeRaw he h₃ h₄)) (polyHasEdgeRaw he h₄ h₀))
    (polyNotB (polyHasEdgeRaw he h₀ h₂))) (polyNotB (polyHasEdgeRaw he h₁ h₃)))
    (polyNotB (polyHasEdgeRaw he h₂ h₄))) (polyNotB (polyHasEdgeRaw he h₃ h₀)))
    (polyNotB (polyHasEdgeRaw he h₄ h₁))

private theorem polyC5FreeRaw : IsPolyTime c5FreeRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL3 : IsPolyTime fun s => c5Loop3Raw (firstFrame s) (afterFrame s) := by
    have hEr := hF.comp hF
    have he₁ := (hF.comp hA).comp hF
    have he₂ := (hF.comp hA).comp hA
    exact combine Bool.or (combine Bool.or (combine Bool.or
      (polyC5AtRaw hEr (he₁.comp hF) (he₁.comp hA) (he₂.comp hF) (he₂.comp hA) (hA.comp hF))
      (polyC5AtRaw hEr (he₁.comp hF) (he₁.comp hA) (he₂.comp hF) (he₂.comp hA) (hA.comp hA)))
      (polyC5AtRaw hEr (he₁.comp hF) (he₁.comp hA) (he₂.comp hA) (he₂.comp hF) (hA.comp hF)))
      (polyC5AtRaw hEr (he₁.comp hF) (he₁.comp hA) (he₂.comp hA) (he₂.comp hF) (hA.comp hA))
  have hL2 : IsPolyTime fun s => c5Loop2Raw (firstFrame s) (afterFrame s) :=
    polyAnyF hL3 (polyPack (hF.comp hF) (polyPack (hF.comp hA) hA)) (hF.comp hF)
  have hL1 : IsPolyTime fun s => c5Loop1Raw (firstFrame s) (afterFrame s) :=
    polyAnyF hL2 (polyPack hF hA) hF
  have hEr := hA.comp hF
  exact polyNotB (polyAnyF hL1 hEr hEr)

/-! ### Membership in NP -/

-- On every input, the problem is fixed 3-colorability together with the `C_5`-free test.
private theorem threeColorabilityC5FreeDec_eq (x : List Bool) :
    threeColorabilityC5FreeDec x =
      (FixedKColorability.fixedKColorabilityDec 3 x && c5FreeRaw x) := by
  classical
  delta threeColorabilityC5FreeDec FixedKColorability.fixedKColorabilityDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => rfl
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨-, hx₁⟩ := decode_pair_fields hx
    obtain ⟨hE, -⟩ := decode_pair_fields hx₁
    by_cases hwf : GraphColoring.WellFormed (n, E, K)
    · have hc5 : c5FreeRaw x =
          decide (¬ (SimpleGraph.cycleGraph 5).IsIndContained (Graph (n, E, K))) := by
        rw [c5FreeRaw, hasC5Raw_eq hE, Bool.eq_iff_iff, Bool.not_eq_true',
          Bool.eq_false_iff, decide_eq_true_eq]
        exact (hasC5_iff hwf).not
      rw [hc5, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        decide_eq_true_eq, WellFormed, ChromaticNumberHFreeGraphs.WellFormed,
        FixedKColorability.WellFormed]
      constructor
      · rintro ⟨⟨⟨hw, _, hnc5⟩, rfl⟩, hf⟩
        exact ⟨⟨⟨hw, rfl⟩, hf⟩, hnc5⟩
      · rintro ⟨⟨⟨hw, rfl⟩, hf⟩, hnc5⟩
        exact ⟨⟨⟨hw, by simp, hnc5⟩, rfl⟩, hf⟩
    · have h1 : ¬ WellFormed (n, E, K) := fun h => hwf h.1.1
      have h2 : ¬ FixedKColorability.WellFormed 3 (n, E, K) := fun h => hwf h.1
      simp [h1, h2]

/-- **3-COLORABILITY OF C5-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityC5Free_mem_NP :
    threeColorabilityC5FreeDec ∈ Cslib.Complexity.NP := by
  obtain ⟨p, R, hR, hiff⟩ := FixedKColorability.fixedKColorabilityDec_mem_NP 3
  refine ⟨p, fun q => R q && c5FreeRaw q.1,
    polyCombinePair hR (isPolyTime_fst.comp polyC5FreeRaw), fun x => ?_⟩
  rw [threeColorabilityC5FreeDec_eq, Bool.and_eq_true, hiff x]
  constructor
  · rintro ⟨⟨w, hw, hRw⟩, hc⟩
    exact ⟨w, hw, by simp [hRw, hc]⟩
  · rintro ⟨w, hw, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨⟨w, hw, h.1⟩, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free
