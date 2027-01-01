/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete

Source:
C. Moore and J. M. Robson, "Hard tiling problems with simple tiles", Discrete and Computational
Geometry 26 (2001), 573-590, doi:10.1007/s00454-001-0047-6 (arXiv:math/0003039), Section 3.1:
"Planar Monotone 1-in-3 SAT is NP-complete" (credited there to P. Laroche, "Planar 1-in-3
satisfiability is NP-complete", ASMICS Workshop on Tilings, ENS Lyon, 1992), and NP-complete
even when every variable occurs exactly three times.

This formalisation makes no claim of independence or priority.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSatDefs
public import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarFeedbackVertexSetBipartitePlanarMemNP
import CSLibExt.Complexity.NPComplete.OneInThreeSatMemNP
import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatNPComplete
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Data.List.SplitLengths
import MathlibExt.GraphTheory.HamiltonianBook.Drawing

/-!
# PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete

This module proves `planarPositiveOneInThreeSat_npComplete`: PLANAR POSITIVE ONE-IN-THREE 3SAT
(`CSLibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSatDefs`) belongs to NP, and every
language in NP has a polynomial-time many-one reduction to it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat

open BitstringEncoding ComplexityTheory Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open OneInThreeSat (OneInThreeSatInstance OneInThreeSatFeasible)
open PlanarThreeSat (IncidenceGraph)
open PlanarMonotoneRectilinearThreeSat (PlanarMonotoneRectilinearThreeSatInstance clause side leg)


/-! ### Membership in NP -/

-- For bounded variable indices, the edges of the variable-clause graph, where clause `c` is the
-- vertex `n + c`.
private def edges (i : OneInThreeSatInstance) : List (ℕ × ℕ) :=
  (i.2.zipIdx.flatMap fun p => p.1.map fun l => (l.1, i.1 + p.2)).dedup

-- For bounded variable indices, the variable-clause graph as an instance of FEEDBACK VERTEX SET
-- whose bound is the number of vertices, or an ill-formed instance when some literal is negated.
private def network (i : OneInThreeSatInstance) : FeedbackVertexSet.FeedbackVertexSetInstance :=
  if (i.2.all fun C => C.all fun l => l.2) = true then
    (i.1 + i.2.length, edges i, i.1 + i.2.length)
  else (0, [(0, 0)], 0)

private theorem rawNetwork : PolyRaw network := by
  unfold network edges
  fun_prop

private theorem mem_edges {i : OneInThreeSatInstance} {a b : ℕ} : (a, b) ∈ edges i ↔
    ∃ c, ∃ h : c < i.2.length, b = i.1 + c ∧ ∃ l ∈ i.2[c], l.1 = a := by
  simp only [edges, List.mem_dedup, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, l, hl, rfl, rfl⟩
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
    exact ⟨p.2, h, rfl, l, he ▸ hl, rfl⟩
  · rintro ⟨c, h, rfl, l, hl, rfl⟩
    exact ⟨(i.2[c], c), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h), l, hl, rfl,
      rfl⟩

private theorem network_iff {i : OneInThreeSatInstance} (hw : OneInThreeSat.WellFormed i) :
    FeedbackVertexSetBipartitePlanar.WellFormed (network i) ∧
        FeedbackVertexSet.FeedbackVertexSetFeasible (network i) ↔ WellFormed i := by
  obtain ⟨n, φ⟩ := i
  have bound {c : ℕ} (hc : c < φ.length) {l : ℕ × Bool} (hl : l ∈ φ[c]) : l.1 < n :=
    (hw _ (List.getElem_mem hc)).2 l hl
  by_cases hp : ∀ C ∈ φ, ∀ l ∈ C, l.2 = true
  · have hn : network (n, φ) = (n + φ.length, edges (n, φ), n + φ.length) :=
      ite_eq_left (by simpa only [List.all_eq_true] using hp)
    rw [hn]
    have adj (a b) : (FeedbackVertexSet.Graph (n + φ.length, edges (n, φ), n + φ.length)).Adj
        (finSumFinEquiv a) (finSumFinEquiv b) ↔ (IncidenceGraph (n, φ)).Adj a b := by
      simp only [FeedbackVertexSet.Graph, Cslib.Complexity.Karp.edgeGraph, IncidenceGraph,
        SimpleGraph.fromRel_adj, finSumFinEquiv.injective.ne_iff, mem_edges]
      refine and_congr_right fun _ => ?_
      have fwd (a b : Fin n ⊕ Fin φ.length) :
          (∃ c, ∃ h : c < φ.length, (finSumFinEquiv b).val = n + c ∧
            ∃ l ∈ φ[c], l.1 = (finSumFinEquiv a).val) ↔
          ∃ (u : Fin n) (c : Fin φ.length), a = Sum.inl u ∧ b = Sum.inr c ∧
            ∃ l ∈ φ[c], l.1 = (u : ℕ) := by
        constructor
        · rintro ⟨c, hc, hb, l, hl, ha⟩
          have hlt := bound hc hl
          rcases a with u | d
          · rcases b with v | d
            · have := v.isLt
              simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hb
              omega
            · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.add_left_cancel_iff] at hb
              subst hb
              exact ⟨u, d, rfl, rfl, l, hl, ha⟩
          · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at ha
            omega
        · rintro ⟨u, c, rfl, rfl, l, hl, ha⟩
          exact ⟨c, c.isLt, by simp, l, hl, by simpa using ha⟩
      exact or_congr (fwd a b) (fwd b a)
    have planar : (FeedbackVertexSet.Graph (n + φ.length, edges (n, φ), n + φ.length)).IsPlanar ↔
        (IncidenceGraph (n, φ)).IsPlanar := by
      constructor <;> intro h
      · exact FiveColor.planar_of_injective_hom h ⟨finSumFinEquiv, fun h => (adj _ _).2 h⟩
          finSumFinEquiv.injective
      · refine FiveColor.planar_of_injective_hom h
          ⟨finSumFinEquiv.symm, fun {a b} h => (adj _ _).1 ?_⟩ finSumFinEquiv.symm.injective
        simpa using h
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨hw, hp⟩, planar.1 h.2⟩
    · rintro ⟨_, h⟩
      refine ⟨⟨⟨⟨List.nodup_dedup _, ?_⟩, ?_⟩, planar.2 h⟩, Finset.univ, by simp, ?_⟩
      · rintro ⟨a, b⟩ he
        obtain ⟨c, hc, rfl, l, hl, rfl⟩ := mem_edges.1 he
        have hlt := bound hc hl
        refine ⟨by simp only; omega, by simpa using hc, by simp only; omega, fun hr => ?_⟩
        obtain ⟨d, _, hd, _⟩ := mem_edges.1 hr
        simp only at hd
        omega
      · refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val < n then 0 else 1) ?_⟩
        intro a b hab
        obtain ⟨_, he | he⟩ := (SimpleGraph.fromRel_adj _ a b).1 hab <;>
          obtain ⟨c, hc, hb, l, hl, ha⟩ := mem_edges.1 he <;> have hlt := bound hc hl <;>
          simp only at hb ha
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; decide
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; decide
      · rintro ⟨v, hv⟩
        simp at hv
  · have hn : network (n, φ) = (0, [(0, 0)], 0) :=
      ite_eq_right (by simpa only [List.all_eq_true] using hp)
    rw [hn]
    constructor
    · rintro ⟨h, _⟩
      exact absurd (h.1.1.2 (0, 0) (by simp)).1 (by simp)
    · intro h
      exact absurd h.1.2 hp

private theorem membership : planarPositiveOneInThreeSatDec ∈ NP := by
  have hf : IsPolyTime fun x => bitEncode
      ((bitDecode (α := OneInThreeSatInstance) x).elim (0, [(0, 0)], 0) network) :=
    (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
        (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))) rawNetwork
      (0, [(0, 0)], 0)).comp polyEncode
  convert Cslib.Complexity.and_mem_NP OneInThreeSat.oneInThreeSat_mem_NP
    (comp_mem_NP FeedbackVertexSetBipartitePlanar.feedbackVertexSetBipartitePlanar_mem_NP hf)
    using 1
  funext x
  simp only [planarPositiveOneInThreeSatDec, OneInThreeSat.oneInThreeSatDec, Function.comp_apply,
    FeedbackVertexSetBipartitePlanar.feedbackVertexSetBipartitePlanarDec, bitDecode_bitEncode]
  cases bitDecode (α := OneInThreeSatInstance) x with
  | none => rfl
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      exact ⟨⟨hw.1.1, hs⟩, (network_iff hw.1.1).2 hw⟩
    · rintro ⟨⟨hw, hs⟩, h⟩
      exact ⟨(network_iff hw).1 h, hs⟩

/-! ### The reduction -/

private abbrev Drawing := PlanarMonotoneRectilinearThreeSatInstance

-- Literal `j` of clause `c`, the number of literals of `c`, and the position of its leg on the
-- line, with legs above the line placed after legs below it at the same abscissa.
private def lit (i : Drawing) (c j : ℕ) : ℕ × Bool := (clause i c).getD j (0, true)
private def size (i : Drawing) (c : ℕ) : ℕ := (clause i c).length
private def key (i : Drawing) (c j : ℕ) : ℕ := 2 * leg i c j + if side i c then 1 else 0

-- All legs `(c, j)`.
private def legs (i : Drawing) : List (ℕ × ℕ) :=
  (List.range i.2.1.length).flatMap fun c => (List.range (size i c)).map fun j => (c, j)

-- The legs of the variable of leg `(c, j)` just before it in the order of keys.
private def before (i : Drawing) (c j : ℕ) : List (ℕ × ℕ) :=
  (legs i).filter fun μ => (lit i μ.1 μ.2).1 == (lit i c j).1 &&
    decide (key i μ.1 μ.2 < key i c j) &&
    (legs i).all fun ν => !((lit i ν.1 ν.2).1 == (lit i c j).1 &&
      decide (key i μ.1 μ.2 < key i ν.1 ν.2) && decide (key i ν.1 ν.2 < key i c j))

-- Variable `r` (below 10) of the block of leg `j` of clause `c`.
private def slot (c j r : ℕ) : ℕ := 32 * c + 2 + 10 * j + r

private def pos (v : ℕ) : ℕ × Bool := (v, true)

-- The first variable of the chain clause of leg `(c, j)`: variable 3 of the first leg in
-- `before i c j`, or variable 6 of its own block when there is none or `c` has no leg `j`.
private def link (i : Drawing) (c j : ℕ) : ℕ :=
  if j < size i c then (((before i c j).map fun μ => slot μ.1 μ.2 3) ++ [slot c j 6]).headD 0
  else slot c j 6

private def legClauses (i : Drawing) (c j : ℕ) : List CNFClause :=
  [[pos (slot c j 5), pos (slot c j 4), pos (slot c j 4)],
   [pos (slot c j 8), pos (slot c j 7), pos (slot c j 7)],
   [pos (slot c j 2), pos (slot c j 3), pos (slot c j 4)],
   [pos (slot c j 0), pos (slot c j (if side i c then 3 else 2)), pos (slot c j 1)],
   [pos (link i c j), pos (slot c j 2), pos (slot c j 7)]]

private def select (i : Drawing) (c j : ℕ) : ℕ × Bool :=
  pos (if j < size i c then slot c j 0 else 32 * c)

private def gadget (i : Drawing) (c : ℕ) : List CNFClause :=
  [[pos (32 * c + 1), pos (32 * c), pos (32 * c)], [select i c 0, select i c 1, select i c 2]] ++
    (List.range 3).flatMap (legClauses i c)

private def target (i : Drawing) : OneInThreeSatInstance :=
  (32 * i.2.1.length, (List.range i.2.1.length).flatMap (gadget i))

open PlanarMonotoneRectilinearThreeSat (varInterval height) in
-- A test of well-formedness with nonempty clauses. The loops over variables run over the
-- interval list, whose length is tested to be the number of variables.
private def wellFormedB (i : Drawing) : Bool :=
  (i.2.1.all fun C => decide (0 < C.length) && decide (C.length ≤ 3) &&
      decide ((C.map Prod.fst).dedup = C.map Prod.fst) && C.all (fun l => decide (l.1 < i.1)) &&
      (C.all (fun l => decide (l.2 = true)) || C.all fun l => decide (l.2 = false))) &&
    decide (i.2.2.1.length = i.1) && decide (i.2.2.2.1.length = i.2.1.length) &&
    decide (i.2.2.2.2.map List.length = i.2.1.map List.length) &&
    (List.range i.2.2.1.length).all (fun u =>
      decide ((varInterval i u).1 ≤ (varInterval i u).2)) &&
    (List.range i.2.2.1.length).all (fun u => (List.range i.2.2.1.length).all fun v =>
      decide (u = v) || decide ((varInterval i u).2 < (varInterval i v).1) ||
        decide ((varInterval i v).2 < (varInterval i u).1)) &&
    i.2.2.2.1.all (fun h => decide (0 < h)) &&
    (List.range i.2.1.length).all (fun c => (List.range (clause i c).length).all fun j =>
      decide ((varInterval i ((clause i c).getD j (0, true)).1).1 ≤ leg i c j) &&
        decide (leg i c j ≤ (varInterval i ((clause i c).getD j (0, true)).1).2)) &&
    (List.range i.2.1.length).all (fun c => (List.range i.2.1.length).all fun c' =>
      !decide (side i c = side i c') ||
        (List.range (clause i c).length).all fun j => (List.range (clause i c').length).all
          fun j' => (decide (c = c') && decide (j = j')) || !decide (leg i c j = leg i c' j')) &&
    (List.range i.2.1.length).all (fun c => (List.range i.2.1.length).all fun c' =>
      decide (c = c') || !decide (side i c = side i c') || !decide (height i c' ≤ height i c) ||
        (List.range (clause i c).length).all fun j => (List.range (clause i c').length).all
          fun j₁ => (List.range (clause i c').length).all fun j₂ =>
            !(decide (leg i c' j₁ ≤ leg i c j) && decide (leg i c j ≤ leg i c' j₂)))

open PlanarMonotoneRectilinearThreeSat (varInterval height
  IsMonotoneRectilinearRepresentation) in
private theorem wellFormedB_iff (i : Drawing) :
    wellFormedB i = true ↔
      PlanarMonotoneRectilinearThreeSat.WellFormed i ∧ ∀ C ∈ i.2.1, 0 < C.length := by
  have nd (l : List ℕ) : (l.dedup = l) ↔ l.Nodup := List.dedup_eq_self
  by_cases e : i.2.2.1.length = i.1
  · simp only [wellFormedB, PlanarMonotoneRectilinearThreeSat.WellFormed,
      IsMonotoneRectilinearRepresentation, e, nd,
      List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Prod.mk.injEq, ne_eq, true_and]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, -⟩, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩, hI⟩, hJ⟩
      refine ⟨⟨fun C hC => ⟨(hA C hC).1.1.1.2, (hA C hC).1.1.2, (hA C hC).1.2⟩,
        fun C hC => (hA C hC).2, hB, hC, hD, fun u hu v hv huv => ?_, hF, hG,
        fun c hc c' hc' hs j hj j' hj' hne => ?_,
        fun c hc c' hc' hne hs hh j hj j₁ hj₁ j₂ hj₂ => ?_⟩,
        fun C hC => (hA C hC).1.1.1.1⟩
      · rcases hE u hu v hv with (h | h) | h
        · exact absurd h huv
        · exact .inl h
        · exact .inr h
      · rcases hI c hc c' hc' with h | h
        · exact absurd hs h
        · exact (h j hj j' hj').resolve_left hne
      · rcases hJ c hc c' hc' with ((h | h) | h) | h
        · exact absurd h hne
        · exact absurd hs h
        · exact absurd hh h
        · have := h j hj j₁ hj₁ j₂ hj₂
          simpa using this
    · rintro ⟨⟨hA, hA', hB, hC, hD, hE, hF, hG, hH, hJ⟩, h0⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨fun C hC => ⟨⟨⟨⟨h0 C hC, (hA C hC).1⟩, (hA C hC).2.1⟩, (hA C hC).2.2⟩,
        hA' C hC⟩, trivial⟩, hB⟩, hC⟩, hD⟩, fun u hu v hv => ?_⟩, hF⟩, hG⟩,
        fun c hc c' hc' => ?_⟩, fun c hc c' hc' => ?_⟩
      · by_cases huv : u = v
        · exact .inl (.inl huv)
        · rcases hE u hu v hv huv with h | h
          · exact .inl (.inr h)
          · exact .inr h
      · by_cases hs : side i c = side i c'
        · exact .inr fun j hj j' hj' => by
            by_cases hne : c = c' ∧ j = j'
            · exact .inl hne
            · exact .inr (hH c hc c' hc' hs j hj j' hj' hne)
        · exact .inl hs
      · by_cases hne : c = c'
        · exact .inl (.inl (.inl hne))
        by_cases hs : side i c = side i c'
        · by_cases hh : height i c' ≤ height i c
          · refine .inr fun j hj j₁ hj₁ j₂ hj₂ => ?_
            have := hJ c hc c' hc' hne hs hh j hj j₁ hj₁ j₂ hj₂
            simpa using this
          · exact .inl (.inr hh)
        · exact .inl (.inl (.inr hs))
  · simp [wellFormedB, PlanarMonotoneRectilinearThreeSat.WellFormed,
      IsMonotoneRectilinearRepresentation, e]

section Raw

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) :=
  (hf.pair hg).comp BinaryNatArith.natLe_raw

@[local fun_prop]
private theorem rawLit {f : α → Drawing} {c j : α → ℕ} (hf : PolyRaw f) (hc : PolyRaw c)
    (hj : PolyRaw j) : PolyRaw fun a => lit (f a) (c a) (j a) := by
  unfold lit clause
  fun_prop

@[local fun_prop]
private theorem rawSize {f : α → Drawing} {c : α → ℕ} (hf : PolyRaw f) (hc : PolyRaw c) :
    PolyRaw fun a => size (f a) (c a) := by
  unfold size clause
  fun_prop

@[local fun_prop]
private theorem rawKey {f : α → Drawing} {c j : α → ℕ} (hf : PolyRaw f) (hc : PolyRaw c)
    (hj : PolyRaw j) : PolyRaw fun a => key (f a) (c a) (j a) := by
  unfold key side leg clause
  fun_prop

@[local fun_prop]
private theorem rawLegs {f : α → Drawing} (hf : PolyRaw f) : PolyRaw fun a => legs (f a) := by
  unfold legs size clause
  fun_prop

@[local fun_prop]
private theorem rawLink {f : α → Drawing} {c j : α → ℕ} (hf : PolyRaw f) (hc : PolyRaw c)
    (hj : PolyRaw j) : PolyRaw fun a => link (f a) (c a) (j a) := by
  unfold link before slot
  simp only [Bool.beq_eq_decide_eq]
  fun_prop

open PlanarMonotoneRectilinearThreeSat (varInterval height) in
private theorem rawWellFormedB : PolyRaw wellFormedB := by
  have nd (l : List ℕ) : decide (l.Nodup) = decide (l.dedup = l) := by simp [List.dedup_eq_self]
  unfold wellFormedB varInterval height side leg clause
  fun_prop

private theorem rawTarget : PolyRaw target := by
  unfold target gadget select legClauses slot pos side clause
  fun_prop

end Raw

/-! ### Exactly one true literal -/

-- The condition of `OneInThreeSatFeasible` on one clause, for an assignment `V`.
private def Exact (V : ℕ → Bool) (C : CNFClause) : Prop :=
  ∃ k < C.length, CNFLiteral.Satisfies V (C.getD k (0, false)) ∧
    ∀ j < C.length, CNFLiteral.Satisfies V (C.getD j (0, false)) → j = k

private theorem exact_iff (V : ℕ → Bool) (a b d : ℕ) :
    Exact V [pos a, pos b, pos d] ↔ [V a, V b, V d].count true = 1 := by
  have e3 {P : ℕ → Prop} : (∃ k < 3, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
    constructor
    · rintro ⟨k, hk, h⟩
      interval_cases k <;> simp_all
    · rintro (h | h | h) <;> exact ⟨_, by norm_num, h⟩
  have a3 {P : ℕ → Prop} : (∀ k < 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 := by
    constructor
    · intro h
      exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)⟩
    · rintro ⟨h0, h1, h2⟩ k hk
      interval_cases k <;> assumption
  simp only [Exact, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, e3, a3, pos,
    List.getD_cons_zero, List.getD_cons_succ, CNFLiteral.satisfies_def]
  cases V a <;> cases V b <;> cases V d <;> simp

-- Feasibility with an assignment of all natural numbers, when every variable is below `n`.
private theorem feasible_iff {n : ℕ} {φ : CNF} (h : ∀ C ∈ φ, ∀ l ∈ C, l.1 < n) :
    OneInThreeSatFeasible (n, φ) ↔ ∃ V : ℕ → Bool, ∀ C ∈ φ, Exact V C := by
  constructor
  · rintro ⟨as, -, h⟩
    exact ⟨_, h⟩
  · rintro ⟨V, hV⟩
    refine ⟨(List.range n).map V, by simp, fun C hC => ?_⟩
    have e : ∀ l ∈ C, CNFLiteral.Satisfies (fun x => ((List.range n).map V).getD x false) l ↔
        CNFLiteral.Satisfies V l := fun l hl => by
      simp [CNFLiteral.Satisfies, List.getD_eq_getElem?_getD, h C hC l hl]
    obtain ⟨k, hk, hs, hu⟩ := hV C hC
    have g (j : ℕ) (hj : j < C.length) :
        CNFLiteral.Satisfies (fun x => ((List.range n).map V).getD x false) (C.getD j (0, false)) ↔
          CNFLiteral.Satisfies V (C.getD j (0, false)) := by
      rw [List.getD_eq_getElem _ _ hj]
      exact e _ (List.getElem_mem hj)
    exact ⟨k, hk, (g k hk).2 hs, fun j hj h => hu j hj ((g j hj).1 h)⟩

/-! ### The clauses of the target -/

private theorem mem_legs {i : Drawing} {c j : ℕ} :
    (c, j) ∈ legs i ↔ c < i.2.1.length ∧ j < size i c := by
  simp [legs]

private theorem mem_before {i : Drawing} {c j : ℕ} {μ : ℕ × ℕ} : μ ∈ before i c j ↔
    μ ∈ legs i ∧ (lit i μ.1 μ.2).1 = (lit i c j).1 ∧ key i μ.1 μ.2 < key i c j ∧
      ∀ ν ∈ legs i, ¬((lit i ν.1 ν.2).1 = (lit i c j).1 ∧ key i μ.1 μ.2 < key i ν.1 ν.2 ∧
        key i ν.1 ν.2 < key i c j) := by
  simp only [before, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_false_iff_not,
    not_and, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun ν => imp_congr_right fun _ => ?_
  tauto

private theorem link_cases (i : Drawing) (c j : ℕ) :
    (j < size i c ∧ ∃ μ ∈ before i c j, link i c j = slot μ.1 μ.2 3) ∨
      ((j < size i c → before i c j = []) ∧ link i c j = slot c j 6) := by
  unfold link
  by_cases hj : j < size i c
  · rw [ite_eq_left_iff.mpr (fun h => absurd hj h)]
    cases h : before i c j with
    | nil => exact .inr ⟨fun _ => rfl, by simp⟩
    | cons μ t => exact .inl ⟨hj, μ, by simp, by simp⟩
  · exact .inr ⟨fun h => absurd h hj, ite_eq_right_iff.mpr (fun h => absurd h hj)⟩

private theorem mem_target {i : Drawing} {C : CNFClause} :
    C ∈ (target i).2 ↔ ∃ c < i.2.1.length, C ∈ gadget i c := by
  simp [target]

private theorem mem_gadget {i : Drawing} {c : ℕ} {C : CNFClause} : C ∈ gadget i c ↔
    C = [pos (32 * c + 1), pos (32 * c), pos (32 * c)] ∨
      C = [select i c 0, select i c 1, select i c 2] ∨ ∃ j < 3, C ∈ legClauses i c j := by
  simp [gadget]

private theorem count_false {a b : Bool} (h : [a, b, false].count true = 1) : b = !a := by
  cases a <;> cases b <;> simp_all

/-! ### Well-formed drawings -/

section WellFormed

variable {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
include hw

omit hw in
private theorem clause_eq {c : ℕ} (hc : c < i.2.1.length) : clause i c = i.2.1[c] :=
  List.getD_eq_getElem _ _ hc

private theorem size_le {c : ℕ} (hc : c < i.2.1.length) : size i c ≤ 3 := by
  rw [size, clause_eq hc]
  exact (hw.1 _ (List.getElem_mem hc)).1

omit hw in
private theorem lit_mem {c j : ℕ} (h : (c, j) ∈ legs i) :
    lit i c j ∈ i.2.1[c]'(mem_legs.1 h).1 := by
  obtain ⟨hc, hj⟩ := mem_legs.1 h
  rw [lit, clause_eq hc] at *
  rw [size, clause_eq hc] at hj
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem side_eq {c j : ℕ} (h : (c, j) ∈ legs i) : side i c = (lit i c j).2 := by
  obtain ⟨hc, hj⟩ := mem_legs.1 h
  have hm := lit_mem h
  have h0 : (0 : ℕ) < (i.2.1[c]).length := by
    rw [size, clause_eq hc] at hj
    omega
  unfold side
  rw [clause_eq hc, List.headD_eq_getD, List.getD_eq_getElem _ _ h0]
  rcases hw.2.1 _ (List.getElem_mem hc) with hs | hs
  · rw [hs _ (List.getElem_mem h0), hs _ hm]
  · rw [hs _ (List.getElem_mem h0), hs _ hm]

private theorem key_inj {μ ν : ℕ × ℕ} (hμ : μ ∈ legs i) (hν : ν ∈ legs i)
    (h : key i μ.1 μ.2 = key i ν.1 ν.2) : μ = ν := by
  obtain ⟨hμc, hμj⟩ := mem_legs.1 hμ
  obtain ⟨hνc, hνj⟩ := mem_legs.1 hν
  by_contra hne
  have hs : side i μ.1 = side i ν.1 := by
    unfold key at h
    cases h1 : side i μ.1 <;> cases h2 : side i ν.1 <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;> first | rfl | omega
  have hl : leg i μ.1 μ.2 = leg i ν.1 ν.2 := by
    unfold key at h
    rw [hs] at h
    omega
  exact hw.2.2.2.2.2.2.2.2.2.1 μ.1 hμc ν.1 hνc hs μ.2 hμj ν.2 hνj (fun e => hne e) hl

-- All variables of the target are below `32 m`.
private theorem target_bound {C : CNFClause} (hC : C ∈ (target i).2) :
    ∀ l ∈ C, l.1 < 32 * i.2.1.length := by
  obtain ⟨c, hc, hC⟩ := mem_target.1 hC
  have hs : slot c 2 9 < 32 * i.2.1.length := by unfold slot; omega
  have sl (j r : ℕ) (hj : j < 3) (hr : r < 10) : slot c j r < 32 * i.2.1.length := by
    unfold slot at *; omega
  rcases mem_gadget.1 hC with rfl | rfl | ⟨j, hj, hC⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, pos]
    rintro l (rfl | rfl | rfl) <;> simp only <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, select, pos]
    rintro l (rfl | rfl | rfl) <;> simp only <;> split_ifs <;>
      first | exact sl _ _ (by omega) (by omega) | omega
  · simp only [legClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, pos] <;>
      rintro l (rfl | rfl | rfl) <;> simp only
    all_goals try first
      | exact sl _ _ hj (by omega)
      | exact sl _ _ hj (by split_ifs <;> omega)
    rcases link_cases i c j with ⟨-, μ, hμ, e⟩ | ⟨-, e⟩
    · rw [e]
      obtain ⟨hμl, -⟩ := mem_before.1 hμ
      obtain ⟨hμc, hμj⟩ := mem_legs.1 hμl
      have := size_le hw hμc
      unfold slot at *
      omega
    · rw [e]
      exact sl _ _ hj (by omega)

omit hw in
private theorem before_ne_nil {c j : ℕ} {ν : ℕ × ℕ} (hν : ν ∈ legs i)
    (he : (lit i ν.1 ν.2).1 = (lit i c j).1) (hk : key i ν.1 ν.2 < key i c j) :
    before i c j ≠ [] := by
  classical
  let S := ((legs i).filter fun ρ => decide ((lit i ρ.1 ρ.2).1 = (lit i c j).1) &&
    decide (key i ρ.1 ρ.2 < key i c j)).toFinset
  have hS : ν ∈ S := by simp [S, hν, he, hk]
  obtain ⟨ρ, hρ, hmax⟩ := Finset.exists_max_image S (fun ρ => key i ρ.1 ρ.2) ⟨ν, hS⟩
  simp only [S, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hρ hmax
  apply List.ne_nil_of_mem (a := ρ)
  refine mem_before.2 ⟨hρ.1, hρ.2.1, hρ.2.2, fun τ hτ ⟨h1, h2, h3⟩ => ?_⟩
  exact absurd (hmax τ ⟨hτ, h1, h3⟩) (by omega)

-- The clauses of the target that the satisfiability argument uses.
omit hw in
private theorem mem_Q {c : ℕ} (hc : c < i.2.1.length) :
    [pos (32 * c + 1), pos (32 * c), pos (32 * c)] ∈ (target i).2 :=
  mem_target.2 ⟨c, hc, mem_gadget.2 (.inl rfl)⟩

omit hw in
private theorem mem_S {c : ℕ} (hc : c < i.2.1.length) :
    [select i c 0, select i c 1, select i c 2] ∈ (target i).2 :=
  mem_target.2 ⟨c, hc, mem_gadget.2 (.inr (.inl rfl))⟩

omit hw in
private theorem mem_leg {c j : ℕ} (hc : c < i.2.1.length) (hj : j < 3) {C : CNFClause}
    (hC : C ∈ legClauses i c j) : C ∈ (target i).2 :=
  mem_target.2 ⟨c, hc, mem_gadget.2 (.inr (.inr ⟨j, hj, hC⟩))⟩

section Sound

variable {V : ℕ → Bool} (hV : ∀ C ∈ (target i).2, Exact V C)
include hV

omit hw in
private theorem count3 {a b d : ℕ} (h : [pos a, pos b, pos d] ∈ (target i).2) :
    [V a, V b, V d].count true = 1 :=
  (exact_iff V a b d).1 (hV _ h)

omit hw in
private theorem false_pin {c : ℕ} (hc : c < i.2.1.length) : V (32 * c) = false := by
  have h := count3 hV (mem_Q hc)
  revert h
  cases V (32 * c) <;> cases V (32 * c + 1) <;> simp

-- Three consequences of the clauses of leg `j` of clause `c`.
omit hw in
private theorem leg_facts {c j : ℕ} (hc : c < i.2.1.length) (hj : j < 3) :
    V (slot c j 3) = !V (slot c j 2) ∧ V (link i c j) = !V (slot c j 2) ∧
      (V (slot c j 0) = true → V (slot c j (if side i c then 3 else 2)) = false) := by
  have m (k : ℕ) (hk : k < 5) := mem_leg (i := i) hc hj (List.getElem_mem (l := legClauses i c j)
    (n := k) (by simp [legClauses]; omega))
  have hP := count3 hV (m 0 (by norm_num))
  have hP2 := count3 hV (m 1 (by norm_num))
  have hK := count3 hV (m 2 (by norm_num))
  have hI := count3 hV (m 3 (by norm_num))
  have hL := count3 hV (m 4 (by norm_num))
  have f4 : V (slot c j 4) = false := by
    revert hP
    cases V (slot c j 4) <;> cases V (slot c j 5) <;> simp
  have f7 : V (slot c j 7) = false := by
    revert hP2
    cases V (slot c j 7) <;> cases V (slot c j 8) <;> simp
  rw [f4] at hK
  rw [f7] at hL
  refine ⟨count_false hK, ?_, fun hs => ?_⟩
  · have := count_false hL
    revert this
    cases V (link i c j) <;> cases V (slot c j 2) <;> simp
  · rw [hs] at hI
    revert hI
    cases V (slot c j (if side i c then 3 else 2)) <;> cases V (slot c j 1) <;> simp

private theorem chain_eq : ∀ n, ∀ μ ∈ legs i, ∀ ν ∈ legs i, key i μ.1 μ.2 + key i ν.1 ν.2 < n →
    (lit i μ.1 μ.2).1 = (lit i ν.1 ν.2).1 → V (slot μ.1 μ.2 2) = V (slot ν.1 ν.2 2) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    -- One step back along the chain of a leg with an earlier leg of its variable.
    have step : ∀ μ ∈ legs i, ∀ ν ∈ legs i, (lit i μ.1 μ.2).1 = (lit i ν.1 ν.2).1 →
        key i ν.1 ν.2 < key i μ.1 μ.2 → ∃ ρ ∈ legs i, (lit i ρ.1 ρ.2).1 = (lit i μ.1 μ.2).1 ∧
          key i ρ.1 ρ.2 < key i μ.1 μ.2 ∧ V (slot μ.1 μ.2 2) = V (slot ρ.1 ρ.2 2) := by
      intro μ hμ ν hν he hk
      obtain ⟨hμc, hμj⟩ := mem_legs.1 hμ
      have hμ3 : μ.2 < 3 := lt_of_lt_of_le hμj (size_le hw hμc)
      have hne := before_ne_nil hν he.symm hk
      rcases link_cases i μ.1 μ.2 with ⟨-, ρ, hρ, e⟩ | ⟨h, -⟩
      · obtain ⟨hρl, hρe, hρk, -⟩ := mem_before.1 hρ
        obtain ⟨hρc, hρj⟩ := mem_legs.1 hρl
        have hρ3 : ρ.2 < 3 := lt_of_lt_of_le hρj (size_le hw hρc)
        refine ⟨ρ, hρl, hρe, hρk, ?_⟩
        have h1 := (leg_facts hV hμc hμ3).2.1
        have h2 := (leg_facts hV hρc hρ3).1
        rw [e, h2] at h1
        revert h1
        cases V (slot μ.1 μ.2 2) <;> cases V (slot ρ.1 ρ.2 2) <;> simp
      · exact absurd (h hμj) hne
    intro μ hμ ν hν hn he
    rcases lt_trichotomy (key i μ.1 μ.2) (key i ν.1 ν.2) with hk | hk | hk
    · obtain ⟨ρ, hρ, hρe, hρk, e⟩ := step ν hν μ hμ he.symm hk
      rw [e]
      exact ih μ hμ ρ hρ (by omega) (he.trans hρe.symm)
    · rw [key_inj hw hμ hν hk]
    · obtain ⟨ρ, hρ, hρe, hρk, e⟩ := step μ hμ ν hν he hk
      rw [e]
      exact ih ρ hρ ν hν (by omega) (hρe.trans he)

private theorem sound : ∃ a : ℕ → Bool, ∀ C ∈ i.2.1, ∃ l ∈ C, a l.1 = l.2 := by
  classical
  let a : ℕ → Bool := fun u => if h : ∃ μ ∈ legs i, (lit i μ.1 μ.2).1 = u then
    V (slot h.choose.1 h.choose.2 2) else false
  refine ⟨a, fun C hC => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hC
  -- The selected leg of clause `c`.
  have hS := count3 hV (mem_S hc)
  have hf := false_pin hV hc
  obtain ⟨j, hj, hsj⟩ : ∃ j < size i c, V (slot c j 0) = true := by
    have hsz := size_le hw hc
    by_cases h0 : 0 < size i c <;> by_cases h1 : 1 < size i c <;> by_cases h2 : 2 < size i c <;>
      simp only [h0, h1, h2, ↓reduceIte, hf] at hS
    all_goals first
      | omega
      | (by_cases e0 : V (slot c 0 0) = true
         · exact ⟨0, h0, e0⟩
         by_cases e1 : V (slot c 1 0) = true
         · exact ⟨1, h1, e1⟩
         by_cases e2 : V (slot c 2 0) = true
         · exact ⟨2, h2, e2⟩
         simp_all)
      | (by_cases e0 : V (slot c 0 0) = true
         · exact ⟨0, h0, e0⟩
         by_cases e1 : V (slot c 1 0) = true
         · exact ⟨1, h1, e1⟩
         simp_all)
      | (by_cases e0 : V (slot c 0 0) = true
         · exact ⟨0, h0, e0⟩
         simp_all)
      | simp_all
  have hl0 : (c, j) ∈ legs i := mem_legs.2 ⟨hc, hj⟩
  have hj3 : j < 3 := lt_of_lt_of_le hj (size_le hw hc)
  obtain ⟨hK, -, hI⟩ := leg_facts hV hc hj3
  have hy := hI hsj
  refine ⟨lit i c j, lit_mem hl0, ?_⟩
  have hex : ∃ μ ∈ legs i, (lit i μ.1 μ.2).1 = (lit i c j).1 := ⟨(c, j), hl0, rfl⟩
  have ha : a (lit i c j).1 = V (slot c j 2) := by
    simp only [a, hex, ↓reduceDIte]
    exact chain_eq hw hV _ _ hex.choose_spec.1 (c, j) hl0 (Nat.lt_succ_self _) hex.choose_spec.2
  rw [ha, ← side_eq hw hl0]
  cases hs : side i c <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy
  · exact hy
  · rw [hK] at hy
    simpa using hy

end Sound

section Complete

-- An assignment of the target built from an assignment `a` of the source; `chosen` marks the
-- first leg whose literal `a` satisfies.
private def sat (i : Drawing) (a : ℕ → Bool) (c j : ℕ) : Bool :=
  decide (j < size i c) && a (lit i c j).1 == (lit i c j).2

private def chosen (i : Drawing) (a : ℕ → Bool) (c j : ℕ) : Bool :=
  sat i a c j && (List.range j).all fun k => !sat i a c k

private def value (i : Drawing) (a : ℕ → Bool) (c j : ℕ) : Bool :=
  decide (j < size i c) && a (lit i c j).1

private def legValue (i : Drawing) (a : ℕ → Bool) (c j r : ℕ) : Bool :=
  let w := value i a c j
  let y := if side i c then !w else w
  match r with
  | 0 => chosen i a c j
  | 1 => !chosen i a c j && !y
  | 2 => w
  | 3 => !w
  | 5 => true
  | 6 => !w
  | 8 => true
  | _ => false

private def assignOf (i : Drawing) (a : ℕ → Bool) (x : ℕ) : Bool :=
  if x % 32 < 2 then x % 32 == 1 else legValue i a (x / 32) ((x % 32 - 2) / 10) ((x % 32 - 2) % 10)

omit hw in
private theorem assignOf_slot (a : ℕ → Bool) {c j r : ℕ} (hj : j < 3) (hr : r < 10) :
    assignOf i a (slot c j r) = legValue i a c j r := by
  have h1 : slot c j r % 32 = 2 + 10 * j + r := by unfold slot; omega
  have h2 : slot c j r / 32 = c := by unfold slot; omega
  have h3 : (2 + 10 * j + r - 2) / 10 = j := by omega
  have h4 : (2 + 10 * j + r - 2) % 10 = r := by omega
  rw [assignOf, h1, h2]
  simp only [show ¬2 + 10 * j + r < 2 by omega, ↓reduceIte]
  rw [h3, h4]

omit hw in
private theorem assignOf_zero (a : ℕ → Bool) (c : ℕ) : assignOf i a (32 * c) = false := by
  simp [assignOf]

omit hw in
private theorem assignOf_one (a : ℕ → Bool) (c : ℕ) : assignOf i a (32 * c + 1) = true := by
  simp [assignOf, Nat.add_mod]

omit hw in
private theorem count_first (s0 s1 s2 : Bool) (h : (s0 || s1 || s2) = true) :
    [s0, s1 && !s0, s2 && !s0 && !s1].count true = 1 := by
  cases s0 <;> cases s1 <;> cases s2 <;> simp_all

private theorem complete {a : ℕ → Bool} (ha : ∀ C ∈ i.2.1, ∃ l ∈ C, a l.1 = l.2) :
    ∀ C ∈ (target i).2, Exact (assignOf i a) C := by
  intro C hC
  obtain ⟨c, hc, hC⟩ := mem_target.1 hC
  have hsz := size_le hw hc
  rcases mem_gadget.1 hC with rfl | rfl | ⟨j, hj, hC⟩
  · rw [exact_iff, assignOf_one, assignOf_zero]
    rfl
  · -- The first satisfied leg.
    obtain ⟨l, hl, hal⟩ := ha _ (List.getElem_mem hc)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hsat : sat i a c j = true := by
      have hj' : j < size i c := by rw [size, clause_eq hc]; exact hj
      simp only [sat, decide_eq_true hj', Bool.true_and, beq_iff_eq, lit, clause_eq hc,
        List.getD_eq_getElem _ _ hj, hal]
    have e (k : ℕ) (hk : k < 3) : assignOf i a (if k < size i c then slot c k 0 else 32 * c) =
        chosen i a c k := by
      split_ifs with h
      · rw [assignOf_slot a hk (by norm_num)]
        rfl
      · rw [assignOf_zero]
        simp [chosen, sat, h]
    unfold select
    rw [exact_iff, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num)]
    have hs : (sat i a c 0 || sat i a c 1 || sat i a c 2) = true := by
      have : j < 3 := by
        have : j < size i c := by rw [size, clause_eq hc]; exact hj
        omega
      interval_cases j <;> simp [hsat]
    have := count_first _ _ _ hs
    simpa [chosen, List.range_succ, Bool.and_assoc] using this
  · have hl := mem_legs (i := i) (c := c) (j := j)
    simp only [legClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl <;> rw [exact_iff]
    · simp only [assignOf_slot a hj (by norm_num : 5 < 10),
        assignOf_slot a hj (by norm_num : 4 < 10)]
      rfl
    · simp only [assignOf_slot a hj (by norm_num : 8 < 10),
        assignOf_slot a hj (by norm_num : 7 < 10)]
      rfl
    · simp only [assignOf_slot a hj (by norm_num : 2 < 10),
        assignOf_slot a hj (by norm_num : 3 < 10), assignOf_slot a hj (by norm_num : 4 < 10),
        legValue]
      cases value i a c j <;> rfl
    · have hy : 0 < 10 ∧ 1 < 10 ∧ (if side i c then 3 else 2) < 10 := by
        refine ⟨by norm_num, by norm_num, by split_ifs <;> norm_num⟩
      simp only [assignOf_slot a hj hy.1, assignOf_slot a hj hy.2.1, assignOf_slot a hj hy.2.2]
      -- A chosen leg has a satisfied literal, whose sign is the side of the clause.
      have key_fact : chosen i a c j = true → value i a c j = side i c := by
        intro h
        simp only [chosen, sat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨hj', he⟩, -⟩ := h
        rw [side_eq hw (mem_legs.2 ⟨hc, hj'⟩), value, decide_eq_true hj', Bool.true_and, he]
      cases hch : chosen i a c j
      · cases hs : side i c <;> cases value i a c j <;> simp [legValue, hch, hs]
      · have := key_fact hch
        cases hs : side i c <;> simp_all [legValue]
    · rcases link_cases i c j with ⟨hj', ρ, hρ, e⟩ | ⟨-, e⟩
      · obtain ⟨hρl, hρe, -, -⟩ := mem_before.1 hρ
        obtain ⟨hρc, hρj⟩ := mem_legs.1 hρl
        have hρ3 : ρ.2 < 3 := lt_of_lt_of_le hρj (size_le hw hρc)
        rw [e, assignOf_slot a hρ3 (by norm_num), assignOf_slot a hj (by norm_num),
          assignOf_slot a hj (by norm_num : 7 < 10)]
        simp only [legValue, value, decide_eq_true hρj, decide_eq_true hj', Bool.true_and, hρe]
        cases a (lit i c j).1 <;> rfl
      · rw [e, assignOf_slot a hj (by norm_num), assignOf_slot a hj (by norm_num),
          assignOf_slot a hj (by norm_num : 7 < 10)]
        simp only [legValue]
        cases value i a c j <;> rfl

end Complete

private theorem target_feasible_iff :
    OneInThreeSatFeasible (target i) ↔
      PlanarMonotoneRectilinearThreeSat.PlanarMonotoneRectilinearThreeSatFeasible i := by
  have hb (C : CNFClause) (hC : C ∈ (target i).2) := target_bound hw hC
  rw [show target i = (32 * i.2.1.length, (target i).2) from rfl, feasible_iff hb]
  have var (C : CNFClause) (hC : C ∈ i.2.1) (l : ℕ × Bool) (hl : l ∈ C) : l.1 < i.1 :=
    (hw.1 C hC).2.2 l hl
  constructor
  · rintro ⟨V, hV⟩
    obtain ⟨a, ha⟩ := sound hw hV
    refine ⟨(List.range i.1).map a, by simp, fun C hC => ?_⟩
    obtain ⟨l, hl, e⟩ := ha C hC
    exact ⟨l, hl, by simp [List.getD_eq_getElem?_getD, var C hC l hl, e]⟩
  · rintro ⟨as, -, hs⟩
    exact ⟨_, complete hw fun C hC => CNFClause.satisfies_def.1 (hs C hC)⟩

private theorem target_wellFormed : PositiveOneInThreeSat.WellFormed (target i) := by
  refine ⟨fun C hC => ⟨?_, target_bound hw hC⟩, fun C hC => ?_⟩
  · obtain ⟨c, -, hC⟩ := mem_target.1 hC
    rcases mem_gadget.1 hC with rfl | rfl | ⟨j, -, hC⟩
    · rfl
    · rfl
    · simp only [legClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨c, -, hC⟩ := mem_target.1 hC
    rcases mem_gadget.1 hC with rfl | rfl | ⟨j, -, hC⟩
    · simp [pos]
    · simp [select, pos]
    · simp only [legClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl | rfl <;> simp [pos]

end WellFormed






/-! ### A two-page order for the target

For a well-formed source drawing, positions on a line for the vertices of the variable-clause
graph of the target, and a page for each edge. The vertices of each leg lie in an interval of
their own; the blocks of legs follow their keys, and the blocks of padding legs come after them.
-/

-- A strict upper bound on real-leg keys; padding block IDs start at this bound.
private def big (i : Drawing) : ℕ := 2 * (i.2.2.2.2.map List.sum).sum + 2

private def blockId (i : Drawing) (c j : ℕ) : ℕ :=
  if j < size i c then key i c j else big i + 3 * c + j

-- The leg of variable `32 c + r` and of clause `17 c + r`.
private def varJ (r : ℕ) : ℕ := if r < 2 then 0 else (r - 2) / 10
private def clauseJ (r : ℕ) : ℕ := if r < 2 then 0 else (r - 2) / 5

private def tableV (σ : Bool) : ℕ → ℕ
  | 0 => if σ then 12 else 7
  | 1 => if σ then 11 else 6
  | 2 => if σ then 5 else 12
  | 3 => 17
  | 4 => if σ then 7 else 14
  | 5 => if σ then 9 else 16
  | 6 => 1
  | 7 => 2
  | 8 => 4
  | _ => 18

private def tableC (σ : Bool) : ℕ → ℕ
  | 0 => if σ then 8 else 15
  | 1 => 3
  | 2 => if σ then 6 else 13
  | 3 => if σ then 10 else 5
  | _ => 0

private def varLocal (σ : Bool) (r : ℕ) : ℕ :=
  if r = 0 then (if σ then 14 else 9) else if r = 1 then (if σ then 16 else 11)
  else tableV σ ((r - 2) % 10)

private def clauseLocal (σ : Bool) (r : ℕ) : ℕ :=
  if r = 0 then (if σ then 15 else 10) else if r = 1 then (if σ then 13 else 8)
  else tableC σ ((r - 2) % 5)

private def posV (i : Drawing) (v : ℕ) : ℕ :=
  blockId i (v / 32) (varJ (v % 32)) * 64 + varLocal (side i (v / 32)) (v % 32)

private def posC (i : Drawing) (q : ℕ) : ℕ :=
  blockId i (q / 17) (clauseJ (q % 17)) * 64 + clauseLocal (side i (q / 17)) (q % 17)

-- The pairs of positions in a block that an edge inside the block can join.
private def pattern (σ : Bool) : List (ℕ × ℕ) :=
  if σ then
    [(16, 15), (14, 15), (12, 13), (14, 13), (9, 8), (7, 8), (4, 3), (2, 3), (5, 6), (17, 6),
      (7, 6), (12, 10), (17, 10), (11, 10), (1, 0), (5, 0), (2, 0)]
  else
    [(11, 10), (9, 10), (7, 8), (9, 8), (16, 15), (14, 15), (4, 3), (2, 3), (12, 13), (17, 13),
      (14, 13), (7, 5), (12, 5), (6, 5), (1, 0), (12, 0), (2, 0)]

-- Two segments of a line whose ends interleave.
private def Cross (a b c d : ℕ) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

private instance (a b c d : ℕ) : Decidable (Cross a b c d) := by unfold Cross; infer_instance

private theorem pattern_clear (σ : Bool) :
    ∀ e ∈ pattern σ, ∀ f ∈ pattern σ, ¬Cross e.1 e.2 f.1 f.2 := by
  cases σ <;> decide

private theorem cross_shift {a b c d : ℕ} (k : ℕ) (h : Cross (k + a) (k + b) (k + c) (k + d)) :
    Cross a b c d := by
  unfold Cross at *
  omega

-- Positions of a variable and of a clause of the same block are different.
private theorem local_ne (σ : Bool) (r s : ℕ) (hr : r < 32) (hs : s < 17) :
    varLocal σ r ≠ clauseLocal σ s := by
  have h : ∀ σ : Bool, ∀ r < 32, ∀ s < 17, varLocal σ r ≠ clauseLocal σ s := by decide +kernel
  exact h σ r hr s hs

private theorem varLocal_lt (σ : Bool) (r : ℕ) : varLocal σ r < 64 := by
  unfold varLocal tableV
  split_ifs <;> (try split) <;> omega

private theorem clauseLocal_lt (σ : Bool) (r : ℕ) : clauseLocal σ r < 64 := by
  unfold clauseLocal tableC
  split_ifs <;> (try split) <;> omega

-- Within a leg, the position of a variable or clause determines it.
private theorem var_determined (σ : Bool) {r s : ℕ} (hr : r < 32) (hs : s < 32)
    (hj : varJ r = varJ s) (hl : varLocal σ r = varLocal σ s) : r = s := by
  have h : ∀ σ : Bool, ∀ r < 32, ∀ s < 32, varJ r = varJ s → varLocal σ r = varLocal σ s →
    r = s := by decide +kernel
  exact h σ r hr s hs hj hl

private theorem clause_determined (σ : Bool) {r s : ℕ} (hr : r < 17) (hs : s < 17)
    (hj : clauseJ r = clauseJ s) (hl : clauseLocal σ r = clauseLocal σ s) : r = s := by
  have h : ∀ σ : Bool, ∀ r < 17, ∀ s < 17, clauseJ r = clauseJ s →
    clauseLocal σ r = clauseLocal σ s → r = s := by decide +kernel
  exact h σ r hr s hs hj hl

private theorem flatMap_range_get {β : Type} (g : ℕ → List β) (k : ℕ)
    (hg : ∀ c, (g c).length = k) :
    ∀ m c r, c < m → r < k → ((List.range m).flatMap g)[k * c + r]? = (g c)[r]? := by
  intro m c r hc hr
  have e := List.extract_flatMap_range m k g (fun i _ => hg i) hc
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left] at e
  rw [Nat.mul_comm k c, ← e, List.getElem?_take_of_lt hr, List.getElem?_drop]

private theorem length_gadget (i : Drawing) (c : ℕ) : (gadget i c).length = 17 := by
  simp [gadget, legClauses]

private theorem target_get (i : Drawing) {c r : ℕ} (hc : c < i.2.1.length) (hr : r < 17) :
    (target i).2[17 * c + r]? = (gadget i c)[r]? :=
  flatMap_range_get (gadget i) 17 (length_gadget i) _ c r hc hr

private theorem length_target (i : Drawing) : (target i).2.length = 17 * i.2.1.length :=
  (List.length_flatMap_range i.2.1.length 17 (gadget i)
    (fun c _ => length_gadget i c)).trans (Nat.mul_comm _ _)

-- The three kinds of edges of the target.
private def Internal (i : Drawing) (v q : ℕ) : Prop :=
  v / 32 = q / 17 ∧ varJ (v % 32) = clauseJ (q % 17) ∧
    (varLocal (side i (q / 17)) (v % 32), clauseLocal (side i (q / 17)) (q % 17)) ∈
      pattern (side i (q / 17))

private def Far (i : Drawing) (v q : ℕ) : Prop :=
  q % 17 = 1 ∧ ∃ j, 1 ≤ j ∧ j < size i (q / 17) ∧ v = slot (q / 17) j 0

private def Link (i : Drawing) (v q : ℕ) : Prop :=
  ∃ j < size i (q / 17), q % 17 = 6 + 5 * j ∧ ∃ μ ∈ before i (q / 17) j, v = slot μ.1 μ.2 3

private theorem slot_div {c j r : ℕ} (hj : j < 3) (hr : r < 10) : slot c j r / 32 = c := by
  unfold slot; omega

private theorem slot_mod {c j r : ℕ} (hj : j < 3) (hr : r < 10) :
    slot c j r % 32 = 2 + 10 * j + r := by
  unfold slot; omega

private theorem internal_slot (i : Drawing) {c j r' r : ℕ} (hj : j < 3) (hr' : r' < 10)
    (hr : r < 17) (hJ : varJ (2 + 10 * j + r') = clauseJ r)
    (hp : (varLocal (side i c) (2 + 10 * j + r'), clauseLocal (side i c) r) ∈ pattern (side i c)) :
    Internal i (slot c j r') (17 * c + r) := by
  have hq : (17 * c + r) / 17 = c := by omega
  have hm : (17 * c + r) % 17 = r := by omega
  unfold Internal
  rw [hq, hm, slot_div hj hr', slot_mod hj hr']
  exact ⟨rfl, hJ, hp⟩

private theorem internal_base (i : Drawing) {c a r : ℕ} (ha : a < 2) (hr : r < 17)
    (hJ : varJ a = clauseJ r)
    (hp : (varLocal (side i c) a, clauseLocal (side i c) r) ∈ pattern (side i c)) :
    Internal i (32 * c + a) (17 * c + r) := by
  have hq : (17 * c + r) / 17 = c := by omega
  have hm : (17 * c + r) % 17 = r := by omega
  have hv : (32 * c + a) / 32 = c := by omega
  have hw : (32 * c + a) % 32 = a := by omega
  unfold Internal
  rw [hq, hm, hv, hw]
  exact ⟨rfl, hJ, hp⟩

private theorem far_slot (i : Drawing) {c j : ℕ} (hj : 1 ≤ j) (hs : j < size i c) :
    Far i (slot c j 0) (17 * c + 1) := by
  have hq : (17 * c + 1) / 17 = c := by omega
  have hm : (17 * c + 1) % 17 = 1 := by omega
  unfold Far
  rw [hq, hm]
  exact ⟨rfl, j, hj, hs, rfl⟩

private theorem link_of (i : Drawing) {c j : ℕ} {μ : ℕ × ℕ} (hj : j < size i c) (hj3 : j < 3)
    (hμ : μ ∈ before i c j) : Link i (slot μ.1 μ.2 3) (17 * c + (6 + 5 * j)) := by
  have hq : (17 * c + (6 + 5 * j)) / 17 = c := by omega
  have hm : (17 * c + (6 + 5 * j)) % 17 = 6 + 5 * j := by omega
  unfold Link
  rw [hq, hm]
  exact ⟨j, hj, rfl, μ, hμ, rfl⟩

private theorem classify (i : Drawing) {c r v : ℕ} (hr : r < 17)
    (hv : ∃ l ∈ (gadget i c).getD r [], l.1 = v) :
    Internal i v (17 * c + r) ∨ Far i v (17 * c + r) ∨ Link i v (17 * c + r) := by
  obtain ⟨l, hl, rfl⟩ := hv
  interval_cases r <;>
    simp only [gadget, legClauses, select, pos, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.range_succ, List.range_zero,
      List.append_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl
  -- The selector.
  case «1».inl =>
    split_ifs
    · exact .inl (internal_slot i (by norm_num) (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
    · exact .inl (internal_base (a := 0) i (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
  case «1».inr.inl =>
    split_ifs with h
    · exact .inr (.inl (far_slot i (by norm_num) h))
    · exact .inl (internal_base (a := 0) i (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
  case «1».inr.inr =>
    split_ifs with h
    · exact .inr (.inl (far_slot i (by norm_num) h))
    · exact .inl (internal_base (a := 0) i (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
  -- The chain clauses.
  case «6».inl | «11».inl | «16».inl =>
    rcases link_cases i c _ with ⟨hj, μ, hμ, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact .inr (.inr (link_of i hj (by norm_num) hμ))
    · exact .inl (internal_slot i (by norm_num) (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
  all_goals first
    | exact .inl (internal_slot i (by norm_num) (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
    | exact .inl (internal_base (a := 0) i (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
    | exact .inl (internal_base (a := 1) i (by norm_num) (by norm_num) (by decide)
        (by cases side i c <;> decide))
    | (cases hs : side i c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact .inl (internal_slot i (by norm_num) (by norm_num) (by norm_num) (by decide)
          (by rw [hs]; decide)))

section Geometry

variable {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
include hw

private theorem leg_le_sum {c j : ℕ} (h : (c, j) ∈ legs i) :
    leg i c j ≤ (i.2.2.2.2.map List.sum).sum := by
  obtain ⟨hc, hj⟩ := mem_legs.1 h
  have hlen := hw.2.2.2.2.1
  have hl : i.2.2.2.2.length = i.2.1.length := by
    have := congrArg List.length hlen
    simpa using this
  have hc' : c < i.2.2.2.2.length := hl ▸ hc
  have hj' : j < (i.2.2.2.2[c]).length := by
    have := congrArg (fun l => l[c]?) hlen
    simp only [List.getElem?_map, List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc,
      Option.map_some, Option.some.injEq] at this
    rw [this]
    rw [size, clause_eq hc] at hj
    exact hj
  unfold leg
  rw [List.getD_eq_getElem _ _ hc', List.getD_eq_getElem _ _ hj']
  calc i.2.2.2.2[c][j] ≤ (i.2.2.2.2[c]).sum := List.le_sum_of_mem (List.getElem_mem hj')
    _ ≤ _ := List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hc', rfl⟩)

private theorem key_lt_big {c j : ℕ} (h : (c, j) ∈ legs i) : key i c j < big i := by
  have := leg_le_sum hw h
  unfold key big
  split_ifs <;> omega

private theorem blockId_inj {c c' j j' : ℕ} (hc : c < i.2.1.length) (hc' : c' < i.2.1.length)
    (hj : j < 3) (hj' : j' < 3) (h : blockId i c j = blockId i c' j') : c = c' ∧ j = j' := by
  unfold blockId at h
  split_ifs at h with h1 h2 h2
  · have := key_inj hw (mem_legs.2 ⟨hc, h1⟩) (mem_legs.2 ⟨hc', h2⟩) h
    exact Prod.mk.inj this
  · have := key_lt_big hw (mem_legs.2 ⟨hc, h1⟩)
    omega
  · have := key_lt_big hw (mem_legs.2 ⟨hc', h2⟩)
    omega
  · omega

-- A leg strictly between two legs of one variable, in the order of keys, is a leg of that
-- variable: the intervals of the variables are disjoint.
private theorem between_var {μ ν κ : ℕ × ℕ} (hμ : μ ∈ legs i) (hν : ν ∈ legs i)
    (hκ : κ ∈ legs i) (he : (lit i μ.1 μ.2).1 = (lit i κ.1 κ.2).1)
    (h1 : key i μ.1 μ.2 < key i ν.1 ν.2) (h2 : key i ν.1 ν.2 < key i κ.1 κ.2) :
    (lit i ν.1 ν.2).1 = (lit i κ.1 κ.2).1 := by
  have inside (τ : ℕ × ℕ) (hτ : τ ∈ legs i) :
      (PlanarMonotoneRectilinearThreeSat.varInterval i (lit i τ.1 τ.2).1).1 ≤ leg i τ.1 τ.2 ∧
        leg i τ.1 τ.2 ≤ (PlanarMonotoneRectilinearThreeSat.varInterval i (lit i τ.1 τ.2).1).2 := by
    obtain ⟨hc, hj⟩ := mem_legs.1 hτ
    exact hw.2.2.2.2.2.2.2.2.1 τ.1 hc τ.2 hj
  have bound (τ : ℕ × ℕ) (hτ : τ ∈ legs i) : (lit i τ.1 τ.2).1 < i.1 := by
    obtain ⟨hc, -⟩ := mem_legs.1 hτ
    exact (hw.1 _ (List.getElem_mem hc)).2.2 _ (lit_mem hτ)
  by_contra hne
  have hd := hw.2.2.2.2.2.2.1 _ (bound ν hν) _ (bound κ hκ) hne
  have a1 := inside μ hμ
  have a2 := inside ν hν
  have a3 := inside κ hκ
  rw [he] at a1
  unfold key at h1 h2
  split_ifs at h1 h2 <;> omega

private def Edge (i : Drawing) (v q : ℕ) : Prop :=
  q < 17 * i.2.1.length ∧ ∃ l ∈ (target i).2.getD q [], l.1 = v

omit hw in
private theorem edge_classify {v q : ℕ} (he : Edge i v q) :
    Internal i v q ∨ Far i v q ∨ Link i v q := by
  obtain ⟨hq, hv⟩ := he
  have hc : q / 17 < i.2.1.length := by omega
  have hr : q % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have e : (target i).2.getD q [] = (gadget i (q / 17)).getD (q % 17) [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← target_get i hc hr]
    congr 2
    omega
  rw [e] at hv
  have := classify i hr hv
  rwa [show 17 * (q / 17) + q % 17 = q by omega] at this

private theorem edge_var {v q : ℕ} (he : Edge i v q) : v / 32 < i.2.1.length := by
  obtain ⟨hq, l, hl, rfl⟩ := he
  have hm : (target i).2.getD q [] ∈ (target i).2 := by
    rw [List.getD_eq_getElem _ _ (by rw [length_target]; exact hq)]
    exact List.getElem_mem _
  have := target_bound hw hm l hl
  omega

omit hw in
private theorem varJ_lt (r : ℕ) (hr : r < 32) : varJ r < 3 := by unfold varJ; split_ifs <;> omega

omit hw in
private theorem clauseJ_lt (r : ℕ) (hr : r < 17) : clauseJ r < 3 := by
  unfold clauseJ; split_ifs <;> omega

omit hw in
private theorem posV_split (v : ℕ) : posV i v / 64 = blockId i (v / 32) (varJ (v % 32)) ∧
    posV i v % 64 = varLocal (side i (v / 32)) (v % 32) := by
  have := varLocal_lt (side i (v / 32)) (v % 32)
  unfold posV
  omega

omit hw in
private theorem posC_split (q : ℕ) : posC i q / 64 = blockId i (q / 17) (clauseJ (q % 17)) ∧
    posC i q % 64 = clauseLocal (side i (q / 17)) (q % 17) := by
  have := clauseLocal_lt (side i (q / 17)) (q % 17)
  unfold posC
  omega

omit hw in
private theorem pattern_fst (σ : Bool) : ∀ e ∈ pattern σ, e.1 ≠ 18 := by cases σ <;> decide

omit hw in
private theorem varLocal_leg (σ : Bool) {j r : ℕ} (hr : r < 10) :
    varLocal σ (2 + 10 * j + r) = tableV σ r := by
  unfold varLocal
  simp only [show ¬2 + 10 * j + r = 0 by omega, show ¬2 + 10 * j + r = 1 by omega, ↓reduceIte]
  congr 1
  omega

-- Endpoints of edges never sit at position 18 of a block.
private theorem edge_local {v q : ℕ} (he : Edge i v q) :
    varLocal (side i (v / 32)) (v % 32) ≠ 18 := by
  have hc : q / 17 < i.2.1.length := by have := he.1; omega
  rcases edge_classify he with ⟨h1, -, h3⟩ | ⟨-, j, -, hj, rfl⟩ | ⟨j, -, -, μ, hμ, rfl⟩
  · rw [h1]
    exact pattern_fst _ _ h3
  · have hj3 : j < 3 := lt_of_lt_of_le hj (size_le hw hc)
    rw [slot_mod hj3 (by norm_num), varLocal_leg _ (by norm_num)]
    cases side i (slot (q / 17) j 0 / 32) <;> simp [tableV]
  · obtain ⟨hμl, -⟩ := mem_before.1 hμ
    obtain ⟨hμc, hμj⟩ := mem_legs.1 hμl
    have hj3 : μ.2 < 3 := lt_of_lt_of_le hμj (size_le hw hμc)
    rw [slot_mod hj3 (by norm_num), varLocal_leg _ (by norm_num)]
    simp [tableV]

omit hw in
private theorem clauseLocal_le (σ : Bool) (r : ℕ) : clauseLocal σ r ≤ 15 := by
  unfold clauseLocal tableC
  split_ifs <;> (try split) <;> omega

omit hw in
private theorem varJ_leg {j r : ℕ} (hj : j < 3) (hr : r < 10) : varJ (2 + 10 * j + r) = j := by
  unfold varJ
  simp only [show ¬2 + 10 * j + r < 2 by omega, ↓reduceIte]
  omega

omit hw in
private theorem clauseJ_leg {j t : ℕ} (hj : j < 3) (ht : t < 5) : clauseJ (2 + 5 * j + t) = j := by
  unfold clauseJ
  simp only [show ¬2 + 5 * j + t < 2 by omega, ↓reduceIte]
  omega

omit hw in
private theorem clauseLocal_leg (σ : Bool) {j t : ℕ} (ht : t < 5) :
    clauseLocal σ (2 + 5 * j + t) = tableC σ t := by
  unfold clauseLocal
  simp only [show ¬2 + 5 * j + t = 0 by omega, show ¬2 + 5 * j + t = 1 by omega, ↓reduceIte]
  congr 1
  omega

omit hw in
private theorem varLocal_le (σ : Bool) (r : ℕ) : varLocal σ r ≤ 18 := by
  unfold varLocal tableV
  split_ifs <;> (try split) <;> omega

-- The two ends of a chain edge: the negated copy of the previous leg and the chain clause.
private theorem link_pos {v q : ℕ} (hl : Link i v q) (hq : q < 17 * i.2.1.length) :
    ∃ μ ∈ legs i, ∃ j < size i (q / 17), μ ∈ before i (q / 17) j ∧
      posV i v = key i μ.1 μ.2 * 64 + 17 ∧ posC i q = key i (q / 17) j * 64 := by
  obtain ⟨j, hj, hr, μ, hμ, rfl⟩ := hl
  have hc : q / 17 < i.2.1.length := by omega
  obtain ⟨hμl, -⟩ := mem_before.1 hμ
  obtain ⟨hμc, hμj⟩ := mem_legs.1 hμl
  have hμ3 : μ.2 < 3 := lt_of_lt_of_le hμj (size_le hw hμc)
  have hj3 : j < 3 := lt_of_lt_of_le hj (size_le hw hc)
  refine ⟨μ, hμl, j, hj, hμ, ?_, ?_⟩
  · unfold posV
    rw [slot_div hμ3 (by norm_num), slot_mod hμ3 (by norm_num), varJ_leg hμ3 (by norm_num),
      varLocal_leg _ (by norm_num)]
    simp [blockId, hμj, tableV]
  · unfold posC
    rw [hr, show 6 + 5 * j = 2 + 5 * j + 4 by omega, clauseJ_leg hj3 (by norm_num),
      clauseLocal_leg _ (by norm_num)]
    simp [blockId, hj, tableC]

-- No endpoint of an edge sits strictly between the two ends of a chain edge.
private theorem link_gap {v q : ℕ} (hl : Link i v q) (hq : q < 17 * i.2.1.length)
    {c' j' ℓ : ℕ} (hc' : c' < i.2.1.length) (hj' : j' < 3) (hℓ : ℓ ≤ 18) (h18 : ℓ ≠ 18)
    (h1 : posV i v < blockId i c' j' * 64 + ℓ) (h2 : blockId i c' j' * 64 + ℓ < posC i q) :
    False := by
  obtain ⟨μ, hμl, j, hj, hμ, e1, e2⟩ := link_pos hw hl hq
  have hc : q / 17 < i.2.1.length := by omega
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨-, he, hk, hmax⟩ := mem_before.1 hμ
  have hlam : (q / 17, j) ∈ legs i := mem_legs.2 ⟨hc, hj⟩
  have hbig := key_lt_big hw hlam
  by_cases hu : j' < size i c'
  · have hb : blockId i c' j' = key i c' j' := by simp [blockId, hu]
    rw [hb] at h1 h2
    have hν : (c', j') ∈ legs i := mem_legs.2 ⟨hc', hu⟩
    have k1 : key i μ.1 μ.2 < key i c' j' := by omega
    have k2 : key i c' j' < key i (q / 17) j := by omega
    exact hmax (c', j') hν ⟨between_var hw hμl hν hlam he k1 k2, k1, k2⟩
  · have hb : blockId i c' j' = big i + 3 * c' + j' := by simp [blockId, hu]
    rw [hb] at h2
    omega

omit hw in
private theorem cross_inside {a b c d : ℕ} (h : Cross a b c d) :
    (min a b < c ∧ c < max a b) ∨ (min a b < d ∧ d < max a b) := by
  unfold Cross at h; omega

omit hw in
private theorem cross_symm {a b c d : ℕ} (h : Cross a b c d) : Cross c d a b := by
  unfold Cross at *; omega

-- A chain edge crosses no edge.
private theorem link_free {v q v' q' : ℕ} (hl : Link i v q) (e : Edge i v q) (e' : Edge i v' q')
    (hc : Cross (posV i v) (posC i q) (posV i v') (posC i q')) : False := by
  obtain ⟨μ, -, j, -, hμ, p1, p2⟩ := link_pos hw hl e.1
  have hlt : posV i v < posC i q := by
    have := (mem_before.1 hμ).2.2.1
    rw [p1, p2]
    omega
  have hv' := edge_var hw e'
  have hq' : q' / 17 < i.2.1.length := by have := e'.1; omega
  rcases cross_inside hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [min_eq_left hlt.le] at h1
    rw [max_eq_right hlt.le] at h2
    have hlv : posV i v' = blockId i (v' / 32) (varJ (v' % 32)) * 64 +
        varLocal (side i (v' / 32)) (v' % 32) := rfl
    rw [hlv] at h1 h2
    exact link_gap hw hl e.1 hv' (varJ_lt _ (Nat.mod_lt _ (by norm_num)))
      (varLocal_le _ _) (edge_local hw e') h1 h2
  · rw [min_eq_left hlt.le] at h1
    rw [max_eq_right hlt.le] at h2
    have hlc : posC i q' = blockId i (q' / 17) (clauseJ (q' % 17)) * 64 +
        clauseLocal (side i (q' / 17)) (q' % 17) := rfl
    rw [hlc] at h1 h2
    have := clauseLocal_le (side i (q' / 17)) (q' % 17)
    exact link_gap hw hl e.1 hq' (clauseJ_lt _ (Nat.mod_lt _ (by norm_num))) (by omega)
      (by omega) h1 h2

-- The page of an edge: selector edges to the other legs on the side of their clause, the others
-- on the opposite side.
private def page (i : Drawing) (v q : ℕ) : Bool :=
  if q % 17 = 1 ∧ varJ (v % 32) ≠ 0 then side i (q / 17) else !side i (q / 17)

omit hw in
private theorem page_internal {v q : ℕ} (h : Internal i v q) : page i v q = !side i (q / 17) := by
  have hn : ¬(q % 17 = 1 ∧ varJ (v % 32) ≠ 0) := by
    rintro ⟨h1, h2⟩
    rw [h.2.1, h1] at h2
    exact h2 rfl
  simp only [page, hn, ↓reduceIte]

private theorem far_pos {v q : ℕ} (h : Far i v q) (hq : q < 17 * i.2.1.length) :
    ∃ j, 1 ≤ j ∧ j < size i (q / 17) ∧ page i v q = side i (q / 17) ∧
      posC i q = key i (q / 17) 0 * 64 + clauseLocal (side i (q / 17)) 1 ∧
      posV i v = key i (q / 17) j * 64 + tableV (side i (q / 17)) 0 := by
  obtain ⟨hr, j, hj1, hj, rfl⟩ := h
  have hc : q / 17 < i.2.1.length := by omega
  have hj3 : j < 3 := lt_of_lt_of_le hj (size_le hw hc)
  refine ⟨j, hj1, hj, ?_, ?_, ?_⟩
  · unfold page
    have hy : q % 17 = 1 ∧ varJ (slot (q / 17) j 0 % 32) ≠ 0 :=
      ⟨hr, by rw [slot_mod hj3 (by norm_num), varJ_leg hj3 (by norm_num)]; omega⟩
    simp only [hy, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · unfold posC
    rw [hr]
    simp [blockId, clauseJ, show 0 < size i (q / 17) by omega]
  · unfold posV
    rw [slot_div hj3 (by norm_num), slot_mod hj3 (by norm_num), varJ_leg hj3 (by norm_num),
      varLocal_leg _ (by norm_num)]
    simp [blockId, hj]

omit hw in
private theorem internal_pos {v q : ℕ} (h : Internal i v q) :
    posV i v = blockId i (q / 17) (clauseJ (q % 17)) * 64 + varLocal (side i (q / 17)) (v % 32) ∧
      posC i q = blockId i (q / 17) (clauseJ (q % 17)) * 64 +
        clauseLocal (side i (q / 17)) (q % 17) := by
  refine ⟨?_, rfl⟩
  unfold posV
  rw [h.1, h.2.1]

-- An edge inside a block and a selector edge on the same page do not cross.
private theorem internal_far {v q v' q' : ℕ} (h : Internal i v q) (e : Edge i v q)
    (h' : Far i v' q') (e' : Edge i v' q') (hp : page i v q = page i v' q')
    (hc : Cross (posV i v) (posC i q) (posV i v') (posC i q')) : False := by
  obtain ⟨p1, p2⟩ := internal_pos h
  obtain ⟨j, hj1, hj, pg, p3, p4⟩ := far_pos hw h' e'.1
  have hc1 : q / 17 < i.2.1.length := by have := e.1; omega
  have hc2 : q' / 17 < i.2.1.length := by have := e'.1; omega
  have hJ := clauseJ_lt (q % 17) (Nat.mod_lt _ (by norm_num))
  have l1 := varLocal_lt (side i (q / 17)) (v % 32)
  have l2 := clauseLocal_lt (side i (q / 17)) (q % 17)
  have l3 := clauseLocal_lt (side i (q' / 17)) 1
  have hj3 : j < 3 := lt_of_lt_of_le hj (size_le hw hc2)
  have l4 : tableV (side i (q' / 17)) 0 < 64 := by
    cases side i (q' / 17) <;> simp [tableV]
  have b0 : blockId i (q' / 17) 0 = key i (q' / 17) 0 := by
    simp [blockId, show 0 < size i (q' / 17) by omega]
  have bj : blockId i (q' / 17) j = key i (q' / 17) j := by simp [blockId, hj]
  rw [page_internal h, pg] at hp
  -- An end of the selector edge lies in the block of the other edge.
  have same : q / 17 = q' / 17 := by
    rw [p1, p2, p3, p4] at hc
    rcases cross_inside hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e : blockId i (q / 17) (clauseJ (q % 17)) = blockId i (q' / 17) j := by
        rw [bj]; omega
      exact (blockId_inj hw hc1 hc2 hJ hj3 e).1
    · have e : blockId i (q / 17) (clauseJ (q % 17)) = blockId i (q' / 17) 0 := by
        rw [b0]; omega
      exact (blockId_inj hw hc1 hc2 hJ (by norm_num) e).1
  rw [same] at hp
  cases side i (q' / 17) <;> simp at hp

-- Two edges inside blocks do not cross.
private theorem internal_internal {v q v' q' : ℕ} (h : Internal i v q) (e : Edge i v q)
    (h' : Internal i v' q') (e' : Edge i v' q')
    (hc : Cross (posV i v) (posC i q) (posV i v') (posC i q')) : False := by
  obtain ⟨p1, p2⟩ := internal_pos h
  obtain ⟨p3, p4⟩ := internal_pos h'
  have hc1 : q / 17 < i.2.1.length := by have := e.1; omega
  have hc2 : q' / 17 < i.2.1.length := by have := e'.1; omega
  have hJ := clauseJ_lt (q % 17) (Nat.mod_lt _ (by norm_num))
  have hJ' := clauseJ_lt (q' % 17) (Nat.mod_lt _ (by norm_num))
  have l1 := varLocal_lt (side i (q / 17)) (v % 32)
  have l2 := clauseLocal_lt (side i (q / 17)) (q % 17)
  have l3 := varLocal_lt (side i (q' / 17)) (v' % 32)
  have l4 := clauseLocal_lt (side i (q' / 17)) (q' % 17)
  rw [p1, p2, p3, p4] at hc
  have eb : blockId i (q / 17) (clauseJ (q % 17)) = blockId i (q' / 17) (clauseJ (q' % 17)) := by
    rcases cross_inside hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  obtain ⟨ec, -⟩ := blockId_inj hw hc1 hc2 hJ hJ' eb
  rw [eb, ← ec] at hc
  have h3 := h'.2.2
  rw [← ec] at h3
  exact pattern_clear _ _ h.2.2 _ h3 (cross_shift _ hc)

-- Two selector edges on the same page do not cross.
private theorem far_far {v q v' q' : ℕ} (h : Far i v q) (e : Edge i v q)
    (h' : Far i v' q') (e' : Edge i v' q') (hp : page i v q = page i v' q')
    (hc : Cross (posV i v) (posC i q) (posV i v') (posC i q')) : False := by
  obtain ⟨j, hj1, hj, pg, p1, p2⟩ := far_pos hw h e.1
  obtain ⟨j', hj1', hj', pg', p3, p4⟩ := far_pos hw h' e'.1
  have hc1 : q / 17 < i.2.1.length := by have := e.1; omega
  have hc2 : q' / 17 < i.2.1.length := by have := e'.1; omega
  rw [pg, pg'] at hp
  rw [p1, p2, p3, p4, hp] at hc
  have l1 := clauseLocal_lt (side i (q' / 17)) 1
  have l2 : tableV (side i (q' / 17)) 0 < 64 := by cases side i (q' / 17) <;> simp [tableV]
  by_cases hcc : q / 17 = q' / 17
  · rw [hcc] at hc
    unfold Cross at hc
    omega
  -- The four legs are distinct, so their keys and then their abscissae cross.
  have m0 : (q / 17, 0) ∈ legs i := mem_legs.2 ⟨hc1, by omega⟩
  have mj : (q / 17, j) ∈ legs i := mem_legs.2 ⟨hc1, hj⟩
  have m0' : (q' / 17, 0) ∈ legs i := mem_legs.2 ⟨hc2, by omega⟩
  have mj' : (q' / 17, j') ∈ legs i := mem_legs.2 ⟨hc2, hj'⟩
  have ne (μ ν : ℕ × ℕ) (hμ : μ ∈ legs i) (hν : ν ∈ legs i) (hne : μ ≠ ν) :
      key i μ.1 μ.2 ≠ key i ν.1 ν.2 := fun e => hne (key_inj hw hμ hν e)
  have n1 := ne _ _ mj m0 (by simp; omega)
  have n2 := ne _ _ mj mj' (by simp; omega)
  have n3 := ne _ _ mj m0' (by simp; omega)
  have n4 := ne _ _ m0 mj' (by simp; omega)
  have n5 := ne _ _ m0 m0' (by simp; omega)
  have n6 := ne _ _ mj' m0' (by simp; omega)
  simp only at n1 n2 n3 n4 n5 n6
  have hs : side i (q / 17) = side i (q' / 17) := hp
  have kc : Cross (key i (q / 17) j) (key i (q / 17) 0) (key i (q' / 17) j')
      (key i (q' / 17) 0) := by
    unfold Cross at hc ⊢
    omega
  have xc : Cross (leg i (q / 17) j) (leg i (q / 17) 0) (leg i (q' / 17) j')
      (leg i (q' / 17) 0) := by
    unfold key at kc
    rw [hs] at kc
    unfold Cross at kc ⊢
    split_ifs at kc <;> omega
  have hn := hw.2.2.2.2.2.2.2.2.2.2
  have z1 : 0 < (clause i (q / 17)).length := show 0 < size i (q / 17) by omega
  have z2 : 0 < (clause i (q' / 17)).length := show 0 < size i (q' / 17) by omega
  unfold Cross at xc
  rcases le_total (PlanarMonotoneRectilinearThreeSat.height i (q' / 17))
      (PlanarMonotoneRectilinearThreeSat.height i (q / 17)) with hh | hh
  · have a1 := hn _ hc1 _ hc2 hcc hs hh j hj j' hj' 0 z2
    have a2 := hn _ hc1 _ hc2 hcc hs hh j hj 0 z2 j' hj'
    have a3 := hn _ hc1 _ hc2 hcc hs hh 0 z1 j' hj' 0 z2
    have a4 := hn _ hc1 _ hc2 hcc hs hh 0 z1 0 z2 j' hj'
    omega
  · have a1 := hn _ hc2 _ hc1 (Ne.symm hcc) hs.symm hh j' hj' j hj 0 z1
    have a2 := hn _ hc2 _ hc1 (Ne.symm hcc) hs.symm hh j' hj' 0 z1 j hj
    have a3 := hn _ hc2 _ hc1 (Ne.symm hcc) hs.symm hh 0 z2 j hj 0 z1
    have a4 := hn _ hc2 _ hc1 (Ne.symm hcc) hs.symm hh 0 z2 0 z1 j hj
    omega

private theorem no_cross {v q v' q' : ℕ} (e : Edge i v q) (e' : Edge i v' q')
    (hp : page i v q = page i v' q') (hc : Cross (posV i v) (posC i q) (posV i v') (posC i q')) :
    False := by
  rcases edge_classify e with h | h | h
  · rcases edge_classify e' with h' | h' | h'
    · exact internal_internal hw h e h' e' hc
    · exact internal_far hw h e h' e' hp hc
    · exact link_free hw h' e' e (cross_symm hc)
  · rcases edge_classify e' with h' | h' | h'
    · exact internal_far hw h' e' h e hp.symm (cross_symm hc)
    · exact far_far hw h e h' e' hp hc
    · exact link_free hw h' e' e (cross_symm hc)
  · exact link_free hw h e e' hc

end Geometry





/-! ### Planarity of the target -/



private theorem posV_inj {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
    {v v' : ℕ} (hv : v < 32 * i.2.1.length) (hv' : v' < 32 * i.2.1.length)
    (h : posV i v = posV i v') : v = v' := by
  obtain ⟨d1, m1⟩ := posV_split (i := i) v
  obtain ⟨d2, m2⟩ := posV_split (i := i) v'
  have hr : v % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hr' : v' % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have c1 : v / 32 < i.2.1.length := by omega
  have c2 : v' / 32 < i.2.1.length := by omega
  obtain ⟨hc, hj⟩ := blockId_inj hw c1 c2 (varJ_lt _ hr) (varJ_lt _ hr')
    (by rw [← d1, ← d2, h])
  have hl : varLocal (side i (v / 32)) (v % 32) = varLocal (side i (v / 32)) (v' % 32) := by
    rw [← m1, h, m2, hc]
  have := var_determined _ hr hr' hj hl
  omega

private theorem posC_inj {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
    {q q' : ℕ} (hq : q < 17 * i.2.1.length) (hq' : q' < 17 * i.2.1.length)
    (h : posC i q = posC i q') : q = q' := by
  obtain ⟨d1, m1⟩ := posC_split (i := i) q
  obtain ⟨d2, m2⟩ := posC_split (i := i) q'
  have hr : q % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have hr' : q' % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have c1 : q / 17 < i.2.1.length := by omega
  have c2 : q' / 17 < i.2.1.length := by omega
  obtain ⟨hc, hj⟩ := blockId_inj hw c1 c2 (clauseJ_lt _ hr) (clauseJ_lt _ hr')
    (by rw [← d1, ← d2, h])
  have hl : clauseLocal (side i (q / 17)) (q % 17) = clauseLocal (side i (q / 17)) (q' % 17) := by
    rw [← m1, h, m2, hc]
  have := clause_determined _ hr hr' hj hl
  omega

private theorem posV_ne_posC {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i)
    {v q : ℕ} (hv : v < 32 * i.2.1.length) (hq : q < 17 * i.2.1.length) : posV i v ≠ posC i q := by
  intro h
  obtain ⟨d1, m1⟩ := posV_split (i := i) v
  obtain ⟨d2, m2⟩ := posC_split (i := i) q
  have hr : v % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hr' : q % 17 < 17 := Nat.mod_lt _ (by norm_num)
  have c1 : v / 32 < i.2.1.length := by omega
  have c2 : q / 17 < i.2.1.length := by omega
  obtain ⟨hc, -⟩ := blockId_inj hw c1 c2 (varJ_lt _ hr) (clauseJ_lt _ hr')
    (by rw [← d1, ← d2, h])
  apply local_ne (side i (v / 32)) _ _ hr hr'
  rw [← m1, h, m2, hc]

private theorem planar_target {i : Drawing} (hw : PlanarMonotoneRectilinearThreeSat.WellFormed i) :
    (IncidenceGraph (target i)).IsPlanar := by
  classical
  apply MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
  have hN : (target i).1 = 32 * i.2.1.length := rfl
  have hM : (target i).2.length = 17 * i.2.1.length := length_target i
  let pos : Fin (target i).1 ⊕ Fin (target i).2.length → ℕ :=
    Sum.elim (fun v => posV i v) (fun q => posC i q)
  have rep : ∀ e : (IncidenceGraph (target i)).edgeSet, ∃ (v : Fin (target i).1)
      (q : Fin (target i).2.length), e.val = s(Sum.inl v, Sum.inr q) ∧ Edge i v q := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [IncidenceGraph, SimpleGraph.fromRel_adj] at he
      have edge (u : Fin (target i).1) (c : Fin (target i).2.length)
          (h : ∃ l ∈ (target i).2[c], l.1 = (u : ℕ)) : Edge i u c := by
        refine ⟨hM ▸ c.isLt, ?_⟩
        rw [List.getD_eq_getElem _ _ c.isLt]
        exact h
      rcases he.2 with ⟨u, c, rfl, rfl, h⟩ | ⟨u, c, rfl, rfl, h⟩
      · exact ⟨u, c, rfl, edge u c h⟩
      · exact ⟨u, c, Sym2.eq_swap, edge u c h⟩
  let color : (IncidenceGraph (target i)).edgeSet → Fin 2 := fun e =>
    if ∃ (v : Fin (target i).1) (q : Fin (target i).2.length),
      e.val = s(Sum.inl v, Sum.inr q) ∧ page i v q = true then 1 else 0
  have hcolor (e : (IncidenceGraph (target i)).edgeSet) (v : Fin (target i).1)
      (q : Fin (target i).2.length) (h : e.val = s(Sum.inl v, Sum.inr q)) :
      color e = if page i v q = true then 1 else 0 := by
    simp only [color]
    congr 1
    apply propext
    constructor
    · rintro ⟨v', q', h', hp⟩
      rw [h] at h'
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Prod.swap_prod_mk, reduceCtorEq, and_false, or_false] at h'
      rw [h'.1, h'.2]
      exact hp
    · intro hp
      exact ⟨v, q, h, hp⟩
  refine ⟨pos, ?_, color, fun e₁ e₂ hcr => ?_⟩
  · rintro (v | q) (v' | q') h
    · exact congrArg Sum.inl (Fin.ext (posV_inj hw (hN ▸ v.isLt) (hN ▸ v'.isLt) h))
    · exact absurd h (posV_ne_posC hw (hN ▸ v.isLt) (hM ▸ q'.isLt))
    · exact absurd h.symm (posV_ne_posC hw (hN ▸ v'.isLt) (hM ▸ q.isLt))
    · exact congrArg Sum.inr (Fin.ext (posC_inj hw (hM ▸ q.isLt) (hM ▸ q'.isLt) h))
  obtain ⟨v₁, q₁, h₁, E₁⟩ := rep e₁
  obtain ⟨v₂, q₂, h₂, E₂⟩ := rep e₂
  rw [hcolor e₁ v₁ q₁ h₁, hcolor e₂ v₂ q₂ h₂]
  intro hc
  have hp : page i v₁ q₁ = page i v₂ q₂ := by
    revert hc
    cases page i v₁ q₁ <;> cases page i v₂ q₂ <;> simp
  apply no_cross hw E₁ E₂ hp
  obtain ⟨a, b, x, y, ha, hb, hab, hx, hy, hxy, hr⟩ := hcr
  rw [h₁] at ha hb
  rw [h₂] at hx hy
  simp only [Sym2.mem_iff] at ha hb hx hy
  unfold Cross
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;> simp only [ne_eq, not_true_eq_false] at hab hxy <;>
    simp only [pos, Sum.elim_inl, Sum.elim_inr] at hr <;> omega

/-! ### The reduction on bit strings -/

private def noInstance : OneInThreeSatInstance := (0, [[]])

private def emit (i : Drawing) : OneInThreeSatInstance :=
  if wellFormedB i = true then target i else noInstance

private theorem rawEmit : PolyRaw emit :=
  (PolyRaw.ite rawWellFormedB rawTarget (PolyRaw.const noInstance)).congr fun i => by
    unfold emit
    cases wellFormedB i <;> rfl

private theorem reduction : Cslib.CookLevin.PolyManyOneRed
    PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec
    planarPositiveOneInThreeSatDec := by
  refine ⟨_, (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
          polyCanonical_bool)))
        (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
          polyCanonical_nat)) (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
            (polyCanonical_list (polyCanonical_list polyCanonical_nat))))))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_bool)))
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)) (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list (polyDecodable_list polyDecodable_nat))))))
      rawEmit noInstance).comp polyEncode, fun x => ?_⟩
  have no : ¬WellFormed noInstance := fun h => by
    have := (h.1.1 [] (by simp [noInstance])).1
    simp at this
  have accept (j : OneInThreeSatInstance) : planarPositiveOneInThreeSatDec (bitEncode j) = true ↔
      WellFormed j ∧ OneInThreeSatFeasible j := by
    simp [planarPositiveOneInThreeSatDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Function.comp_apply, accept]
  unfold PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSatDec
  cases bitDecode (α := Drawing) x with
  | none => simp [no]
  | some i =>
    simp only [Option.elim_some, decide_eq_true_eq]
    by_cases h : wellFormedB i = true
    · obtain ⟨hw, -⟩ := (wellFormedB_iff i).1 h
      have he : emit i = target i := ite_eq_left_iff.mpr fun h' => absurd h h'
      rw [he, target_feasible_iff hw]
      exact ⟨fun ⟨_, hf⟩ => ⟨⟨target_wellFormed hw, planar_target hw⟩, hf⟩,
        fun ⟨_, hf⟩ => ⟨hw, hf⟩⟩
    · have he : emit i = noInstance := ite_eq_right_iff.mpr fun h' => absurd h' h
      rw [he]
      refine ⟨fun ⟨hw, ⟨as, _, hs⟩⟩ => ?_, fun ⟨hw, _⟩ => absurd hw no⟩
      exact absurd ((wellFormedB_iff i).2 ⟨hw, fun C hC => by
        obtain ⟨l, hl, -⟩ := CNFClause.satisfies_def.1 (hs C hC)
        exact List.length_pos_of_mem hl⟩) h

/-- **PLANAR POSITIVE ONE-IN-THREE 3SAT is NP-complete.** Source: Moore and Robson (2001),
Section 3.1 (Laroche, 1992). -/
public theorem planarPositiveOneInThreeSat_npComplete :
    planarPositiveOneInThreeSatDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarPositiveOneInThreeSatDec :=
  ⟨membership, fun L h => Cslib.Complexity.PolyManyOneRed.trans
    (PlanarMonotoneRectilinearThreeSat.planarMonotoneRectilinearThreeSat_npComplete.2 L h)
    reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarPositiveOneInThreeSat
