/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# CUBIC SUBGRAPH belongs to NP

A certificate for an instance `(n, E)` is `delimit w₁ ++ w₂`. The first part `w₁` is a GRAPH
COLORING certificate for the instance `(n, E, n)`. Every graph on `n` vertices is `n`-colorable, so
GRAPH COLORING accepts `(n, E, n)` exactly when `(n, E)` is well formed
(`graphColoringDec_toGraphColoring`), and its certificate check
`GraphColoring.Verification.gcCheck` checks well-formedness. The second part `w₂` lists stars
`(z, y₁, y₂, y₃)`: a vertex `z` of the subgraph and its three neighbours. The check `check i C` asks
that the list `C` of stars is nonempty; that the three neighbours of each star are distinct, each
joined to the centre by an edge of `E` and each the centre of a star that lists the centre; and that
two stars with the same centre list the same neighbours in the same order. Vertices are only
compared, never enumerated, so the certificate stays short when `n` is large.

* `check_sound`, `check_complete`: on a well-formed instance, a passing list of stars gives a
  nonempty subgraph in which every vertex has degree `0` or `3`, two vertices being adjacent when a
  star centred at one of them lists the other; and every such subgraph passes the list of the stars
  of the endpoints of its edges in `E` (`certificateOf`). With `w₁`, the certificate has at most
  `200 (|x| + 1)²` bits on an encoding `x`.
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `cubicSubgraph_mem_NP`: CUBIC SUBGRAPH belongs to NP.

The scaffolding of the verifier, a check on decoded instances read on raw bit strings through
`allF_decode` and `anyF_decode`, its polynomial-time proof `polyVerify` through
`MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw`, and the bound on the length of the
certificate, is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. Checking
an instance with GRAPH COLORING's certificate check through a transducer on raw bit strings follows
`CSLibExt.Complexity.NPComplete.CutCoverCutCoverMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A star `(z, y₁, y₂, y₃)`: a vertex `z` and three vertices `y₁, y₂, y₃`, its neighbours in
the subgraph. -/
private abbrev CubicStar := ℕ × ℕ × ℕ × ℕ

/-- The edge list `E` lists the edge `{z, y}`, as `(z, y)` or as `(y, z)`. -/
private def edgeListed (E : List (ℕ × ℕ)) (z y : ℕ) : Bool :=
  E.any fun e => decide (e.1 = z) && decide (e.2 = y) || decide (e.1 = y) && decide (e.2 = z)

/-- The star `s` lists `y` among its three neighbours. -/
private def listsNbr (s : CubicStar) (y : ℕ) : Bool :=
  decide (s.2.1 = y) || decide (s.2.2.1 = y) || decide (s.2.2.2 = y)

/-- Some star of `C` is centred at `y` and lists `z` among its neighbours. -/
private def listedBack (C : List CubicStar) (z y : ℕ) : Bool :=
  C.any fun t => decide (t.1 = y) && listsNbr t z

/-- A neighbour `y` of a star centred at `z`: `E` lists `{z, y}`, and some star of `C` is
centred at `y` and lists `z`. -/
private def nbrOk (E : List (ℕ × ℕ)) (C : List CubicStar) (z y : ℕ) : Bool :=
  edgeListed E z y && listedBack C z y

/-- A star whose three neighbours are distinct and pass `nbrOk`. -/
private def starOk (E : List (ℕ × ℕ)) (C : List CubicStar) (s : CubicStar) : Bool :=
  nbrOk E C s.1 s.2.1 && nbrOk E C s.1 s.2.2.1 && nbrOk E C s.1 s.2.2.2 &&
    !decide (s.2.1 = s.2.2.1) && !decide (s.2.1 = s.2.2.2) && !decide (s.2.2.1 = s.2.2.2)

/-- Two stars with the same centre list the same neighbours, in the same order. -/
private def sameNbrs (s t : CubicStar) : Bool :=
  !decide (s.1 = t.1) ||
    decide (s.2.1 = t.2.1) && decide (s.2.2.1 = t.2.2.1) && decide (s.2.2.2 = t.2.2.2)

/-- The check of a list `C` of stars against a decoded instance `(n, E)`: `C` is nonempty, each
star passes `starOk`, and two stars with the same centre list the same neighbours in the same
order. -/
private def check (i : CubicSubgraphInstance) (C : List CubicStar) : Bool :=
  !C.isEmpty && C.all (starOk i.2 C) && C.all fun s => C.all (sameNbrs s)

private theorem listsNbr_iff (s : CubicStar) (y : ℕ) :
    listsNbr s y = true ↔ y = s.2.1 ∨ y = s.2.2.1 ∨ y = s.2.2.2 := by
  simp only [listsNbr, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  constructor <;> rintro (h | h | h) <;> simp [h]

private theorem edgeListed_spec {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E)) {z y : ℕ}
    (h : edgeListed E z y = true) :
    z < n ∧ y < n ∧ z ≠ y ∧ ((z, y) ∈ E ∨ (y, z) ∈ E) := by
  simp only [edgeListed, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    exact ⟨h₁, h₂, h₃, Or.inl he⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    exact ⟨h₂, h₁, Ne.symm h₃, Or.inr he⟩

private theorem edgeListed_of_mem {E : List (ℕ × ℕ)} {z y : ℕ} (h : (z, y) ∈ E ∨ (y, z) ∈ E) :
    edgeListed E z y = true := by
  simp only [edgeListed, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

/-- What `starOk` gives on a well-formed instance: each neighbour `y` of the star is joined to
its centre by an edge of `E`, both are vertices, and some star of `C` centred at `y` lists the
centre; and the three neighbours are distinct. -/
private theorem starOk_spec {n : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    {C : List CubicStar} {s : CubicStar} (h : starOk E C s = true) :
    (∀ y, listsNbr s y = true → s.1 < n ∧ y < n ∧ s.1 ≠ y ∧ ((s.1, y) ∈ E ∨ (y, s.1) ∈ E) ∧
      ∃ t ∈ C, t.1 = y ∧ listsNbr t s.1 = true) ∧
    s.2.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.2 ∧ s.2.2.1 ≠ s.2.2.2 := by
  simp only [starOk, nbrOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨e₁, b₁⟩, e₂, b₂⟩, e₃, b₃⟩, d₁₂⟩, d₁₃⟩, d₂₃⟩ := h
  refine ⟨fun y hy => ?_, d₁₂, d₁₃, d₂₃⟩
  have key : ∀ y, edgeListed E s.1 y = true → listedBack C s.1 y = true →
      s.1 < n ∧ y < n ∧ s.1 ≠ y ∧ ((s.1, y) ∈ E ∨ (y, s.1) ∈ E) ∧
        ∃ t ∈ C, t.1 = y ∧ listsNbr t s.1 = true := by
    intro y he hb
    simp only [listedBack, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨(edgeListed_spec hw he).1, (edgeListed_spec hw he).2.1, (edgeListed_spec hw he).2.2.1,
      (edgeListed_spec hw he).2.2.2, hb⟩
  rcases (listsNbr_iff s y).mp hy with rfl | rfl | rfl
  · exact key _ e₁ b₁
  · exact key _ e₂ b₂
  · exact key _ e₃ b₃

/-- **Soundness.** On a well-formed instance, a passing list of stars gives a nonempty subgraph
in which every vertex has degree `0` or `3`: two vertices are adjacent when a star centred at one
of them lists the other. -/
private theorem check_sound {i : CubicSubgraphInstance} {C : List CubicStar} (hw : WellFormed i)
    (h : check i C = true) : CubicSubgraphFeasible i := by
  classical
  obtain ⟨n, E⟩ := i
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at h
  obtain ⟨⟨hne, hstar⟩, hsame⟩ := h
  have spec := fun s (hs : s ∈ C) => starOk_spec hw (hstar s hs)
  -- Two stars of `C` with the same centre have the same neighbours.
  have hnbr : ∀ s ∈ C, ∀ t ∈ C, t.1 = s.1 → ∀ y, listsNbr t y = listsNbr s y := by
    intro s hs t ht hts y
    have := hsame t ht s hs
    simp only [sameNbrs, hts, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := this
    simp only [listsNbr, h₁, h₂, h₃]
  -- `R a b`: some star of `C` is centred at `a` and lists `b`.
  let R : Fin n → Fin n → Prop := fun a b => ∃ s ∈ C, s.1 = a.val ∧ listsNbr s b.val = true
  have hsymm : ∀ a b, R a b → R b a := by
    rintro a b ⟨s, hs, hsa, hsb⟩
    obtain ⟨t, ht, htb, hta⟩ := ((spec s hs).1 _ hsb).2.2.2.2
    exact ⟨t, ht, htb, hsa ▸ hta⟩
  let H : SimpleGraph (Fin n) := SimpleGraph.fromRel R
  have hadj : ∀ a b, H.Adj a b ↔ R a b := by
    intro a b
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact hsymm _ _ h
    · intro hab
      refine ⟨?_, Or.inl hab⟩
      rintro rfl
      obtain ⟨s, hs, hsa, hsb⟩ := hab
      exact ((spec s hs).1 _ hsb).2.2.1 hsa
  refine ⟨H, fun a b hab => ?_, ?_, fun a => ?_⟩
  · obtain ⟨s, hs, hsa, hsb⟩ := (hadj a b).mp hab
    obtain ⟨-, -, hab', hE⟩ := (spec s hs).1 _ hsb
    rw [hsa] at hab' hE
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hab' (congrArg Fin.val h), hE.1⟩
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil C hne
    have hsy : listsNbr s s.2.1 = true := by simp [listsNbr]
    obtain ⟨hz, hy, -⟩ := (spec s hs).1 _ hsy
    exact ⟨s(⟨s.1, hz⟩, ⟨s.2.1, hy⟩), (hadj _ _).mpr ⟨s, hs, rfl, hsy⟩⟩
  · by_cases hc : ∃ s ∈ C, s.1 = a.val
    · right
      obtain ⟨s, hs, hsa⟩ := hc
      obtain ⟨hall, d₁₂, d₁₃, d₂₃⟩ := spec s hs
      have h₁ := (hall s.2.1 (by simp [listsNbr])).2.1
      have h₂ := (hall s.2.2.1 (by simp [listsNbr])).2.1
      have h₃ := (hall s.2.2.2 (by simp [listsNbr])).2.1
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three]
      refine ⟨⟨s.2.1, h₁⟩, ⟨s.2.2.1, h₂⟩, ⟨s.2.2.2, h₃⟩,
        fun h => d₁₂ (congrArg Fin.val h), fun h => d₁₃ (congrArg Fin.val h),
        fun h => d₂₃ (congrArg Fin.val h), ?_⟩
      ext b
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, hadj,
        Fin.ext_iff]
      constructor
      · rintro ⟨t, ht, hta, htb⟩
        rw [hnbr s hs t ht (hta.trans hsa.symm)] at htb
        exact (listsNbr_iff s _).mp htb
      · intro hb
        exact ⟨s, hs, hsa, (listsNbr_iff s _).mpr hb⟩
    · left
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext b
      simp only [SimpleGraph.mem_neighborFinset, hadj, Finset.notMem_empty, iff_false]
      rintro ⟨s, hs, hsa, -⟩
      exact hc ⟨s, hs, hsa⟩

/-! ### The certificate of a cubic subgraph -/

open Classical in
/-- The star of a vertex `z` of a graph `H`: `z` and the first three entries of a list of its
neighbours, with `0` for missing entries. -/
private noncomputable def starOf {n : ℕ} (H : SimpleGraph (Fin n)) (z : Fin n) : CubicStar :=
  (z.val, ((H.neighborFinset z).toList.map Fin.val).getD 0 0,
    ((H.neighborFinset z).toList.map Fin.val).getD 1 0,
    ((H.neighborFinset z).toList.map Fin.val).getD 2 0)

open Classical in
/-- The certificate of a subgraph `H`: for each edge `(u, v)` of `E` that `H` keeps, the stars
of `u` and `v`. -/
private noncomputable def certificateOf (n : ℕ) (E : List (ℕ × ℕ)) (H : SimpleGraph (Fin n)) :
    List CubicStar :=
  E.flatMap fun e =>
    if h : e.1 < n ∧ e.2 < n then
      if H.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ then [starOf H ⟨e.1, h.1⟩, starOf H ⟨e.2, h.2⟩] else []
    else []

open Classical in
/-- The star of a vertex `z` of degree `3`: its centre is `z`, it lists exactly the neighbours of
`z`, and its three neighbours are distinct. -/
private theorem starOf_spec {n : ℕ} {H : SimpleGraph (Fin n)} {z : Fin n}
    (h3 : (H.neighborFinset z).card = 3) :
    (starOf H z).1 = z.val ∧
      (∀ y, listsNbr (starOf H z) y = true ↔ ∃ w, H.Adj z w ∧ w.val = y) ∧
      (starOf H z).2.1 ≠ (starOf H z).2.2.1 ∧ (starOf H z).2.1 ≠ (starOf H z).2.2.2 ∧
      (starOf H z).2.2.1 ≠ (starOf H z).2.2.2 := by
  have hlen : ((H.neighborFinset z).toList.map Fin.val).length = 3 := by
    simp [h3]
  have hnd : ((H.neighborFinset z).toList.map Fin.val).Nodup :=
    (Finset.nodup_toList _).map Fin.val_injective
  have hmem : ∀ y, y ∈ (H.neighborFinset z).toList.map Fin.val ↔ ∃ w, H.Adj z w ∧ w.val = y := by
    intro y
    simp
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp hlen
  have hs : starOf H z = (z.val, a, b, c) := by
    simp only [starOf, habc]
    rfl
  rw [habc] at hnd hmem
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rw [hs]
  refine ⟨rfl, fun y => ?_, hnd.1.1, hnd.1.2, hnd.2⟩
  rw [listsNbr_iff, ← hmem y]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

private theorem mem_certificateOf {n : ℕ} {E : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    {s : CubicStar} (hs : s ∈ certificateOf n E H) : ∃ z w : Fin n, H.Adj z w ∧ s = starOf H z := by
  classical
  simp only [certificateOf, List.mem_flatMap] at hs
  obtain ⟨e, -, he⟩ := hs
  split_ifs at he with h₁ h₂
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨_, _, h₂, rfl⟩
    · exact ⟨_, _, h₂.symm, rfl⟩
  · simp at he
  · simp at he

private theorem starOf_mem_certificateOf {n : ℕ} {E : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hle : H ≤ Graph (n, E)) {a b : Fin n} (hab : H.Adj a b) :
    starOf H a ∈ certificateOf n E H := by
  classical
  have hG := hle hab
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hG
  simp only [certificateOf, List.mem_flatMap]
  rcases hG.2 with he | he
  · refine ⟨_, he, ?_⟩
    simp [a.isLt, b.isLt, hab]
  · refine ⟨_, he, ?_⟩
    simp [a.isLt, b.isLt, hab.symm]

open Classical in
/-- **Completeness.** A nonempty subgraph `H` of the graph of `(n, E)` in which every vertex has
degree `0` or `3` passes its certificate. -/
private theorem check_complete {n : ℕ} {E : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    (hle : H ≤ Graph (n, E)) (hne : H.edgeSet.Nonempty)
    (hdeg : ∀ v, H.degree v = 0 ∨ H.degree v = 3) :
    check (n, E) (certificateOf n E H) = true := by
  have hdeg3 : ∀ z w : Fin n, H.Adj z w → (H.neighborFinset z).card = 3 := by
    intro z w hzw
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    refine (hdeg z).resolve_left fun h0 => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
    have : w ∈ H.neighborFinset z := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
    simp [h0] at this
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  refine ⟨⟨?_, fun s hs => ?_⟩, fun s hs t ht => ?_⟩
  · obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | mk a b => exact List.ne_nil_of_mem (starOf_mem_certificateOf hle he)
  · obtain ⟨z, w, hzw, rfl⟩ := mem_certificateOf hs
    obtain ⟨hc, hl, d₁₂, d₁₃, d₂₃⟩ := starOf_spec (hdeg3 z w hzw)
    have key : ∀ y, listsNbr (starOf H z) y = true →
        nbrOk E (certificateOf n E H) (starOf H z).1 y = true := by
      intro y hy
      obtain ⟨v, hzv, rfl⟩ := (hl y).mp hy
      rw [hc]
      simp only [nbrOk, Bool.and_eq_true]
      refine ⟨edgeListed_of_mem ?_, ?_⟩
      · have hG := hle hzv
        simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hG
        exact hG.2
      · simp only [listedBack, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        obtain ⟨hc', hl', -⟩ := starOf_spec (hdeg3 v z hzv.symm)
        exact ⟨starOf H v, starOf_mem_certificateOf hle hzv.symm, hc',
          (hl' z.val).mpr ⟨z, hzv.symm, rfl⟩⟩
    simp only [starOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨key _ (by simp [listsNbr]), key _ (by simp [listsNbr])⟩,
      key _ (by simp [listsNbr])⟩, d₁₂⟩, d₁₃⟩, d₂₃⟩
  · obtain ⟨a, -, -, rfl⟩ := mem_certificateOf hs
    obtain ⟨b, -, -, rfl⟩ := mem_certificateOf ht
    by_cases hab : a = b
    · subst hab
      simp [sameNbrs]
    · have hab' : (starOf H a).1 ≠ (starOf H b).1 := fun h => hab (Fin.ext h)
      simp [sameNbrs, hab']

open Classical in
private theorem starOf_lt {n : ℕ} (H : SimpleGraph (Fin n)) (z : Fin n) :
    (starOf H z).1 < n ∧ (starOf H z).2.1 < n ∧ (starOf H z).2.2.1 < n ∧
      (starOf H z).2.2.2 < n := by
  have hget : ∀ k, ((H.neighborFinset z).toList.map Fin.val).getD k 0 < n := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    cases h : ((H.neighborFinset z).toList.map Fin.val)[k]? with
    | none => exact Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
    | some v =>
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
      exact w.isLt
  exact ⟨z.isLt, hget 0, hget 1, hget 2⟩

private theorem length_certificateOf_le (n : ℕ) (E : List (ℕ × ℕ)) (H : SimpleGraph (Fin n)) :
    (certificateOf n E H).length ≤ 2 * E.length := by
  classical
  induction E with
  | nil => simp [certificateOf]
  | cons e E ih =>
    simp only [certificateOf, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

private theorem length_encode_stars_le (C : List CubicStar) (m : ℕ)
    (h : ∀ s ∈ C, s.1.size ≤ m ∧ s.2.1.size ≤ m ∧ s.2.2.1.size ≤ m ∧ s.2.2.2.size ≤ m) :
    (bitEncode C).length ≤ C.length * (14 * m + 7) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons s C ih =>
    obtain ⟨h₀, h₁, h₂, h₃⟩ := h s (by simp)
    have hC := ih fun t ht => h t (by simp [ht])
    have hs : (bitEncode s).length = 2 * s.1.size + 1 +
        (2 * s.2.1.size + 1 + (2 * s.2.2.1.size + 1 + s.2.2.2.size)) := by
      change (delimit (bitEncode s.1) ++ (delimit (bitEncode s.2.1) ++
        (delimit (bitEncode s.2.2.1) ++ bitEncode s.2.2.2))).length = _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    change (delimit (bitEncode s) ++ bitEncode C).length ≤ _
    rw [List.length_append, length_delimit, hs, List.length_cons, Nat.add_mul, Nat.one_mul]
    generalize C.length * (14 * m + 7) = K at hC ⊢
    omega

/-! ### The check on raw bit strings -/

/-- An edge `e` that is `(z, y)` or `(y, z)`, read on `delimit (delimit Z ++ Y) ++ e` for binary
payloads `Z` and `Y` of `z` and `y`. -/
private def edgeRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) ||
    decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c))

/-- A star `t` centred at `y` and listing `z`, read on `delimit (delimit Y ++ Z) ++ t` for binary
payloads `Y` and `Z` of `y` and `z`. -/
private def backRaw (c t : List Bool) : Bool :=
  decide (decodeNat (firstFrame t) = decodeNat (firstFrame c)) &&
    (decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame c)) ||
      decide (decodeNat (firstFrame (afterFrame (afterFrame t))) = decodeNat (afterFrame c)) ||
      decide (decodeNat (afterFrame (afterFrame (afterFrame t))) = decodeNat (afterFrame c)))

/-- `nbrOk` for binary payloads `Z` and `Y`, with the raw edge list and the raw list of stars
read on `c = delimit Ew ++ Cw`. -/
private def nbrRaw (c Z Y : List Bool) : Bool :=
  anyF edgeRaw (delimit Z ++ Y) (firstFrame c) && anyF backRaw (delimit Y ++ Z) (afterFrame c)

/-- `starOk` for a raw star `s`, with the raw edge list and the raw list of stars read on
`c = delimit Ew ++ Cw`. -/
private def starOkRaw (c s : List Bool) : Bool :=
  nbrRaw c (firstFrame s) (firstFrame (afterFrame s)) &&
    nbrRaw c (firstFrame s) (firstFrame (afterFrame (afterFrame s))) &&
    nbrRaw c (firstFrame s) (afterFrame (afterFrame (afterFrame s))) &&
    !decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (firstFrame (afterFrame (afterFrame s)))) &&
    !decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame (afterFrame s)))) &&
    !decide (decodeNat (firstFrame (afterFrame (afterFrame s))) =
      decodeNat (afterFrame (afterFrame (afterFrame s))))

/-- `sameNbrs` for raw stars `s` and `t`, read on `delimit s ++ t`. -/
private def sameNbrsRaw (s t : List Bool) : Bool :=
  !decide (decodeNat (firstFrame s) = decodeNat (firstFrame t)) ||
    decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (firstFrame (afterFrame t))) &&
      decide (decodeNat (firstFrame (afterFrame (afterFrame s))) =
        decodeNat (firstFrame (afterFrame (afterFrame t)))) &&
      decide (decodeNat (afterFrame (afterFrame (afterFrame s))) =
        decodeNat (afterFrame (afterFrame (afterFrame t))))

/-- The check on a raw instance `x` and a raw list `w` of stars: `w` lists a star, each star
passes `starOkRaw`, and every two stars pass `sameNbrsRaw`. -/
private def checkRaw (x w : List Bool) : Bool :=
  anyF (fun _ _ => true) [] w && allF starOkRaw (delimit (afterFrame x) ++ w) w &&
    allF (fun C s => allF sameNbrsRaw s C) w w

/-! ### The raw check reads the decoded instance -/

private theorem star_fields {s : List Bool} {t : CubicStar} (h : bitDecode s = some t) :
    decodeNat (firstFrame s) = t.1 ∧ decodeNat (firstFrame (afterFrame s)) = t.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame s))) = t.2.2.1 ∧
      decodeNat (afterFrame (afterFrame (afterFrame s))) = t.2.2.2 := by
  obtain ⟨z, y₁, y₂, y₃⟩ := t
  obtain ⟨h₀, h₁⟩ := decode_pair_fields h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h₁
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₀, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃⟩

private theorem edgeRaw_eq (Z Y e : List Bool) {p : ℕ × ℕ} (he : bitDecode e = some p) :
    edgeRaw (delimit Z ++ Y) e =
      (decide (p.1 = decodeNat Z) && decide (p.2 = decodeNat Y) ||
        decide (p.1 = decodeNat Y) && decide (p.2 = decodeNat Z)) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := decode_pair_fields he
  have ea : decodeNat (firstFrame e) = a := Option.some.inj ha
  have eb : decodeNat (afterFrame e) = b := Option.some.inj hb
  simp only [edgeRaw, firstFrame_delimit, afterFrame_delimit, ea, eb]

private theorem backRaw_eq (Y Z t : List Bool) {st : CubicStar} (ht : bitDecode t = some st) :
    backRaw (delimit Y ++ Z) t = (decide (st.1 = decodeNat Y) && listsNbr st (decodeNat Z)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := star_fields ht
  simp only [backRaw, firstFrame_delimit, afterFrame_delimit, h₀, h₁, h₂, h₃, listsNbr]

private theorem nbrRaw_eq {Ew Cw : List Bool} {E : List (ℕ × ℕ)} {C : List CubicStar}
    (hE : bitDecode Ew = some E) (hC : bitDecode Cw = some C) (Z Y : List Bool) :
    nbrRaw (delimit Ew ++ Cw) Z Y = nbrOk E C (decodeNat Z) (decodeNat Y) := by
  simp only [nbrRaw, nbrOk, firstFrame_delimit, afterFrame_delimit, edgeListed, listedBack]
  rw [anyF_decode hE (fun e p he => edgeRaw_eq Z Y e he),
    anyF_decode hC (fun t st ht => backRaw_eq Y Z t ht)]

private theorem starOkRaw_eq {Ew Cw : List Bool} {E : List (ℕ × ℕ)} {C : List CubicStar}
    (hE : bitDecode Ew = some E) (hC : bitDecode Cw = some C) {s : List Bool} {st : CubicStar}
    (hs : bitDecode s = some st) : starOkRaw (delimit Ew ++ Cw) s = starOk E C st := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := star_fields hs
  simp only [starOkRaw, starOk, nbrRaw_eq hE hC, h₀, h₁, h₂, h₃]

private theorem sameNbrsRaw_eq {s t : List Bool} {a b : CubicStar} (hs : bitDecode s = some a)
    (ht : bitDecode t = some b) : sameNbrsRaw s t = sameNbrs a b := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := star_fields hs
  obtain ⟨g₀, g₁, g₂, g₃⟩ := star_fields ht
  simp only [sameNbrsRaw, sameNbrs, h₀, h₁, h₂, h₃, g₀, g₁, g₂, g₃]

/-- On a decoded instance and list of stars, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CubicSubgraphInstance} {C : List CubicStar}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨n, E⟩ := i
  obtain ⟨-, hE⟩ := decode_pair_fields hx
  have hany : (C.any fun _ => true) = !C.isEmpty := by cases C <;> rfl
  simp only [checkRaw, check]
  rw [anyF_decode hw (Q := fun _ => true) (fun _ _ _ => rfl), hany,
    allF_decode hw (fun s st hs => starOkRaw_eq hE hw hs),
    allF_decode hw (fun s a hs => by rw [allF_decode hw (fun t b ht => sameNbrsRaw_eq hs ht)])]

/-! ### The raw check is polynomial-time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst) in
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The four fields of a raw star.
  have f₀ : IsPolyTime fun s => firstFrame s := hF
  have f₁ : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have f₂ : IsPolyTime fun s => firstFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hF
  have f₃ : IsPolyTime fun s => afterFrame (afterFrame (afterFrame s)) := (hA.comp hA).comp hA
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
        (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA))
        (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hBack : IsPolyTime fun s => backRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp f₀) (hF.comp hF))
      (combine Bool.or (combine Bool.or (polyNatEq (hA.comp f₁) (hF.comp hA))
        (polyNatEq (hA.comp f₂) (hF.comp hA))) (polyNatEq (hA.comp f₃) (hF.comp hA)))
  have hNbr : ∀ {c Z Y : List Bool → List Bool}, IsPolyTime c → IsPolyTime Z → IsPolyTime Y →
      IsPolyTime fun s => nbrRaw (c s) (Z s) (Y s) := fun hc hZ hY =>
    combine Bool.and (polyAnyF hEdge (polyPack hZ hY) (hc.comp hF))
      (polyAnyF hBack (polyPack hY hZ) (hc.comp hA))
  have hStar : IsPolyTime fun s => starOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hNbr hF (hA.comp f₀) (hA.comp f₁)) (hNbr hF (hA.comp f₀) (hA.comp f₂)))
      (hNbr hF (hA.comp f₀) (hA.comp f₃)))
      (polyNotB (polyNatEq (hA.comp f₁) (hA.comp f₂))))
      (polyNotB (polyNatEq (hA.comp f₁) (hA.comp f₃))))
      (polyNotB (polyNatEq (hA.comp f₂) (hA.comp f₃)))
  have hSame : IsPolyTime fun s => sameNbrsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp f₀) (hA.comp f₀)))
      (combine Bool.and (combine Bool.and (polyNatEq (hF.comp f₁) (hA.comp f₁))
        (polyNatEq (hF.comp f₂) (hA.comp f₂))) (polyNatEq (hF.comp f₃) (hA.comp f₃)))
  have hTrue : IsPolyTime fun _ : List Bool => true := polyHead (polyConst [true])
  have hRow : IsPolyTime fun s => allF sameNbrsRaw (afterFrame s) (firstFrame s) :=
    polyAllF hSame hA hF
  exact combine Bool.and (combine Bool.and
    (polyAnyF (P := fun _ _ => true) hTrue (polyConst []) hW)
    (polyAllF hStar (polyPack (hX.comp hA) hW) hW))
    (polyAllF (P := fun C s => allF sameNbrsRaw s C) hRow hW hW)

/-! ### Well-formedness through GRAPH COLORING -/

-- The same glue, the transducer `toGraphColoring` and the lemma
-- `graphColoringDec_toGraphColoring`, can serve sibling membership proofs that check a list of
-- edges with GRAPH COLORING's certificate check; it can be folded into one shared lemma.

/-- The GRAPH COLORING instance `(n, E, n)` of an instance `(n, E)`, on raw bit strings: the
vertex count is copied as the bound on the number of colors. -/
private def toGraphColoring (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (afterFrame x) ++ firstFrame x)

private theorem polyToGraphColoring : IsPolyTime toGraphColoring :=
  polyPack polyFirstFrame (polyPack polyAfterFrame polyFirstFrame)

private theorem decode_toGraphColoring {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := CubicSubgraphInstance) x = some (n, E)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (toGraphColoring x) = some (n, E, n) := by
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  simp only [toGraphColoring, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hp, hr, Option.map_some]

/-- Every graph on `n` vertices is `n`-colorable, so GRAPH COLORING accepts `(n, E, n)` exactly
when the instance `(n, E)` is well formed. -/
private theorem graphColoringDec_toGraphColoring {x : List Bool} {n : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := CubicSubgraphInstance) x = some (n, E)) :
    GraphColoring.graphColoringDec (toGraphColoring x) = true ↔ WellFormed (n, E) := by
  classical
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    change (GraphColoring.Graph (n, E, n)).Colorable n
    simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype
  simp only [GraphColoring.graphColoringDec, decode_toGraphColoring hx, decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, hcol⟩⟩

/-! ### The verifier -/

/-- **The verifier.** The certificate is `delimit w₁ ++ w₂`: `w₁` is a GRAPH COLORING certificate
for `(n, E, n)`, whose passing check shows that the instance is well formed, and `w₂` decodes as a
list of stars that passes the check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := CubicSubgraphInstance) q.1).isSome &&
    (bitDecode (α := List CubicStar) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (toGraphColoring q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable CubicSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable (List CubicStar) :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyToGraphColoring) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ (hW.comp polyAfterFrame))) hgc) (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **CUBIC SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cubicSubgraph_mem_NP :
    cubicSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := CubicSubgraphInstance) x with
  | none => simp [cubicSubgraphDec, hx, verify]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [cubicSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, H, hle, hne, hdeg⟩
      obtain ⟨w₁, hw₁, hc₁⟩ := (GraphColoring.Verification.graphColoringDec_iff _).mp
        ((graphColoringDec_toGraphColoring hx).mpr hw)
      refine ⟨delimit w₁ ++ bitEncode (certificateOf n E H), ?_, ?_⟩
      · obtain ⟨p, r, hxpr, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
        have hE : E.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hx
        have hsn : n.size ≤ x.length + 1 := by
          have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
          rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
            BinaryNatEncoding.length_encodeNat, (Option.some.inj hp : decodeNat p = n)] at h₁
          rw [hxpr, List.length_append, length_delimit]
          omega
        have hg : (toGraphColoring x).length ≤ 2 * x.length := by
          rw [hxpr]
          simp only [toGraphColoring, firstFrame_delimit, afterFrame_delimit, List.length_append,
            length_delimit]
          omega
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hC := length_encode_stars_le (certificateOf n E H) n.size fun s hs => by
          obtain ⟨z, -, -, rfl⟩ := mem_certificateOf hs
          obtain ⟨h₀, h₁, h₂, h₃⟩ := starOf_lt H z
          exact ⟨Nat.size_le_size h₀.le, Nat.size_le_size h₁.le, Nat.size_le_size h₂.le,
            Nat.size_le_size h₃.le⟩
        have hlen := length_certificateOf_le n E H
        have h₁ : (certificateOf n E H).length * (14 * n.size + 7) ≤
            (2 * x.length) * (14 * (x.length + 1) + 7) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h₂ : (toGraphColoring x).length + 1 ≤ 2 * x.length + 1 := by omega
        have h₃ := Nat.pow_le_pow_left h₂ 2
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, firstFrame_delimit, afterFrame_delimit, bitDecode_bitEncode,
          Option.isSome_some, hc₁, Bool.true_and, checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hle hne hdeg
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨⟨hC, hgc⟩, hck⟩ := hv
      obtain ⟨C, hCw⟩ := Option.isSome_iff_exists.mp hC
      rw [checkRaw_eq hx hCw] at hck
      have hw : WellFormed (n, E) := by
        cases hw₁ : bitDecode (α := List (ℕ × ℕ)) (firstFrame w) with
        | none =>
          simp [GraphColoring.Verification.gcCheck, decode_toGraphColoring hx, hw₁] at hgc
        | some cs =>
          have hok : GraphColoring.Verification.ok n n E cs = true := by
            simpa [GraphColoring.Verification.gcCheck, decode_toGraphColoring hx, hw₁] using hgc
          exact (GraphColoring.Verification.sound hok).1
      exact ⟨hw, check_sound hw hck⟩

end MetaMathlibExt.Complexity.NPComplete.CubicSubgraph
