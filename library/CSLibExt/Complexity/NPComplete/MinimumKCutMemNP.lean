/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum

/-!
# MINIMUM k-CUT belongs to NP

This module proves `minimumKCut_mem_NP`. The numbers `n` and `k` of an instance `(n, E, k, B)` are
written in binary, so a certificate cannot list a part for every vertex. It lists parts only for
the endpoints of the edges; the other vertices are isolated and fill the parts that no endpoint
takes. A certificate `(C, T, R, s₁, s₂)` has five components.

* `C` is a certificate of GRAPH COLORING for the instance `(n, E', n)`, where `E'` lists the
  edges of `E` without their weights. As in `MaximumWeightConnectedSubgraphMemNP`, the sparse
  verifier `GraphColoring.Verification.gcCheck` checks the edge list: every graph on `n` vertices
  is `n`-colorable, and both problems ask the same of the edge list.
* `T` is a list of entries `(v, c, z)`: the vertex `v < n` lies in the part `c < k`. Equal
  vertices get equal parts. The entries with `z = 0` mark at most one vertex in each part, so the
  vertices of `T` take at least as many parts as there are marked vertices.
* `R` gives, for each edge `(u, v, w)` of `E` in order, a record `(a, b, w')`: `T` puts `u` in the
  part `a` and `v` in the part `b`, and `w' = w` unless `a = b`.
* `k + ∑ z + s₁ = n`, summed over the entries of `T`: the vertices without an entry are enough to
  fill the parts that the vertices of `T` do not take.
* `∑ w' + s₂ = B`, summed over the records of `R`: the cut weight is at most `B`.

The proof follows the shape of `ConjunctiveBooleanQueryMemNP`: a check on decoded values, a raw
check that reads it, soundness, completeness and a bound on the certificate.
`check_sound` and `check_complete` relate the check to the problem on decoded instances. A
passing certificate gives a partition that keeps the parts of `T`, puts the vertices without an
entry into the parts that `T` leaves empty, one vertex for each such part, and every other vertex
into the part `0`. A feasible instance passes with the endpoints of its edges, the parts of a
feasible partition, `z = 0` exactly at the smallest endpoint of each part, and the GRAPH COLORING
certificate of `GraphColoring.Verification.complete`.

`checkRaw` reads the check on raw bit strings with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`; it also tests that the instance and the
certificate decode. Each of the two sums is one call of the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` that selects every number, on a list whose numbers are
read off the raw entries by a finite-state scan of each frame
(`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`). A yes-instance `x` has a certificate
of at most `100 (|x| + 1)²` bits.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)

/-! ### Helpers adapted from other modules -/

-- Copy of `ConjunctiveBooleanQueryMemNP`'s private `size_decodeNat_le`, names shortened by `open`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

/-! ### The check on decoded instances -/

-- A certificate `(C, T, R, s₁, s₂)`, described in the module docstring.
private abbrev Certificate :=
  List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × ℕ × ℕ

-- Two entries `t = (v, c, z)` and `t' = (v', c', z')` of `T`: `v = v'` gives `c = c'`, and
-- `z = z' = 0` with `c = c'` gives `v = v'`.
private def entriesOk (t t' : ℕ × ℕ × ℕ) : Bool :=
  (!decide (t.1 = t'.1) || decide (t.2.1 = t'.2.1)) &&
    (!decide (t.2.2 = 0) || !decide (t'.2.2 = 0) || !decide (t.2.1 = t'.2.1) ||
      decide (t.1 = t'.1))

-- `T` puts the vertex `v` in the part `c`.
private def listed (T : List (ℕ × ℕ × ℕ)) (v c : ℕ) : Bool :=
  T.any fun t => decide (t.1 = v) && decide (t.2.1 = c)

-- The record `r = (a, b, w')` of the edge `e = (u, v, w)`.
private def edgeOk (T : List (ℕ × ℕ × ℕ)) (e r : ℕ × ℕ × ℕ) : Bool :=
  listed T e.1 r.1 && listed T e.2.1 r.2.1 && (decide (r.2.2 = e.2.2) || decide (r.1 = r.2.1))

-- The check of a certificate `(C, T, R, s₁, s₂)` against a decoded instance `(n, E, k, B)`.
private def check (i : MinimumKCutInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 (i.2.1.map fun e => (e.1, e.2.1)) c.1 &&
    decide (1 < i.2.2.1) && decide (i.2.2.1 ≤ i.1) &&
    c.2.1.all (fun t =>
      decide (t.1 < i.1) && decide (t.2.1 < i.2.2.1) && c.2.1.all (entriesOk t)) &&
    (decide (i.2.1.length = c.2.2.1.length) &&
      (i.2.1.zip c.2.2.1).all fun p => edgeOk c.2.1 p.1 p.2) &&
    decide (i.2.2.1 + (c.2.1.map fun t => t.2.2).sum + c.2.2.2.1 = i.1) &&
    decide ((c.2.2.1.map fun r => r.2.2).sum + c.2.2.2.2 = i.2.2.2)

-- When each record carries the weight of its edge whenever `part` cuts the edge, the cut weight
-- of `part` is at most the sum of the weights of the records.
private theorem cutWeight_le (part : ℕ → ℕ) : ∀ E R : List (ℕ × ℕ × ℕ), E.length = R.length →
    (∀ p ∈ E.zip R, part p.1.1 ≠ part p.1.2.1 → p.1.2.2 ≤ p.2.2.2) →
      cutWeight E part ≤ (R.map fun r => r.2.2).sum
  | [], _, _, _ => by simp [cutWeight]
  | _ :: _, [], h, _ => by simp at h
  | e :: E, r :: R, h, hp => by
    have ih := cutWeight_le part E R (by simpa using h) fun p hp' =>
      hp p (List.mem_cons_of_mem _ hp')
    have he := hp (e, r) List.mem_cons_self
    unfold cutWeight at ih ⊢
    by_cases hc : part e.1 = part e.2.1
    · rw [List.filter_cons_of_neg (by simpa using hc), List.map_cons, List.sum_cons]
      omega
    · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons]
      have : e.2.2 ≤ r.2.2 := he hc
      omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a partition of the
vertices into `k` nonempty parts of cut weight at most `B`. -/
private theorem check_sound {i : MinimumKCutInstance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ MinimumKCutFeasible i := by
  classical
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨C, T, R, s₁, s₂⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hC, hk⟩, hkn⟩, hT'⟩, hlen, hR⟩, hs₁⟩, hs₂⟩ := h
  have hT : ∀ t ∈ T, t.1 < n ∧ t.2.1 < k := fun t ht => (hT' t ht).1
  have hTT : ∀ t ∈ T, ∀ t' ∈ T, entriesOk t t' = true := fun t ht => (hT' t ht).2
  obtain ⟨hnd, hE⟩ := (GraphColoring.Verification.sound hC).1
  refine ⟨⟨hnd, fun e he => ?_, hk, hkn⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hE _ (List.mem_map_of_mem (f := fun e => (e.1, e.2.1)) he)
    exact ⟨h₁, h₂, h₃, fun e' he' hrev => h₄ (hrev ▸ List.mem_map_of_mem he')⟩
  -- Equal vertices of `T` have equal parts; the marked entries (`z = 0`) of a part share a vertex.
  have hsame : ∀ t ∈ T, ∀ t' ∈ T, t.1 = t'.1 → t.2.1 = t'.2.1 := fun t ht t' ht' hv => by
    have := hTT t ht t' ht'
    simp only [entriesOk, hv, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    exact this.1
  have hmark : ∀ t ∈ T, ∀ t' ∈ T, t.2.2 = 0 → t'.2.2 = 0 → t.2.1 = t'.2.1 → t.1 = t'.1 :=
    fun t ht t' ht' hz hz' hc => by
      have := hTT t ht t' ht'
      simp only [entriesOk, hz, hz', hc, decide_true, Bool.not_true, Bool.false_or,
        Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
  -- The part of a vertex of `T`.
  let cls : ℕ → ℕ := fun v => ((T.find? fun t => t.1 = v).map fun t => t.2.1).getD 0
  have hcls : ∀ t ∈ T, cls t.1 = t.2.1 := fun t ht => by
    obtain ⟨t₀, hf⟩ : ∃ t₀, T.find? (fun s => s.1 = t.1) = some t₀ :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨t, ht, by simp⟩)
    have h₀ : t₀.1 = t.1 := by simpa using List.find?_some hf
    simp only [cls, hf, Option.map_some, Option.getD_some]
    exact hsame t₀ (List.mem_of_find?_eq_some hf) t ht h₀
  have hlisted : ∀ v a, listed T v a = true → v ∈ (T.map Prod.fst).toFinset ∧ cls v = a :=
    fun v a hva => by
      simp only [listed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hva
      obtain ⟨t, ht, rfl, rfl⟩ := hva
      exact ⟨List.mem_toFinset.2 (List.mem_map_of_mem ht), hcls t ht⟩
  -- The vertices and the parts of `T`, and the vertices of its marked entries.
  set U : Finset ℕ := (T.map Prod.fst).toFinset with hU
  set P : Finset ℕ := (T.map fun t => t.2.1).toFinset with hP
  set M : Finset ℕ := ((T.filter fun t => t.2.2 = 0).map Prod.fst).toFinset with hM
  have hUn : U ⊆ Finset.range n := fun v hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    simpa using (hT t ht).1
  have hPk : P ⊆ Finset.range k := fun a ha => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    simpa using (hT t ht).2
  have hMP : M.card ≤ P.card := by
    refine Finset.card_le_card_of_injOn cls (fun v hv => ?_) (fun v hv v' hv' hvv' => ?_)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      have ht' := (List.mem_filter.1 ht).1
      rw [Finset.mem_coe, hcls t ht']
      exact List.mem_toFinset.2 (List.mem_map_of_mem ht')
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hv))
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 hv'))
      obtain ⟨htT, hz⟩ := List.mem_filter.1 ht
      obtain ⟨htT', hz'⟩ := List.mem_filter.1 ht'
      rw [hcls t htT, hcls t' htT'] at hvv'
      exact hmark t htT t' htT' (by simpa using hz) (by simpa using hz') hvv'
  have hsum : ∀ L : List (ℕ × ℕ × ℕ),
      (L.filter fun t => t.2.2 ≠ 0).length ≤ (L.map fun t => t.2.2).sum := fun L => by
    induction L with
    | nil => simp
    | cons t L ih =>
      by_cases hz : t.2.2 = 0
      · rw [List.filter_cons_of_neg (by simpa using hz), List.map_cons, List.sum_cons]
        omega
      · rw [List.filter_cons_of_pos (by simpa using hz), List.length_cons, List.map_cons,
          List.sum_cons]
        omega
  have hUM : U.card ≤ M.card + (T.map fun t => t.2.2).sum := by
    have hsub : U ⊆ M ∪ ((T.filter fun t => t.2.2 ≠ 0).map Prod.fst).toFinset := fun v hv => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      by_cases hz : t.2.2 = 0
      · exact Finset.mem_union_left _
          (List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simpa using hz⟩)))
      · exact Finset.mem_union_right _
          (List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_filter.2 ⟨ht, by simpa using hz⟩)))
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le M ((T.filter fun t => t.2.2 ≠ 0).map Prod.fst).toFinset
    have h₃ := List.toFinset_card_le ((T.filter fun t => t.2.2 ≠ 0).map Prod.fst)
    rw [List.length_map] at h₃
    have h₄ := hsum T
    omega
  -- The parts that `T` leaves empty are at most as many as the vertices without an entry.
  have hcount : (Finset.range k \ P).card ≤ (Finset.range n \ U).card := by
    rw [Finset.card_sdiff_of_subset hPk, Finset.card_sdiff_of_subset hUn, Finset.card_range,
      Finset.card_range]
    have := Finset.card_le_card hUn
    have := Finset.card_le_card hPk
    simp only [Finset.card_range] at *
    omega
  obtain ⟨f⟩ : Nonempty (↥(Finset.range k \ P) ↪ ↥(Finset.range n \ U)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcount)
  -- The partition: the part of `T` on its vertices, an empty part on each vertex `f c`, and the
  -- part `0` elsewhere.
  let part : ℕ → ℕ := fun v => if v ∈ U then cls v else
    if h : ∃ c, (f c : ℕ) = v then ((Classical.choose h : ↥(Finset.range k \ P)) : ℕ) else 0
  have hfill : ∀ c : ↥(Finset.range k \ P), part (f c) = c := fun c => by
    have hout := Finset.mem_sdiff.1 (f c).2
    have hex : ∃ c', (f c' : ℕ) = f c := ⟨c, rfl⟩
    simp only [part, hout.2, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg Subtype.val (f.injective (Subtype.ext (Classical.choose_spec hex)))
  refine ⟨part, fun v hv => ?_, fun a ha => ?_, ?_⟩
  · by_cases hvU : v ∈ U
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hvU)
      simp only [part, hvU, ↓reduceIte, hcls t ht]
      exact (hT t ht).2
    · simp only [part, hvU, ↓reduceIte]
      split_ifs with hex
      · exact Finset.mem_range.1 (Finset.mem_sdiff.1 (Classical.choose hex).2).1
      · omega
  · by_cases haP : a ∈ P
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 haP)
      have htU : t.1 ∈ U := List.mem_toFinset.2 (List.mem_map_of_mem ht)
      refine ⟨t.1, (hT t ht).1, ?_⟩
      simp only [part, htU, ↓reduceIte, hcls t ht]
    · let c : ↥(Finset.range k \ P) := ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 ha, haP⟩⟩
      exact ⟨f c, Finset.mem_range.1 (Finset.mem_sdiff.1 (f c).2).1, hfill c⟩
  · refine (cutWeight_le part E R hlen fun p hp hcut => ?_).trans (by dsimp only; omega)
    have hp' := hR p hp
    simp only [edgeOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp'
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hp'
    obtain ⟨hu, hcu⟩ := hlisted _ _ h₁
    obtain ⟨hv, hcv⟩ := hlisted _ _ h₂
    simp only [part, hu, hv, ↓reduceIte, hcu, hcv] at hcut
    rcases h₃ with h₃ | h₃
    · omega
    · exact absurd h₃ hcut

/-- **Completeness.** A well-formed instance with a partition of the vertices into `k` nonempty
parts of cut weight at most `B` passes a certificate whose numbers are small. -/
private theorem check_complete {i : MinimumKCutInstance} (hw : WellFormed i)
    (hf : MinimumKCutFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (c.1.length = i.2.1.length ∧ ∀ p ∈ c.1, p.1 < 2 * i.2.1.length ∧ p.2 < 2 * i.2.1.length) ∧
      (c.2.1.length ≤ 2 * i.2.1.length ∧ ∀ t ∈ c.2.1, t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 ≤ 1) ∧
      (c.2.2.1.length = i.2.1.length ∧
        ∀ r ∈ c.2.2.1, r.1 < i.1 ∧ r.2.1 < i.1 ∧ ∃ e ∈ i.2.1, r.2.2 ≤ e.2.2) ∧
      c.2.2.2.1 ≤ i.1 ∧ c.2.2.2.2 ≤ i.2.2.2 := by
  classical
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨hnd, hE, hk, hkn⟩ := hw
  obtain ⟨part, hlt, hon, hcut⟩ := hf
  dsimp only at hnd hE hk hkn hlt hon hcut ⊢
  -- The certificate of GRAPH COLORING for `(n, E', n)`.
  have hgw : GraphColoring.WellFormed (n, E.map fun e => (e.1, e.2.1), n) := by
    refine ⟨hnd, fun p hp => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hE e he
    refine ⟨h₁, h₂, h₃, fun hrev => ?_⟩
    obtain ⟨e', he', heq⟩ := List.mem_map.1 hrev
    exact h₄ e' he' heq
  have hgf : GraphColoring.GraphColoringFeasible (n, E.map fun e => (e.1, e.2.1), n) := by
    unfold GraphColoring.GraphColoringFeasible
    simpa using (GraphColoring.Graph (n, E.map fun e => (e.1, e.2.1), n)).colorable_of_fintype
  obtain ⟨C, hok, hClen, hCb⟩ := GraphColoring.Verification.complete hgw hgf
  rw [List.length_map] at hClen hCb
  -- The endpoints of the edges, and the endpoints that are the smallest of their part.
  set U : Finset ℕ := (E.flatMap fun e => [e.1, e.2.1]).toFinset with hU
  have hmemU : ∀ e ∈ E, e.1 ∈ U ∧ e.2.1 ∈ U := fun e he => by
    simp only [hU, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩
  have hUn : ∀ v ∈ U, v < n := fun v hv => by
    simp only [hU, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    obtain ⟨e, he, rfl | rfl⟩ := hv
    · exact (hE e he).1
    · exact (hE e he).2.1
  set rep : ℕ → Prop := fun v => ∀ u ∈ U, part u = part v → v ≤ u with hrep
  set T : List (ℕ × ℕ × ℕ) := U.toList.map fun v => (v, part v, if rep v then 0 else 1) with hT
  set R : List (ℕ × ℕ × ℕ) :=
    E.map fun e => (part e.1, part e.2.1, if part e.1 = part e.2.1 then 0 else e.2.2) with hR
  -- The entries `z = 1` of `T` are as many as the endpoints minus the parts they take.
  have hreps : (U.filter rep).card = (U.image part).card := by
    rw [← Finset.card_image_of_injOn (f := part) (s := U.filter rep) ?_]
    · congr 1
      ext a
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨hv, -⟩, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        have hne : (U.filter fun u => part u = part v).Nonempty := ⟨v, by simp [hv]⟩
        have hm := Finset.mem_filter.1 (Finset.min'_mem _ hne)
        refine ⟨_, ⟨hm.1, fun u hu hpu => Finset.min'_le _ u ?_⟩, hm.2⟩
        rw [hm.2] at hpu
        simp [hu, hpu]
    · intro v hv v' hv' hpv
      have h₁ := (Finset.mem_filter.1 hv).2 v' (Finset.mem_filter.1 hv').1 hpv.symm
      have h₂ := (Finset.mem_filter.1 hv').2 v (Finset.mem_filter.1 hv).1 hpv
      omega
  have hzsum : (T.map fun t => t.2.2).sum + (U.image part).card = U.card := by
    have h₁ : (T.map fun t => t.2.2).sum = (U.filter fun v => ¬ rep v).card := by
      rw [hT, List.map_map]
      change (U.toList.map fun v => if rep v then 0 else 1).sum = _
      rw [Finset.sum_map_toList]
      simp [Finset.sum_ite]
    rw [h₁, ← hreps, add_comm]
    exact Finset.card_filter_add_card_filter_not rep
  -- The parts that no endpoint takes are filled by vertices that are not endpoints.
  have hgap : k + U.card ≤ n + (U.image part).card := by
    have hsub : U.image part ⊆ Finset.range k := fun a ha => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_range.2 (hlt v (hUn v hv))
    have hUr : U ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (hUn v hv)
    let g : ℕ → ℕ := fun a => if h : a < k then Classical.choose (hon a h) else 0
    have hg : ∀ a < k, g a < n ∧ part (g a) = a := fun a ha => by
      simp only [g, ha, ↓reduceDIte]
      exact Classical.choose_spec (hon a ha)
    have hle : (Finset.range k \ U.image part).card ≤ (Finset.range n \ U).card := by
      refine Finset.card_le_card_of_injOn g (fun a ha => ?_) (fun a ha a' ha' hga => ?_)
      · obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.1 ha
        obtain ⟨hgn, hgp⟩ := hg a (Finset.mem_range.1 ha₁)
        refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hgn, fun hgU => ha₂ ?_⟩)
        exact Finset.mem_image.2 ⟨g a, hgU, hgp⟩
      · have h₁ := (hg a (Finset.mem_range.1 (Finset.mem_sdiff.1 ha).1)).2
        have h₂ := (hg a' (Finset.mem_range.1 (Finset.mem_sdiff.1 ha').1)).2
        rw [← h₁, ← h₂, hga]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hUr, Finset.card_range,
      Finset.card_range] at hle
    have h₃ : (U.image part).card ≤ k := by simpa using Finset.card_le_card hsub
    have h₄ : U.card ≤ n := by simpa using Finset.card_le_card hUr
    omega
  -- The records carry the cut weight.
  have hcutsum : ∀ L : List (ℕ × ℕ × ℕ),
      (L.map fun e => if part e.1 = part e.2.1 then 0 else e.2.2).sum = cutWeight L part :=
    fun L => by
      induction L with
      | nil => rfl
      | cons e L ih =>
        unfold cutWeight at ih ⊢
        by_cases hc : part e.1 = part e.2.1
        · rw [List.filter_cons_of_neg (by simpa using hc)]
          simp only [List.map_cons, List.sum_cons, hc, ↓reduceIte, ih, Nat.zero_add]
        · rw [List.filter_cons_of_pos (by simpa using hc)]
          simp only [List.map_cons, List.sum_cons, hc, ↓reduceIte, ih]
  have hRsum : (R.map fun r => r.2.2).sum = cutWeight E part := by
    rw [hR, List.map_map]
    exact hcutsum E
  have hTmem : ∀ t ∈ T, t.1 ∈ U ∧ t.2.1 = part t.1 ∧ t.2.2 = if rep t.1 then 0 else 1 :=
    fun t ht => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
      exact ⟨Finset.mem_toList.1 hv, rfl, rfl⟩
  have hlistedT : ∀ v ∈ U, listed T v (part v) = true := fun v hv => by
    simp only [listed, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 hv), rfl, rfl⟩
  refine ⟨(C, T, R, n - (k + (T.map fun t => t.2.2).sum), B - (R.map fun r => r.2.2).sum), ?_,
    ⟨hClen, hCb⟩, ⟨?_, fun t ht => ?_⟩, ⟨by simp [hR], fun r hr => ?_⟩, Nat.sub_le _ _,
    Nat.sub_le _ _⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨hok, hk⟩, hkn⟩, fun t ht => ⟨?_, fun t' ht' => ?_⟩⟩, ⟨by simp [hR], ?_⟩⟩,
      by omega⟩, by omega⟩
    · obtain ⟨htU, htp, -⟩ := hTmem t ht
      simp only [htp]
      exact ⟨hUn _ htU, hlt _ (hUn _ htU)⟩
    · obtain ⟨htU, htp, htz⟩ := hTmem t ht
      obtain ⟨htU', htp', htz'⟩ := hTmem t' ht'
      simp only [entriesOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · by_cases hv : t.1 = t'.1
        · exact Or.inr (by rw [htp, htp', hv])
        · exact Or.inl hv
      · by_cases hz : t.2.2 = 0
        · by_cases hz' : t'.2.2 = 0
          · by_cases hc : t.2.1 = t'.2.1
            · refine Or.inr ?_
              have hr : rep t.1 := by
                by_contra hr
                simp [htz, hr] at hz
              have hr' : rep t'.1 := by
                by_contra hr'
                simp [htz', hr'] at hz'
              have h₁ := hr t'.1 htU' (by rw [← htp, ← htp', hc])
              have h₂ := hr' t.1 htU (by rw [← htp, ← htp', hc])
              omega
            · exact Or.inl (Or.inr hc)
          · exact Or.inl (Or.inl (Or.inr hz'))
        · exact Or.inl (Or.inl (Or.inl hz))
    · rw [hR, ← List.map_prod_left_eq_zip]
      intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hu, hv⟩ := hmemU e he
      simp only [edgeOk, hlistedT _ hu, hlistedT _ hv, Bool.true_and, Bool.or_eq_true,
        decide_eq_true_eq]
      by_cases hc : part e.1 = part e.2.1
      · exact Or.inr hc
      · exact Or.inl (by simp [hc])
  · rw [hT, List.length_map, Finset.length_toList]
    refine (List.toFinset_card_le _).trans ?_
    simp [List.length_flatMap, Nat.mul_comm]
  · obtain ⟨htU, htp, htz⟩ := hTmem t ht
    refine ⟨hUn _ htU, htp ▸ (hlt _ (hUn _ htU)).trans_le hkn, ?_⟩
    rw [htz]
    split_ifs <;> omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    refine ⟨(hlt _ (hE e he).1).trans_le hkn, (hlt _ (hE e he).2.1).trans_le hkn, e, he, ?_⟩
    dsimp only
    split_ifs <;> omega

/-! ### Finite-state scans of raw triples -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyPair polyAppend polyDelimit)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap marksStep
  frameMarks frameMarks_frames)

-- A scan of a raw triple `delimit p ++ (delimit q ++ r)`. In the states `0` and `1` it expects a
-- marker bit and a payload bit of the first frame, in `2` and `3` those of the second frame, and
-- in `4` it reads the rest. It writes the first frame as it is and the payload of the second
-- frame: the raw pair `delimit p ++ q`.
private def edgeStep (q : Fin 5) (b : Bool) : Fin 5 × List Bool :=
  if q = 0 then (if b then 1 else 2, [b])
  else if q = 1 then (0, [b])
  else if q = 2 then (if b then 3 else 4, [])
  else if q = 3 then (2, [b])
  else (4, [])

private theorem scan_edgeStep (p q r : List Bool) :
    scan edgeStep (fun _ => []) 0 (delimit p ++ (delimit q ++ r)) = delimit p ++ q := by
  have hr : ∀ r : List Bool, scan edgeStep (fun _ => []) 4 r = [] := fun r => by
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, edgeStep] using ih
  have hq : ∀ q : List Bool, scan edgeStep (fun _ => []) 2 (delimit q ++ r) = q := fun q => by
    induction q with
    | nil => simpa [delimit, scan, edgeStep] using hr r
    | cons b q ih => cases b <;> simpa [delimit, scan, edgeStep] using ih
  induction p with
  | nil => simpa [delimit, scan, edgeStep] using hq q
  | cons b p ih => cases b <;> simpa [delimit, scan, edgeStep] using ih

-- A scan of a raw triple `delimit p ++ (delimit q ++ r)` that skips both frames like `edgeStep`
-- and copies `r`; the states `4` and `5` record whether the last bit of `r` read so far is
-- `false` (state `5`). At the end it writes `true` after a final `false`, which gives the
-- canonical encoding of the number with the binary payload `r`.
private def thirdStep (q : Fin 6) (b : Bool) : Fin 6 × List Bool :=
  if q = 0 then (if b then 1 else 2, [])
  else if q = 1 then (0, [])
  else if q = 2 then (if b then 3 else 4, [])
  else if q = 3 then (2, [])
  else (if b then 4 else 5, [b])

private def thirdFinish (q : Fin 6) : List Bool := if q = 5 then [true] else []

private theorem scan_thirdStep (p q r : List Bool) :
    scan thirdStep thirdFinish 0 (delimit p ++ (delimit q ++ r)) =
      normalizeNat r := by
  have hcons : ∀ (r : List Bool) (b : Bool), b :: scan thirdStep thirdFinish
      (if b then 4 else 5) r = normalizeNat (b :: r) := fun r => by
    induction r with
    | nil => intro b; cases b <;> rfl
    | cons c r ih =>
      intro b
      have hn : normalizeNat (b :: c :: r) =
          b :: normalizeNat (c :: r) := by
        simp only [normalizeNat, List.getLast?_cons_cons]
        split_ifs <;> rfl
      rw [hn, ← ih c]
      cases b <;> cases c <;> rfl
  have hr : scan thirdStep thirdFinish 4 r = normalizeNat r := by
    cases r with
    | nil => rfl
    | cons c r =>
      rw [← hcons r c]
      cases c <;> rfl
  have hq : ∀ q : List Bool, scan thirdStep thirdFinish 2 (delimit q ++ r) =
      normalizeNat r := fun q => by
    induction q with
    | nil => simpa [delimit, scan, thirdStep] using hr
    | cons b q ih => cases b <;> simpa [delimit, scan, thirdStep] using ih
  induction p with
  | nil => simpa [delimit, scan, thirdStep] using hq q
  | cons b p ih => cases b <;> simpa [delimit, scan, thirdStep] using ih

/-! ### The edge list through GRAPH COLORING, and the sums through SUBSET-SUM -/

-- The raw instance `(n, E', n)` of GRAPH COLORING for the raw number `N` of vertices and the raw
-- list `E` of weighted edges: the instance that `MaximumWeightConnectedSubgraphMemNP` and
-- `MaximumLeafSpanningTreeMemNP` build from their edge lists, here with the weights dropped.
private def gcInst (N E : List Bool) : List Bool :=
  delimit N ++ (delimit (frameMap edgeStep (fun _ => []) 0 E) ++ N)

private theorem gcInst_decode {N Er : List Bool} {n : ℕ} {E : List (ℕ × ℕ × ℕ)}
    (hN : bitDecode N = some n) (hE : bitDecode Er = some E) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N Er) =
      some (n, E.map fun e => (e.1, e.2.1), n) := by
  change (undelimitBlocks _).bind (List.mapM (bitDecode (α := ℕ × ℕ × ℕ))) = some E at hE
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.1 hE
  have hE' : bitDecode (α := List (ℕ × ℕ)) (frameMap edgeStep (fun _ => []) 0 Er) =
      some (E.map fun e => (e.1, e.2.1)) := by
    have hmap : (bs.map fun p => delimit (scan edgeStep (fun _ => []) 0 p)) =
        (bs.map (scan edgeStep (fun _ => []) 0)).map delimit := by simp
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames, hmap]
    change (undelimitBlocks (((bs.map (scan edgeStep (fun _ => []) 0)).map delimit).flatten)).bind
      (List.mapM (bitDecode (α := ℕ × ℕ))) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some]
    refine List.mapM_eq_some_iff_forall₂.2 ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (List.mapM_eq_some_iff_forall₂.1 hm).imp fun b e hbe => ?_
    obtain ⟨pu, r, rfl, hpu, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbe
    obtain ⟨pv, pw, rfl, hpv, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
    rw [scan_edgeStep, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit]
    simp [hpu, hpv]
  simp only [gcInst, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, hN, hE', Option.map_some]

-- `a + ∑ c + s = t`, summed over the raw triples `(_, _, c)` of `L`: the SUBSET-SUM verifier on
-- the instance `I` with the target `t` and the numbers `a`, the third entries of the triples and
-- `s`, each written canonically, with a mask that selects every number.
private def sumRaw (t a L s : List Bool) : Bool :=
  let I := delimit (normalizeNat t) ++
    (delimit (normalizeNat a) ++ (frameMap thirdStep thirdFinish 0 L ++ delimit (normalizeNat s)))
  Cslib.Complexity.Karp.SSVerify.ssCheck I (frameMarks I)

private theorem sumRaw_eq (t a s : List Bool) {L : List Bool} {ls : List (ℕ × ℕ × ℕ)}
    (hL : bitDecode L = some ls) :
    sumRaw t a L s =
      decide (decodeNat a + (ls.map fun e => e.2.2).sum + decodeNat s = decodeNat t) := by
  change (undelimitBlocks L).bind (List.mapM bitDecode) = some ls at hL
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.1 hL
  have hf := List.mapM_eq_some_iff_forall₂.1 hm
  have hthird : bs.map (scan thirdStep thirdFinish 0) = ls.map fun e => encodeNat e.2.2 := by
    clear hm hb hL
    induction hf with
    | nil => rfl
    | @cons b e bs ls hbe _ ih =>
      obtain ⟨pu, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hbe
      obtain ⟨pv, pw, rfl, -, hpw⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
      rw [List.map_cons, List.map_cons, ih, scan_thirdStep,
        normalizeNat_eq_encode_decode, Option.some.inj hpw]
  have hinst : delimit (normalizeNat t) ++ (delimit (normalizeNat a) ++
      (frameMap thirdStep thirdFinish 0 L ++ delimit (normalizeNat s))) = ((normalizeNat t ::
      normalizeNat a :: (ls.map fun e => encodeNat e.2.2) ++
        [normalizeNat s]).map delimit).flatten := by
    have hmap : (bs.map fun b => delimit (scan thirdStep thirdFinish 0 b)) =
        (bs.map (scan thirdStep thirdFinish 0)).map delimit := by simp
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, frameMap_frames, hmap, hthird]
    simp
  have hlen := hf.length_eq
  rw [sumRaw, hinst, frameMarks_frames]
  have hss : ((normalizeNat t ::
      normalizeNat a :: (ls.map fun e => encodeNat e.2.2) ++
        [normalizeNat s]).map delimit).flatten =
      Cslib.Complexity.Karp.encodeSS (decodeNat a :: (ls.map fun e => e.2.2) ++ [decodeNat s])
        (decodeNat t) := by
    simp [Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode,
      List.flatMap_def, Function.comp_def]
  rw [hss, Bool.eq_iff_iff, decide_eq_true_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]
  simp only [List.cons_append, List.sum_cons, List.sum_append, List.sum_nil]
  omega

/-! ### The check on raw bit strings -/

-- `entriesOk` on two raw entries, read on `delimit t ++ t'`.
local notation "entriesRaw" => fun (t t' : List Bool) =>
  (!decide (decodeNat (firstFrame t) = decodeNat (firstFrame t')) ||
      decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (firstFrame (afterFrame t')))) &&
    (!List.isEmpty (afterFrame (afterFrame t)) || !List.isEmpty (afterFrame (afterFrame t')) ||
      !decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (firstFrame (afterFrame t'))) ||
      decide (decodeNat (firstFrame t) = decodeNat (firstFrame t')))

-- An entry `t = (v, c, z)` of `T`, read on `delimit (delimit N ++ (delimit K ++ T)) ++ t`:
-- `v < n`, `c < k`, and `entriesOk t t'` for every entry `t'` of `T`.
local notation "entryRaw" => fun (c t : List Bool) =>
  decide (decodeNat (firstFrame t) < decodeNat (firstFrame c)) &&
    decide (decodeNat (firstFrame (afterFrame t)) < decodeNat (firstFrame (afterFrame c))) &&
    allF entriesRaw t (afterFrame (afterFrame c))

-- `listed T v a` on a raw entry `t` of `T`, read on `delimit (delimit v ++ a) ++ t`.
local notation "listedRaw" => fun (q t : List Bool) =>
  decide (decodeNat (firstFrame t) = decodeNat (firstFrame q)) &&
    decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame q))

-- `edgeOk T e r` on a raw edge `e` and its raw record `r`, with the raw list `T`.
private def edgeRaw (T e r : List Bool) : Bool :=
  anyF listedRaw (delimit (firstFrame e) ++ firstFrame r) T &&
    anyF listedRaw (delimit (firstFrame (afterFrame e)) ++ firstFrame (afterFrame r)) T &&
    (decide (decodeNat (afterFrame (afterFrame r)) = decodeNat (afterFrame (afterFrame e))) ||
      decide (decodeNat (firstFrame r) = decodeNat (firstFrame (afterFrame r))))

-- The check on a raw instance `x = (n, E, k, B)` and a raw certificate `w = (C, T, R, s₁, s₂)`:
-- both decode, and `check` passes, read on the raw fields.
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := MinimumKCutInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (firstFrame (afterFrame x)))
      (firstFrame w) &&
    decide (decodeNat [true] < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    !decide (decodeNat (firstFrame x) < decodeNat (firstFrame (afterFrame (afterFrame x)))) &&
    allF entryRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame (afterFrame x))) ++
      firstFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    all2 edgeRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame w))) &&
    sumRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame w)))) &&
    sumRaw (afterFrame (afterFrame (afterFrame x))) [] (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame (afterFrame w))))

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MinimumKCutInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨C, T, R, s₁, s₂⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hK, hB⟩ := decode_pair_fields hx₂
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hT, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hR, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hs₁, hs₂⟩ := decode_pair_fields hw₃
  -- The fields of a raw triple of numbers.
  have triple_fields : ∀ {b : List Bool} {e : ℕ × ℕ × ℕ}, bitDecode b = some e →
      decodeNat (firstFrame b) = e.1 ∧ decodeNat (firstFrame (afterFrame b)) = e.2.1 ∧
        decodeNat (afterFrame (afterFrame b)) = e.2.2 := fun h => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields h
    obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
    exact ⟨Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄⟩
  have hgc : GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (firstFrame (afterFrame x)))
      (firstFrame w) = GraphColoring.Verification.ok n n (E.map fun e => (e.1, e.2.1)) C := by
    simp only [GraphColoring.Verification.gcCheck, gcInst_decode hN hE, hC]
  have hzero : ∀ (b : List Bool) (z : ℕ), decodeNat b = z → b.isEmpty = decide (z = 0) :=
    fun b z hz => by rw [← hz, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff,
      decodeNat_eq_zero_iff]
  have hentry : allF entryRaw (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ firstFrame (afterFrame w)))
      (firstFrame (afterFrame w)) =
        T.all fun t => decide (t.1 < n) && decide (t.2.1 < k) && T.all (entriesOk t) := by
    refine allF_decode hT fun b t hb => ?_
    obtain ⟨h₁, h₂, h₃⟩ := triple_fields hb
    simp only [firstFrame_delimit, afterFrame_delimit, h₁, h₂, Option.some.inj hN,
      Option.some.inj hK]
    rw [allF_decode hT fun b' t' hb' => ?_]
    obtain ⟨h₁', h₂', h₃'⟩ := triple_fields hb'
    simp only [entriesOk, h₁, h₂, h₁', h₂', hzero _ _ h₃, hzero _ _ h₃']
  have hedges : all2 edgeRaw (firstFrame (afterFrame w)) (firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame w))) =
        (decide (E.length = R.length) && (E.zip R).all fun p => edgeOk T p.1 p.2) := by
    refine all2_decode hE hR fun e r a b he hr => ?_
    obtain ⟨g₁, g₂, g₃⟩ := triple_fields he
    obtain ⟨f₁, f₂, f₃⟩ := triple_fields hr
    have hl : ∀ q : List Bool, anyF listedRaw q (firstFrame (afterFrame w)) =
        listed T (decodeNat (firstFrame q)) (decodeNat (afterFrame q)) := fun q => by
      refine anyF_decode hT fun t' tt ht' => ?_
      obtain ⟨h₁, h₂, -⟩ := triple_fields ht'
      simp only [h₁, h₂]
    simp only [edgeRaw, edgeOk, hl, firstFrame_delimit, afterFrame_delimit, g₁, g₂, g₃, f₁, f₂,
      f₃]
  have h₀ : decodeNat [] = 0 := rfl
  have h₁ : decodeNat [true] = 1 := rfl
  simp only [checkRaw, hx, hw, Option.isSome_some, Bool.true_and, hgc, hentry, hedges]
  simp only [check, sumRaw_eq _ _ _ hT, sumRaw_eq _ _ _ hR, Option.some.inj hN, Option.some.inj hK,
    Option.some.inj hB, Option.some.inj hs₁, Option.some.inj hs₂, h₀, h₁, Nat.zero_add,
    ← decide_not, Nat.not_lt]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The sums.
  have hSum : ∀ {t a L s : List Bool → List Bool}, IsPolyTime t → IsPolyTime a → IsPolyTime L →
      IsPolyTime s → IsPolyTime fun x => sumRaw (t x) (a x) (L x) (s x) := fun ht ha hL hs => by
    have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
    have hi := polyPack (ht.comp hn) (polyPack (ha.comp hn)
      (polyAppend (hL.comp (polyFrameMap thirdStep thirdFinish 0)) ((hs.comp hn).comp polyDelimit)))
    exact (polyPair hi (hi.comp (polyScan marksStep (fun _ => []) false))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  have hnat := polyDecodable_nat
  have htr : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod hnat (polyDecodable_prod hnat hnat)
  have hinst : PolyDecodable MinimumKCutInstance := polyDecodable_prod hnat
    (polyDecodable_prod (polyDecodable_list htr) (polyDecodable_prod hnat hnat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hnat hnat))
      (polyDecodable_prod (polyDecodable_list htr) (polyDecodable_prod (polyDecodable_list htr)
        (polyDecodable_prod hnat hnat)))
  -- The fields of the instance `(n, E, k, B)` and of the certificate `(C, T, R, s₁, s₂)`.
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hF
  have hB := ((hX.comp hA).comp hA).comp hA
  have hC := hW.comp hF
  have hT := (hW.comp hA).comp hF
  have hR := ((hW.comp hA).comp hA).comp hF
  have hs₁ := (((hW.comp hA).comp hA).comp hA).comp hF
  have hs₂ := (((hW.comp hA).comp hA).comp hA).comp hA
  have hgc : IsPolyTime fun s =>
      GraphColoring.Verification.gcCheck (gcInst (firstFrame (X s)) (firstFrame (afterFrame (X s))))
        (firstFrame (W s)) :=
    (polyPair (polyPack hN (polyPack (hE.comp (polyFrameMap edgeStep (fun _ => []) 0)) hN))
      hC).comp GraphColoring.Verification.isPolyTime_gcCheck
  have hPairs : IsPolyTime fun s => entriesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
        (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF)))
      (combine Bool.or (combine Bool.or (combine Bool.or
        (polyNotB (((hF.comp hA).comp hA).comp polyIsEmpty))
        (polyNotB (((hA.comp hA).comp hA).comp polyIsEmpty)))
        (polyNotB (polyNatEq ((hF.comp hA).comp hF) ((hA.comp hA).comp hF))))
        (polyNatEq (hF.comp hF) (hA.comp hF)))
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) (hF.comp hF))
      (polyNatLt ((hA.comp hA).comp hF) ((hF.comp hA).comp hF)))
      (polyAllF (P := entriesRaw) hPairs hA ((hF.comp hA).comp hA))
  have hListed : IsPolyTime fun s => listedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF))
      (polyNatEq ((hA.comp hA).comp hF) (hF.comp hA))
  have hEdge : IsPolyTime fun s =>
      edgeRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
    have he := hA.comp hF
    have hr := hA.comp hA
    exact combine Bool.and (combine Bool.and
      (polyAnyF (P := listedRaw) hListed (polyPack (he.comp hF) (hr.comp hF)) hF)
      (polyAnyF (P := listedRaw) hListed (polyPack ((he.comp hA).comp hF) ((hr.comp hA).comp hF))
        hF))
      (combine Bool.or (polyNatEq ((hr.comp hA).comp hA) ((he.comp hA).comp hA))
        (polyNatEq (hr.comp hF) ((hr.comp hA).comp hF)))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hinst _ hX) (hcert _ hW)) hgc)
      (polyNatLt (polyConst [true]) hK))
      (polyNotB (polyNatLt hN hK)))
      (polyAllF (P := entryRaw) hEntry (polyPack hN (polyPack hK hT)) hT))
      (polyAll2 hEdge hT hE hR))
      (hSum hN hK hT hs₁))
      (hSum hB (polyConst []) hR hs₂)

/-! ### The certificate is short -/

/-- **The certificate is short.** A certificate whose numbers are bounded as in
`check_complete` has at most `100 (|x| + 1)²` bits on an encoding `x`. -/
private theorem length_certificate_le {x : List Bool} {i : MinimumKCutInstance}
    (hx : bitDecode x = some i) {c : Certificate}
    (hC : c.1.length = i.2.1.length ∧ ∀ p ∈ c.1, p.1 < 2 * i.2.1.length ∧ p.2 < 2 * i.2.1.length)
    (hT : c.2.1.length ≤ 2 * i.2.1.length ∧ ∀ t ∈ c.2.1, t.1 < i.1 ∧ t.2.1 < i.1 ∧ t.2.2 ≤ 1)
    (hR : c.2.2.1.length = i.2.1.length ∧
      ∀ r ∈ c.2.2.1, r.1 < i.1 ∧ r.2.1 < i.1 ∧ ∃ e ∈ i.2.1, r.2.2 ≤ e.2.2)
    (hs : c.2.2.2.1 ≤ i.1 ∧ c.2.2.2.2 ≤ i.2.2.2) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨n, E, k, B⟩ := i
  obtain ⟨C, T, R, s₁, s₂⟩ := c
  obtain ⟨hClen, hCb⟩ := hC
  obtain ⟨hTlen, hTb⟩ := hT
  obtain ⟨hRlen, hRb⟩ := hR
  obtain ⟨hs₁, hs₂⟩ := hs
  dsimp only at hClen hCb hTlen hTb hRlen hRb hs₁ hs₂ ⊢
  obtain ⟨pn, r₁, rfl, hpn, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨pE, r₂, rfl, hpE, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨pk, pB, rfl, -, hpB⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  set X := (delimit pn ++ (delimit pE ++ (delimit pk ++ pB))).length with hX
  have hXe : X = 2 * pn.length + 1 + (2 * pE.length + 1 + (2 * pk.length + 1 + pB.length)) := by
    simp [hX]
  -- Every number of the certificate but those of `C` has at most `X + 1` bits.
  have hn : n.size ≤ X + 1 := by
    have := size_decodeNat_le pn
    rw [Option.some.inj hpn] at this
    omega
  have hB : B.size ≤ X + 1 := by
    have := size_decodeNat_le pB
    rw [Option.some.inj hpB] at this
    omega
  have hEX : E.length ≤ X := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hpE
    omega
  have hw : ∀ e ∈ E, e.2.2.size ≤ X := fun e he => by
    have hf := sum_le_of_decode (fun t : ℕ × ℕ × ℕ => t.2.2.size) (fun b t hb => by
      obtain ⟨u, v, w⟩ := t
      obtain ⟨pu, r, rfl, -, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
      obtain ⟨pv, pw, rfl, -, hpw⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
      have := size_decodeNat_le pw
      rw [Option.some.inj hpw] at this
      change w.size ≤ _
      simp only [List.length_append, length_delimit]
      omega) hpE
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : ℕ × ℕ × ℕ => e.2.2.size) he)
    omega
  have hlt : ∀ a < n, a.size ≤ X + 1 := fun a ha => (Nat.size_le_size ha.le).trans hn
  have hTs : (T.map fun e => 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5).sum ≤
      T.length * (10 * X + 15) := by
    refine (List.sum_le_length_nsmul _ (10 * X + 15) fun a ha => ?_).trans (by simp)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h₁, h₂, h₃⟩ := hTb t ht
    have := hlt _ h₁
    have := hlt _ h₂
    have : t.2.2.size ≤ 1 := (Nat.size_le_size h₃).trans (by decide)
    omega
  have hRs : (R.map fun e => 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5).sum ≤
      R.length * (10 * X + 15) := by
    refine (List.sum_le_length_nsmul _ (10 * X + 15) fun a ha => ?_).trans (by simp)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h₁, h₂, e, he, h₃⟩ := hRb r hr
    have := hlt _ h₁
    have := hlt _ h₂
    have := (Nat.size_le_size h₃).trans (hw e he)
    omega
  have hCl := GraphColoring.Verification.witness_length_le C (2 * E.length) hCb
  rw [hClen] at hCl
  have hs₁' : s₁.size ≤ X + 1 := (Nat.size_le_size hs₁).trans hn
  have hs₂' : s₂.size ≤ X + 1 := (Nat.size_le_size hs₂).trans hB
  -- The length of the encoding of a list of triples of numbers; adapted from
  -- `GraphColoring.Verification.encoded_pairs_length`, its form for pairs.
  have htriples : ∀ L : List (ℕ × ℕ × ℕ), (bitEncode L).length =
      (L.map fun e => 4 * e.1.size + 4 * e.2.1.size + 2 * e.2.2.size + 5).sum := fun L => by
    induction L with
    | nil => rfl
    | cons e L ih =>
      change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
        bitEncode e.2.2)) ++ bitEncode L).length = _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, ih,
        List.map_cons, List.sum_cons]
      omega
  change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++ (delimit (bitEncode R) ++
    (delimit (bitEncode s₁) ++ bitEncode s₂)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, htriples]
  have h₁ : E.length * (6 * (2 * E.length) + 3) ≤ X * (12 * X + 3) :=
    Nat.mul_le_mul hEX (by omega)
  have h₂ : T.length * (10 * X + 15) ≤ (2 * X) * (10 * X + 15) :=
    Nat.mul_le_mul (by omega) le_rfl
  have h₃ : R.length * (10 * X + 15) ≤ X * (10 * X + 15) := Nat.mul_le_mul (by omega) le_rfl
  nlinarith

/-- **MINIMUM k-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumKCut_mem_NP :
    minimumKCutDec ∈ Cslib.Complexity.NP := by
  classical
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2,
    polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_,
    fun x => ?_⟩
  · obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · cases hx : bitDecode (α := MinimumKCutInstance) x with
    | none => simp [minimumKCutDec, hx, checkRaw]
    | some i =>
      simp only [minimumKCutDec, hx, decide_eq_true_eq]
      constructor
      · rintro ⟨hw, hf⟩
        obtain ⟨c, hc, hC, hT, hR, hs⟩ := check_complete hw hf
        refine ⟨bitEncode c, ?_, ?_⟩
        · simpa using length_certificate_le hx hC hT hR hs
        · rw [checkRaw_eq hx (bitDecode_bitEncode c)]
          exact hc
      · rintro ⟨w, -, hv⟩
        cases hw : bitDecode (α := Certificate) w with
        | none => simp [checkRaw, hw] at hv
        | some c =>
          rw [checkRaw_eq hx hw] at hv
          exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumKCut
