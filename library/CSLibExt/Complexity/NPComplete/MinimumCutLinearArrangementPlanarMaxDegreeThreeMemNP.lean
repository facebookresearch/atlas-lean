/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# MINIMUM CUT LINEAR ARRANGEMENT for planar graphs of maximum degree 3 belongs to NP

This module proves `minimumCutLinearArrangementPlanarMaxDegreeThree_mem_NP`: the decision problem
`minimumCutLinearArrangementPlanarMaxDegreeThreeDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MinimumCutLinearArrangement (MinimumCutLinearArrangementInstance
  MinimumCutLinearArrangementFeasible minimumCutLinearArrangementDec)

-- The problem is the conjunction of MINIMUM CUT LINEAR ARRANGEMENT and of the test that an
-- instance is well formed with a planar graph of maximum degree 3 (`shapeDec`); a certificate for
-- the test is a drawing certificate of `ChromaticNumberPlanarMaxDegreeFour.drawingCheck`.

open Classical in
/-- The bit strings encoding a well-formed instance whose graph is planar of maximum degree 3. -/
private noncomputable def shapeDec : DecisionProblem := fun x =>
  match bitDecode (α := MinimumCutLinearArrangementInstance) x with
  | some i => decide (WellFormed i)
  | none => false

private theorem dec_eq : minimumCutLinearArrangementPlanarMaxDegreeThreeDec =
    fun x => minimumCutLinearArrangementDec x && shapeDec x := by
  funext x
  unfold minimumCutLinearArrangementPlanarMaxDegreeThreeDec minimumCutLinearArrangementDec shapeDec
  cases bitDecode (α := MinimumCutLinearArrangementInstance) x with
  | none => rfl
  | some i =>
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hw, hf⟩ => ⟨⟨hw.1, hf⟩, hw⟩, fun ⟨⟨_, hf⟩, hw⟩ => ⟨hw, hf⟩⟩

/-! ### Degrees -/

/-- The number of entries of the edge list `E` with `v` as an endpoint. -/
private def incident (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (E.filter fun e => decide (e.1 = v) || decide (e.2 = v)).length

/-- The endpoint of the entry `e` other than `v`: `e.2` when `e.1 = v`, and `e.1` otherwise. -/
private def other (v : ℕ) (e : ℕ × ℕ) : ℕ := if e.1 = v then e.2 else e.1

open Classical in
-- In a simple edge list, the degree of a vertex is its number of entries: each entry with `v` as
-- an endpoint gives a different neighbour of `v`, and every neighbour comes from such an entry.
private theorem degree_eq {n : ℕ} {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) (v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n E).degree v = incident E v := by
  set S := E.filter fun e => decide (e.1 = (v : ℕ)) || decide (e.2 = (v : ℕ)) with hS
  have hmemS : ∀ e, e ∈ S ↔ e ∈ E ∧ (e.1 = v ∨ e.2 = v) := fun e => by
    simp [hS, List.mem_filter]
  have hnodup : (S.map (other v)).Nodup := by
    refine (hnd.filter _).map_on ?_
    intro x hx y hy hxy
    obtain ⟨hxE, hxv⟩ := (hmemS x).mp hx
    obtain ⟨hyE, hyv⟩ := (hmemS y).mp hy
    have hxr := (hE x hxE).2.2.2
    have hyr := (hE y hyE).2.2.2
    unfold other at hxy
    by_cases h1 : x.1 = v <;> by_cases h2 : y.1 = v <;> simp only [h1, h2, ↓reduceIte] at hxy
    · exact Prod.ext (h1.trans h2.symm) hxy
    · have hy2 : y.2 = v := hyv.resolve_left h2
      exact absurd (show (x.2, x.1) ∈ E from (Prod.ext hxy (h1.trans hy2.symm) : (x.2, x.1) = y) ▸
        hyE) hxr
    · have hx2 : x.2 = v := hxv.resolve_left h1
      exact absurd (show (y.2, y.1) ∈ E from
        (Prod.ext hxy.symm (h2.trans hx2.symm) : (y.2, y.1) = x) ▸ hxE) hyr
    · exact Prod.ext hxy ((hxv.resolve_left h1).trans (hyv.resolve_left h2).symm)
  have hmem : ∀ u : ℕ, u ∈ S.map (other v) ↔
      ∃ h : u < n, (Cslib.Complexity.Karp.edgeGraph n E).Adj v ⟨u, h⟩ := by
    intro u
    constructor
    · intro hu
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      obtain ⟨heE, hev⟩ := (hmemS e).mp he
      obtain ⟨h1, h2, h12, -⟩ := hE e heE
      by_cases h : e.1 = v
      · refine ⟨by simpa [other, h] using h2, ?_⟩
        rw [← DecodedInputTests.joins_iff]
        refine ⟨fun hv => h12 ?_, Or.inl ?_⟩
        · simp only [other, h, ↓reduceIte] at hv
          exact h.trans hv
        · simp only [other, h, ↓reduceIte]
          rw [← h]
          exact heE
      · have hv2 : e.2 = v := hev.resolve_left h
        refine ⟨by simpa [other, h] using h1, ?_⟩
        rw [← DecodedInputTests.joins_iff]
        refine ⟨fun hv => h ?_, Or.inr ?_⟩
        · simp only [other, h, ↓reduceIte] at hv
          exact hv.symm
        · simp only [other, h, ↓reduceIte]
          rw [← hv2]
          exact heE
    · rintro ⟨h, hadj⟩
      rw [← DecodedInputTests.joins_iff] at hadj
      obtain ⟨hne, hvu | huv⟩ := hadj
      · exact List.mem_map.mpr ⟨((v : ℕ), u), (hmemS _).mpr ⟨hvu, Or.inl rfl⟩, by simp [other]⟩
      · exact List.mem_map.mpr ⟨(u, (v : ℕ)), (hmemS _).mpr ⟨huv, Or.inr rfl⟩,
          by simp [other, Ne.symm hne]⟩
  have hfin : ((Cslib.Complexity.Karp.edgeGraph n E).neighborFinset v).map Fin.valEmbedding =
      (S.map (other v)).toFinset := by
    ext u
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Fin.valEmbedding_apply,
      List.mem_toFinset, hmem]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, hw⟩
    · rintro ⟨h, hadj⟩
      exact ⟨⟨u, h⟩, hadj, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding, hfin,
    List.toFinset_card_of_nodup hnodup, List.length_map]
  rfl

open Classical in
-- Every endpoint of an entry is an endpoint of fewer than `4` entries exactly when every vertex
-- has degree at most `3`: a vertex on no entry has degree `0`.
private theorem degrees_iff {n : ℕ} {E : List (ℕ × ℕ)} (hnd : E.Nodup)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    (∀ e ∈ E, incident E e.1 < 4 ∧ incident E e.2 < 4) ↔
      ∀ v, (Cslib.Complexity.Karp.edgeGraph n E).degree v ≤ 3 := by
  constructor
  · intro h v
    rw [degree_eq hnd hE v]
    by_cases hz : incident E v = 0
    · omega
    · obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hz)
      rw [List.mem_filter] at he
      obtain ⟨heE, hev⟩ := he
      obtain ⟨h1, h2⟩ := h e heE
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hev
      rcases hev with hv | hv
      · rw [← hv]; omega
      · rw [← hv]; omega
  · intro h e he
    obtain ⟨h1, h2, -, -⟩ := hE e he
    have d1 := h ⟨e.1, h1⟩
    have d2 := h ⟨e.2, h2⟩
    rw [degree_eq hnd hE] at d1 d2
    exact ⟨by simpa using Nat.lt_succ_of_le d1, by simpa using Nat.lt_succ_of_le d2⟩

/-! ### Drawing certificates -/

/-- Drawing certificates of `ChromaticNumberPlanarMaxDegreeFour.drawingCheck`. -/
private abbrev Drawing := List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)

/-- The test of a drawing certificate `rs` for an instance `(n, E, K)`: the edge list has no
repeated entries, every entry joins two different vertices below `n` and its reversal is not
listed, every endpoint of an entry is an endpoint of fewer than `4` entries, `0 < K`, and either
`n = 0` or `rs` passes `drawingCheck` for the instance `(n, E, 1)`. -/
private def test (q : MinimumCutLinearArrangementInstance × Drawing) : Bool :=
  decide (q.1.2.1.dedup.length = q.1.2.1.length) &&
  q.1.2.1.all (fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ q.1.2.1) && decide (incident q.1.2.1 e.1 < 4) &&
    decide (incident q.1.2.1 e.2 < 4)) &&
  decide (0 < q.1.2.2) &&
  (decide (q.1.1 = 0) ||
    ChromaticNumberPlanarMaxDegreeFour.drawingCheck ((q.1.1, q.1.2.1, 1), q.2))

private theorem test_iff {n K : ℕ} {E : List (ℕ × ℕ)} {rs : Drawing} :
    test ((n, E, K), rs) = true ↔
      (E.dedup.length = E.length ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E ∧
        incident E e.1 < 4 ∧ incident E e.2 < 4) ∧ 0 < K ∧
      (n = 0 ∨ ChromaticNumberPlanarMaxDegreeFour.drawingCheck ((n, E, 1), rs) = true) := by
  simp [test, and_assoc]

attribute [local fun_prop] ChromaticNumberPlanarMaxDegreeFour.drawingCheck_polyRaw in
private theorem rawTest : PolyRaw test := by
  unfold test incident
  fun_prop

private theorem nodup_iff {E : List (ℕ × ℕ)} : E.dedup.length = E.length ↔ E.Nodup :=
  ⟨fun h => List.dedup_eq_self.mp ((List.dedup_sublist E).eq_of_length h),
    fun h => by rw [List.dedup_eq_self.mpr h]⟩

private theorem test_sound {i : MinimumCutLinearArrangementInstance} {rs : Drawing}
    (h : test (i, rs) = true) : WellFormed i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hd, hall⟩, hK, hdraw⟩ := test_iff.mp h
  have hnd : E.Nodup := nodup_iff.mp hd
  have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := fun e he =>
    ⟨(hall e he).1, (hall e he).2.1, (hall e he).2.2.1, (hall e he).2.2.2.1⟩
  refine ⟨⟨⟨hnd, hE⟩, hK⟩, ?_, (degrees_iff hnd hE).mp fun e he =>
    ⟨(hall e he).2.2.2.2.1, (hall e he).2.2.2.2.2⟩⟩
  rcases hdraw with hn | hr
  · subst hn
    exact Or.inl fun ⟨v⟩ => v.elim0
  · exact (ChromaticNumberPlanarMaxDegreeFour.drawingCheck_sound
      (i := ((n, E, 1) : GraphColoring.GraphColoringInstance)) ⟨hnd, hE⟩ hr).2.2.2.1

private theorem test_complete {i : MinimumCutLinearArrangementInstance} (hw : WellFormed i) :
    ∃ rs : Drawing, test (i, rs) = true ∧
      (bitEncode rs).length ≤ 14000 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨⟨hnd, hE⟩, hK⟩, hp, hdeg⟩ := hw
  have hdeg' := (degrees_iff hnd hE).mpr hdeg
  have hbase : ∀ rs : Drawing,
      (n = 0 ∨ ChromaticNumberPlanarMaxDegreeFour.drawingCheck ((n, E, 1), rs) = true) →
        test ((n, E, K), rs) = true := fun rs hrs =>
    test_iff.mpr ⟨⟨nodup_iff.mpr hnd, fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1,
      (hE e he).2.2.2, (hdeg' e he).1, (hdeg' e he).2⟩⟩, hK, hrs⟩
  have hone : 1 ≤ ((bitEncode ((n, E, K) : MinimumCutLinearArrangementInstance)).length + 1) ^ 3 :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨[], hbase [] (Or.inl hn), ?_⟩
    have h0 : (bitEncode ([] : Drawing)).length ≤ 1 := by decide
    omega
  · have hw' : ChromaticNumberPlanarMaxDegreeFour.WellFormed
        ((n, E, 1) : GraphColoring.GraphColoringInstance) :=
      ⟨⟨hnd, hE⟩, Nat.one_pos, hn, hp, fun v => (hdeg v).trans (by norm_num)⟩
    obtain ⟨rs, hr, hb⟩ :=
      ChromaticNumberPlanarMaxDegreeFour.drawingCheck_complete hw' (bitDecode_bitEncode _)
    refine ⟨rs, hbase rs (Or.inr hr), hb.trans ?_⟩
    have hK' : 0 < K := hK
    have hlen : (bitEncode ((n, E, 1) : GraphColoring.GraphColoringInstance)).length ≤
        (bitEncode ((n, E, K) : MinimumCutLinearArrangementInstance)).length := by
      rw [PolyRaw.encode_pair, PolyRaw.encode_pair, PolyRaw.encode_pair, PolyRaw.encode_pair]
      simp only [List.length_append, BinaryNatEncoding.length_bitEncode, Nat.size_one]
      have := Nat.size_pos.mpr hK'
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) _)

/-! ### Membership in NP -/

private theorem shapeDec_mem_NP : shapeDec ∈ Cslib.Complexity.NP := by
  classical
  have hn : PolyCanonical ℕ := polyCanonical_nat
  have hm : PolyCanonical (ℕ × ℕ × ℕ) := polyCanonical_prod hn (polyCanonical_prod hn hn)
  have hi : PolyCanonical MinimumCutLinearArrangementInstance :=
    polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn)) hn)
  have hd : PolyCanonical Drawing :=
    polyCanonical_list (polyCanonical_prod hm (polyCanonical_prod hm hn))
  have dn : PolyDecodable ℕ := polyDecodable_nat
  have dm : PolyDecodable (ℕ × ℕ × ℕ) := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have di : PolyDecodable MinimumCutLinearArrangementInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)
  have dd : PolyDecodable Drawing :=
    polyDecodable_list (polyDecodable_prod dm (polyDecodable_prod dm dn))
  obtain ⟨C, hC, hCe⟩ := hi
  obtain ⟨b, hb⟩ := hC.length_bound
  refine DecodedInputTests.mem_NP_of_checks (good := WellFormed)
    (check := fun i rs => test (i, rs) = true) di dd (Polynomial.C 14000 * (b + 1) ^ 3)
    (fun x => ?_) ?_ (fun _ _ h => test_sound h) (fun x i hxd hw => ?_)
  · unfold shapeDec
    cases bitDecode (α := MinimumCutLinearArrangementInstance) x <;> simp
  · exact ⟨_, PolyRaw.decodeElim (polyCanonical_prod ⟨C, hC, hCe⟩ hd) (polyDecodable_prod di dd)
      rawTest false, fun hs => by simp [hs]⟩
  · obtain ⟨rs, hr, hl⟩ := test_complete hw
    refine ⟨rs, hr, hl.trans ?_⟩
    have hlx := hb x
    rw [hCe x i hxd] at hlx
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlx) _)

/-- **MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for planar graphs of maximum degree 3 belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumCutLinearArrangementPlanarMaxDegreeThree_mem_NP :
    minimumCutLinearArrangementPlanarMaxDegreeThreeDec ∈ Cslib.Complexity.NP := by
  rw [dec_eq]
  exact Cslib.Complexity.and_mem_NP MinimumCutLinearArrangement.minimumCutLinearArrangement_mem_NP
    shapeDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
