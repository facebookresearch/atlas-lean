/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubicDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MONOPOLARITY on triangle-free planar graphs of maximum degree 3 belongs to NP

This module proves `monopolarityTriangleFreePlanarSubcubic_mem_NP`: the decision problem
`monopolarityTriangleFreePlanarSubcubicDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MonopolarityTriangleFree (monopolarityTriangleFreeDec)

-- The problem is MONOPOLARITY OF TRIANGLE-FREE GRAPHS together with `Shape`, the test that the
-- graph is planar of maximum degree 3, certified by a drawing for
-- `ChromaticNumberPlanarMaxDegreeFour.drawingCheck`.

open Classical in
/-- A simple edge list on `Fin n` whose graph is planar with every degree at most `3`. -/
private def Shape (i : MonopolarityInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsPlanar ∧ ∀ v, (Graph i).degree v ≤ 3

open Classical in
/-- The bit strings that decode to an instance with `Shape`. -/
private noncomputable def shapeDec : DecisionProblem := fun x =>
  match bitDecode (α := MonopolarityInstance) x with
  | some i => decide (Shape i)
  | none => false

-- The two monopolarity predicates have the same body, and the two well-formedness conditions
-- split the shape and triangle-freeness between them.
private theorem dec_eq (x : List Bool) : monopolarityTriangleFreePlanarSubcubicDec x =
    (monopolarityTriangleFreeDec x && shapeDec x) := by
  classical
  unfold monopolarityTriangleFreePlanarSubcubicDec monopolarityTriangleFreeDec shapeDec
  rcases bitDecode (α := MonopolarityInstance) x with _ | i
  · rfl
  · dsimp only
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr
      ⟨fun h => ⟨⟨⟨h.1.1, h.1.2.2.1⟩, h.2⟩, h.1.1, h.1.2.1, h.1.2.2.2⟩,
        fun h => ⟨⟨h.1.1.1, h.2.2.1, h.1.1.2, h.2.2.2⟩, h.1.2⟩⟩

/-! ### Neighbours in an edge list -/

/-- The other ends of the entries of `E` at `v`, with repetitions. -/
private def nbrs (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (E.filter fun e => decide (e.1 = v) || decide (e.2 = v)).map fun e =>
    if e.1 = v then e.2 else e.1

private theorem mem_nbrs {E : List (ℕ × ℕ)} (hl : ∀ e ∈ E, e.1 ≠ e.2) {v u : ℕ} :
    u ∈ nbrs E v ↔ (v, u) ∈ E ∨ (u, v) ∈ E := by
  simp only [nbrs, List.mem_map, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨he, hv⟩, rfl⟩
    by_cases ha : a = v
    · subst ha
      simp [he]
    · have hb : b = v := hv.resolve_left ha
      subst hb
      simp [ha, he]
  · rintro (h | h)
    · exact ⟨(v, u), ⟨h, Or.inl rfl⟩, by simp⟩
    · have huv : u ≠ v := hl _ h
      exact ⟨(u, v), ⟨h, Or.inr rfl⟩, by simp [huv]⟩

open Classical in
-- For a loop-free edge list on `Fin n`, the neighbours of `v` are the distinct entries of
-- `nbrs E v`.
private theorem degree_eq_dedup {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n E).degree v = (nbrs E v).dedup.length := by
  have hl : ∀ e ∈ E, e.1 ≠ e.2 := fun e he => (hE e he).2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.card_toFinset,
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  rw [Finset.mem_map, List.mem_toFinset, mem_nbrs hl]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, ← DecodedInputTests.joins_iff] at hw
    exact hw.2
  · rintro (h | h)
    · exact ⟨⟨u, (hE _ h).2.1⟩, by
        rw [SimpleGraph.mem_neighborFinset, ← DecodedInputTests.joins_iff]
        exact ⟨(hE _ h).2.2, Or.inl h⟩, rfl⟩
    · exact ⟨⟨u, (hE _ h).1⟩, by
        rw [SimpleGraph.mem_neighborFinset, ← DecodedInputTests.joins_iff]
        exact ⟨fun e => (hE _ h).2.2 e.symm, Or.inr h⟩, rfl⟩

/-! ### The drawing test -/

/-- The test of a drawing certificate `rs` for the instance `(n, E)`: the edge list is simple,
every end of an entry has fewer than `4` distinct neighbours, and either `n = 0` or `rs` passes
`drawingCheck` for the instance `(n, E, 1)`. -/
private def check (q : MonopolarityInstance × List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)) : Bool :=
  (decide (q.1.2.dedup.length = q.1.2.length) &&
    q.1.2.all fun e => decide (e.1 < q.1.1) && decide (e.2 < q.1.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ q.1.2) && decide ((nbrs q.1.2 e.1).dedup.length < 4) &&
      decide ((nbrs q.1.2 e.2).dedup.length < 4)) &&
  (decide (q.1.1 = 0) ||
    ChromaticNumberPlanarMaxDegreeFour.drawingCheck ((q.1.1, q.1.2, 1), q.2))

attribute [local fun_prop] ChromaticNumberPlanarMaxDegreeFour.drawingCheck_polyRaw in
private theorem polyRaw_check : PolyRaw check := by
  unfold check nbrs
  fun_prop

open Classical in
-- Below the simplicity checks, the neighbour counts at the ends of the entries bound every
-- degree: a vertex on no entry has degree `0`.
private theorem degrees_of_counts {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∀ v, (Cslib.Complexity.Karp.edgeGraph n E).degree v ≤ 3) ↔
      ∀ e ∈ E, (nbrs E e.1).dedup.length < 4 ∧ (nbrs E e.2).dedup.length < 4 := by
  refine ⟨fun h e he => ?_, fun h v => ?_⟩
  · have h1 := h ⟨e.1, (hE e he).1⟩
    have h2 := h ⟨e.2, (hE e he).2.1⟩
    rw [degree_eq_dedup hE] at h1 h2
    exact ⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2⟩
  · rw [degree_eq_dedup hE]
    by_cases h0 : nbrs E v = []
    · simp [h0]
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h0
      rcases (mem_nbrs (fun e he => (hE e he).2.2)).mp hu with hvu | huv
      · exact Nat.le_of_lt_succ (h _ hvu).1
      · exact Nat.le_of_lt_succ (h _ huv).2

open Classical in
private theorem check_iff {n : ℕ} {E : List (ℕ × ℕ)}
    {rs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)} :
    check ((n, E), rs) = true ↔
      (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
        (∀ v, (Cslib.Complexity.Karp.edgeGraph n E).degree v ≤ 3) ∧
        (n = 0 ∨ ChromaticNumberPlanarMaxDegreeFour.drawingCheck ((n, E, 1), rs) = true) := by
  have hnd : E.dedup.length = E.length ↔ E.Nodup :=
    ⟨fun h => List.dedup_eq_self.mp ((List.dedup_sublist E).eq_of_length h),
      fun h => by rw [List.dedup_eq_self.mpr h]⟩
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, hnd]
  constructor
  · rintro ⟨⟨hd, hall⟩, hr⟩
    have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
      ⟨(hall e he).1.1.1.1.1, (hall e he).1.1.1.1.2, (hall e he).1.1.1.2⟩
    exact ⟨⟨hd, fun e he => ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2,
      (hall e he).1.1.2⟩⟩, (degrees_of_counts hE).mpr fun e he =>
        ⟨(hall e he).1.2, (hall e he).2⟩, hr⟩
  · rintro ⟨⟨hd, hs⟩, hdeg, hr⟩
    have hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
      ⟨(hs e he).1, (hs e he).2.1, (hs e he).2.2.1⟩
    have hc := (degrees_of_counts hE).mp hdeg
    exact ⟨⟨hd, fun e he => ⟨⟨⟨⟨⟨(hs e he).1, (hs e he).2.1⟩, (hs e he).2.2.1⟩,
      (hs e he).2.2.2⟩, (hc e he).1⟩, (hc e he).2⟩⟩, hr⟩

/-! ### Membership in NP -/

private theorem shape_of_check {i : MonopolarityInstance}
    {rs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ)} (h : check (i, rs) = true) : Shape i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hs, hdeg, hr⟩ := check_iff.mp h
  refine ⟨hs, ?_, hdeg⟩
  rcases hr with rfl | hr
  · exact Or.inl fun ⟨v⟩ => v.elim0
  · exact (ChromaticNumberPlanarMaxDegreeFour.drawingCheck_sound
      (i := ((n, E, 1) : GraphColoring.GraphColoringInstance)) hs hr).2.2.2.1

-- A drawing for `(n, E, 1)` is short in the encoding of `(n, E)`: that encoding repeats the
-- vertex count and the edge list, and the bound `1` adds two bits.
private theorem exists_check {i : MonopolarityInstance} (hi : Shape i) :
    ∃ rs : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ), check (i, rs) = true ∧
      (bitEncode rs).length ≤ 14000 * (2 * (bitEncode i).length + 3) ^ 3 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨hs, hp, hdeg⟩ := hi
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨[], check_iff.mpr ⟨hs, hdeg, Or.inl hn⟩, ?_⟩
    have h0 : (bitEncode ([] : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ))).length ≤ 1 := by decide
    have h1 : 1 ≤ (2 * (bitEncode ((n, E) : MonopolarityInstance)).length + 3) ^ 3 :=
      Nat.one_le_pow _ _ (by omega)
    omega
  · obtain ⟨rs, hr, hb⟩ := ChromaticNumberPlanarMaxDegreeFour.drawingCheck_complete
      (i := ((n, E, 1) : GraphColoring.GraphColoringInstance))
      ⟨hs, Nat.one_pos, hn, hp, fun v => (hdeg v).trans (by norm_num)⟩ (bitDecode_bitEncode _)
    refine ⟨rs, check_iff.mpr ⟨hs, hdeg, Or.inr hr⟩, hb.trans ?_⟩
    have he : (bitEncode ((n, E, 1) : GraphColoring.GraphColoringInstance)).length + 1 ≤
        2 * (bitEncode ((n, E) : MonopolarityInstance)).length + 3 := by
      rw [PolyRaw.encode_pair, PolyRaw.encode_pair, PolyRaw.encode_pair]
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        Nat.size_one]
      omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)

open Classical in
private theorem shapeDec_mem_NP : shapeDec ∈ Cslib.Complexity.NP := by
  have cn : PolyCanonical ℕ := polyCanonical_nat
  have dn : PolyDecodable ℕ := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cn cn))
      (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_list (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn dn))
      (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod dn dn)) dn)))
    (P := Shape) (fun x => ?_) polyRaw_check (fun _ _ h => shape_of_check h)
    (Polynomial.C 14000 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) ^ 3)
    (fun i hi => ?_)
  · unfold shapeDec
    cases bitDecode (α := MonopolarityInstance) x <;> simp
  · obtain ⟨rs, hr, hb⟩ := exists_check hi
    exact ⟨rs, hr, by simpa using hb⟩

/-- **MONOPOLARITY on triangle-free planar graphs of maximum degree 3 belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem monopolarityTriangleFreePlanarSubcubic_mem_NP :
    monopolarityTriangleFreePlanarSubcubicDec ∈ Cslib.Complexity.NP := by
  rw [show monopolarityTriangleFreePlanarSubcubicDec =
    fun x => monopolarityTriangleFreeDec x && shapeDec x from funext dec_eq]
  exact Cslib.Complexity.and_mem_NP MonopolarityTriangleFree.monopolarityTriangleFree_mem_NP
    shapeDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MonopolarityTriangleFreePlanarSubcubic
