/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Combinatorics.SimpleGraph.Paths
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TRUNCATED HEXAGONAL SLITHER LINK belongs to NP

A certificate lists the vertices of a closed walk, with no repeated vertex in its tail.
The verifier checks grid adjacency, the shape of the clue grids, the existence of each clued
triangle, and the number of sides of each clued face used by the walk. A bounded list of indices
supports the verifier's loops. The number of grid sides bounds the length of the walk.

Source:
J. Kölker, "Selected Slither Link variants are NP-complete", Journal of Information
Processing 20(3) (2012), 709-712, Theorem 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink

@[expose] public section

/-- An instance: the dodecagon clue grid (row `r`, entry `c` for dodecagon `(c, r)`) and the
triangle clue grid (row `y`, entry `x` for the triangle at hex vertex `(x, y)`); `0` for no
clue and `v + 1` for clue value `v`. -/
abbrev TruncatedHexagonalSlitherLinkInstance := List (List ℕ) × List (List ℕ)

/-- A vertex of the truncated grid: the pair `(p, q)` is the vertex on the hex side from `p` to
`q` next to `p`. -/
abbrev Point := (ℕ × ℕ) × (ℕ × ℕ)

/-- The number of rows `h`. -/
def height (i : TruncatedHexagonalSlitherLinkInstance) : ℕ := i.1.length

/-- The number `w` of dodecagons in each row (the length of the first row). -/
def width (i : TruncatedHexagonalSlitherLinkInstance) : ℕ := (i.1.headD []).length

/-- The clue entry of dodecagon `(c, r)`. -/
def dodecagonClue (i : TruncatedHexagonalSlitherLinkInstance) (c r : ℕ) : ℕ :=
  (i.1.getD r []).getD c 0

/-- The clue entry of the triangle at hex vertex `(x, y)`. -/
def triangleClue (i : TruncatedHexagonalSlitherLinkInstance) (x y : ℕ) : ℕ :=
  (i.2.getD y []).getD x 0

/-- The twelve sides of dodecagon `(c, r)`, obtained from hexagon `(c, r)` with corners
`p₀, …, p₅`: for each `k`, the side cutting the corner `pₖ` and the rest of the hex side
`pₖpₖ₊₁`. -/
def dodecagonSides (c r : ℕ) : List (Sym2 Point) :=
  let x₀ := 2 * c + r % 2
  let p₀ := (x₀, r)
  let p₁ := (x₀ + 1, r)
  let p₂ := (x₀ + 2, r)
  let p₃ := (x₀ + 2, r + 1)
  let p₄ := (x₀ + 1, r + 1)
  let p₅ := (x₀, r + 1)
  [s((p₀, p₅), (p₀, p₁)), s((p₀, p₁), (p₁, p₀)),
    s((p₁, p₀), (p₁, p₂)), s((p₁, p₂), (p₂, p₁)),
    s((p₂, p₁), (p₂, p₃)), s((p₂, p₃), (p₃, p₂)),
    s((p₃, p₂), (p₃, p₄)), s((p₃, p₄), (p₄, p₃)),
    s((p₄, p₃), (p₄, p₅)), s((p₄, p₅), (p₅, p₄)),
    s((p₅, p₄), (p₅, p₀)), s((p₅, p₀), (p₀, p₅))]

/-- The three sides of the triangle at hex vertex `p = (x, y)`, whose hex neighbours are
`(x - 1, y)`, `(x + 1, y)` and `(x, y + 1)` or `(x, y - 1)` as `x + y` is even or odd. -/
def triangleSides (p : ℕ × ℕ) : List (Sym2 Point) :=
  let a := (p.1 - 1, p.2)
  let b := (p.1 + 1, p.2)
  let d := if (p.1 + p.2) % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)
  [s((p, a), (p, b)), s((p, b), (p, d)), s((p, a), (p, d))]

/-- The truncated hexagonal grid with `h` rows of `w` dodecagons: two vertices are adjacent
when they are the ends of a side of one of its dodecagons. -/
def Graph (i : TruncatedHexagonalSlitherLinkInstance) : SimpleGraph Point :=
  SimpleGraph.fromRel fun u v => ∃ c < width i, ∃ r < height i, s(u, v) ∈ dodecagonSides c r

/-- Well-formedness: `h ≥ 1` rows of `w ≥ 1` dodecagon clue entries, `h + 1` rows of `2w + 2`
triangle clue entries, and clues only on triangles that are faces of the grid. -/
def WellFormed (i : TruncatedHexagonalSlitherLinkInstance) : Prop :=
  0 < height i ∧ 0 < width i ∧ (∀ row ∈ i.1, row.length = width i) ∧
    i.2.length = height i + 1 ∧ (∀ row ∈ i.2, row.length = 2 * width i + 2) ∧
    ∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
      ∀ e ∈ triangleSides (x, y), e ∈ (Graph i).edgeSet

/-- Some cycle `cyc` of the grid has, for every clue dodecagon and every clue triangle, exactly
as many of the face's sides among its edges as the clue value. -/
def TruncatedHexagonalSlitherLinkFeasible (i : TruncatedHexagonalSlitherLinkInstance) : Prop :=
  ∃ u, ∃ cyc : (Graph i).Walk u u, cyc.IsCycle ∧
    (∀ r < height i, ∀ c < width i, 0 < dodecagonClue i c r →
      (dodecagonSides c r).countP (· ∈ cyc.edges) + 1 = dodecagonClue i c r) ∧
    ∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
      (triangleSides (x, y)).countP (· ∈ cyc.edges) + 1 = triangleClue i x y

open Classical in
/-- TRUNCATED HEXAGONAL SLITHER LINK as a decision problem over bitstrings. -/
noncomputable def truncatedHexagonalSlitherLinkDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TruncatedHexagonalSlitherLinkInstance) x with
  | some i => decide (WellFormed i ∧ TruncatedHexagonalSlitherLinkFeasible i)
  | none => false

end

open BitstringEncoding SimpleGraph.Walk
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Use ordered pairs to compute with sides, forgetting the order when testing membership.
private def edge (e : Point × Point) : Sym2 Point := s(e.1, e.2)

private def dodecagon (c r : ℕ) : List (Point × Point) :=
  let x := 2 * c + r % 2
  let p₀ := (x, r)
  let p₁ := (x + 1, r)
  let p₂ := (x + 2, r)
  let p₃ := (x + 2, r + 1)
  let p₄ := (x + 1, r + 1)
  let p₅ := (x, r + 1)
  [((p₀, p₅), (p₀, p₁)), ((p₀, p₁), (p₁, p₀)),
    ((p₁, p₀), (p₁, p₂)), ((p₁, p₂), (p₂, p₁)),
    ((p₂, p₁), (p₂, p₃)), ((p₂, p₃), (p₃, p₂)),
    ((p₃, p₂), (p₃, p₄)), ((p₃, p₄), (p₄, p₃)),
    ((p₄, p₃), (p₄, p₅)), ((p₄, p₅), (p₅, p₄)),
    ((p₅, p₄), (p₅, p₀)), ((p₅, p₀), (p₀, p₅))]

private theorem map_dodecagon (c r : ℕ) : (dodecagon c r).map edge = dodecagonSides c r := rfl

private def triangle (p : ℕ × ℕ) : List (Point × Point) :=
  let a := (p.1 - 1, p.2)
  let b := (p.1 + 1, p.2)
  let d := if (p.1 + p.2) % 2 = 0 then (p.1, p.2 + 1) else (p.1, p.2 - 1)
  [((p, a), (p, b)), ((p, b), (p, d)), ((p, a), (p, d))]

private theorem map_triangle (p : ℕ × ℕ) : (triangle p).map edge = triangleSides p := rfl

/-- The list of all grid sides, retaining shared sides once for each incident dodecagon. -/
private def boardSides (i : TruncatedHexagonalSlitherLinkInstance) : List (Sym2 Point) :=
  (List.range (width i)).flatMap fun c =>
    (List.range (height i)).flatMap fun r => dodecagonSides c r

private theorem adj_iff {i : TruncatedHexagonalSlitherLinkInstance} {v w : Point} :
    (Graph i).Adj v w ↔ v ≠ w ∧ s(v, w) ∈ boardSides i := by
  simp only [Graph, SimpleGraph.fromRel_adj, @Sym2.eq_swap _ w v, or_self, boardSides,
    List.mem_flatMap, List.mem_range]

private def gridEdge (i : TruncatedHexagonalSlitherLinkInstance) (e : Point × Point) : Bool :=
  !decide (e.1 = e.2) && decide (edge e ∈ boardSides i)

private theorem gridEdge_true (i : TruncatedHexagonalSlitherLinkInstance) (e : Point × Point) :
    gridEdge i e = true ↔ edge e ∈ (Graph i).edgeSet := by
  rw [gridEdge, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    edge, SimpleGraph.mem_edgeSet, adj_iff]

private def cycleCheck (i : TruncatedHexagonalSlitherLinkInstance) (l : List Point) : Bool :=
  decide (3 < l.length) && decide (l.headD default = l.reverse.headD default) &&
    decide (l.tail.dedup = l.tail) && (l.zip l.tail).all (gridEdge i)

private theorem chain_iff (i : TruncatedHexagonalSlitherLinkInstance) (l : List Point) :
    (l.zip l.tail).all (gridEdge i) = true ↔ l.IsChain (Graph i).Adj := by
  induction l with
  | nil => simp
  | cons v l ih =>
    cases l with
    | nil => simp
    | cons w l =>
      rw [List.isChain_cons_cons, ← ih]
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        gridEdge_true, edge, SimpleGraph.mem_edgeSet]

private theorem cycleCheck_true (i : TruncatedHexagonalSlitherLinkInstance) (l : List Point) :
    cycleCheck i l = true ↔ ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧ p.support = l := by
  simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, chain_iff,
    List.headD_eq_head?_getD, List.head?_reverse, and_assoc]
  constructor
  · rintro ⟨hm, he, hn, ha⟩
    have hne : l ≠ [] := by rintro rfl; simp at hm
    have hclosed : l.head hne = l.getLast hne := by
      simpa only [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
        Option.getD_some] using he
    let q := ofSupport l hne ha
    let p : (Graph i).Walk (l.head hne) (l.head hne) := q.copy rfl hclosed.symm
    have hs : p.support = l := by simp [p, q, support_ofSupport]
    have hl : 3 ≤ p.length := by rw [← hs, length_support] at hm; omega
    have hp : ¬p.Nil := by rw [not_nil_iff_lt_length]; omega
    refine ⟨_, p, ?_, hs⟩
    rw [isCycle_iff_isPath_tail_and_le_length, isPath_def, p.support_tail_of_not_nil hp, hs]
    exact ⟨hn, hl⟩
  · rintro ⟨u, p, hp, rfl⟩
    refine ⟨?_, ?_, hp.support_nodup, p.isChain_adj_support⟩
    · rw [length_support]
      exact Nat.lt_succ_of_le hp.isCircuit.three_le_length
    · simp [List.head?_eq_some_head p.support_ne_nil,
        List.getLast?_eq_some_getLast p.support_ne_nil]

private def faceCheck (i : TruncatedHexagonalSlitherLinkInstance) (es : List (Sym2 Point)) : Bool :=
  decide (0 < height i) && decide (0 < width i) &&
    i.1.all (fun row => decide (row.length = width i)) && decide (i.2.length = height i + 1) &&
    i.2.all (fun row => decide (row.length = 2 * width i + 2)) &&
    ((List.range (height i + 1)).all fun y => (List.range (2 * width i + 1 + 1)).all fun x =>
      decide (triangleClue i x y = 0) || ((triangle (x, y)).all (gridEdge i) &&
        decide ((triangleSides (x, y)).countP (· ∈ es) + 1 = triangleClue i x y))) &&
    ((List.range (height i)).all fun r => (List.range (width i)).all fun c =>
      decide (dodecagonClue i c r = 0) ||
        decide ((dodecagonSides c r).countP (· ∈ es) + 1 = dodecagonClue i c r))

private theorem faceCheck_true (i : TruncatedHexagonalSlitherLinkInstance)
    (es : List (Sym2 Point)) :
    faceCheck i es = true ↔ WellFormed i ∧
      (∀ y ≤ height i, ∀ x ≤ 2 * width i + 1, 0 < triangleClue i x y →
        (triangleSides (x, y)).countP (· ∈ es) + 1 = triangleClue i x y) ∧
      ∀ r < height i, ∀ c < width i, 0 < dodecagonClue i c r →
        (dodecagonSides c r).countP (· ∈ es) + 1 = dodecagonClue i c r := by
  simp only [faceCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_add_one_iff, decide_eq_true_eq, or_iff_not_imp_left, ← Nat.pos_iff_ne_zero,
    gridEdge_true, forall_and]
  simp only [WellFormed, ← map_triangle, List.forall_mem_map, and_assoc]

private def check (z : TruncatedHexagonalSlitherLinkInstance × List Point) : Bool :=
  cycleCheck z.1 z.2 && faceCheck z.1 ((z.2.zip z.2.tail).map edge)

private theorem check_support {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    check (i, p.support) = faceCheck i p.edges := by
  have hc := (cycleCheck_true i p.support).mpr ⟨u, p, hp, rfl⟩
  simp only [check, hc, Bool.true_and, List.map_zip_eq_zipWith, edges_eq_zipWith_support]
  rfl

attribute [local fun_prop] BinaryNatGcd.mod2 PolyRaw.tail PolyRaw.reverse PolyRaw.zip

variable {α : Type} [BitstringEncoding α]

@[local fun_prop]
private theorem polyDodecagon {c r : α → ℕ} (hc : PolyRaw c) (hr : PolyRaw r) :
    PolyRaw (fun a => dodecagon (c a) (r a)) := by
  unfold dodecagon
  fun_prop

@[local fun_prop]
private theorem polyTriangle {p : α → ℕ × ℕ} (hp : PolyRaw p) :
    PolyRaw (fun a => triangle (p a)) := by
  unfold triangle
  fun_prop

@[local fun_prop]
private theorem polyEdgeMem {e : α → Point × Point} {es : α → List (Point × Point)}
    (he : PolyRaw e) (hes : PolyRaw es) :
    PolyRaw (fun a => decide (edge (e a) ∈ (es a).map edge)) := by
  have h : PolyRaw (fun a => (es a).any fun f =>
      decide (f.1 = (e a).1 ∧ f.2 = (e a).2) || decide (f.1 = (e a).2 ∧ f.2 = (e a).1)) := by
    fun_prop
  refine h.congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_map, edge, Sym2.eq_iff]

@[local fun_prop]
private theorem polyGridEdge {i : α → TruncatedHexagonalSlitherLinkInstance} {e : α → Point × Point}
    (hi : PolyRaw i) (he : PolyRaw e) : PolyRaw (fun a => gridEdge (i a) (e a)) := by
  simp only [gridEdge, boardSides, ← map_dodecagon, ← List.map_flatMap, height, width]
  fun_prop

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [cycleCheck, faceCheck, ← map_dodecagon, ← map_triangle, List.countP_map,
    Function.comp_def, height, width, dodecagonClue, triangleClue, two_mul, List.range_add]
  simp only [List.countP_eq_length_filter]
  fun_prop

private theorem cycle_length {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) : p.length ≤ width i * (height i * 12) := by
  have hs : ∀ e ∈ p.edges, e ∈ boardSides i := by
    intro e he
    induction e using Sym2.ind with
    | _ v w => exact (adj_iff.mp (p.adj_of_mem_edges he)).2
  have hb : (boardSides i).length = width i * (height i * 12) := by
    have h (c r : ℕ) : (dodecagonSides c r).length = 12 := rfl
    simp only [boardSides, List.length_flatMap, h, List.map_const', List.sum_replicate_nat,
      List.length_range]
  simpa only [length_edges, hb] using (hp.isCircuit.isTrail.edges_nodup.subperm hs).length_le

private def within (n : ℕ) (v : Point) : Prop :=
  v.1.1 ≤ n ∧ v.1.2 ≤ n ∧ v.2.1 ≤ n ∧ v.2.2 ≤ n

private theorem side_endpoint {i : TruncatedHexagonalSlitherLinkInstance} {v w : Point}
    (h : (Graph i).Adj v w) (n : ℕ) (hw : width i ≤ n) (hh : height i ≤ n) :
    within (2 * n + 1) v := by
  have hs := (adj_iff.mp h).2
  simp only [boardSides, List.mem_flatMap, List.mem_range] at hs
  obtain ⟨c, hc, r, hr, he⟩ := hs
  simp only [dodecagonSides, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at he
  rcases he with he | he | he | he | he | he | he | he | he | he | he | he <;>
    rcases he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    simp only [within] <;> omega

private theorem support_endpoint {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) (n : ℕ)
    (hw : width i ≤ n) (hh : height i ≤ n) (v : Point) (hv : v ∈ p.support) :
    within (2 * n + 1) v := by
  obtain ⟨e, he, hv⟩ := (mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
  induction e using Sym2.ind with
  | _ x y =>
    have ha := p.adj_of_mem_edges he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact side_endpoint ha n hw hh
    · exact side_endpoint ha.symm n hw hh

private theorem point_code_length {n : ℕ} {v : Point} (h : within n v) :
    (bitEncode v).length ≤ 9 * n + 4 := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := (size_le_self _).trans ha
  have := (size_le_self _).trans hb
  have := (size_le_self _).trans hc
  have := (size_le_self _).trans hd
  omega

private theorem certificate_length {i : TruncatedHexagonalSlitherLinkInstance} {u : Point}
    {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    let n := (bitEncode i).length
    (bitEncode p.support).length ≤ (n * (n * 12) + 1) * (36 * n + 27) := by
  intro n
  have hh : height i ≤ n :=
    (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hw : width i ≤ n := by
    cases he : i.1 with
    | nil => simp [width, he]
    | cons row rest =>
      have hr : row ∈ i.1 := by simp [he]
      simpa only [width, he, List.headD_cons] using (PolyRaw.length_le_encode_list row).trans
        ((PolyRaw.length_encode_mem_le hr).trans (PolyRaw.length_encode_fst_le i))
  have hl : p.support.length ≤ n * (n * 12) + 1 := by
    rw [length_support]
    exact Nat.add_le_add_right ((cycle_length hp).trans
      (Nat.mul_le_mul hw (Nat.mul_le_mul_right 12 hh))) 1
  have hc := length_bitEncode_list_le fun v hv =>
    point_code_length (support_endpoint hp n hw hh v hv)
  exact hc.trans (Nat.mul_le_mul hl (by omega))

/-- **TRUNCATED HEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem truncatedHexagonalSlitherLink_mem_NP :
    truncatedHexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  classical
  have cg := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have dg := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod cg cg) (polyDecodable_prod dg dg)
    (polyCanonical_list (polyCanonical_prod cp cp)) (polyDecodable_list (polyDecodable_prod dp dp))
    (P := fun i => WellFormed i ∧ TruncatedHexagonalSlitherLinkFeasible i) (fun x => ?_)
    polyCheck ?_ ((Polynomial.X * (Polynomial.X * 12) + 1) * (36 * Polynomial.X + 27)) ?_
  · cases hx : bitDecode (α := TruncatedHexagonalSlitherLinkInstance) x <;>
      simp [truncatedHexagonalSlitherLinkDec, hx]
  · intro i l h
    obtain ⟨u, p, hp, rfl⟩ := (cycleCheck_true i l).mp (Bool.and_eq_true_iff.mp h).1
    rw [check_support hp, faceCheck_true] at h
    exact ⟨h.1, u, p, hp, h.2.2, h.2.1⟩
  · rintro i ⟨hw, u, p, hp, hd, ht⟩
    refine ⟨p.support, ?_, by simpa using certificate_length hp⟩
    rw [check_support hp, faceCheck_true]
    exact ⟨hw, ht, hd⟩

end MetaMathlibExt.Complexity.NPComplete.TruncatedHexagonalSlitherLink
