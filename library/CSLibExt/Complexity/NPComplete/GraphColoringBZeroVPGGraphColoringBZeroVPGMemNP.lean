/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC
NUMBER), the problem restricted here;
A. Asinowski, E. Cohen, M. C. Golumbic, V. Limouzy, M. Lipshteyn, and M. Stern, "Vertex
intersection graphs of paths on a grid", Journal of Graph Algorithms and Applications 16 (2012),
129-150, doi:10.7155/jgaa.00253, Theorem 8.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith

/-!
# GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP

This module proves `graphColoringBZeroVPG_mem_NP`.

A certificate for an instance `(n, E, K)` lists, for the edge at each position of `E`, a grid
segment `(x₁, y₁, x₂, y₂)` and a color for each of its two endpoints, and a tag. The check asks
that `3 ≤ K ≤ n`, that every edge joins two distinct vertices below `n`, that every segment is
horizontal or vertical with `x₁ ≤ x₂` and `y₁ ≤ y₂` and every color is below `K`, that for any two
endpoints of any two positions equal vertices carry equal segments and colors, while distinct
vertices carry meeting segments exactly when they are adjacent and distinct colors when they are
adjacent, that no edge is listed in both orientations, that equal edges carry equal tags, and that
the tags strictly decrease, so that `E` has no repeated edge. Vertices in no edge get one-point
segments far away from all others and color `0`.

For completeness every coordinate of a representation is replaced by its rank among the
coordinates of the same axis of the edge endpoints, which keeps all coordinates at most `4 |E|`;
colors are below `K`, so their binary size is at most that of `K`, and the certificate stays
quadratic in the input length although `n` is binary. The check is read on raw bit strings with
the polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

/-! ### The check on decoded instances -/

/-- A colored segment `(x₁, y₁, x₂, y₂, c)`: the grid points `(x, y)` with `x₁ ≤ x ≤ x₂` and
`y₁ ≤ y ≤ y₂`, and the color `c`. -/
private abbrev Seg := ℕ × ℕ × ℕ × ℕ × ℕ

/-- A certificate entry: the colored segments of the two endpoints of an edge and a tag. -/
private abbrev Entry := Seg × Seg × ℕ

/-- The certificate: one entry per position of the edge list. -/
private abbrev Certificate := List Entry

/-- An edge list. -/
private abbrev Edges := List (ℕ × ℕ)

/-- Two segments meet. -/
private def MeetsP (r s : Seg) : Prop :=
  r.1 ≤ s.2.2.1 ∧ s.1 ≤ r.2.2.1 ∧ r.2.1 ≤ s.2.2.2.1 ∧ s.2.1 ≤ r.2.2.2.1

/-- The vertices `v` and `w` are adjacent. -/
private def AdjP (E : Edges) (v w : ℕ) : Prop := (v, w) ∈ E ∨ (w, v) ∈ E

/-- Equality of colored segments. -/
private def segEq (r s : Seg) : Bool :=
  decide (r.1 = s.1) && decide (r.2.1 = s.2.1) && decide (r.2.2.1 = s.2.2.1) &&
    decide (r.2.2.2.1 = s.2.2.2.1) && decide (r.2.2.2.2 = s.2.2.2.2)

/-- Two segments meet. -/
private def meets (r s : Seg) : Bool :=
  !decide (s.2.2.1 < r.1) && !decide (r.2.2.1 < s.1) && !decide (s.2.2.2.1 < r.2.1) &&
    !decide (r.2.2.2.1 < s.2.1)

/-- The vertices `v` and `w` are adjacent. -/
private def isAdj (E : Edges) (v w : ℕ) : Bool :=
  E.any fun f => (decide (f.1 = v) && decide (f.2 = w)) || (decide (f.1 = w) && decide (f.2 = v))

/-- The check on the segment `r` of the vertex `v` and the segment `s` of the vertex `w`. -/
private def endOk (E : Edges) (v : ℕ) (r : Seg) (w : ℕ) (s : Seg) : Bool :=
  if decide (v = w) then segEq r s
  else (isAdj E v w == meets r s) && (!isAdj E v w || !decide (r.2.2.2.2 = s.2.2.2.2))

/-- The check on the entries `c` and `c'` of the edges `e` and `e'`. -/
private def pairOk (E : Edges) (e : ℕ × ℕ) (c : Entry) (e' : ℕ × ℕ) (c' : Entry) : Bool :=
  endOk E e.1 c.1 e'.1 c'.1 && endOk E e.1 c.1 e'.2 c'.2.1 && endOk E e.2 c.2.1 e'.1 c'.1 &&
    endOk E e.2 c.2.1 e'.2 c'.2.1 && !(decide (e.1 = e'.2) && decide (e.2 = e'.1)) &&
    (!(decide (e.1 = e'.1) && decide (e.2 = e'.2)) || decide (c.2.2 = c'.2.2))

/-- An edge joins two distinct vertices below `n`. -/
private def edgeOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- A colored segment is proper: horizontal or vertical, ordered, with a color below `K`. -/
private def segOk (K : ℕ) (r : Seg) : Bool :=
  !decide (r.2.2.1 < r.1) && !decide (r.2.2.2.1 < r.2.1) &&
    (decide (r.1 = r.2.2.1) || decide (r.2.1 = r.2.2.2.1)) && decide (r.2.2.2.2 < K)

/-- The segments of an entry are proper. -/
private def entryOk (K : ℕ) (c : Entry) : Bool := segOk K c.1 && segOk K c.2.1

/-- The entry after the last one, with tag `0`. -/
private def sentinel : Entry := ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), 0)

/-- The check on every two positions. -/
private def pairsOk (E : Edges) (C : Certificate) : Bool :=
  decide (E.length = C.length) && (E.zip C).all fun p =>
    decide (E.length = C.length) && (E.zip C).all fun q => pairOk E p.1 p.2 q.1 q.2

/-- The tags strictly decrease and the last one is positive. -/
private def chainOk (C : Certificate) : Bool :=
  decide (C.length = (C ++ [sentinel]).tail.length) &&
    (C.zip (C ++ [sentinel]).tail).all fun p => decide (p.2.2.2 < p.1.2.2)

/-- The check of a certificate against a decoded instance. -/
private def check (i : GraphColoringInstance) (C : Certificate) : Bool :=
  decide (2 < i.2.2) && !decide (i.1 < i.2.2) && i.2.1.all (edgeOk i.1) &&
    C.all (entryOk i.2.2) && pairsOk i.2.1 C && chainOk C

private theorem meets_iff (r s : Seg) : meets r s = true ↔ MeetsP r s := by
  simp [meets, MeetsP, and_assoc]

private theorem segEq_iff (r s : Seg) : segEq r s = true ↔ r = s := by
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := r
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := s
  simp [segEq, and_assoc]

private theorem isAdj_iff (E : Edges) (v w : ℕ) : isAdj E v w = true ↔ AdjP E v w := by
  simp only [isAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, AdjP]
  constructor
  · rintro ⟨f, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hf
    · exact Or.inr hf
  · rintro (h | h)
    · exact ⟨(v, w), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(w, v), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem segOk_iff (K : ℕ) (r : Seg) : segOk K r = true ↔
    (r.1 ≤ r.2.2.1 ∧ r.2.1 ≤ r.2.2.2.1) ∧ (r.1 = r.2.2.1 ∨ r.2.1 = r.2.2.2.1) ∧
      r.2.2.2.2 < K := by
  simp [segOk, and_assoc]

private theorem endOk_iff {E : Edges} {v w : ℕ} {r s : Seg} :
    endOk E v r w s = true ↔ (v = w → r = s) ∧
      (v ≠ w → (AdjP E v w ↔ MeetsP r s) ∧ (AdjP E v w → r.2.2.2.2 ≠ s.2.2.2.2)) := by
  have hb : ∀ x y : Bool, (x == y) = true ↔ (x = true ↔ y = true) := by decide
  have ho : ∀ x : Bool, ∀ p : Prop, ∀ _ : Decidable p,
      (!x || !decide p) = true ↔ (x = true → ¬p) := by
    intro x p _
    cases x <;> by_cases hp : p <;> simp [hp]
  by_cases h : v = w
  · simp [endOk, h, segEq_iff]
  · simp only [endOk, h, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true, hb, ho,
      isAdj_iff, meets_iff]
    simp only [false_implies, true_and, ne_eq]
    exact ⟨fun h' _ => h', fun h' => h' h⟩

private theorem pairOk_iff {E : Edges} {e e' : ℕ × ℕ} {c c' : Entry} :
    pairOk E e c e' c' = true ↔
      endOk E e.1 c.1 e'.1 c'.1 = true ∧ endOk E e.1 c.1 e'.2 c'.2.1 = true ∧
      endOk E e.2 c.2.1 e'.1 c'.1 = true ∧ endOk E e.2 c.2.1 e'.2 c'.2.1 = true ∧
      ¬(e.1 = e'.2 ∧ e.2 = e'.1) ∧ (e = e' → c.2.2 = c'.2.2) := by
  have h₅ : (!(decide (e.1 = e'.2) && decide (e.2 = e'.1))) = true ↔
      ¬(e.1 = e'.2 ∧ e.2 = e'.1) := by
    by_cases a : e.1 = e'.2 <;> by_cases b : e.2 = e'.1 <;> simp [a, b]
  have h₆ : (!(decide (e.1 = e'.1) && decide (e.2 = e'.2)) || decide (c.2.2 = c'.2.2)) = true ↔
      (e = e' → c.2.2 = c'.2.2) := by
    rw [Prod.ext_iff]
    by_cases a : e.1 = e'.1 <;> by_cases b : e.2 = e'.2 <;> simp [a, b]
  simp only [pairOk, Bool.and_eq_true]
  rw [h₅, h₆]
  simp only [and_assoc]

/-! ### Segments on the grid -/

private theorem intersection_iff (a b c d : ℕ × ℕ) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔
      a ≤ b ∧ c ≤ d ∧ a ≤ d ∧ c ≤ b := by
  constructor
  · rintro ⟨z, ⟨haz, hzb⟩, ⟨hcz, hzd⟩⟩
    exact ⟨haz.trans hzb, hcz.trans hzd, haz.trans hzd, hcz.trans hzb⟩
  · rintro ⟨hab, hcd, had, hcb⟩
    refine ⟨(max a.1 c.1, max a.2 c.2), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact ⟨le_max_left _ _, le_max_left _ _⟩
    · exact ⟨max_le hab.1 hcb.1, max_le hab.2 hcb.2⟩
    · exact ⟨le_max_right _ _, le_max_right _ _⟩
    · exact ⟨max_le had.1 hcd.1, max_le had.2 hcd.2⟩

/-- The lower end of a segment. -/
private def loS (r : Seg) : ℕ × ℕ := (r.1, r.2.1)

/-- The upper end of a segment. -/
private def hiS (r : Seg) : ℕ × ℕ := (r.2.2.1, r.2.2.2.1)

private theorem inter_iff_meets {r s : Seg} (hr : r.1 ≤ r.2.2.1 ∧ r.2.1 ≤ r.2.2.2.1)
    (hs : s.1 ≤ s.2.2.1 ∧ s.2.1 ≤ s.2.2.2.1) :
    (Set.Icc (loS r) (hiS r) ∩ Set.Icc (loS s) (hiS s)).Nonempty ↔ MeetsP r s := by
  rw [intersection_iff]
  simp only [loS, hiS, Prod.mk_le_mk, MeetsP]
  constructor
  · rintro ⟨-, -, ⟨a, b⟩, c, d⟩
    exact ⟨a, c, b, d⟩
  · rintro ⟨a, c, b, d⟩
    exact ⟨hr, hs, ⟨a, b⟩, c, d⟩

private theorem graph_adj_iff {n K : ℕ} {E : Edges} (u v : Fin n) :
    (Graph ((n, E, K) : GraphColoringInstance)).Adj u v ↔ u ≠ v ∧ AdjP E u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, AdjP]

/-! ### Soundness -/

private theorem nodup_of_chain : ∀ C : Certificate,
    (C.zip (C ++ [sentinel]).tail).all (fun p => decide (p.2.2.2 < p.1.2.2)) = true →
      (C.map fun c => c.2.2).Nodup ∧ ∀ c ∈ C, c.2.2 ≤ (C.headD sentinel).2.2
  | [], _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: C, h => by
    have hz : (c :: C).zip ((c :: C) ++ [sentinel]).tail =
        (c, (C ++ [sentinel]).headD sentinel) :: C.zip (C ++ [sentinel]).tail := by
      cases C <;> rfl
    have hhd : (C ++ [sentinel]).headD sentinel = C.headD sentinel := by cases C <;> rfl
    rw [hz, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, hhd] at h
    obtain ⟨ih₁, ih₂⟩ := nodup_of_chain C h.2
    have hc := h.1
    dsimp only at hc
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, ih₁⟩, fun d hd => ?_⟩
    · obtain ⟨d, hd, hde⟩ := List.mem_map.mp hm
      have := ih₂ d hd
      dsimp only at hde
      omega
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact le_refl _
      · have := ih₂ d hd
        simp only [List.headD_cons]
        omega

private theorem exists_mem_zip {α β : Type} : ∀ {E : List α} {D : List β},
    E.length = D.length → ∀ {e : α}, e ∈ E → ∃ d, (e, d) ∈ E.zip D
  | [], _, _, _, he => absurd he List.not_mem_nil
  | _ :: _, [], hl, _, _ => absurd hl (by simp)
  | x :: E, d :: D, hl, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨d, by simp⟩
    · obtain ⟨d', hd'⟩ := exists_mem_zip (by simpa using hl) he
      exact ⟨d', by simp [hd']⟩

/-- The endpoints of all positions with their segments. -/
private def ends (L : List ((ℕ × ℕ) × Entry)) : List (ℕ × Seg) :=
  L.flatMap fun p => [(p.1.1, p.2.1), (p.1.2, p.2.2.1)]

private theorem mem_ends {L : List ((ℕ × ℕ) × Entry)} {a : ℕ × Seg} :
    a ∈ ends L ↔ ∃ p ∈ L, a = (p.1.1, p.2.1) ∨ a = (p.1.2, p.2.2.1) := by
  simp [ends]

/-- The segment of `v`: that of the first listed endpoint `v`, or else the point `(M + v, M + v)`
with color `0`. That point can lie on a listed segment unless `M` is large, as in `pick_adj`. -/
private def pick (A : List (ℕ × Seg)) (M v : ℕ) : Seg :=
  match A.find? (fun a => a.1 == v) with
  | some a => a.2
  | none => (M + v, M + v, M + v, M + v, 0)

private theorem pick_spec (A : List (ℕ × Seg)) (M v : ℕ) :
    (∃ a ∈ A, a.1 = v ∧ pick A M v = a.2) ∨
      ((∀ a ∈ A, a.1 ≠ v) ∧ pick A M v = (M + v, M + v, M + v, M + v, 0)) := by
  unfold pick
  cases hf : A.find? (fun a => a.1 == v) with
  | none => exact Or.inr ⟨fun a ha => by simpa using List.find?_eq_none.mp hf a ha, rfl⟩
  | some a =>
    exact Or.inl ⟨a, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

/-- The sum of the coordinates of a segment. -/
private def segSum (r : Seg) : ℕ := r.1 + r.2.1 + r.2.2.1 + r.2.2.2.1

/-- The sum of the coordinates of an entry. -/
private def entrySum (c : Entry) : ℕ := segSum c.1 + segSum c.2.1

/-- The segments of the listed endpoints, and far points elsewhere, represent the graph. -/
private theorem pick_adj {E : Edges} {A : List (ℕ × Seg)} {M : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, endOk E a.1 a.2 b.1 b.2 = true)
    (hM : ∀ a ∈ A, segSum a.2 < M)
    (hfar : ∀ v, (∀ a ∈ A, a.1 ≠ v) → ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v)
    {u v : ℕ} (hne : u ≠ v) : (AdjP E u v ↔ MeetsP (pick A M u) (pick A M v)) ∧
      (AdjP E u v → (pick A M u).2.2.2.2 ≠ (pick A M v).2.2.2.2) := by
  have hnadj : ∀ x y, (∀ a ∈ A, a.1 ≠ y) → ¬AdjP E x y := by
    rintro x y hy (h | h)
    · exact (hfar y hy _ h).2 rfl
    · exact (hfar y hy _ h).1 rfl
  rcases pick_spec A M u with ⟨a, ha, hau, hpa⟩ | ⟨hnu, hpa⟩ <;>
    rcases pick_spec A M v with ⟨b, hb, hbv, hpb⟩ | ⟨hnv, hpb⟩ <;> rw [hpa, hpb]
  · have := (endOk_iff.mp (hA a ha b hb)).2 (by rw [hau, hbv]; exact hne)
    rw [hau, hbv] at this
    exact this
  · have := hM a ha
    simp only [segSum] at this
    refine ⟨⟨fun h => absurd h (hnadj u v hnv), fun hm => ?_⟩,
      fun h => absurd h (hnadj u v hnv)⟩
    obtain ⟨-, h, -, -⟩ := hm
    dsimp only at h
    omega
  · have := hM b hb
    simp only [segSum] at this
    refine ⟨⟨fun h => absurd h (fun h' => hnadj v u hnu (Or.symm h')), fun hm => ?_⟩,
      fun h => absurd h (fun h' => hnadj v u hnu (Or.symm h'))⟩
    obtain ⟨h, -, -, -⟩ := hm
    dsimp only at h
    omega
  · refine ⟨⟨fun h => absurd h (hnadj u v hnv), fun hm => ?_⟩,
      fun h => absurd h (hnadj u v hnv)⟩
    obtain ⟨h, h', -, -⟩ := hm
    dsimp only at h h'
    omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a representation and
a coloring. -/
private theorem check_sound {i : GraphColoringInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨n, E, K⟩ := i
  simp only [check, pairsOk, chainOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    at h
  obtain ⟨⟨⟨⟨⟨hK3, hKn⟩, hE⟩, hseg⟩, hlen, hpair⟩, -, hchain⟩ := h
  have hKn' : K ≤ n := by simpa using hKn
  have hchain' : (C.zip (C ++ [sentinel]).tail).all (fun p => decide (p.2.2.2 < p.1.2.2)) =
      true := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hchain
  set L := E.zip C with hL
  have hP : ∀ p ∈ L, ∀ q ∈ L, pairOk E p.1 p.2 q.1 q.2 = true :=
    fun p hp q hq => (hpair p hp).2 q hq
  have hnot : ∀ e ∈ E, ∃ p ∈ L, p.1 = e := fun e he => by
    obtain ⟨d, hd⟩ := exists_mem_zip hlen he
    exact ⟨_, hd, rfl⟩
  have hEdge : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he => by
    simpa [edgeOk, and_assoc] using hE e he
  set A := ends L with hAdef
  set M := (C.map entrySum).sum + 1 with hM
  have hA : ∀ a ∈ A, ∀ b ∈ A, endOk E a.1 a.2 b.1 b.2 = true := by
    intro a ha b hb
    obtain ⟨p, hp, rfl | rfl⟩ := mem_ends.mp ha <;> obtain ⟨q, hq, rfl | rfl⟩ := mem_ends.mp hb
    · exact (pairOk_iff.mp (hP p hp q hq)).1
    · exact (pairOk_iff.mp (hP p hp q hq)).2.1
    · exact (pairOk_iff.mp (hP p hp q hq)).2.2.1
    · exact (pairOk_iff.mp (hP p hp q hq)).2.2.2.1
  have hAok : ∀ a ∈ A, segOk K a.2 = true := by
    intro a ha
    obtain ⟨p, hp, rfl | rfl⟩ := mem_ends.mp ha
    · have := hseg _ (List.of_mem_zip hp).2
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.1
    · have := hseg _ (List.of_mem_zip hp).2
      simp only [entryOk, Bool.and_eq_true] at this
      exact this.2
  have hAM : ∀ a ∈ A, segSum a.2 < M := by
    intro a ha
    have hle : ∀ p ∈ L, entrySum p.2 < M := fun p hp =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem (List.of_mem_zip hp).2))
    obtain ⟨p, hp, rfl | rfl⟩ := mem_ends.mp ha
    · have := hle p hp
      simp only [entrySum] at this
      dsimp only
      omega
    · have := hle p hp
      simp only [entrySum] at this
      dsimp only
      omega
  have hfar : ∀ v, (∀ a ∈ A, a.1 ≠ v) → ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v := by
    intro v hv e he
    obtain ⟨p, hp, rfl⟩ := hnot e he
    exact ⟨hv _ (mem_ends.mpr ⟨p, hp, Or.inl rfl⟩), hv _ (mem_ends.mpr ⟨p, hp, Or.inr rfl⟩)⟩
  have hpickOk : ∀ v, segOk K (pick A M v) = true := by
    intro v
    rcases pick_spec A M v with ⟨a, ha, -, hpa⟩ | ⟨-, hpa⟩ <;> rw [hpa]
    · exact hAok a ha
    · rw [segOk_iff]
      exact ⟨⟨le_refl _, le_refl _⟩, Or.inl rfl, show 0 < K by omega⟩
  have hpickOk' := fun v => (segOk_iff K _).mp (hpickOk v)
  have hrep : ∀ u v : Fin n, u ≠ v →
      (AdjP E u v ↔ MeetsP (pick A M u) (pick A M v)) ∧
        (AdjP E u v → (pick A M u).2.2.2.2 ≠ (pick A M v).2.2.2.2) := fun u v huv =>
    pick_adj hA hAM hfar (fun h => huv (Fin.ext h))
  refine ⟨⟨⟨?_, fun e he => ⟨(hEdge e he).1, (hEdge e he).2.1, (hEdge e he).2.2,
    fun hm => ?_⟩⟩, ⟨show 3 ≤ K by omega, hKn'⟩, fun u => loS (pick A M u),
    fun u => hiS (pick A M u), fun u => ⟨(hpickOk' u).1, (hpickOk' u).2.1⟩, fun u v huv => ?_⟩, ?_⟩
  · -- No repeated edge.
    obtain ⟨hK, -⟩ := nodup_of_chain C hchain'
    have hmap : L.map (fun p => p.2.2.2) = C.map (fun c => c.2.2) := by
      conv_rhs => rw [← List.map_snd_zip hlen.symm.le]
      rw [List.map_map]
      rfl
    have hLK : (L.map fun p => p.2.2.2).Nodup := hmap ▸ hK
    have hinj := List.inj_on_of_nodup_map hLK
    change E.Nodup
    rw [← List.map_fst_zip hlen.le]
    exact List.Nodup.map_on (fun x hx y hy hxy =>
      hinj hx hy ((pairOk_iff.mp (hP x hx y hy)).2.2.2.2.2 hxy)) (List.Nodup.of_map _ hLK)
  · -- No edge in both orientations.
    obtain ⟨p, hp, hpe⟩ := hnot e he
    obtain ⟨q, hq, hqe⟩ := hnot _ hm
    have := (pairOk_iff.mp (hP p hp q hq)).2.2.2.2.1
    rw [hpe, hqe] at this
    exact this ⟨rfl, rfl⟩
  · rw [graph_adj_iff, inter_iff_meets (hpickOk' u).1 (hpickOk' v).1, ← (hrep u v huv).1]
    exact ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(pick A M v).2.2.2.2, (hpickOk' v).2.2⟩) ?_⟩
    intro u v huv heq
    rw [graph_adj_iff] at huv
    exact (hrep u v huv.1).2 huv.2 (congrArg Fin.val heq)

/-! ### Completeness -/

/-- The rank of `t` among the entries of `L`: the number of entries below `t`. -/
private def rk (L : List ℕ) (t : ℕ) : ℕ := L.countP fun x => decide (x < t)

private theorem rk_mono (L : List ℕ) {s t : ℕ} (h : s ≤ t) : rk L s ≤ rk L t :=
  List.countP_mono_left fun x _ hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    exact lt_of_lt_of_le hx h

private theorem rk_strict : ∀ {L : List ℕ} {s t : ℕ}, s ∈ L → s < t → rk L s < rk L t
  | [], _, _, hs, _ => absurd hs List.not_mem_nil
  | x :: L, s, t, hs, hst => by
    have hm := rk_mono L hst.le
    simp only [rk] at hm ⊢
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · simp [hst]
      omega
    · have := rk_strict hs hst
      simp only [rk] at this
      by_cases h₁ : x < s
      · have h₂ : x < t := lt_trans h₁ hst
        simp [h₁, h₂]
        omega
      · by_cases h₂ : x < t <;> simp [h₁, h₂] <;> omega

private theorem rk_le_iff {L : List ℕ} {s t : ℕ} (ht : t ∈ L) :
    rk L s ≤ rk L t ↔ s ≤ t :=
  ⟨fun h => by_contra fun hn => absurd h (not_le.mpr (rk_strict ht (not_le.mp hn))),
    rk_mono L⟩

private theorem rk_le_length (L : List ℕ) (t : ℕ) : rk L t ≤ L.length :=
  List.countP_le_length

/-- A vertex lies on an edge. -/
private def IsEnd (E : Edges) (v : ℕ) : Prop := ∃ e ∈ E, e.1 = v ∨ e.2 = v

/-- The `x`-coordinates of the segments of the edge endpoints. -/
private def xsOf (E : Edges) (lo hi : ℕ → ℕ × ℕ) : List ℕ :=
  E.flatMap fun e => [(lo e.1).1, (hi e.1).1, (lo e.2).1, (hi e.2).1]

/-- The `y`-coordinates of the segments of the edge endpoints. -/
private def ysOf (E : Edges) (lo hi : ℕ → ℕ × ℕ) : List ℕ :=
  E.flatMap fun e => [(lo e.1).2, (hi e.1).2, (lo e.2).2, (hi e.2).2]

private theorem length_flatMap_four {α : Type} (E : List α) (g₁ g₂ g₃ g₄ : α → ℕ) :
    (E.flatMap fun e => [g₁ e, g₂ e, g₃ e, g₄ e]).length = 4 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem mem_coords {E : Edges} {lo hi : ℕ → ℕ × ℕ} {v : ℕ} (hv : IsEnd E v) :
    (lo v).1 ∈ xsOf E lo hi ∧ (hi v).1 ∈ xsOf E lo hi ∧ (lo v).2 ∈ ysOf E lo hi ∧
      (hi v).2 ∈ ysOf E lo hi := by
  obtain ⟨e, he, rfl | rfl⟩ := hv
  · exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩,
      List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩,
      List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- The segment of `v` with every coordinate replaced by its rank, and the color of `v`. -/
private def segOf (E : Edges) (lo hi : ℕ → ℕ × ℕ) (col : ℕ → ℕ) (v : ℕ) : Seg :=
  (rk (xsOf E lo hi) (lo v).1, rk (ysOf E lo hi) (lo v).2, rk (xsOf E lo hi) (hi v).1,
    rk (ysOf E lo hi) (hi v).2, col v)

/-- The rank-compressed colored segments of an edge's endpoints. -/
private def compress (E : Edges) (lo hi : ℕ → ℕ × ℕ) (col : ℕ → ℕ) (e : ℕ × ℕ) : Seg × Seg :=
  (segOf E lo hi col e.1, segOf E lo hi col e.2)

/-- The certificate: the entry of each edge, tagged with the number of edges from it on. -/
private def certOf (f : ℕ × ℕ → Seg × Seg) : Edges → Certificate
  | [] => []
  | e :: E => ((f e).1, (f e).2, E.length + 1) :: certOf f E

private theorem length_certOf (f : ℕ × ℕ → Seg × Seg) (E : Edges) :
    (certOf f E).length = E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [certOf, ih]

private theorem mem_zip_certOf (f : ℕ × ℕ → Seg × Seg) : ∀ {E : Edges} {p},
    p ∈ E.zip (certOf f E) → p.2.1 = (f p.1).1 ∧ p.2.2.1 = (f p.1).2
  | [], _, hp => absurd hp (by simp)
  | e :: E, p, hp => by
    rw [certOf, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨rfl, rfl⟩
    · exact mem_zip_certOf f hp

private theorem mem_certOf (f : ℕ × ℕ → Seg × Seg) : ∀ {E : Edges} {c},
    c ∈ certOf f E → ∃ e ∈ E, c.1 = (f e).1 ∧ c.2.1 = (f e).2 ∧ c.2.2 ≤ E.length
  | [], _, hc => absurd hc List.not_mem_nil
  | e :: E, c, hc => by
    rw [certOf, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨e, List.mem_cons_self, rfl, rfl, by simp⟩
    · obtain ⟨d, hd, h₁, h₂, h₃⟩ := mem_certOf f hc
      exact ⟨d, List.mem_cons_of_mem _ hd, h₁, h₂, by simp only [List.length_cons]; omega⟩

private theorem chain_certOf (f : ℕ × ℕ → Seg × Seg) : ∀ E : Edges,
    ((certOf f E).zip (certOf f E ++ [sentinel]).tail).all
      (fun p => decide (p.2.2.2 < p.1.2.2)) = true
  | [] => rfl
  | e :: E => by
    have hz : (certOf f (e :: E)).zip (certOf f (e :: E) ++ [sentinel]).tail =
        (((f e).1, (f e).2, E.length + 1), (certOf f E ++ [sentinel]).headD sentinel) ::
          (certOf f E).zip (certOf f E ++ [sentinel]).tail := by
      rw [certOf]
      cases certOf f E <;> rfl
    have hhd : ((certOf f E ++ [sentinel]).headD sentinel).2.2 = E.length := by
      cases E <;> rfl
    rw [hz, List.all_cons, chain_certOf f E, Bool.and_true, decide_eq_true_eq]
    dsimp only
    omega

private theorem zip_inj {α β : Type} : ∀ {E : List α} {D : List β}, E.Nodup →
    ∀ {p q : α × β}, p ∈ E.zip D → q ∈ E.zip D → p.1 = q.1 → p = q
  | [], _, _, _, _, hp, _, _ => absurd hp (by simp)
  | _ :: _, [], _, _, _, hp, _, _ => absurd hp (by simp)
  | e :: E, d :: D, hn, p, q, hp, hq, h => by
    rw [List.zip_cons_cons, List.mem_cons] at hp hq
    have hn' := List.nodup_cons.mp hn
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · have h' : e = q.1 := h
      exact absurd (h' ▸ (List.of_mem_zip hq).1) hn'.1
    · have h' : e = p.1 := h.symm
      exact absurd (h' ▸ (List.of_mem_zip hp).1) hn'.1
    · exact zip_inj hn'.2 hp hq h

private theorem endOk_segOf {E : Edges} {lo hi : ℕ → ℕ × ℕ} {col : ℕ → ℕ}
    (hadj : ∀ v w, IsEnd E v → IsEnd E w → v ≠ w → (AdjP E v w ↔
      (lo v).1 ≤ (hi w).1 ∧ (lo w).1 ≤ (hi v).1 ∧ (lo v).2 ≤ (hi w).2 ∧ (lo w).2 ≤ (hi v).2))
    (hprop : ∀ v w, v ≠ w → AdjP E v w → col v ≠ col w)
    {v w : ℕ} (hv : IsEnd E v) (hw : IsEnd E w) :
    endOk E v (segOf E lo hi col v) w (segOf E lo hi col w) = true := by
  rw [endOk_iff]
  refine ⟨fun h => by rw [h], fun hne => ⟨?_, hprop v w hne⟩⟩
  obtain ⟨-, hvx, -, hvy⟩ := mem_coords (lo := lo) (hi := hi) hv
  obtain ⟨-, hwx, -, hwy⟩ := mem_coords (lo := lo) (hi := hi) hw
  rw [hadj v w hv hw hne]
  simp only [MeetsP, segOf]
  rw [rk_le_iff hwx, rk_le_iff hvx, rk_le_iff hwy, rk_le_iff hvy]

/-- **Completeness.** A well-formed instance whose edge endpoints carry a representation and a
proper coloring passes the certificate of the rank-compressed representation. -/
private theorem check_complete {n K : ℕ} {E : Edges}
    (hw : GraphColoring.WellFormed ((n, E, K) : GraphColoringInstance))
    (hK : 3 ≤ K ∧ K ≤ n) (lo hi : ℕ → ℕ × ℕ) (col : ℕ → ℕ) (hle : ∀ v, lo v ≤ hi v)
    (hax : ∀ v, (lo v).1 = (hi v).1 ∨ (lo v).2 = (hi v).2)
    (hcol : ∀ v, IsEnd E v → col v < K)
    (hadj : ∀ v w, IsEnd E v → IsEnd E w → v ≠ w → (AdjP E v w ↔
      (lo v).1 ≤ (hi w).1 ∧ (lo w).1 ≤ (hi v).1 ∧ (lo v).2 ≤ (hi w).2 ∧ (lo w).2 ≤ (hi v).2))
    (hprop : ∀ v w, v ≠ w → AdjP E v w → col v ≠ col w) :
    check (n, E, K) (certOf (compress E lo hi col) E) = true := by
  simp only [check, pairsOk, chainOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨by omega, by simp only [Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_lt]; omega⟩, fun e he => ?_⟩, fun c hc => ?_⟩,
    (length_certOf _ E).symm, fun p hp => ⟨(length_certOf _ E).symm, fun q hq => ?_⟩⟩,
    by simp, by simpa only [List.all_eq_true, decide_eq_true_eq] using chain_certOf _ E⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    simp [edgeOk, h₁, h₂, h₃]
  · obtain ⟨e, he, h₁, h₂, -⟩ := mem_certOf _ hc
    have hr : ∀ v, IsEnd E v → segOk K (segOf E lo hi col v) = true := fun v hv => by
      have := Prod.le_def.mp (hle v)
      rw [segOk_iff]
      refine ⟨⟨rk_mono _ this.1, rk_mono _ this.2⟩, ?_, hcol v hv⟩
      rcases hax v with h | h
      · exact Or.inl (congrArg (rk (xsOf E lo hi)) h)
      · exact Or.inr (congrArg (rk (ysOf E lo hi)) h)
    simp only [entryOk, h₁, h₂, compress, hr e.1 ⟨e, he, Or.inl rfl⟩,
      hr e.2 ⟨e, he, Or.inr rfl⟩, Bool.and_self]
  · obtain ⟨hp₁, hp₂⟩ := mem_zip_certOf _ hp
    obtain ⟨hq₁, hq₂⟩ := mem_zip_certOf _ hq
    have hpE := (List.of_mem_zip hp).1
    have hqE := (List.of_mem_zip hq).1
    have hp₁' : IsEnd E p.1.1 := ⟨p.1, hpE, Or.inl rfl⟩
    have hp₂' : IsEnd E p.1.2 := ⟨p.1, hpE, Or.inr rfl⟩
    have hq₁' : IsEnd E q.1.1 := ⟨q.1, hqE, Or.inl rfl⟩
    have hq₂' : IsEnd E q.1.2 := ⟨q.1, hqE, Or.inr rfl⟩
    rw [pairOk_iff, hp₁, hp₂, hq₁, hq₂]
    refine ⟨endOk_segOf hadj hprop hp₁' hq₁', endOk_segOf hadj hprop hp₁' hq₂',
      endOk_segOf hadj hprop hp₂' hq₁', endOk_segOf hadj hprop hp₂' hq₂', fun h₁₂ => ?_,
      fun h => by rw [zip_inj hw.1 hp hq h]⟩
    have hrev := (hw.2 _ hqE).2.2.2
    have : (q.1.2, q.1.1) = p.1 := Prod.ext h₁₂.1.symm h₁₂.2.symm
    rw [this] at hrev
    exact hrev hpE

/-! ### The certificate is short -/

private theorem size_le_of_le {n N : ℕ} (h : n ≤ N) : n.size ≤ N := by
  have hN : N < 2 ^ N := by
    clear h
    induction N with
    | zero => decide
    | succ N ih => rw [pow_succ]; omega
  exact (Nat.size_le_size h).trans (Nat.size_le.mpr hN)

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem size_bound_le {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some ((n, E, K) : GraphColoringInstance)) : K.size ≤ x.length + 1 := by
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ep, Kp, rfl, -, hKp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  have hK : decodeNat Kp = K := Option.some.inj hKp
  have := size_decodeNat_le Kp
  rw [hK] at this
  simp only [List.length_append, length_delimit]
  omega

private theorem length_encode_seg (r : Seg) (N S : ℕ)
    (h : r.1 ≤ N ∧ r.2.1 ≤ N ∧ r.2.2.1 ≤ N ∧ r.2.2.2.1 ≤ N) (hS : r.2.2.2.2.size ≤ S) :
    (bitEncode r).length ≤ 8 * N + S + 4 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
    (delimit (bitEncode r.2.2.1) ++ (delimit (bitEncode r.2.2.2.1) ++
      bitEncode r.2.2.2.2)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := size_le_of_le h₁
  have := size_le_of_le h₂
  have := size_le_of_le h₃
  have := size_le_of_le h₄
  omega

private theorem length_encode_cert (C : Certificate) (N S : ℕ)
    (h : ∀ c ∈ C, (c.1.1 ≤ N ∧ c.1.2.1 ≤ N ∧ c.1.2.2.1 ≤ N ∧ c.1.2.2.2.1 ≤ N) ∧
      c.1.2.2.2.2.size ≤ S ∧
      (c.2.1.1 ≤ N ∧ c.2.1.2.1 ≤ N ∧ c.2.1.2.2.1 ≤ N ∧ c.2.1.2.2.2.1 ≤ N) ∧
      c.2.1.2.2.2.2.size ≤ S ∧ c.2.2 ≤ N) :
    (bitEncode C).length ≤ C.length * (70 * N + 8 * S + 40) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons c C ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h c (by simp)
    have hC := ih fun d hd => h d (by simp [hd])
    change (delimit (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
      bitEncode c.2.2)) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    have := length_encode_seg c.1 N S h₁ h₂
    have := length_encode_seg c.2.1 N S h₃ h₄
    have := size_le_of_le h₅
    omega

/-- **The certificate is short.** The certificate of a rank-compressed representation with colors
below `K` is at most `400 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certOf_le {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some ((n, E, K) : GraphColoringInstance)) (lo hi : ℕ → ℕ × ℕ)
    (col : ℕ → ℕ) (hcol : ∀ v, IsEnd E v → col v < K) :
    (bitEncode (certOf (compress E lo hi col) E)).length ≤ 400 * (x.length + 1) ^ 2 := by
  have hm := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hS := size_bound_le hx
  have hX : (xsOf E lo hi).length = 4 * E.length := length_flatMap_four _ _ _ _ _
  have hY : (ysOf E lo hi).length = 4 * E.length := length_flatMap_four _ _ _ _ _
  have hr : ∀ v, (segOf E lo hi col v).1 ≤ 4 * E.length ∧
      (segOf E lo hi col v).2.1 ≤ 4 * E.length ∧
      (segOf E lo hi col v).2.2.1 ≤ 4 * E.length ∧
      (segOf E lo hi col v).2.2.2.1 ≤ 4 * E.length :=
    fun v => by
      simp only [segOf]
      have := rk_le_length (xsOf E lo hi) (lo v).1
      have := rk_le_length (ysOf E lo hi) (lo v).2
      have := rk_le_length (xsOf E lo hi) (hi v).1
      have := rk_le_length (ysOf E lo hi) (hi v).2
      omega
  have hc : ∀ v, IsEnd E v → (segOf E lo hi col v).2.2.2.2.size ≤ x.length + 1 :=
    fun v hv => (Nat.size_le_size (hcol v hv).le).trans hS
  have hb := length_encode_cert (certOf (compress E lo hi col) E) (4 * E.length)
    (x.length + 1) fun c hc' => by
    obtain ⟨e, he, h₁, h₂, h₃⟩ := mem_certOf _ hc'
    rw [h₁, h₂]
    exact ⟨hr e.1, hc e.1 ⟨e, he, Or.inl rfl⟩, hr e.2, hc e.2 ⟨e, he, Or.inr rfl⟩, by omega⟩
  rw [length_certOf] at hb
  set m := E.length
  set X := x.length
  have h₁ : m * (70 * (4 * m) + 8 * (X + 1) + 40) ≤ X * (288 * X + 48) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-! ### The check on raw bit strings -/

/-- The first coordinate of a raw segment. -/
private def c₁ (r : List Bool) : ℕ := decodeNat (firstFrame r)

/-- The second coordinate of a raw segment. -/
private def c₂ (r : List Bool) : ℕ := decodeNat (firstFrame (afterFrame r))

/-- The third coordinate of a raw segment. -/
private def c₃ (r : List Bool) : ℕ := decodeNat (firstFrame (afterFrame (afterFrame r)))

/-- The fourth coordinate of a raw segment. -/
private def c₄ (r : List Bool) : ℕ :=
  decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r))))

/-- The color of a raw segment. -/
private def c₅ (r : List Bool) : ℕ :=
  decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r))))

/-- Equality of colored segments `r` and `s`, read on their raw encodings. -/
private def segEqRaw (r s : List Bool) : Bool :=
  decide (c₁ r = c₁ s) && decide (c₂ r = c₂ s) && decide (c₃ r = c₃ s) &&
    decide (c₄ r = c₄ s) && decide (c₅ r = c₅ s)

/-- The segments `r` and `s` meet, read on their raw encodings. -/
private def meetsRaw (r s : List Bool) : Bool :=
  !decide (c₃ s < c₁ r) && !decide (c₃ r < c₁ s) && !decide (c₄ s < c₂ r) &&
    !decide (c₄ r < c₂ s)

/-- An edge `f` joining the pair `k`, read on `delimit v ++ w` and the raw edge. -/
private def adjMatchRaw (k f : List Bool) : Bool :=
  (decide (decodeNat (firstFrame f) = decodeNat (firstFrame k)) &&
      decide (decodeNat (afterFrame f) = decodeNat (afterFrame k))) ||
    (decide (decodeNat (firstFrame f) = decodeNat (afterFrame k)) &&
      decide (decodeNat (afterFrame f) = decodeNat (firstFrame k)))

/-- The check on the raw segment `r` of the raw vertex `v` and the raw segment `s` of the raw
vertex `w`. -/
private def endOkRaw (E v r w s : List Bool) : Bool :=
  if decide (decodeNat v = decodeNat w) then segEqRaw r s
  else (anyF adjMatchRaw (delimit v ++ w) E == meetsRaw r s) &&
    (!anyF adjMatchRaw (delimit v ++ w) E || !decide (c₅ r = c₅ s))

/-- The check on two positions, read on the raw edge list, edges and entries. -/
private def pairOkRaw (E e c e' c' : List Bool) : Bool :=
  endOkRaw E (firstFrame e) (firstFrame c) (firstFrame e') (firstFrame c') &&
    endOkRaw E (firstFrame e) (firstFrame c) (afterFrame e') (firstFrame (afterFrame c')) &&
    endOkRaw E (afterFrame e) (firstFrame (afterFrame c)) (firstFrame e') (firstFrame c') &&
    endOkRaw E (afterFrame e) (firstFrame (afterFrame c)) (afterFrame e')
      (firstFrame (afterFrame c')) &&
    !(decide (decodeNat (firstFrame e) = decodeNat (afterFrame e')) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame e'))) &&
    (!(decide (decodeNat (firstFrame e) = decodeNat (firstFrame e')) &&
        decide (decodeNat (afterFrame e) = decodeNat (afterFrame e'))) ||
      decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (afterFrame (afterFrame c'))))

/-- The inner loop step, read on `delimit (delimit E ++ C) ++ (delimit e ++ c)`. -/
private def innerRaw (k e' c' : List Bool) : Bool :=
  pairOkRaw (firstFrame (firstFrame k)) (firstFrame (afterFrame k))
    (afterFrame (afterFrame k)) e' c'

/-- The outer loop step, read on `delimit E ++ C`. -/
private def outerRaw (k e c : List Bool) : Bool :=
  all2 innerRaw (delimit k ++ (delimit e ++ c)) (firstFrame k) (afterFrame k)

/-- The check on every two positions, read on the raw edge list and certificate. -/
private def pairsRaw (E C : List Bool) : Bool := all2 outerRaw (delimit E ++ C) E C

/-- An edge joining two distinct vertices below `n`, read on `n`. -/
private def edgeOkRaw (k e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat k) &&
    decide (decodeNat (afterFrame e) < decodeNat k) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- A proper raw colored segment, read on `K`. -/
private def segOkRaw (k r : List Bool) : Bool :=
  !decide (c₃ r < c₁ r) && !decide (c₄ r < c₂ r) &&
    (decide (c₁ r = c₃ r) || decide (c₂ r = c₄ r)) && decide (c₅ r < decodeNat k)

/-- Proper segments of a raw entry, read on `K`. -/
private def entryOkRaw (k c : List Bool) : Bool :=
  segOkRaw k (firstFrame c) && segOkRaw k (firstFrame (afterFrame c))

/-- The tag of the raw entry `y` is below that of `x`. -/
private def chainRaw (_k x y : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame y)) < decodeNat (afterFrame (afterFrame x)))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (bitEncode (2 : ℕ)) < decodeNat (afterFrame (afterFrame x))) &&
    !decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x))) &&
    allF edgeOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    allF entryOkRaw (afterFrame (afterFrame x)) w &&
    pairsRaw (firstFrame (afterFrame x)) w &&
    all2 chainRaw [] w (afterFrame (w ++ delimit (bitEncode sentinel)))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphColoringInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem nat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem seg_fields {s : List Bool} {t : Seg} (h : bitDecode s = some t) :
    c₁ s = t.1 ∧ c₂ s = t.2.1 ∧ c₃ s = t.2.2.1 ∧ c₄ s = t.2.2.2.1 ∧ c₅ s = t.2.2.2.2 := by
  obtain ⟨a, b, c, d, k⟩ := t
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₄
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h₆
  exact ⟨nat_of_decode h₁, nat_of_decode h₃, nat_of_decode h₅, nat_of_decode h₇,
    nat_of_decode h₈⟩

private theorem entry_fields {c : List Bool} {γ : Entry} (h : bitDecode c = some γ) :
    bitDecode (α := Seg) (firstFrame c) = some γ.1 ∧
      bitDecode (α := Seg) (firstFrame (afterFrame c)) = some γ.2.1 ∧
      decodeNat (afterFrame (afterFrame c)) = γ.2.2 := by
  obtain ⟨s, t, k⟩ := γ
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨h₁, h₃, nat_of_decode h₄⟩

private theorem edge_fields {e : List Bool} {ε : ℕ × ℕ} (h : bitDecode e = some ε) :
    decodeNat (firstFrame e) = ε.1 ∧ decodeNat (afterFrame e) = ε.2 := by
  obtain ⟨u, w⟩ := ε
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨nat_of_decode h₁, nat_of_decode h₂⟩

private theorem segEqRaw_eq {s t : List Bool} {σ τ : Seg} (hs : bitDecode s = some σ)
    (ht : bitDecode t = some τ) : segEqRaw s t = segEq σ τ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := seg_fields hs
  obtain ⟨h₆, h₇, h₈, h₉, h₁₀⟩ := seg_fields ht
  simp only [segEqRaw, segEq, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

private theorem meetsRaw_eq {s t : List Bool} {σ τ : Seg} (hs : bitDecode s = some σ)
    (ht : bitDecode t = some τ) : meetsRaw s t = meets σ τ := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := seg_fields hs
  obtain ⟨h₆, h₇, h₈, h₉, -⟩ := seg_fields ht
  simp only [meetsRaw, meets, h₁, h₂, h₃, h₄, h₆, h₇, h₈, h₉]

private theorem endOkRaw_eq {Er v r w s : List Bool} {E : Edges} {ν ω : ℕ} {ρ σ : Seg}
    (hE : bitDecode Er = some E) (hv : decodeNat v = ν) (hr : bitDecode r = some ρ)
    (hw : decodeNat w = ω) (hs : bitDecode s = some σ) :
    endOkRaw Er v r w s = endOk E ν ρ ω σ := by
  have hi : anyF adjMatchRaw (delimit v ++ w) Er = isAdj E ν ω := by
    rw [anyF_decode (Q := fun f => (decide (f.1 = ν) && decide (f.2 = ω)) ||
      (decide (f.1 = ω) && decide (f.2 = ν))) hE]
    · rfl
    · intro f φ hf
      obtain ⟨hf₁, hf₂⟩ := edge_fields hf
      simp only [adjMatchRaw, firstFrame_delimit, afterFrame_delimit, hf₁, hf₂, hv, hw]
  have h₅ := (seg_fields hr).2.2.2.2
  have h₅' := (seg_fields hs).2.2.2.2
  simp only [endOkRaw, endOk, hv, hw, hi, segEqRaw_eq hr hs, meetsRaw_eq hr hs, h₅, h₅']

private theorem pairOkRaw_eq {Er e c e' c' : List Bool} {E : Edges} {ε ε' : ℕ × ℕ}
    {γ γ' : Entry} (hE : bitDecode Er = some E) (he : bitDecode e = some ε)
    (hc : bitDecode c = some γ) (he' : bitDecode e' = some ε')
    (hc' : bitDecode c' = some γ') : pairOkRaw Er e c e' c' = pairOk E ε γ ε' γ' := by
  obtain ⟨he₁, he₂⟩ := edge_fields he
  obtain ⟨he₁', he₂'⟩ := edge_fields he'
  obtain ⟨hh, hv, hk⟩ := entry_fields hc
  obtain ⟨hh', hv', hk'⟩ := entry_fields hc'
  simp only [pairOkRaw, pairOk, he₁, he₂, he₁', he₂', hk, hk',
    endOkRaw_eq hE he₁ hh he₁' hh', endOkRaw_eq hE he₁ hh he₂' hv',
    endOkRaw_eq hE he₂ hv he₁' hh', endOkRaw_eq hE he₂ hv he₂' hv']

private theorem outerRaw_eq {Er Cr e c : List Bool} {E : Edges} {C : Certificate}
    {ε : ℕ × ℕ} {γ : Entry} (hE : bitDecode Er = some E) (hC : bitDecode Cr = some C)
    (he : bitDecode e = some ε) (hc : bitDecode c = some γ) :
    outerRaw (delimit Er ++ Cr) e c =
      (decide (E.length = C.length) && (E.zip C).all fun q => pairOk E ε γ q.1 q.2) := by
  simp only [outerRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode hE hC fun e' c' ε' γ' he' hc' => by
    simp only [innerRaw, firstFrame_delimit, afterFrame_delimit]
    exact pairOkRaw_eq hE he hc he' hc'

private theorem pairsRaw_eq {Er Cr : List Bool} {E : Edges} {C : Certificate}
    (hE : bitDecode Er = some E) (hC : bitDecode Cr = some C) :
    pairsRaw Er Cr = pairsOk E C := by
  rw [pairsRaw, all2_decode hE hC fun e c ε γ he hc => outerRaw_eq hE hC he hc]
  rfl

private theorem decode_after_append {x p : List Bool} {C : Certificate} {d : Entry}
    (hx : bitDecode x = some C) (hp : bitDecode p = some d) :
    bitDecode (α := Certificate) (afterFrame (x ++ delimit p)) = some (C ++ [d]).tail := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some C at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  subst ex
  cases bs with
  | nil =>
    have hC : C = [] := by simpa using hm.symm
    subst hC
    rw [List.map_nil, List.flatten_nil, List.nil_append, ← List.append_nil (delimit p),
      afterFrame_delimit]
    rfl
  | cons b bs =>
    obtain ⟨c, hc, C', hC', rfl⟩ : ∃ c, bitDecode (α := Entry) b = some c ∧
        ∃ C', bs.mapM (bitDecode (α := Entry)) = some C' ∧ C = c :: C' := by
      cases h₁ : bitDecode (α := Entry) b <;>
        cases h₂ : bs.mapM (bitDecode (α := Entry)) <;> simp_all
    have he : ((b :: bs).map delimit).flatten ++ delimit p =
        delimit b ++ ((bs ++ [p]).map delimit).flatten := by simp
    rw [he, afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    simp [hC', hp]

private theorem checkRaw_eq {x w : List Bool} {i : GraphColoringInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  have hs : bitDecode (α := Entry) (bitEncode sentinel) = some sentinel := bitDecode_bitEncode _
  have h2 : decodeNat (bitEncode (2 : ℕ)) = 2 := nat_of_decode (bitDecode_bitEncode _)
  simp only [checkRaw, check, h2, nat_of_decode hn, nat_of_decode hK]
  rw [allF_decode (Q := edgeOk n) hE fun e ε he => by
      obtain ⟨h₁, h₂⟩ := edge_fields he
      simp only [edgeOkRaw, h₁, h₂, edgeOk, nat_of_decode hn],
    allF_decode (Q := entryOk K) hw fun c γ hc => by
      obtain ⟨hh, hv, -⟩ := entry_fields hc
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := seg_fields hh
      obtain ⟨h₆, h₇, h₈, h₉, h₁₀⟩ := seg_fields hv
      simp only [entryOkRaw, entryOk, segOkRaw, segOk, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
        h₁₀, nat_of_decode hK],
    pairsRaw_eq hE hw,
    all2_decode (Q := fun γ δ => decide (δ.2.2 < γ.2.2)) hw (decode_after_append hw hs)
      fun c c' γ γ' hc hc' => by
        simp only [chainRaw, (entry_fields hc).2.2, (entry_fields hc').2.2]]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : GraphColoringInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    verify (x, w) = check i C := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GraphColoringInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyC₁ {P : List Bool → List Bool} (hP : IsPolyTime P) :
    IsPolyTime fun s => firstFrame (P s) :=
  hP.comp polyFirstFrame

private theorem polyC₂ {P : List Bool → List Bool} (hP : IsPolyTime P) :
    IsPolyTime fun s => firstFrame (afterFrame (P s)) :=
  (hP.comp polyAfterFrame).comp polyFirstFrame

private theorem polyC₃ {P : List Bool → List Bool} (hP : IsPolyTime P) :
    IsPolyTime fun s => firstFrame (afterFrame (afterFrame (P s))) :=
  ((hP.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyC₄ {P : List Bool → List Bool} (hP : IsPolyTime P) :
    IsPolyTime fun s => firstFrame (afterFrame (afterFrame (afterFrame (P s)))) :=
  (((hP.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyC₅ {P : List Bool → List Bool} (hP : IsPolyTime P) :
    IsPolyTime fun s => afterFrame (afterFrame (afterFrame (afterFrame (P s)))) :=
  (((hP.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem polySegEq {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => segEqRaw (P s) (Q s) :=
  combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (polyC₁ hP) (polyC₁ hQ)) (polyNatEq (polyC₂ hP) (polyC₂ hQ)))
    (polyNatEq (polyC₃ hP) (polyC₃ hQ))) (polyNatEq (polyC₄ hP) (polyC₄ hQ)))
    (polyNatEq (polyC₅ hP) (polyC₅ hQ))

private theorem polyMeets {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => meetsRaw (P s) (Q s) :=
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt (polyC₃ hQ) (polyC₁ hP)))
    (polyNotB (polyNatLt (polyC₃ hP) (polyC₁ hQ))))
    (polyNotB (polyNatLt (polyC₄ hQ) (polyC₂ hP))))
    (polyNotB (polyNatLt (polyC₄ hP) (polyC₂ hQ)))

private theorem polySegOk {K P : List Bool → List Bool} (hK : IsPolyTime K)
    (hP : IsPolyTime P) : IsPolyTime fun s => segOkRaw (K s) (P s) :=
  combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatLt (polyC₃ hP) (polyC₁ hP)))
    (polyNotB (polyNatLt (polyC₄ hP) (polyC₂ hP))))
    (combine Bool.or (polyNatEq (polyC₁ hP) (polyC₃ hP)) (polyNatEq (polyC₂ hP) (polyC₄ hP))))
    (polyNatLt (polyC₅ hP) hK)

private theorem polyEndOk {E v r w s : List Bool → List Bool} (hE : IsPolyTime E)
    (hv : IsPolyTime v) (hr : IsPolyTime r) (hw : IsPolyTime w) (hs : IsPolyTime s) :
    IsPolyTime fun t => endOkRaw (E t) (v t) (r t) (w t) (s t) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMatch : IsPolyTime fun s => adjMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hAny := polyAnyF hMatch (polyPack hv hw) hE
  exact polyIteB (polyNatEq hv hw) (polySegEq hr hs)
    (combine Bool.and (combine (· == ·) hAny (polyMeets hr hs))
      (combine Bool.or (polyNotB hAny) (polyNotB (polyNatEq (polyC₅ hr) (polyC₅ hs)))))

private theorem polyPairOk {E e c e' c' : List Bool → List Bool} (hE : IsPolyTime E)
    (he : IsPolyTime e) (hc : IsPolyTime c) (he' : IsPolyTime e') (hc' : IsPolyTime c') :
    IsPolyTime fun s => pairOkRaw (E s) (e s) (c s) (e' s) (c' s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyEndOk hE (he.comp hF) (hc.comp hF) (he'.comp hF) (hc'.comp hF))
    (polyEndOk hE (he.comp hF) (hc.comp hF) (he'.comp hA) ((hc'.comp hA).comp hF)))
    (polyEndOk hE (he.comp hA) ((hc.comp hA).comp hF) (he'.comp hF) (hc'.comp hF)))
    (polyEndOk hE (he.comp hA) ((hc.comp hA).comp hF) (he'.comp hA) ((hc'.comp hA).comp hF)))
    (polyNotB (combine Bool.and (polyNatEq (he.comp hF) (he'.comp hA))
      (polyNatEq (he.comp hA) (he'.comp hF)))))
    (combine Bool.or (polyNotB (combine Bool.and (polyNatEq (he.comp hF) (he'.comp hF))
      (polyNatEq (he.comp hA) (he'.comp hA))))
      (polyNatEq ((hc.comp hA).comp hA) ((hc'.comp hA).comp hA)))

private theorem polyPairs {X Y : List Bool → List Bool} (hX : IsPolyTime X)
    (hY : IsPolyTime Y) : IsPolyTime fun s => pairsRaw (X s) (Y s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hInner : IsPolyTime fun s => innerRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyPairOk ((hF.comp hF).comp hF) ((hF.comp hA).comp hF) ((hF.comp hA).comp hA)
      (hA.comp hF) (hA.comp hA)
  have hOuter : IsPolyTime fun s => outerRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hInner (polyPack hF (polyPack (hA.comp hF) (hA.comp hA))) (hF.comp hF)
      (hF.comp hA)
  exact polyAll2 hOuter (polyPack hX hY) hX hY

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt (hA.comp hA) hF)) (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hEntry : IsPolyTime fun s => entryOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polySegOk hF (hA.comp hF)) (polySegOk hF ((hA.comp hA).comp hF))
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (((hA.comp hA).comp hA).comp hA) (((hA.comp hF).comp hA).comp hA)
  have hK : IsPolyTime fun s => afterFrame (afterFrame (X s)) := (hX.comp hA).comp hA
  have hEs : IsPolyTime fun s => firstFrame (afterFrame (X s)) := (hX.comp hA).comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and
      (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        (bitEncode (2 : ℕ))) hK)
      (polyNotB (polyNatLt (hX.comp hF) hK)))
    (polyAllF hEdge (hX.comp hF) hEs))
    (polyAllF hEntry hK hW))
    (polyPairs hEs hW))
    (polyAll2 hChain (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hW
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hW
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
          (delimit (bitEncode sentinel)))).comp hA))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hseg : PolyDecodable Seg :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hinst : PolyDecodable GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod hseg (polyDecodable_prod hseg polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

end Helpers

/-- **GRAPH K-COLORABILITY ON B₀-VPG GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem graphColoringBZeroVPG_mem_NP :
    graphColoringBZeroVPGDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 400 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none =>
    simp [graphColoringBZeroVPGDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [graphColoringBZeroVPGDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hK, lo, hi, h₁, h₂⟩, ⟨Col⟩⟩
      let loN : ℕ → ℕ × ℕ := fun v => if hv : v < n then lo ⟨v, hv⟩ else 0
      let hiN : ℕ → ℕ × ℕ := fun v => if hv : v < n then hi ⟨v, hv⟩ else 0
      let colN : ℕ → ℕ := fun v => if hv : v < n then (Col ⟨v, hv⟩).val else 0
      have hlt : ∀ v, IsEnd E v → v < n := by
        rintro v ⟨e, he, rfl | rfl⟩
        exacts [(hw.2 e he).1, (hw.2 e he).2.1]
      have hloN : ∀ v (hv : v < n), loN v = lo ⟨v, hv⟩ := fun v hv => by simp [loN, hv]
      have hhiN : ∀ v (hv : v < n), hiN v = hi ⟨v, hv⟩ := fun v hv => by simp [hiN, hv]
      have hcolN : ∀ v (hv : v < n), colN v = (Col ⟨v, hv⟩).val := fun v hv => by
        simp [colN, hv]
      have hcol : ∀ v, IsEnd E v → colN v < K := fun v hv => by
        rw [hcolN v (hlt v hv)]
        exact (Col _).isLt
      refine ⟨bitEncode (certOf (compress E loN hiN colN) E), ?_, ?_⟩
      · simpa using length_certOf_le hx loN hiN colN hcol
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        refine check_complete hw hK loN hiN colN (fun v => ?_) (fun v => ?_) hcol
          (fun v w hv hw' hne => ?_) (fun v w hne hvw => ?_)
        · by_cases hv : v < n
          · rw [hloN v hv, hhiN v hv]
            exact (h₁ _).1
          · simp [loN, hiN, hv]
        · by_cases hv : v < n
          · rw [hloN v hv, hhiN v hv]
            exact (h₁ _).2
          · simp [loN, hiN, hv]
        · have hv' := hlt v hv
          have hw'' := hlt w hw'
          have hne' : (⟨v, hv'⟩ : Fin n) ≠ ⟨w, hw''⟩ := fun h => hne (congrArg Fin.val h)
          have := h₂ _ _ hne'
          rw [graph_adj_iff, intersection_iff] at this
          rw [hloN v hv', hhiN v hv', hloN w hw'', hhiN w hw'']
          have hv₁ := (h₁ ⟨v, hv'⟩).1
          have hw₁ := (h₁ ⟨w, hw''⟩).1
          simp only [hv₁, hw₁, true_and, Prod.le_def] at this
          constructor
          · intro h
            obtain ⟨⟨a, b⟩, c, d⟩ := this.mp ⟨hne', h⟩
            exact ⟨a, c, b, d⟩
          · rintro ⟨a, c, b, d⟩
            exact (this.mpr ⟨⟨a, b⟩, c, d⟩).2
        · have hv' : v < n := hlt v (by
            rcases hvw with h | h
            · exact ⟨_, h, Or.inl rfl⟩
            · exact ⟨_, h, Or.inr rfl⟩)
          have hw'' : w < n := hlt w (by
            rcases hvw with h | h
            · exact ⟨_, h, Or.inr rfl⟩
            · exact ⟨_, h, Or.inl rfl⟩)
          have hne' : (⟨v, hv'⟩ : Fin n) ≠ ⟨w, hw''⟩ := fun h => hne (congrArg Fin.val h)
          have hadj : (Graph ((n, E, K) : GraphColoringInstance)).Adj ⟨v, hv'⟩ ⟨w, hw''⟩ :=
            (graph_adj_iff _ _).mpr ⟨hne', hvw⟩
          rw [hcolN v hv', hcolN w hw'']
          exact fun h => Col.valid hadj (Fin.ext h)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some C =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBZeroVPG
