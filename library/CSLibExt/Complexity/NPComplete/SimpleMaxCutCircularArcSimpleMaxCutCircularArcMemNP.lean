/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SIMPLE MAX CUT for circular-arc graphs belongs to NP

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6 (1985),
434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (SIMPLE MAX CUT
for circular-arc graphs, open there) (not read; unverified);
C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's table for
the 21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1 (entry N [1]) (not read; unverified).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# SIMPLE MAX CUT for circular-arc graphs belongs to NP

This module proves `simpleMaxCutCircularArc_mem_NP`.

A certificate for an instance `(n, E, K)` has four parts. For the edge at each position of `E`
it lists, for each of the two endpoints, an arc `(a, b)` of the circle and a side (zero or not),
together with a tag. It lists the tags of at least `K` crossing positions, whose endpoints lie
on different sides, in strictly decreasing order with their number. Finally it either lists all
vertices `0, …, n - 1` in increasing order, each of them an endpoint of an edge, or all arcs are
intervals that do not wrap around the circle.

The check asks that every edge joins two distinct vertices below `n`, that `0 < K`, that for any
two endpoints of any two positions equal vertices carry equal data and distinct vertices carry
meeting arcs exactly when they are adjacent, that no edge is listed in both orientations, that
equal edges carry equal tags and that the tags strictly decrease, so that `E` has no repeated edge.
Two arcs meet exactly when one of them contains the first endpoint of the other, which reads the
meeting of arcs on comparisons of their endpoints only. Vertices in no edge are possible only when
no arc wraps around; they then get pairwise distinct points after all listed arcs.

For completeness, when some vertex is in no edge, the circle is cut at the first endpoint of its
arc, which no other used arc contains, so that the used arcs become intervals. Every endpoint is
then replaced by its rank among the endpoints of the arcs of the edge endpoints, which keeps all
numbers at most `4 |E|` and the certificate quadratic in the input length, although `n` is binary;
when every vertex is in an edge, `n ≤ 2 |E|`. The check is read on raw bit strings with the
polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc

open MaxCut (MaxCutInstance MaxCutFeasible)

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

section Helpers

/-! ### The check on decoded instances -/

/-- The data of an endpoint: an arc `(a, b)` running clockwise from `a` to `b`, and a side. -/
private abbrev Data := ℕ × ℕ × ℕ

/-- A certificate entry: the data of the two endpoints of an edge and a tag. -/
private abbrev Entry := Data × Data × ℕ

/-- An edge list. -/
private abbrev Edges := List (ℕ × ℕ)

/-- The certificate: the number of crossing tags, the crossing tags, the list of all vertices
(or nothing), and one entry per position of the edge list. -/
private abbrev Certificate := ℕ × List ℕ × List ℕ × List Entry

/-- The vertices `v` and `w` are adjacent. -/
private def AdjP (E : Edges) (v w : ℕ) : Prop := (v, w) ∈ E ∨ (w, v) ∈ E

/-- The point `p` lies on the arc `(a, b)`. -/
private def onArcB (a b p : ℕ) : Bool :=
  if decide (b < a) then !decide (p < a) || !decide (b < p)
  else !decide (p < a) && !decide (b < p)

/-- The arcs of two endpoint data meet. -/
private def meetsB (r s : Data) : Bool := onArcB r.1 r.2.1 s.1 || onArcB s.1 s.2.1 r.1

/-- Equality of endpoint data. -/
private def dataEq (r s : Data) : Bool :=
  decide (r.1 = s.1) && decide (r.2.1 = s.2.1) && decide (r.2.2 = s.2.2)

/-- The vertices `v` and `w` are adjacent. -/
private def isAdj (E : Edges) (v w : ℕ) : Bool :=
  E.any fun f => (decide (f.1 = v) && decide (f.2 = w)) || (decide (f.1 = w) && decide (f.2 = v))

/-- The check on the data `r` of the vertex `v` and the data `s` of the vertex `w`. -/
private def endOk (E : Edges) (v : ℕ) (r : Data) (w : ℕ) (s : Data) : Bool :=
  if decide (v = w) then dataEq r s else (isAdj E v w == meetsB r s)

/-- The check on the entries `c` and `c'` of the edges `e` and `e'`. -/
private def pairOk (E : Edges) (e : ℕ × ℕ) (c : Entry) (e' : ℕ × ℕ) (c' : Entry) : Bool :=
  endOk E e.1 c.1 e'.1 c'.1 && endOk E e.1 c.1 e'.2 c'.2.1 && endOk E e.2 c.2.1 e'.1 c'.1 &&
    endOk E e.2 c.2.1 e'.2 c'.2.1 && !(decide (e.1 = e'.2) && decide (e.2 = e'.1)) &&
    (!(decide (e.1 = e'.1) && decide (e.2 = e'.2)) || decide (c.2.2 = c'.2.2))

/-- An edge joins two distinct vertices below `n`. -/
private def edgeOk (n : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)

/-- Neither arc of an entry wraps around the circle. -/
private def noWrap (c : Entry) : Bool :=
  !decide (c.1.2.1 < c.1.1) && !decide (c.2.1.2.1 < c.2.1.1)

/-- Two endpoint data lie on different sides. -/
private def crossD (r s : Data) : Bool := decide (r.2.2 = 0) != decide (s.2.2 = 0)

/-- The entry after the last one, with tag `0`. -/
private def sentinel : Entry := ((0, 0, 0), (0, 0, 0), 0)

/-- Every two consecutive members of `l ++ [s]` are related by `R`. -/
private def chainR {α : Type} (R : α → α → Bool) (s : α) (l : List α) : Bool :=
  (l.zip (l ++ [s]).tail).all fun p => R p.1 p.2

/-- The check on every two positions. -/
private def pairsOk (E : Edges) (C : List Entry) : Bool :=
  decide (E.length = C.length) && (E.zip C).all fun p =>
    decide (E.length = C.length) && (E.zip C).all fun q => pairOk E p.1 p.2 q.1 q.2

/-- The tag `d` is that of a crossing entry. -/
private def tagOk (C : List Entry) (d : ℕ) : Bool :=
  C.any fun c => decide (c.2.2 = d) && crossD c.1 c.2.1

/-- The vertex `v` is an endpoint of an edge. -/
private def isEnd (E : Edges) (v : ℕ) : Bool :=
  E.any fun e => decide (e.1 = v) || decide (e.2 = v)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MaxCutInstance) (c : Certificate) : Bool :=
  i.2.1.all (edgeOk i.1) && decide (0 < i.2.2) && pairsOk i.2.1 c.2.2.2 &&
    chainR (fun x y => decide (y.2.2 < x.2.2)) sentinel c.2.2.2 &&
    decide (c.2.1.length = c.1) && !decide (c.1 < i.2.2) &&
    chainR (fun x y => decide (y < x)) 0 c.2.1 && c.2.1.all (tagOk c.2.2.2) &&
    ((decide (c.2.2.1.length = i.1) && chainR (fun x y => decide (x < y)) i.1 c.2.2.1 &&
        c.2.2.1.all (isEnd i.2.1)) || c.2.2.2.all noWrap)

private theorem onArcB_iff (a b p : ℕ) :
    onArcB a b p = true ↔ CircularArcColoring.OnArc (a, b) p := by
  unfold onArcB CircularArcColoring.OnArc
  by_cases h : a ≤ b
  · have h' : ¬b < a := not_lt.mpr h
    simp only [h, h', decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  · have h' : b < a := not_le.mp h
    simp only [h, h', decide_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]

private theorem meetsB_iff (r s : Data) : meetsB r s = true ↔
    CircularArcColoring.OnArc (r.1, r.2.1) s.1 ∨ CircularArcColoring.OnArc (s.1, s.2.1) r.1 := by
  simp only [meetsB, Bool.or_eq_true, onArcB_iff]

private theorem exists_meet_iff {a b c d L : ℕ} (ha : a < L) (hc : c < L) :
    (∃ p < L, CircularArcColoring.OnArc (a, b) p ∧ CircularArcColoring.OnArc (c, d) p) ↔
      CircularArcColoring.OnArc (a, b) c ∨ CircularArcColoring.OnArc (c, d) a := by
  simp only [CircularArcColoring.OnArc]
  constructor
  · rintro ⟨p, -, h₁, h₂⟩
    split_ifs at h₁ h₂ ⊢ <;> omega
  · rintro (h | h)
    · exact ⟨c, hc, h, by split_ifs <;> omega⟩
    · exact ⟨a, ha, by split_ifs <;> omega, h⟩

private theorem exists_meet_iff' {r s : ℕ × ℕ} {L : ℕ} (hr : r.1 < L) (hs : s.1 < L) :
    (∃ p < L, CircularArcColoring.OnArc r p ∧ CircularArcColoring.OnArc s p) ↔
      CircularArcColoring.OnArc r s.1 ∨ CircularArcColoring.OnArc s r.1 := by
  obtain ⟨a, b⟩ := r
  obtain ⟨c, d⟩ := s
  exact exists_meet_iff hr hs

private theorem dataEq_iff (r s : Data) : dataEq r s = true ↔ r = s := by
  obtain ⟨r₁, r₂, r₃⟩ := r
  obtain ⟨s₁, s₂, s₃⟩ := s
  simp [dataEq, and_assoc]

private theorem isAdj_iff (E : Edges) (v w : ℕ) : isAdj E v w = true ↔ AdjP E v w := by
  simp only [isAdj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, AdjP]
  constructor
  · rintro ⟨f, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hf
    · exact Or.inr hf
  · rintro (h | h)
    · exact ⟨(v, w), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(w, v), h, Or.inr ⟨rfl, rfl⟩⟩

private theorem endOk_iff {E : Edges} {v w : ℕ} {r s : Data} :
    endOk E v r w s = true ↔ (v = w → r = s) ∧ (v ≠ w → (AdjP E v w ↔ meetsB r s = true)) := by
  have hb : ∀ x y : Bool, (x == y) = true ↔ (x = true ↔ y = true) := by decide
  by_cases h : v = w
  · simp [endOk, h, dataEq_iff]
  · simp [endOk, h, hb, isAdj_iff]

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

private theorem graph_adj_iff {n K : ℕ} {E : Edges} (u v : Fin n) :
    (DomaticNumber.Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ AdjP E u v := by
  simp only [DomaticNumber.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, AdjP]

/-! ### Chains -/

private theorem chainR_cons {α : Type} (R : α → α → Bool) (s a : α) (l : List α) :
    chainR R s (a :: l) = (R a (l.headD s) && chainR R s l) := by
  cases l <;> rfl

private theorem pairwise_of_chainR {α : Type} {R : α → α → Bool}
    (htr : ∀ a b c, R a b = true → R b c = true → R a c = true) (s : α) :
    ∀ l : List α, chainR R s l = true → List.Pairwise (fun a b => R a b = true) (l ++ [s])
  | [], _ => List.pairwise_singleton _ _
  | a :: l, h => by
    rw [chainR_cons, Bool.and_eq_true] at h
    have ih := pairwise_of_chainR htr s l h.2
    rw [List.cons_append]
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih⟩
    cases l with
    | nil =>
      rw [List.nil_append, List.mem_singleton] at hy
      subst hy
      exact h.1
    | cons b l =>
      rw [List.cons_append] at hy ih
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact htr _ _ _ h.1 (List.rel_of_pairwise_cons ih hy)

private theorem chainR_of_pairwise {α : Type} {R : α → α → Bool} (s : α) :
    ∀ l : List α, List.Pairwise (fun a b => R a b = true) (l ++ [s]) → chainR R s l = true
  | [], _ => rfl
  | a :: l, h => by
    rw [List.cons_append, List.pairwise_cons] at h
    rw [chainR_cons, chainR_of_pairwise s l h.2, Bool.and_true]
    apply h.1
    cases l <;> simp

/-! ### Soundness -/

private theorem exists_mem_zip {α β : Type} : ∀ {E : List α} {D : List β},
    E.length = D.length → ∀ {e : α}, e ∈ E → ∃ d, (e, d) ∈ E.zip D
  | [], _, _, _, he => absurd he List.not_mem_nil
  | _ :: _, [], hl, _, _ => absurd hl (by simp)
  | x :: E, d :: D, hl, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨d, by simp⟩
    · obtain ⟨d', hd'⟩ := exists_mem_zip (by simpa using hl) he
      exact ⟨d', by simp [hd']⟩

private theorem exists_mem_zip_right {α β : Type} : ∀ {E : List α} {D : List β},
    E.length = D.length → ∀ {d : β}, d ∈ D → ∃ e, (e, d) ∈ E.zip D
  | _, [], _, _, hd => absurd hd List.not_mem_nil
  | [], _ :: _, hl, _, _ => absurd hl (by simp)
  | x :: E, d :: D, hl, d', hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨x, by simp⟩
    · obtain ⟨e', he'⟩ := exists_mem_zip_right (by simpa using hl) hd
      exact ⟨e', by simp [he']⟩

/-- The endpoints of all positions with their data. -/
private def ends (L : List ((ℕ × ℕ) × Entry)) : List (ℕ × Data) :=
  L.flatMap fun p => [(p.1.1, p.2.1), (p.1.2, p.2.2.1)]

private theorem mem_ends {L : List ((ℕ × ℕ) × Entry)} {a : ℕ × Data} :
    a ∈ ends L ↔ ∃ p ∈ L, a = (p.1.1, p.2.1) ∨ a = (p.1.2, p.2.2.1) := by
  simp [ends]

/-- The data of `v`: that of the first listed endpoint `v`, or a point far away from all
listed arcs. -/
private def pick (A : List (ℕ × Data)) (M v : ℕ) : Data :=
  match A.find? (fun a => a.1 == v) with
  | some a => a.2
  | none => (M + v, M + v, 1)

private theorem pick_spec (A : List (ℕ × Data)) (M v : ℕ) :
    (∃ a ∈ A, a.1 = v ∧ pick A M v = a.2) ∨
      ((∀ a ∈ A, a.1 ≠ v) ∧ pick A M v = (M + v, M + v, 1)) := by
  unfold pick
  cases hf : A.find? (fun a => a.1 == v) with
  | none => exact Or.inr ⟨fun a ha => by simpa using List.find?_eq_none.mp hf a ha, rfl⟩
  | some a =>
    exact Or.inl ⟨a, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, rfl⟩

private theorem pick_eq {E : Edges} {A : List (ℕ × Data)} {M : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, endOk E a.1 a.2 b.1 b.2 = true) {a : ℕ × Data} (ha : a ∈ A) :
    pick A M a.1 = a.2 := by
  rcases pick_spec A M a.1 with ⟨b, hb, hba, hpb⟩ | ⟨hn, -⟩
  · rw [hpb]
    exact (endOk_iff.mp (hA b hb a ha)).1 hba
  · exact absurd rfl (hn a ha)

/-- The sum of the arc endpoints of an entry. -/
private def entrySum (c : Entry) : ℕ := c.1.1 + c.1.2.1 + c.2.1.1 + c.2.1.2.1

/-- The arcs of the listed endpoints, and far points elsewhere, represent the graph. -/
private theorem pick_adj {E : Edges} {A : List (ℕ × Data)} {M n : ℕ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, endOk E a.1 a.2 b.1 b.2 = true)
    (hM : ∀ a ∈ A, a.2.1 + a.2.2.1 < M)
    (hfar : ∀ v, (∀ a ∈ A, a.1 ≠ v) → ∀ e ∈ E, e.1 ≠ v ∧ e.2 ≠ v)
    (hmode : (∀ v < n, ∃ a ∈ A, a.1 = v) ∨ ∀ a ∈ A, a.2.1 ≤ a.2.2.1)
    {u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    AdjP E u v ↔ ∃ p < M + n,
      CircularArcColoring.OnArc ((pick A M u).1, (pick A M u).2.1) p ∧
        CircularArcColoring.OnArc ((pick A M v).1, (pick A M v).2.1) p := by
  have hlt : ∀ w < n, (pick A M w).1 < M + n := by
    intro w hw
    rcases pick_spec A M w with ⟨a, ha, -, hpa⟩ | ⟨-, hpa⟩ <;> rw [hpa]
    · have := hM a ha
      omega
    · dsimp only
      omega
  rw [exists_meet_iff (hlt u hu) (hlt v hv), ← meetsB_iff]
  have hnadj : ∀ x y, (∀ a ∈ A, a.1 ≠ y) → ¬AdjP E x y := by
    rintro x y hy (h | h)
    · exact (hfar y hy _ h).2 rfl
    · exact (hfar y hy _ h).1 rfl
  have hfarN : ∀ y < n, (∀ a ∈ A, a.1 ≠ y) → ∀ a ∈ A, a.2.1 ≤ a.2.2.1 := by
    intro y hy hny
    rcases hmode with hall | hnw
    · obtain ⟨b, hb, hby⟩ := hall y hy
      exact absurd hby (hny b hb)
    · exact hnw
  rcases pick_spec A M u with ⟨a, ha, hau, hpa⟩ | ⟨hnu, hpa⟩ <;>
    rcases pick_spec A M v with ⟨b, hb, hbv, hpb⟩ | ⟨hnv, hpb⟩ <;> rw [hpa, hpb]
  · have := (endOk_iff.mp (hA a ha b hb)).2 (by rw [hau, hbv]; exact hne)
    rw [hau, hbv] at this
    exact this
  · have hab := hfarN v hv hnv a ha
    have := hM a ha
    refine ⟨fun h => absurd h (hnadj u v hnv), fun hm => ?_⟩
    rw [meetsB_iff] at hm
    simp only [CircularArcColoring.OnArc] at hm
    split_ifs at hm <;> omega
  · have hab := hfarN u hu hnu b hb
    have := hM b hb
    refine ⟨fun h => absurd h (fun h' => hnadj v u hnu (Or.symm h')), fun hm => ?_⟩
    rw [meetsB_iff] at hm
    simp only [CircularArcColoring.OnArc] at hm
    split_ifs at hm <;> omega
  · refine ⟨fun h => absurd h (hnadj u v hnv), fun hm => ?_⟩
    rw [meetsB_iff] at hm
    simp only [CircularArcColoring.OnArc] at hm
    split_ifs at hm <;> omega

/-- **Soundness.** A passing certificate gives a well-formed instance and a cut. -/
private theorem check_sound {i : MaxCutInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaxCutFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, D, V, C⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hE, hK⟩, hpairs⟩, hchC⟩, hDlen⟩, hmK⟩, hchD⟩, hD⟩, hmode⟩ := h
  simp only [pairsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpairs
  obtain ⟨hlen, hpair⟩ := hpairs
  rw [List.all_eq_true] at hE hD
  have hK' : 0 < K := of_decide_eq_true hK
  have hmK' : K ≤ m := by simpa using hmK
  have hDlen' : D.length = m := of_decide_eq_true hDlen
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
  have hAM : ∀ a ∈ A, a.2.1 + a.2.2.1 < M := by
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
  have hmode' : (∀ v < n, ∃ a ∈ A, a.1 = v) ∨ ∀ a ∈ A, a.2.1 ≤ a.2.2.1 := by
    rcases hmode with ⟨⟨hVlen, hchV⟩, hVend⟩ | hnw
    · left
      have hpw := pairwise_of_chainR (R := fun x y => decide (x < y))
        (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega) n V hchV
      rw [List.pairwise_append] at hpw
      obtain ⟨hVpw, -, hVn⟩ := hpw
      have hVnd : V.Nodup := List.nodup_iff_pairwise_ne.mpr
        (hVpw.imp fun h => by simp only [decide_eq_true_eq] at h; omega)
      have hVlt : ∀ v ∈ V, v < n := fun v hv => by
        simpa using hVn v hv n (List.mem_singleton_self n)
      have hVlen' : V.length = n := of_decide_eq_true hVlen
      intro v hv
      have hvV : v ∈ V := by
        by_contra hvV
        have hsub : V ⊆ (List.range n).erase v := fun x hx =>
          (List.mem_erase_of_ne (fun (h : x = v) => hvV (h ▸ hx))).mpr
            (List.mem_range.mpr (hVlt x hx))
        have := hVnd.length_le_of_subset hsub
        rw [List.length_erase_of_mem (List.mem_range.mpr hv), List.length_range] at this
        omega
      have := (List.all_eq_true.mp hVend) v hvV
      simp only [isEnd, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      obtain ⟨e, he, hev⟩ := this
      obtain ⟨p, hp, rfl⟩ := hnot e he
      rcases hev with hev | hev
      · exact ⟨_, mem_ends.mpr ⟨p, hp, Or.inl rfl⟩, hev⟩
      · exact ⟨_, mem_ends.mpr ⟨p, hp, Or.inr rfl⟩, hev⟩
    · right
      intro a ha
      obtain ⟨p, hp, rfl | rfl⟩ := mem_ends.mp ha
      · have := (List.all_eq_true.mp hnw) p.2 (List.of_mem_zip hp).2
        simp only [noWrap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt] at this
        exact this.1
      · have := (List.all_eq_true.mp hnw) p.2 (List.of_mem_zip hp).2
        simp only [noWrap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          not_lt] at this
        exact this.2
  have hlt : ∀ w < n, (pick A M w).1 < M + n ∧ (pick A M w).2.1 < M + n := by
    intro w hw
    rcases pick_spec A M w with ⟨a, ha, -, hpa⟩ | ⟨-, hpa⟩ <;> rw [hpa]
    · have := hAM a ha
      omega
    · dsimp only
      omega
  refine ⟨⟨⟨?_, fun e he => ⟨(hEdge e he).1, (hEdge e he).2.1, (hEdge e he).2.2, fun hm => ?_⟩⟩,
    ⟨M + n, fun u => ((pick A M u).1, (pick A M u).2.1), fun u => hlt u u.2,
      fun u v huv => ?_⟩, hK'⟩, ?_⟩
  · -- No repeated edge.
    have hpwC := pairwise_of_chainR (R := fun x y : Entry => decide (y.2.2 < x.2.2))
      (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega) sentinel C hchC
    have hK : (C.map fun c => c.2.2).Nodup := List.nodup_iff_pairwise_ne.mpr
      (List.pairwise_map.mpr ((hpwC.sublist (List.sublist_append_left C [sentinel])).imp
        fun h => by simp only [decide_eq_true_eq] at h; omega))
    have hmap : L.map (fun p => p.2.2.2) = C.map (fun c => c.2.2) := by
      conv_rhs => rw [← List.map_snd_zip hlen.symm.le]
      rw [List.map_map]
      rfl
    have hLK : (L.map fun p => p.2.2.2).Nodup := hmap ▸ hK
    have hinj := List.inj_on_of_nodup_map hLK
    rw [← List.map_fst_zip hlen.le]
    exact List.Nodup.map_on (fun x hx y hy hxy =>
      hinj hx hy ((pairOk_iff.mp (hP x hx y hy)).2.2.2.2.2 hxy)) (List.Nodup.of_map _ hLK)
  · -- No edge in both orientations.
    obtain ⟨p, hp, hpe⟩ := hnot e he
    obtain ⟨q, hq, hqe⟩ := hnot _ hm
    have := (pairOk_iff.mp (hP p hp q hq)).2.2.2.2.1
    rw [hpe, hqe] at this
    exact this ⟨rfl, rfl⟩
  · -- The arcs represent the graph.
    have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    have key := pick_adj hA hAM hfar hmode' u.2 v.2 hne
    rw [graph_adj_iff]
    exact ⟨fun h => key.mp h.2, fun h => ⟨huv, key.mpr h⟩⟩
  · -- The cut.
    refine ⟨(Finset.range n).filter (fun v => (pick A M v).2.2 = 0),
      fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      (L.filter fun p => crossD p.2.1 p.2.2.1).map Prod.fst, ?_, ?_, ?_⟩
    · have := (List.filter_sublist (p := fun p : (ℕ × ℕ) × Entry => crossD p.2.1 p.2.2.1)
        (l := L)).map Prod.fst
      rwa [hL, List.map_fst_zip hlen.le] at this
    · have hpwD := pairwise_of_chainR (R := fun x y => decide (y < x))
        (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega) 0 D hchD
      have hDnd : D.Nodup := List.nodup_iff_pairwise_ne.mpr
        ((hpwD.sublist (List.sublist_append_left D [0])).imp
          fun h => by simp only [decide_eq_true_eq] at h; omega)
      have hsub : D ⊆ (L.filter fun p => crossD p.2.1 p.2.2.1).map fun p => p.2.2.2 := by
        intro d hd
        have := hD d hd
        simp only [tagOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨c, hc, hcd, hcx⟩ := this
        obtain ⟨e, he⟩ := exists_mem_zip_right hlen hc
        exact List.mem_map.mpr ⟨(e, c), List.mem_filter.mpr ⟨he, hcx⟩, hcd⟩
      have := hDnd.length_le_of_subset hsub
      simp only [List.length_map] at this ⊢
      omega
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨hpL, hpx⟩ := List.mem_filter.mp hp
      have h₁ : pick A M p.1.1 = p.2.1 := pick_eq hA (mem_ends.mpr ⟨p, hpL, Or.inl rfl⟩)
      have h₂ : pick A M p.1.2 = p.2.2.1 := pick_eq hA (mem_ends.mpr ⟨p, hpL, Or.inr rfl⟩)
      obtain ⟨hu, hv, -⟩ := hEdge p.1 (List.of_mem_zip hpL).1
      simp only [Finset.mem_filter, Finset.mem_range, hu, hv, true_and, h₁, h₂]
      revert hpx
      simp only [crossD]
      by_cases a : p.2.1.2.2 = 0 <;> by_cases b : p.2.2.1.2.2 = 0 <;> simp [a, b]

/-! ### Completeness -/

/-- The rank of `t` among the entries of `L`: the number of entries below `t`. -/
private def rk (L : List ℕ) (t : ℕ) : ℕ := L.countP fun x => decide (x < t)

private theorem rk_mono (L : List ℕ) {s t : ℕ} (h : s ≤ t) : rk L s ≤ rk L t :=
  List.countP_mono_left fun x _ hx => by
    simp only [decide_eq_true_eq] at hx ⊢
    omega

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

private theorem onArc_rk {xs : List ℕ} {r : ℕ × ℕ} {c : ℕ} (hb : r.2 ∈ xs) (hc : c ∈ xs) :
    CircularArcColoring.OnArc (rk xs r.1, rk xs r.2) (rk xs c) ↔
      CircularArcColoring.OnArc r c := by
  obtain ⟨a, b⟩ := r
  dsimp only at hb ⊢
  simp only [CircularArcColoring.OnArc, rk_le_iff hb, rk_le_iff hc]

/-- The point `x` of the circle of `L` points, counted clockwise from the point after `p₀`. -/
private def rot (p₀ L x : ℕ) : ℕ := if p₀ < x then x - p₀ - 1 else x + L - 1 - p₀

private theorem onArc_rot {p₀ L c : ℕ} {r : ℕ × ℕ} (hp : p₀ < L) (ha : r.1 < L) (hb : r.2 < L)
    (hc : c < L) (hn : ¬CircularArcColoring.OnArc r p₀) :
    CircularArcColoring.OnArc (rot p₀ L r.1, rot p₀ L r.2) (rot p₀ L c) ↔
      CircularArcColoring.OnArc r c := by
  obtain ⟨a, b⟩ := r
  dsimp only at ha hb ⊢
  simp only [CircularArcColoring.OnArc, rot] at hn ⊢
  split_ifs at hn ⊢ <;> omega

private theorem rot_le {p₀ L : ℕ} {r : ℕ × ℕ} (hp : p₀ < L) (ha : r.1 < L) (hb : r.2 < L)
    (hn : ¬CircularArcColoring.OnArc r p₀) : rot p₀ L r.1 ≤ rot p₀ L r.2 := by
  obtain ⟨a, b⟩ := r
  dsimp only at ha hb ⊢
  simp only [CircularArcColoring.OnArc, rot] at hn ⊢
  split_ifs at hn ⊢ <;> omega

/-- A vertex lies on an edge. -/
private def IsEnd (E : Edges) (v : ℕ) : Prop := ∃ e ∈ E, e.1 = v ∨ e.2 = v

/-- The endpoints of the arcs of the edge endpoints. -/
private def xsOf (E : Edges) (arc : ℕ → ℕ × ℕ) : List ℕ :=
  E.flatMap fun e => [(arc e.1).1, (arc e.1).2, (arc e.2).1, (arc e.2).2]

private theorem length_xsOf (E : Edges) (arc : ℕ → ℕ × ℕ) :
    (xsOf E arc).length = 4 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [xsOf] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem length_ends₂ (E : Edges) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
    omega

private theorem le_of_all_ends {n : ℕ} {E : Edges} (h : ∀ v < n, IsEnd E v) :
    n ≤ 2 * E.length := by
  have hsub : List.range n ⊆ E.flatMap fun e => [e.1, e.2] := fun v hv => by
    obtain ⟨e, he, h'⟩ := h v (List.mem_range.mp hv)
    exact List.mem_flatMap.mpr ⟨e, he, by rcases h' with rfl | rfl <;> simp⟩
  have := List.nodup_range.length_le_of_subset hsub
  rw [List.length_range, length_ends₂] at this
  exact this

private theorem mem_coords {E : Edges} {arc : ℕ → ℕ × ℕ} {v : ℕ} (hv : IsEnd E v) :
    (arc v).1 ∈ xsOf E arc ∧ (arc v).2 ∈ xsOf E arc := by
  obtain ⟨e, he, rfl | rfl⟩ := hv
  · exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨e, he, by simp⟩, List.mem_flatMap.mpr ⟨e, he, by simp⟩⟩

/-- The data of `v`: its arc with every endpoint replaced by its rank, and its side. -/
private def dataOf (E : Edges) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ) (v : ℕ) : Data :=
  (rk (xsOf E arc) (arc v).1, rk (xsOf E arc) (arc v).2, if v ∈ S then 0 else 1)

/-- The data of the endpoints of an edge. -/
private def pairData (E : Edges) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ) (e : ℕ × ℕ) : Data × Data :=
  (dataOf E arc S e.1, dataOf E arc S e.2)

/-- The entries: the data of each edge, tagged with the number of edges from it on. -/
private def certOf (f : ℕ × ℕ → Data × Data) : Edges → List Entry
  | [] => []
  | e :: E => ((f e).1, (f e).2, E.length + 1) :: certOf f E

/-- The tags of the crossing entries. -/
private def tagsOf (f : ℕ × ℕ → Data × Data) : Edges → List ℕ
  | [] => []
  | e :: E => if crossD (f e).1 (f e).2 then (E.length + 1) :: tagsOf f E else tagsOf f E

/-- The certificate built from arcs, a side set and a vertex list. -/
private def certFor (E : Edges) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ) (V : List ℕ) : Certificate :=
  ((tagsOf (pairData E arc S) E).length, tagsOf (pairData E arc S) E, V,
    certOf (pairData E arc S) E)

private theorem length_certOf (f : ℕ × ℕ → Data × Data) (E : Edges) :
    (certOf f E).length = E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [certOf, ih]

private theorem mem_zip_certOf (f : ℕ × ℕ → Data × Data) : ∀ {E : Edges} {p},
    p ∈ E.zip (certOf f E) → p.2.1 = (f p.1).1 ∧ p.2.2.1 = (f p.1).2
  | [], _, hp => absurd hp (by simp)
  | e :: E, p, hp => by
    rw [certOf, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨rfl, rfl⟩
    · exact mem_zip_certOf f hp

private theorem mem_certOf (f : ℕ × ℕ → Data × Data) : ∀ {E : Edges} {c},
    c ∈ certOf f E → ∃ e ∈ E, c.1 = (f e).1 ∧ c.2.1 = (f e).2 ∧ c.2.2 ≤ E.length
  | [], _, hc => absurd hc List.not_mem_nil
  | e :: E, c, hc => by
    rw [certOf, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨e, List.mem_cons_self, rfl, rfl, by simp⟩
    · obtain ⟨d, hd, h₁, h₂, h₃⟩ := mem_certOf f hc
      exact ⟨d, List.mem_cons_of_mem _ hd, h₁, h₂, by simp only [List.length_cons]; omega⟩

private theorem chain_certOf (f : ℕ × ℕ → Data × Data) : ∀ E : Edges,
    chainR (fun x y : Entry => decide (y.2.2 < x.2.2)) sentinel (certOf f E) = true
  | [] => rfl
  | e :: E => by
    have hhd : ((certOf f E).headD sentinel).2.2 = E.length := by
      cases E <;> rfl
    rw [certOf, chainR_cons, chain_certOf f E, Bool.and_true, decide_eq_true_eq, hhd]
    dsimp only
    omega

private theorem tagsOf_headD (f : ℕ × ℕ → Data × Data) : ∀ E : Edges,
    (tagsOf f E).headD 0 ≤ E.length
  | [] => le_refl _
  | e :: E => by
    have := tagsOf_headD f E
    simp only [tagsOf, List.length_cons]
    split
    · simp
    · omega

private theorem chain_tagsOf (f : ℕ × ℕ → Data × Data) : ∀ E : Edges,
    chainR (fun x y => decide (y < x)) 0 (tagsOf f E) = true
  | [] => rfl
  | e :: E => by
    simp only [tagsOf]
    split
    · rw [chainR_cons, chain_tagsOf f E, Bool.and_true, decide_eq_true_eq]
      have := tagsOf_headD f E
      omega
    · exact chain_tagsOf f E

private theorem mem_tagsOf (f : ℕ × ℕ → Data × Data) : ∀ {E : Edges} {d : ℕ},
    d ∈ tagsOf f E → ∃ c ∈ certOf f E, c.2.2 = d ∧ crossD c.1 c.2.1 = true
  | [], _, h => absurd h List.not_mem_nil
  | e :: E, d, h => by
    simp only [tagsOf] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨((f e).1, (f e).2, E.length + 1), by simp [certOf], rfl, by assumption⟩
      · obtain ⟨c, hc, h₁, h₂⟩ := mem_tagsOf f h
        exact ⟨c, by simp [certOf, hc], h₁, h₂⟩
    · obtain ⟨c, hc, h₁, h₂⟩ := mem_tagsOf f h
      exact ⟨c, by simp [certOf, hc], h₁, h₂⟩

private theorem length_tagsOf (f : ℕ × ℕ → Data × Data) : ∀ E : Edges,
    (tagsOf f E).length = (E.filter fun e => crossD (f e).1 (f e).2).length
  | [] => rfl
  | e :: E => by
    simp only [tagsOf, List.filter_cons]
    split <;> simp [length_tagsOf f E]

private theorem tagsOf_le (f : ℕ × ℕ → Data × Data) : ∀ {E : Edges} {d : ℕ},
    d ∈ tagsOf f E → d ≤ E.length
  | [], _, h => absurd h List.not_mem_nil
  | e :: E, d, h => by
    simp only [tagsOf] at h
    simp only [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_refl _
      · have := tagsOf_le f h
        omega
    · have := tagsOf_le f h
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

private theorem crossD_dataOf (E : Edges) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ) (v w : ℕ) :
    crossD (dataOf E arc S v) (dataOf E arc S w) = true ↔
      (v ∈ S ∧ w ∉ S) ∨ (v ∉ S ∧ w ∈ S) := by
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [crossD, dataOf, hv, hw]

private theorem endOk_dataOf {E : Edges} {arc : ℕ → ℕ × ℕ} {S : Finset ℕ}
    (hadj : ∀ v w, IsEnd E v → IsEnd E w → v ≠ w →
      (AdjP E v w ↔
        CircularArcColoring.OnArc (arc v) (arc w).1 ∨ CircularArcColoring.OnArc (arc w) (arc v).1))
    {v w : ℕ} (hv : IsEnd E v) (hw : IsEnd E w) :
    endOk E v (dataOf E arc S v) w (dataOf E arc S w) = true := by
  rw [endOk_iff]
  refine ⟨fun h => by rw [h], fun hne => ?_⟩
  obtain ⟨hv₁, hv₂⟩ := mem_coords (arc := arc) hv
  obtain ⟨hw₁, hw₂⟩ := mem_coords (arc := arc) hw
  rw [hadj v w hv hw hne, meetsB_iff]
  simp only [dataOf]
  rw [onArc_rk hv₂ hw₁, onArc_rk hw₂ hv₁]

/-- **Completeness.** A well-formed instance whose edge endpoints carry arcs representing the
graph, with a large cut, passes the certificate of the rank-compressed arcs. -/
private theorem check_complete {n K : ℕ} {E : Edges} (hw : MaxCut.WellFormed (n, E, K))
    (hK : 0 < K) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ)
    (hadj : ∀ v w, IsEnd E v → IsEnd E w → v ≠ w →
      (AdjP E v w ↔
        CircularArcColoring.OnArc (arc v) (arc w).1 ∨ CircularArcColoring.OnArc (arc w) (arc v).1))
    (hcut : K ≤ (E.filter fun e => crossD (dataOf E arc S e.1) (dataOf E arc S e.2)).length)
    (V : List ℕ)
    (hmode : (V = List.range n ∧ ∀ v < n, IsEnd E v) ∨
      (V = [] ∧ ∀ v, IsEnd E v → (arc v).1 ≤ (arc v).2)) :
    check (n, E, K) (certFor E arc S V) = true := by
  simp only [check, certFor, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, decide_eq_true hK⟩, ?_⟩, chain_certOf _ E⟩, by simp [certFor]⟩, ?_⟩,
    chain_tagsOf _ E⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.mpr fun e he => ?_
    obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    simp [edgeOk, h₁, h₂, h₃]
  · simp only [pairsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨(length_certOf _ E).symm, fun p hp => ⟨(length_certOf _ E).symm, fun q hq => ?_⟩⟩
    obtain ⟨hp₁, hp₂⟩ := mem_zip_certOf _ hp
    obtain ⟨hq₁, hq₂⟩ := mem_zip_certOf _ hq
    have hpE := (List.of_mem_zip hp).1
    have hqE := (List.of_mem_zip hq).1
    have hp₁' : IsEnd E p.1.1 := ⟨p.1, hpE, Or.inl rfl⟩
    have hp₂' : IsEnd E p.1.2 := ⟨p.1, hpE, Or.inr rfl⟩
    have hq₁' : IsEnd E q.1.1 := ⟨q.1, hqE, Or.inl rfl⟩
    have hq₂' : IsEnd E q.1.2 := ⟨q.1, hqE, Or.inr rfl⟩
    rw [pairOk_iff, hp₁, hp₂, hq₁, hq₂]
    refine ⟨endOk_dataOf hadj hp₁' hq₁', endOk_dataOf hadj hp₁' hq₂',
      endOk_dataOf hadj hp₂' hq₁', endOk_dataOf hadj hp₂' hq₂', fun h₁₂ => ?_,
      fun h => by rw [zip_inj hw.1 hp hq h]⟩
    have hrev := (hw.2 _ hqE).2.2.2
    have : (q.1.2, q.1.1) = p.1 := Prod.ext h₁₂.1.symm h₁₂.2.symm
    rw [this] at hrev
    exact hrev hpE
  · simp only [Bool.not_eq_true']
    exact decide_eq_false (not_lt.mpr (by rw [length_tagsOf]; exact hcut))
  · refine List.all_eq_true.mpr fun d hd => ?_
    obtain ⟨c, hc, h₁, h₂⟩ := mem_tagsOf _ hd
    simp only [tagOk, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨c, hc, h₁, h₂⟩
  · rcases hmode with ⟨rfl, hall⟩ | ⟨rfl, hnw⟩
    · refine Or.inl ⟨⟨decide_eq_true (List.length_range), chainR_of_pairwise n _ ?_⟩,
        List.all_eq_true.mpr fun v hv => ?_⟩
      · rw [← List.range_succ]
        exact List.pairwise_lt_range.imp fun h => decide_eq_true h
      · obtain ⟨e, he, h'⟩ := hall v (List.mem_range.mp hv)
        simp only [isEnd, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        exact ⟨e, he, h'⟩
    · refine Or.inr (List.all_eq_true.mpr fun c hc => ?_)
      obtain ⟨e, he, h₁, h₂, -⟩ := mem_certOf _ hc
      have hle : ∀ v, IsEnd E v → (dataOf E arc S v).1 ≤ (dataOf E arc S v).2.1 :=
        fun v hv => rk_mono _ (hnw v hv)
      have hc₁ := hle e.1 ⟨e, he, Or.inl rfl⟩
      have hc₂ := hle e.2 ⟨e, he, Or.inr rfl⟩
      simp only [noWrap, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
        h₁, h₂, pairData]
      exact ⟨hc₁, hc₂⟩

/-! ### The certificate is short -/

private theorem size_le_of_le {n N : ℕ} (h : n ≤ N) : n.size ≤ N := by
  have hN : N < 2 ^ N := by
    clear h
    induction N with
    | zero => decide
    | succ N ih => rw [pow_succ]; omega
  exact (Nat.size_le_size h).trans (Nat.size_le.mpr hN)

private theorem length_encode_data (r : Data) (N : ℕ) (h : r.1 ≤ N ∧ r.2.1 ≤ N ∧ r.2.2 ≤ N) :
    (bitEncode r).length ≤ 5 * N + 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++ bitEncode r.2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := size_le_of_le h₁
  have := size_le_of_le h₂
  have := size_le_of_le h₃
  omega

private theorem length_encode_cert (C : List Entry) (N : ℕ)
    (h : ∀ c ∈ C, (c.1.1 ≤ N ∧ c.1.2.1 ≤ N ∧ c.1.2.2 ≤ N) ∧
      (c.2.1.1 ≤ N ∧ c.2.1.2.1 ≤ N ∧ c.2.1.2.2 ≤ N) ∧ c.2.2 ≤ N) :
    (bitEncode C).length ≤ C.length * (50 * N + 30) := by
  induction C with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons c C ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h c (by simp)
    have hC := ih fun d hd => h d (by simp [hd])
    change (delimit (delimit (bitEncode c.1) ++ (delimit (bitEncode c.2.1) ++
      bitEncode c.2.2)) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    have := length_encode_data c.1 N h₁
    have := length_encode_data c.2.1 N h₂
    have := size_le_of_le h₃
    omega

/-- **The certificate is short.** It is at most `300 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_certFor {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some ((n, E, K) : MaxCutInstance)) (arc : ℕ → ℕ × ℕ) (S : Finset ℕ)
    (V : List ℕ) (hV₁ : V.length ≤ 2 * E.length + 1) (hV₂ : ∀ v ∈ V, v < 2 * E.length + 1) :
    (bitEncode (certFor E arc S V)).length ≤ 300 * (x.length + 1) ^ 2 := by
  have hm := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hD₁ : (tagsOf (pairData E arc S) E).length ≤ E.length := by
    rw [length_tagsOf]
    exact List.length_filter_le _ _
  have hD₂ : ∀ d ∈ tagsOf (pairData E arc S) E, d < E.length + 1 := fun d hd => by
    have := tagsOf_le _ hd
    omega
  have hDb := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le _
    (E.length + 1) (by omega) hD₂
  have hVb := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le V
    (2 * E.length + 1) hV₁ hV₂
  have hX := length_xsOf E arc
  have hr : ∀ v, (dataOf E arc S v).1 ≤ 4 * E.length + 1 ∧
      (dataOf E arc S v).2.1 ≤ 4 * E.length + 1 ∧ (dataOf E arc S v).2.2 ≤ 4 * E.length + 1 := by
    intro v
    simp only [dataOf]
    have := rk_le_length (xsOf E arc) (arc v).1
    have := rk_le_length (xsOf E arc) (arc v).2
    refine ⟨by omega, by omega, by split <;> omega⟩
  have hCb := length_encode_cert (certOf (pairData E arc S) E) (4 * E.length + 1) fun c hc => by
    obtain ⟨e, -, h₁, h₂, h₃⟩ := mem_certOf _ hc
    rw [h₁, h₂]
    exact ⟨hr e.1, hr e.2, by omega⟩
  rw [length_certOf] at hCb
  have hmb := size_le_of_le hD₁
  change (delimit (bitEncode (tagsOf (pairData E arc S) E).length) ++
    (delimit (bitEncode (tagsOf (pairData E arc S) E)) ++ (delimit (bitEncode V) ++
      bitEncode (certOf (pairData E arc S) E)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hsq : (E.length + 1) ^ 2 ≤ (x.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- **A short passing certificate.** A yes-instance has a passing certificate of length at most
`300 (|x| + 1)²` on an encoding `x`. -/
private theorem exists_cert {x : List Bool} {n K : ℕ} {E : Edges}
    (hx : bitDecode x = some ((n, E, K) : MaxCutInstance)) (hw : WellFormed (n, E, K))
    (hf : MaxCutFeasible (n, E, K)) :
    ∃ c : Certificate, check (n, E, K) c = true ∧
      (bitEncode c).length ≤ 300 * (x.length + 1) ^ 2 := by
  obtain ⟨hmc, ⟨L, arcF, hbd, hiff⟩, hK⟩ := hw
  obtain ⟨S, -, cut, hsub, hKc, hcross⟩ := hf
  let arcN : ℕ → ℕ × ℕ := fun v => if h : v < n then arcF ⟨v, h⟩ else (0, 0)
  have harcN : ∀ v (h : v < n), arcN v = arcF ⟨v, h⟩ := fun v h => by simp [arcN, h]
  have hlt : ∀ v, IsEnd E v → v < n := by
    rintro v ⟨e, he, rfl | rfl⟩
    exacts [(hmc.2 e he).1, (hmc.2 e he).2.1]
  have hbdN : ∀ v, v < n → (arcN v).1 < L ∧ (arcN v).2 < L := fun v hv => by
    rw [harcN v hv]
    exact hbd _
  have hadjN : ∀ v w, v < n → w < n → v ≠ w → (AdjP E v w ↔
      CircularArcColoring.OnArc (arcN v) (arcN w).1 ∨
        CircularArcColoring.OnArc (arcN w) (arcN v).1) := by
    intro v w hv hw hne
    have hne' : (⟨v, hv⟩ : Fin n) ≠ ⟨w, hw⟩ := fun h => hne (congrArg Fin.val h)
    have := hiff _ _ hne'
    rw [graph_adj_iff] at this
    rw [← exists_meet_iff' (hbdN v hv).1 (hbdN w hw).1, harcN v hv, harcN w hw, ← this]
    exact ⟨fun h => ⟨hne', h⟩, fun h => h.2⟩
  have hcut : ∀ arc : ℕ → ℕ × ℕ,
      K ≤ (E.filter fun e => crossD (dataOf E arc S e.1) (dataOf E arc S e.2)).length := by
    intro arc
    have hp : ∀ e ∈ cut, crossD (dataOf E arc S e.1) (dataOf E arc S e.2) = true :=
      fun e he => (crossD_dataOf E arc S e.1 e.2).mpr (hcross e he)
    calc K ≤ cut.length := hKc
      _ = (cut.filter fun e => crossD (dataOf E arc S e.1) (dataOf E arc S e.2)).length := by
          rw [List.filter_eq_self.mpr hp]
      _ ≤ _ := (hsub.filter _).length_le
  by_cases hall : ∀ v < n, IsEnd E v
  · have hn := le_of_all_ends hall
    refine ⟨certFor E arcN S (List.range n), check_complete hmc hK arcN S
      (fun v w hv hw hne => hadjN v w (hlt v hv) (hlt w hw) hne) (hcut arcN) _
      (Or.inl ⟨rfl, hall⟩), length_certFor hx arcN S _ ?_ ?_⟩
    · rw [List.length_range]
      omega
    · intro v hv
      have := List.mem_range.mp hv
      omega
  · obtain ⟨w, hwn, hwe⟩ : ∃ w < n, ¬IsEnd E w := by
      by_contra hc
      exact hall fun v hv => by_contra fun h => hc ⟨v, hv, h⟩
    let p₀ := (arcN w).1
    let arcR : ℕ → ℕ × ℕ := fun v => (rot p₀ L (arcN v).1, rot p₀ L (arcN v).2)
    have hp₀ : p₀ < L := (hbdN w hwn).1
    have hoff : ∀ v, IsEnd E v → ¬CircularArcColoring.OnArc (arcN v) p₀ := by
      intro v hv hon
      have hvw : v ≠ w := fun h => hwe (h ▸ hv)
      have hnadj : ¬AdjP E v w := by
        rintro (h | h)
        · exact hwe ⟨_, h, Or.inr rfl⟩
        · exact hwe ⟨_, h, Or.inl rfl⟩
      exact hnadj ((hadjN v w (hlt v hv) hwn hvw).mpr (Or.inl hon))
    have hadjR : ∀ v w, IsEnd E v → IsEnd E w → v ≠ w → (AdjP E v w ↔
        CircularArcColoring.OnArc (arcR v) (arcR w).1 ∨
          CircularArcColoring.OnArc (arcR w) (arcR v).1) := by
      intro v w hv hw hne
      have hv' := hbdN v (hlt v hv)
      have hw' := hbdN w (hlt w hw)
      rw [onArc_rot hp₀ hv'.1 hv'.2 hw'.1 (hoff v hv), onArc_rot hp₀ hw'.1 hw'.2 hv'.1 (hoff w hw)]
      exact hadjN v w (hlt v hv) (hlt w hw) hne
    have hnw : ∀ v, IsEnd E v → (arcR v).1 ≤ (arcR v).2 := fun v hv =>
      rot_le hp₀ (hbdN v (hlt v hv)).1 (hbdN v (hlt v hv)).2 (hoff v hv)
    exact ⟨certFor E arcR S [], check_complete hmc hK arcR S hadjR (hcut arcR) []
      (Or.inr ⟨rfl, hnw⟩), length_certFor hx arcR S [] (by simp) (by simp)⟩

/-! ### The check on raw bit strings -/

/-- The point `p` lies on the arc `(a, b)`, read on raw numbers. -/
private def onArcRaw (a b p : List Bool) : Bool :=
  if decide (decodeNat b < decodeNat a) then
    !decide (decodeNat p < decodeNat a) || !decide (decodeNat b < decodeNat p)
  else !decide (decodeNat p < decodeNat a) && !decide (decodeNat b < decodeNat p)

/-- The arcs of two raw endpoint data meet. -/
private def meetsRaw (r s : List Bool) : Bool :=
  onArcRaw (firstFrame r) (firstFrame (afterFrame r)) (firstFrame s) ||
    onArcRaw (firstFrame s) (firstFrame (afterFrame s)) (firstFrame r)

/-- Equality of raw endpoint data. -/
private def dataEqRaw (r s : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) &&
    decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame s))) &&
    decide (decodeNat (afterFrame (afterFrame r)) = decodeNat (afterFrame (afterFrame s)))

/-- An edge `f` joining the pair `k`, read on `delimit v ++ w` and the raw edge. -/
private def adjMatchRaw (k f : List Bool) : Bool :=
  (decide (decodeNat (firstFrame f) = decodeNat (firstFrame k)) &&
      decide (decodeNat (afterFrame f) = decodeNat (afterFrame k))) ||
    (decide (decodeNat (firstFrame f) = decodeNat (afterFrame k)) &&
      decide (decodeNat (afterFrame f) = decodeNat (firstFrame k)))

/-- The check on the raw data `r` of the raw vertex `v` and the raw data `s` of the raw
vertex `w`. -/
private def endOkRaw (E v r w s : List Bool) : Bool :=
  if decide (decodeNat v = decodeNat w) then dataEqRaw r s
  else (anyF adjMatchRaw (delimit v ++ w) E == meetsRaw r s)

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

/-- The check on every two positions, read on the raw edge list and entries. -/
private def pairsRaw (E C : List Bool) : Bool := all2 outerRaw (delimit E ++ C) E C

/-- An edge joining two distinct vertices below `n`, read on `n`. -/
private def edgeOkRaw (k e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat k) &&
    decide (decodeNat (afterFrame e) < decodeNat k) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e))

/-- Neither arc of a raw entry wraps around. -/
private def noWrapRaw (_k c : List Bool) : Bool :=
  !decide (decodeNat (firstFrame (afterFrame (firstFrame c))) <
      decodeNat (firstFrame (firstFrame c))) &&
    !decide (decodeNat (firstFrame (afterFrame (firstFrame (afterFrame c)))) <
      decodeNat (firstFrame (firstFrame (afterFrame c))))

/-- The endpoints of a raw entry lie on different sides. -/
private def crossRaw (c : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame (firstFrame c))) = decodeNat []) !=
    decide (decodeNat (afterFrame (afterFrame (firstFrame (afterFrame c)))) = decodeNat [])

/-- The raw entry `c` is crossing with tag `d`. -/
private def tagRaw (d c : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame c)) = decodeNat d) && crossRaw c

/-- The tag `d` is that of a crossing raw entry of `C`. -/
private def tagOkRaw (C d : List Bool) : Bool := anyF tagRaw d C

/-- The raw edge `e` has the raw vertex `v` as an endpoint. -/
private def activeRaw (v e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat v) || decide (decodeNat (afterFrame e) = decodeNat v)

/-- The raw vertex `v` is an endpoint of an edge of `E`. -/
private def isEndRaw (E v : List Bool) : Bool := anyF activeRaw v E

/-- The tag of the raw entry `y` is below that of `x`. -/
private def chainRaw (_k x y : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame y)) < decodeNat (afterFrame (afterFrame x)))

/-- The raw number `y` is below `x`. -/
private def decRaw (_k x y : List Bool) : Bool := decide (decodeNat y < decodeNat x)

/-- The raw number `x` is below `y`. -/
private def incRaw (_k x y : List Bool) : Bool := decide (decodeNat x < decodeNat y)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF edgeOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    pairsRaw (firstFrame (afterFrame x)) (afterFrame (afterFrame (afterFrame w))) &&
    all2 chainRaw [] (afterFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame (afterFrame w)) ++ delimit (bitEncode sentinel))) &&
    frameCountEq (firstFrame w) (firstFrame (afterFrame w)) &&
    !decide (decodeNat (firstFrame w) < decodeNat (afterFrame (afterFrame x))) &&
    all2 decRaw [] (firstFrame (afterFrame w))
      (afterFrame (firstFrame (afterFrame w) ++ delimit (bitEncode (0 : ℕ)))) &&
    allF tagOkRaw (afterFrame (afterFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    ((frameCountEq (firstFrame x) (firstFrame (afterFrame (afterFrame w))) &&
        all2 incRaw [] (firstFrame (afterFrame (afterFrame w)))
          (afterFrame (firstFrame (afterFrame (afterFrame w)) ++ delimit (firstFrame x))) &&
        allF isEndRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame w)))) ||
      allF noWrapRaw [] (afterFrame (afterFrame (afterFrame w))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCutInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_nil : decodeNat [] = 0 := (decodeNat_eq_zero_iff []).mpr rfl

private theorem nat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem data_fields {s : List Bool} {t : Data} (h : bitDecode s = some t) :
    decodeNat (firstFrame s) = t.1 ∧ decodeNat (firstFrame (afterFrame s)) = t.2.1 ∧
      decodeNat (afterFrame (afterFrame s)) = t.2.2 := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  exact ⟨nat_of_decode h₁, nat_of_decode h₃, nat_of_decode h₄⟩

private theorem entry_fields {c : List Bool} {γ : Entry} (h : bitDecode c = some γ) :
    bitDecode (α := Data) (firstFrame c) = some γ.1 ∧
      bitDecode (α := Data) (firstFrame (afterFrame c)) = some γ.2.1 ∧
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

private theorem dataEqRaw_eq {s t : List Bool} {σ τ : Data} (hs : bitDecode s = some σ)
    (ht : bitDecode t = some τ) : dataEqRaw s t = dataEq σ τ := by
  obtain ⟨h₁, h₂, h₃⟩ := data_fields hs
  obtain ⟨h₅, h₆, h₇⟩ := data_fields ht
  simp only [dataEqRaw, dataEq, h₁, h₂, h₃, h₅, h₆, h₇]

private theorem meetsRaw_eq {s t : List Bool} {σ τ : Data} (hs : bitDecode s = some σ)
    (ht : bitDecode t = some τ) : meetsRaw s t = meetsB σ τ := by
  obtain ⟨h₁, h₂, -⟩ := data_fields hs
  obtain ⟨h₅, h₆, -⟩ := data_fields ht
  simp only [meetsRaw, onArcRaw, meetsB, onArcB, h₁, h₂, h₅, h₆]

private theorem crossRaw_eq {c : List Bool} {γ : Entry} (hc : bitDecode c = some γ) :
    crossRaw c = crossD γ.1 γ.2.1 := by
  obtain ⟨hh, hv, -⟩ := entry_fields hc
  obtain ⟨-, -, h₃⟩ := data_fields hh
  obtain ⟨-, -, h₆⟩ := data_fields hv
  simp only [crossRaw, crossD, h₃, h₆, decodeNat_nil]

private theorem endOkRaw_eq {Er v r w s : List Bool} {E : Edges} {ν ω : ℕ} {ρ σ : Data}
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
  simp only [endOkRaw, endOk, hv, hw, hi, dataEqRaw_eq hr hs, meetsRaw_eq hr hs]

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

private theorem outerRaw_eq {Er Cr e c : List Bool} {E : Edges} {C : List Entry}
    {ε : ℕ × ℕ} {γ : Entry} (hE : bitDecode Er = some E) (hC : bitDecode Cr = some C)
    (he : bitDecode e = some ε) (hc : bitDecode c = some γ) :
    outerRaw (delimit Er ++ Cr) e c =
      (decide (E.length = C.length) && (E.zip C).all fun q => pairOk E ε γ q.1 q.2) := by
  simp only [outerRaw, firstFrame_delimit, afterFrame_delimit]
  exact all2_decode hE hC fun e' c' ε' γ' he' hc' => by
    simp only [innerRaw, firstFrame_delimit, afterFrame_delimit]
    exact pairOkRaw_eq hE he hc he' hc'

private theorem pairsRaw_eq {Er Cr : List Bool} {E : Edges} {C : List Entry}
    (hE : bitDecode Er = some E) (hC : bitDecode Cr = some C) :
    pairsRaw Er Cr = pairsOk E C := by
  rw [pairsRaw, all2_decode hE hC fun e c ε γ he hc => outerRaw_eq hE hC he hc]
  rfl

private theorem decode_after_append {α : Type} [BitstringEncoding α] {x p : List Bool}
    {C : List α} {d : α} (hx : bitDecode x = some C) (hp : bitDecode p = some d) :
    bitDecode (α := List α) (afterFrame (x ++ delimit p)) = some (C ++ [d]).tail := by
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
    obtain ⟨c, hc, C', hC', rfl⟩ : ∃ c, bitDecode (α := α) b = some c ∧
        ∃ C', bs.mapM (bitDecode (α := α)) = some C' ∧ C = c :: C' := by
      cases h₁ : bitDecode (α := α) b <;>
        cases h₂ : bs.mapM (bitDecode (α := α)) <;> simp_all
    have he : ((b :: bs).map delimit).flatten ++ delimit p =
        delimit b ++ ((bs ++ [p]).map delimit).flatten := by simp
    rw [he, afterFrame_delimit]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    simp [hC', hp]

private theorem chain_len {α : Type} (l : List α) (s : α) :
    decide (l.length = (l ++ [s]).tail.length) = true := by
  simp

private theorem checkRaw_eq {x w : List Bool} {i : MaxCutInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨m, D, V, C⟩ := c
  obtain ⟨hn, hEK⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hEK
  obtain ⟨hm, hDVC⟩ := decode_pair_fields hw
  obtain ⟨hD, hVC⟩ := decode_pair_fields hDVC
  obtain ⟨hV, hC⟩ := decode_pair_fields hVC
  have hs : bitDecode (α := Entry) (bitEncode sentinel) = some sentinel := bitDecode_bitEncode _
  have h0 : bitDecode (α := ℕ) (bitEncode (0 : ℕ)) = some 0 := bitDecode_bitEncode _
  simp only [checkRaw, check]
  rw [allF_decode (Q := edgeOk n) hE fun e ε he => by
      obtain ⟨h₁, h₂⟩ := edge_fields he
      simp only [edgeOkRaw, h₁, h₂, edgeOk, nat_of_decode hn],
    pairsRaw_eq hE hC,
    all2_decode (Q := fun γ δ : Entry => decide (δ.2.2 < γ.2.2)) hC (decode_after_append hC hs)
      fun c c' γ γ' hc hc' => by
        simp only [chainRaw, (entry_fields hc).2.2, (entry_fields hc').2.2],
    frameCountEq_decode hD,
    all2_decode (Q := fun a b : ℕ => decide (b < a)) hD (decode_after_append hD h0)
      fun a b α β ha hb => by simp only [decRaw, nat_of_decode ha, nat_of_decode hb],
    allF_decode (Q := tagOk C) hD fun d δ hd => by
      simp only [tagOkRaw]
      rw [anyF_decode (Q := fun c => decide (c.2.2 = δ) && crossD c.1 c.2.1) hC]
      · rfl
      · intro c γ hc
        simp only [tagRaw, (entry_fields hc).2.2, nat_of_decode hd, crossRaw_eq hc],
    frameCountEq_decode hV,
    all2_decode (Q := fun a b : ℕ => decide (a < b)) hV (decode_after_append hV hn)
      fun a b α β ha hb => by simp only [incRaw, nat_of_decode ha, nat_of_decode hb],
    allF_decode (Q := isEnd E) hV fun v ν hv => by
      simp only [isEndRaw]
      rw [anyF_decode (Q := fun e => decide (e.1 = ν) || decide (e.2 = ν)) hE]
      · rfl
      · intro e ε he
        obtain ⟨h₁, h₂⟩ := edge_fields he
        simp only [activeRaw, h₁, h₂, nat_of_decode hv],
    allF_decode (Q := noWrap) hC fun c γ hc => by
      obtain ⟨hh, hv, -⟩ := entry_fields hc
      obtain ⟨h₁, h₂, -⟩ := data_fields hh
      obtain ⟨h₄, h₅, -⟩ := data_fields hv
      simp only [noWrapRaw, noWrap, h₁, h₂, h₄, h₅]]
  simp only [chain_len, Bool.true_and, nat_of_decode hn, nat_of_decode hK, nat_of_decode hm,
    decodeNat_nil]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : MaxCutInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MaxCutInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyOnArc {a b p : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hp : IsPolyTime p) :
    IsPolyTime fun s => onArcRaw (a s) (b s) (p s) :=
  polyIteB (polyNatLt hb ha)
    (combine Bool.or (polyNotB (polyNatLt hp ha)) (polyNotB (polyNatLt hb hp)))
    (combine Bool.and (polyNotB (polyNatLt hp ha)) (polyNotB (polyNatLt hb hp)))

private theorem polyMeets {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => meetsRaw (P s) (Q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.or (polyOnArc (hP.comp hF) ((hP.comp hA).comp hF) (hQ.comp hF))
    (polyOnArc (hQ.comp hF) ((hQ.comp hA).comp hF) (hP.comp hF))

private theorem polyDataEq {P Q : List Bool → List Bool} (hP : IsPolyTime P)
    (hQ : IsPolyTime Q) : IsPolyTime fun s => dataEqRaw (P s) (Q s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyNatEq (hP.comp hF) (hQ.comp hF))
    (polyNatEq ((hP.comp hA).comp hF) ((hQ.comp hA).comp hF)))
    (polyNatEq ((hP.comp hA).comp hA) ((hQ.comp hA).comp hA))

private theorem polyEndOk {E v r w s : List Bool → List Bool} (hE : IsPolyTime E)
    (hv : IsPolyTime v) (hr : IsPolyTime r) (hw : IsPolyTime w) (hs : IsPolyTime s) :
    IsPolyTime fun t => endOkRaw (E t) (v t) (r t) (w t) (s t) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMatch : IsPolyTime fun s => adjMatchRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  exact polyIteB (polyNatEq hv hw) (polyDataEq hr hs)
    (combine (· == ·) (polyAnyF hMatch (polyPack hv hw) hE) (polyMeets hr hs))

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
  have hNil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hEdge : IsPolyTime fun s => edgeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (hA.comp hF) hF)
      (polyNatLt (hA.comp hA) hF)) (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (((hA.comp hA).comp hA).comp hA) (((hA.comp hF).comp hA).comp hA)
  have hDec : IsPolyTime fun s => decRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hA) (hA.comp hF)
  have hInc : IsPolyTime fun s => incRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hCross : ∀ {c : List Bool → List Bool}, IsPolyTime c →
      IsPolyTime fun s => crossRaw (c s) :=
    fun hc => combine (· != ·) (polyNatEq (((hc.comp hF).comp hA).comp hA) hNil)
      (polyNatEq ((((hc.comp hA).comp hF).comp hA).comp hA) hNil)
  have hTag : IsPolyTime fun s => tagRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq ((hA.comp hA).comp hA) hF) (hCross hA)
  have hTagOk : IsPolyTime fun s => tagOkRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hTag hA hF
  have hActive : IsPolyTime fun s => activeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hA.comp hF) hF) (polyNatEq (hA.comp hA) hF)
  have hIsEnd : IsPolyTime fun s => isEndRaw (firstFrame s) (afterFrame s) :=
    polyAnyF hActive hA hF
  have hNoWrap : IsPolyTime fun s => noWrapRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNotB (polyNatLt (((hA.comp hF).comp hA).comp hF) ((hA.comp hF).comp hF)))
      (polyNotB (polyNatLt ((((hA.comp hA).comp hF).comp hA).comp hF)
        (((hA.comp hA).comp hF).comp hF)))
  have hn := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hm := hW.comp hF
  have hD := (hW.comp hA).comp hF
  have hV := ((hW.comp hA).comp hA).comp hF
  have hC := ((hW.comp hA).comp hA).comp hA
  have happ := @Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hEdge hn hE) (polyNatLt hNil hK)) (polyPairs hE hC))
      (polyAll2 hChain hNil hC ((happ hC (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        (delimit (bitEncode sentinel)))).comp hA)))
      (polyFrameCountEq hm hD)) (polyNotB (polyNatLt hm hK)))
      (polyAll2 hDec hNil hD ((happ hD (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
        (delimit (bitEncode (0 : ℕ))))).comp hA)))
      (polyAllF hTagOk hC hD))
    (combine Bool.or (combine Bool.and (combine Bool.and (polyFrameCountEq hn hV)
      (polyAll2 hInc hNil hV ((happ hV
        (hn.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)).comp hA)))
      (polyAllF hIsEnd hE hV))
      (polyAllF hNoWrap hNil hC))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hdata : PolyDecodable Data :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hinst : PolyDecodable MaxCutInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list
          (polyDecodable_prod hdata (polyDecodable_prod hdata polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

end Helpers

/-- **SIMPLE MAX CUT for circular-arc graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutCircularArc_mem_NP :
    simpleMaxCutCircularArcDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none =>
    simp [simpleMaxCutCircularArcDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [simpleMaxCutCircularArcDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := exists_cert hx hw hf
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      rw [verify_of_decode hx (bitDecode_bitEncode _)]
      exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc
