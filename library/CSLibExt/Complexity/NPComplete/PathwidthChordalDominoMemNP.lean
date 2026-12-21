/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# PATHWIDTH OF CHORDAL DOMINOES is in NP

The vertex count is binary, so the certificate never lists all vertices. Chordality is certified
without an elimination order. For a vertex `v` with nonadjacent neighbours `a` and `b`, a set
containing `a` but not `b` is closed under steps to `a`, to `b` and to vertices that are neither
`v` nor adjacent to `v`. Along an induced cycle of length at least `4` through `v`, `a` and `b`,
the rest of the cycle forces `b` into such a set. Conversely, if `b` is reachable from `a` through
these vertices, a shortest such path closes an induced cycle of length at least `4` with `v`.
For the domino condition, two cliques through `v` cover its neighbours with no edge between
their two private parts; the maximal cliques through `v` are then among these two. Isolated
vertices need no entry. The width bound uses the sparse bags of `PathwidthBagCertificates`.

Source:
T. Kloks, D. Kratsch and H. Müller, "Dominoes", Graph-Theoretic Concepts in Computer Science
(WG '94), Lecture Notes in Computer Science 903 (1995), 106-120, doi:10.1007/3-540-59071-4_41;
technical report version: Computing Science Note 94/12, Eindhoven University of Technology
(1994).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open PathwidthChordalGraphs (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open PathwidthBagCertificates ClosureCertificatesRaw
open SimpleGraph

/-! ### Induced cycles and cliques in a finite graph -/

section Graphs

variable {V : Type*} {G : SimpleGraph V}

/- Adjacency in a cycle graph read on positions. -/
private theorem cyc_adj {k : ℕ} (hk : 3 ≤ k) (s t : Fin k) :
    (cycleGraph k).Adj s t ↔ s.val + 1 = t.val ∨ t.val + 1 = s.val ∨
      (s.val + 1 = k ∧ t.val = 0) ∨ (t.val + 1 = k ∧ s.val = 0) := by
  rw [cycleGraph_adj']
  have h := Fin.coe_int_sub_eq_ite s t
  have h' := Fin.coe_int_sub_eq_ite t s
  split_ifs at h h' <;> omega

/- The vertices a path from `a` to `b` may use when it avoids `v` and its other neighbours. -/
private def Allowed (G : SimpleGraph V) (v a b : V) : Set V :=
  {y | y = a ∨ y = b ∨ (y ≠ v ∧ ¬G.Adj v y)}

/- A shortest path from `a` to `b` among the allowed vertices closes an induced cycle with `v`. -/
private theorem hole_of_reachable {v a b : V} (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : a ≠ b) (nab : ¬G.Adj a b)
    (r : (G.induce (Allowed G v a b)).Reachable ⟨a, Or.inl rfl⟩ ⟨b, Or.inr (Or.inl rfl)⟩) :
    ∃ k, 4 ≤ k ∧ (cycleGraph k).IsIndContained G := by
  classical
  obtain ⟨p, hp⟩ := r.exists_walk_length_eq_dist
  set m := p.length with hm
  let w : ℕ → V := fun j => (p.getVert j).val
  have short : ∀ q : (G.induce (Allowed G v a b)).Walk ⟨a, Or.inl rfl⟩ ⟨b, Or.inr (Or.inl rfl)⟩,
      m ≤ q.length := fun q => hp ▸ dist_le q
  have w0 : w 0 = a := by simp [w]
  have wm : w m = b := by simp [w, hm]
  have step : ∀ j < m, G.Adj (w j) (w (j + 1)) := fun j hj => p.adj_getVert_succ hj
  have chord : ∀ i j, i + 2 ≤ j → j ≤ m → ¬G.Adj (w i) (w j) := by
    intro i j hij hjm h
    have h' : (G.induce (Allowed G v a b)).Adj (p.getVert i) (p.getVert j) := h
    have := short ((p.take i).append (Walk.cons h' (p.drop j)))
    simp only [Walk.length_append, Walk.take_length, Walk.length_cons, Walk.drop_length] at this
    omega
  have inj : ∀ i j, i < j → j ≤ m → w i ≠ w j := by
    intro i j hij hjm h
    have h' : p.getVert i = p.getVert j := Subtype.ext h
    have := short ((p.take i).append ((p.drop j).copy h'.symm rfl))
    simp only [Walk.length_append, Walk.take_length, Walk.length_copy, Walk.drop_length] at this
    omega
  have m2 : 2 ≤ m := by
    by_contra hlt
    rcases (show m = 0 ∨ m = 1 by omega) with h | h
    · exact hab (w0.symm.trans (by rw [← wm, h]))
    · have := step 0 (by omega)
      rw [w0, show (0 + 1 : ℕ) = m by omega, wm] at this
      exact nab this
  have hv : ∀ j ≤ m, w j ≠ v ∧ (G.Adj v (w j) ↔ j = 0 ∨ j = m) := by
    intro j hj
    rcases (p.getVert j).property with h | h | ⟨h1, h2⟩
    · have hj0 : j = 0 := by
        by_contra hne
        exact inj 0 j (by omega) hj (w0.trans h.symm)
      subst hj0
      exact ⟨fun e => hva.ne (e.symm.trans h), by
        simp only [true_or, iff_true]; rw [show w 0 = a from h]; exact hva⟩
    · have hjm : j = m := by
        by_contra hne
        exact inj j m (by omega) le_rfl (h.trans wm.symm)
      subst hjm
      exact ⟨fun e => hvb.ne (e.symm.trans h), by
        simp only [or_true, iff_true]; rw [show w m = b from h]; exact hvb⟩
    · refine ⟨h1, iff_of_false h2 ?_⟩
      rintro (rfl | rfl)
      · exact h2 (by rw [show ((p.getVert 0 : _) : V) = a from w0]; exact hva)
      · exact h2 (by rw [show ((p.getVert m : _) : V) = b from wm]; exact hvb)
  let φ : ℕ → V := fun t => if t = 0 then v else w (t - 1)
  have adj : ∀ s t, s < m + 2 → t < m + 2 → (G.Adj (φ s) (φ t) ↔
      s + 1 = t ∨ t + 1 = s ∨ (s + 1 = m + 2 ∧ t = 0) ∨ (t + 1 = m + 2 ∧ s = 0)) := by
    intro s t hs ht
    have z : ∀ x : ℕ, x + 1 = 0 ↔ False := fun x => iff_false_intro (Nat.add_one_ne_zero x)
    rcases s with _ | s <;> rcases t with _ | t
    · simp only [φ, ite_true, SimpleGraph.irrefl, false_iff]; omega
    · simp only [φ, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [(hv t (by omega)).2]
      simp only [and_false, and_true, false_or]
      omega
    · simp only [φ, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [G.adj_comm, (hv s (by omega)).2]
      simp only [and_false, and_true, false_or, or_false]
      omega
    · simp only [φ, ite_false, Nat.add_sub_cancel, z, and_false, or_false]
      constructor
      · intro h
        by_contra hne
        rcases lt_trichotomy s t with hst | rfl | hst
        · exact chord s t (by omega) (by omega) h
        · exact G.irrefl h
        · exact chord t s (by omega) (by omega) h.symm
      · intro h
        rcases (show s + 1 = t ∨ t + 1 = s by omega) with h | h
        · rw [← h]; exact step s (by omega)
        · rw [← h]; exact (step t (by omega)).symm
  have injφ : ∀ s t, s < m + 2 → t < m + 2 → φ s = φ t → s = t := by
    intro s t hs ht h
    rcases s with _ | s <;> rcases t with _ | t
    · rfl
    · simp only [φ, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
      exact ((hv t (by omega)).1 h.symm).elim
    · simp only [φ, ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
      exact ((hv s (by omega)).1 h).elim
    · simp only [φ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at h
      rcases lt_trichotomy s t with hst | rfl | hst
      · exact (inj s t hst (by omega) h).elim
      · rfl
      · exact (inj t s hst (by omega) h.symm).elim
  refine ⟨m + 2, by omega, ⟨{ toFun := fun t => φ t.val, inj' := ?_, map_rel_iff' := ?_ }⟩⟩
  · intro s t h
    exact Fin.ext (injφ s t s.isLt t.isLt h)
  · intro s t
    change G.Adj (φ s) (φ t) ↔ _
    rw [adj s t s.isLt t.isLt, cyc_adj (by omega)]

/- Along an induced cycle, every vertex after the first lies in any closed set containing the
second vertex. -/
private theorem no_hole {k : ℕ} (hk : 4 ≤ k) (f : cycleGraph k ↪g G)
    (sep : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → ¬G.Adj a b →
      ∃ S : Set V, a ∈ S ∧ b ∉ S ∧ ∀ x y, x ∈ S → G.Adj x y → y ∈ Allowed G v a b → y ∈ S) :
    False := by
  have cadj (s t : ℕ) (hs : s < k) (ht : t < k) : G.Adj (f ⟨s, hs⟩) (f ⟨t, ht⟩) ↔
      s + 1 = t ∨ t + 1 = s ∨ (s + 1 = k ∧ t = 0) ∨ (t + 1 = k ∧ s = 0) := by
    rw [f.map_rel_iff, cyc_adj (by omega)]
  have finj (s t : ℕ) (hs : s < k) (ht : t < k) : f ⟨s, hs⟩ = f ⟨t, ht⟩ ↔ s = t := by
    rw [f.injective.eq_iff, Fin.mk.injEq]
  obtain ⟨S, ha, hb, hS⟩ := sep (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f ⟨k - 1, by omega⟩)
    ((cadj _ _ _ _).mpr (by omega)) ((cadj _ _ _ _).mpr (by omega))
    (fun h => by have := (finj _ _ _ _).mp h; omega)
    (fun h => by have := (cadj _ _ _ _).mp h; omega)
  have run : ∀ j (hj : j + 1 < k), f ⟨j + 1, hj⟩ ∈ S := by
    intro j
    induction j with
    | zero => exact fun _ => ha
    | succ j ih =>
      intro hj
      refine hS _ _ (ih (by omega)) ((cadj _ _ _ _).mpr (by omega)) ?_
      by_cases hlast : j + 2 = k - 1
      · exact Or.inr (Or.inl (by simp only [finj]; omega))
      · refine Or.inr (Or.inr ⟨fun h => by have := (finj _ _ _ _).mp h; omega, fun h => ?_⟩)
        have := (cadj _ _ _ _).mp h
        omega
  have := run (k - 2) (by omega)
  exact hb (by convert this using 3; omega)

/- A graph has no induced cycle of length at least `4` exactly when for every vertex `v` and
nonadjacent distinct neighbours `a`, `b`, some set contains `a`, misses `b` and is closed under
moves to allowed vertices. -/
private theorem holeFree_iff :
    (∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained G) ↔
      ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → ¬G.Adj a b →
        ∃ S : Set V, a ∈ S ∧ b ∉ S ∧ ∀ x y, x ∈ S → G.Adj x y → y ∈ Allowed G v a b → y ∈ S := by
  constructor
  · intro free v a b hva hvb hab nab
    refine ⟨{x | ∃ hx : x ∈ Allowed G v a b,
      (G.induce (Allowed G v a b)).Reachable ⟨a, Or.inl rfl⟩ ⟨x, hx⟩},
      ⟨Or.inl rfl, Reachable.refl _⟩, ?_, ?_⟩
    · rintro ⟨_, r⟩
      obtain ⟨k, hk, h⟩ := hole_of_reachable hva hvb hab nab r
      exact free k hk h
    · rintro x y ⟨hx, r⟩ hxy hy
      exact ⟨hy, r.trans (Adj.reachable (show (G.induce (Allowed G v a b)).Adj ⟨x, hx⟩ ⟨y, hy⟩
        from hxy))⟩
  · rintro sep k hk ⟨f⟩
    exact no_hole hk f sep

/- At most two maximal cliques contain `v` exactly when two cliques containing `v` cover its
neighbours and no edge joins a vertex of only the first to a vertex of only the second. -/
private theorem domino_iff [Finite V] (v : V) :
    {s : Set V | Maximal G.IsClique s ∧ v ∈ s}.ncard ≤ 2 ↔
      ∃ A B : Set V, G.IsClique A ∧ G.IsClique B ∧ v ∈ A ∧ v ∈ B ∧
        (∀ u, G.Adj v u → u ∈ A ∨ u ∈ B) ∧
        ∀ x ∈ A, ∀ y ∈ B, x ∉ B → y ∉ A → ¬G.Adj x y := by
  classical
  constructor
  · intro h
    have ext (C : Set V) (hC : G.IsClique C) (hv : v ∈ C) :
        ∃ M ∈ {s : Set V | Maximal G.IsClique s ∧ v ∈ s}, C ⊆ M := by
      obtain ⟨M, hCM, hM⟩ := Finite.exists_le_maximal (p := G.IsClique) hC
      exact ⟨M, ⟨hM, hCM hv⟩, hCM⟩
    obtain ⟨M₀, hM₀, -⟩ := ext {v} (isClique_singleton v) rfl
    set Ms := {s : Set V | Maximal G.IsClique s ∧ v ∈ s} with hMs
    have two : ∃ A B, A ∈ Ms ∧ B ∈ Ms ∧ ∀ M ∈ Ms, M = A ∨ M = B := by
      have hpos : 0 < Ms.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨M₀, hM₀⟩
      rcases (show Ms.ncard = 1 ∨ Ms.ncard = 2 by omega) with h1 | h2
      · obtain ⟨A, hA⟩ := Set.ncard_eq_one.mp h1
        have hAm : A ∈ Ms := by rw [hA]; rfl
        exact ⟨A, A, hAm, hAm, fun M hM => Or.inl (by rw [hA] at hM; exact hM)⟩
      · obtain ⟨A, B, -, hAB⟩ := Set.ncard_eq_two.mp h2
        refine ⟨A, B, by rw [hAB]; exact Or.inl rfl, by rw [hAB]; exact Or.inr rfl, fun M hM => ?_⟩
        rw [hAB] at hM
        exact hM
    obtain ⟨A, B, hA, hB, hall⟩ := two
    refine ⟨A, B, hA.1.prop, hB.1.prop, hA.2, hB.2, ?_, ?_⟩
    · intro u hu
      obtain ⟨M, hM, hsub⟩ := ext {v, u} (isClique_pair.mpr fun _ => hu) (Or.inl rfl)
      rcases hall M hM with rfl | rfl
      · exact Or.inl (hsub (Or.inr rfl))
      · exact Or.inr (hsub (Or.inr rfl))
    · intro x hx y hy hxB hyA hxy
      have hxv : v ≠ x := fun e => hxB (e ▸ hB.2)
      have hyv : v ≠ y := fun e => hyA (e ▸ hA.2)
      have hC : G.IsClique {v, x, y} := by
        rw [isClique_insert, isClique_pair]
        refine ⟨fun _ => hxy, ?_⟩
        rintro z (rfl | rfl) hz
        · exact hA.1.prop hA.2 hx hz
        · exact hB.1.prop hB.2 hy hz
      obtain ⟨M, hM, hsub⟩ := ext _ hC (Or.inl rfl)
      rcases hall M hM with rfl | rfl
      · exact hyA (hsub (Or.inr (Or.inr rfl)))
      · exact hxB (hsub (Or.inr (Or.inl rfl)))
  · rintro ⟨A, B, hA, hB, hvA, hvB, cover, sep⟩
    have sub : {s : Set V | Maximal G.IsClique s ∧ v ∈ s} ⊆ {A, B} := by
      rintro M ⟨hM, hvM⟩
      have side : M ⊆ A ∨ M ⊆ B := by
        by_contra hno
        simp only [not_or, Set.not_subset] at hno
        obtain ⟨⟨x, hxM, hxA⟩, ⟨y, hyM, hyB⟩⟩ := hno
        have hxv : v ≠ x := fun e => hxA (e ▸ hvA)
        have hyv : v ≠ y := fun e => hyB (e ▸ hvB)
        have hxB := (cover x (hM.prop hvM hxM hxv)).resolve_left hxA
        have hyA := (cover y (hM.prop hvM hyM hyv)).resolve_right hyB
        have hxy : x ≠ y := fun e => hxA (e ▸ hyA)
        exact sep y hyA x hxB hyB hxA (hM.prop hyM hxM hxy.symm)
      rcases side with h | h
      · exact Or.inl (hM.eq_of_subset hA h)
      · exact Or.inr (hM.eq_of_subset hB h)
    calc _ ≤ ({A, B} : Set (Set V)).ncard := Set.ncard_le_ncard sub (Set.toFinite _)
      _ ≤ ({B} : Set (Set V)).ncard + 1 := Set.ncard_insert_le _ _
      _ = 2 := by rw [Set.ncard_singleton]

end Graphs

/-! ### Certificate checks on decoded lists -/

private abbrev SepRow := ℕ × ℕ × ℕ × List ℕ
private abbrev DomRow := ℕ × List ℕ × List ℕ
private abbrev Certificate :=
  List (ℕ × ℕ) × List SepRow × List DomRow × List (ℕ × List ℕ)

/- `a` and `b` form an edge of the list, in either order. -/
private def joined (es : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ es) || decide ((b, a) ∈ es)

/- `y` is `a`, `b`, or neither `v` nor joined to `v`. -/
private def allowed (es : List (ℕ × ℕ)) (v a b y : ℕ) : Bool :=
  decide (y = a) || decide (y = b) || (!decide (y = v) && !joined es v y)

/- The step from `x` to `y` keeps the set of the row `(v, a, b, S)` closed. -/
private def closedStep (es : List (ℕ × ℕ)) (r : SepRow) (x y : ℕ) : Bool :=
  !decide (x ∈ r.2.2.2) || !allowed es r.1 r.2.1 r.2.2.1 y || decide (y ∈ r.2.2.2)

/- The set `S` of the row `(v, a, b, S)` contains `a`, misses `b` and is closed under the steps
along edges. -/
private def sepRowOK (es : List (ℕ × ℕ)) (r : SepRow) : Bool :=
  decide (r.2.1 ∈ r.2.2.2) && !decide (r.2.2.1 ∈ r.2.2.2) &&
    es.all fun g => closedStep es r g.1 g.2 && closedStep es r g.2 g.1

/- Two edges `(v, a)` and `(v', b)` sharing `v = v'` with `a`, `b` distinct and not joined have a
row `(v, a, b, S)`. -/
private def wedgeOK (es : List (ℕ × ℕ)) (C : List SepRow) (v a v' b : ℕ) : Bool :=
  !decide (v = v') || decide (a = b) || joined es a b ||
    C.any fun r => decide (r.1 = v) && decide (r.2.1 = a) && decide (r.2.2.1 = b)

private def pairOK (es : List (ℕ × ℕ)) (C : List SepRow) (e f : ℕ × ℕ) : Bool :=
  wedgeOK es C e.1 e.2 f.1 f.2 && wedgeOK es C e.1 e.2 f.2 f.1 &&
    wedgeOK es C e.2 e.1 f.1 f.2 && wedgeOK es C e.2 e.1 f.2 f.1

private def sepOK (es : List (ℕ × ℕ)) (C : List SepRow) : Bool :=
  (es.all fun e => es.all fun f => pairOK es C e f) && C.all (sepRowOK es)

private def cliqueOK (es : List (ℕ × ℕ)) (A : List ℕ) : Bool :=
  A.all fun x => A.all fun y => decide (x = y) || joined es x y

private def coverStep (r : DomRow) (x y : ℕ) : Bool :=
  !decide (x = r.1) || decide (y ∈ r.2.1) || decide (y ∈ r.2.2)

/- The row `(v, A, B)` gives two cliques through `v` covering its neighbours, with no edge
between `A \ B` and `B \ A`. -/
private def domRowOK (es : List (ℕ × ℕ)) (r : DomRow) : Bool :=
  decide (r.1 ∈ r.2.1) && decide (r.1 ∈ r.2.2) && cliqueOK es r.2.1 && cliqueOK es r.2.2 &&
    (es.all fun e => coverStep r e.1 e.2 && coverStep r e.2 e.1) &&
    r.2.1.all fun x => r.2.2.all fun y =>
      decide (x ∈ r.2.2) || decide (y ∈ r.2.1) || !joined es x y

private def domOK (es : List (ℕ × ℕ)) (D : List DomRow) : Bool :=
  (es.all fun e => D.any (fun r => decide (r.1 = e.1)) && D.any (fun r => decide (r.1 = e.2))) &&
    D.all (domRowOK es)

/- Check the simple edge list with `n` colours, positivity of the bound, the separating sets,
the domino rows and the sparse bags. -/
private def check (i : PathwidthChordalGraphsInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2.1 c.1 && decide (0 < i.2.2) &&
    sepOK i.2.1 c.2.1 && domOK i.2.1 c.2.2.1 && bagsOK i.2.1 i.2.2 c.2.2.2

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ joined es u v = true := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, joined]

private theorem edge_of_adj {n K : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n}
    (h : (Graph (n, es, K)).Adj u v) :
    ∃ e ∈ es, (e.1 = u.val ∧ e.2 = v.val) ∨ (e.2 = u.val ∧ e.1 = v.val) := by
  obtain ⟨-, h⟩ := graph_adj.mp h
  simp only [joined, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem joined_comm (es : List (ℕ × ℕ)) (a b : ℕ) : joined es a b = joined es b a := by
  simp only [joined, Bool.or_comm]

private theorem joined_of_mem {es : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es) :
    joined es e.1 e.2 = true := by
  simp [joined, he]

private theorem holeFree_of_sepOK {n K : ℕ} {es : List (ℕ × ℕ)} {C : List SepRow}
    (h : sepOK es C = true) :
    ∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained (Graph (n, es, K)) := by
  simp only [sepOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hp, hr⟩ := h
  refine holeFree_iff.mpr fun v a b hva hvb hab nab => ?_
  have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have nab' : joined es a b = false := by
    rw [graph_adj] at nab
    simpa [hab] using nab
  have hw : wedgeOK es C v a v b = true := by
    obtain ⟨e, he, he'⟩ := edge_of_adj hva
    obtain ⟨f, hf, hf'⟩ := edge_of_adj hvb
    have := hp e he f hf
    simp only [pairOK, Bool.and_eq_true] at this
    obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := this
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hf' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h1, h2, h3, h4] at w1
    · rwa [h1, h2, h3, h4] at w2
    · rwa [h1, h2, h3, h4] at w3
    · rwa [h1, h2, h3, h4] at w4
  simp only [wedgeOK, decide_true, Bool.not_true, Bool.false_or, hab', decide_false, nab',
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨r, hrC, ⟨hr1, hr2⟩, hr3⟩ := hw
  have hrow := hr r hrC
  simp only [sepRowOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at hrow
  obtain ⟨⟨haS, hbS⟩, hcl⟩ := hrow
  refine ⟨{x | x.val ∈ r.2.2.2}, by simpa [hr2] using haS, by simpa [hr3] using hbS, ?_⟩
  intro x y hx hxy hy
  have hal : allowed es r.1 r.2.1 r.2.2.1 y.val = true := by
    rw [hr1, hr2, hr3]
    rcases hy with rfl | rfl | ⟨h1, h2⟩
    · simp [allowed]
    · simp [allowed]
    · have h1' : y.val ≠ v.val := fun e => h1 (Fin.ext e)
      have h2' : joined es v y = false := by
        rw [graph_adj] at h2
        simpa [Ne.symm h1] using h2
      simp [allowed, h1', h2']
  obtain ⟨g, hg, hg'⟩ := edge_of_adj hxy
  have := hcl g hg
  simp only [closedStep, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  change x.val ∈ r.2.2.2 at hx
  change y.val ∈ r.2.2.2
  rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at this
    rcases this.1 with (h | h) | h
    · exact (h hx).elim
    · rw [hal] at h; exact (Bool.noConfusion h)
    · exact h
  · rw [h1, h2] at this
    rcases this.2 with (h | h) | h
    · exact (h hx).elim
    · rw [hal] at h; exact (Bool.noConfusion h)
    · exact h

/- The endpoints of the edges, in a list. -/
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.map Prod.fst ++ es.map Prod.snd

private theorem mem_ends {es : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es) :
    e.1 ∈ ends es ∧ e.2 ∈ ends es :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem he),
    List.mem_append_right _ (List.mem_map_of_mem he)⟩

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  simp [ends, two_mul]

private theorem lt_of_mem_ends {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {x : ℕ} (hx : x ∈ ends es) : x < n := by
  simp only [ends, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact (hes e he).1
  · exact (hes e he).2.1

private theorem exists_sepOK {n K : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hfree : ∀ k, 4 ≤ k → ¬(cycleGraph k).IsIndContained (Graph (n, es, K))) :
    ∃ C : List SepRow, sepOK es C = true ∧ C.length ≤ (2 * es.length) ^ 3 ∧
      ∀ r ∈ C, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2.length ≤ 2 * es.length ∧
        ∀ x ∈ r.2.2.2, x < n := by
  classical
  set G := Graph (n, es, K)
  have hsep := holeFree_iff.mp hfree
  have tot : ∀ v a b : Fin n, ∃ S : Set (Fin n), G.Adj v a → G.Adj v b → a ≠ b → ¬G.Adj a b →
      a ∈ S ∧ b ∉ S ∧ ∀ x y, x ∈ S → G.Adj x y → y ∈ Allowed G v a b → y ∈ S := by
    intro v a b
    by_cases hc : G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ ¬G.Adj a b
    · obtain ⟨S, hS⟩ := hsep v a b hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      exact ⟨S, fun _ _ _ _ => hS⟩
    · exact ⟨∅, fun h1 h2 h3 h4 => (hc ⟨h1, h2, h3, h4⟩).elim⟩
  choose S hS using tot
  let P := ends es
  let need : ℕ × ℕ × ℕ → Prop := fun t => ∃ (hv : t.1 < n) (ha : t.2.1 < n) (hb : t.2.2 < n),
    G.Adj ⟨_, hv⟩ ⟨_, ha⟩ ∧ G.Adj ⟨_, hv⟩ ⟨_, hb⟩ ∧ t.2.1 ≠ t.2.2 ∧ ¬G.Adj ⟨_, ha⟩ ⟨_, hb⟩
  let mem : ℕ × ℕ × ℕ → ℕ → Prop := fun t x => ∃ (hv : t.1 < n) (ha : t.2.1 < n)
    (hb : t.2.2 < n) (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ S ⟨_, hv⟩ ⟨_, ha⟩ ⟨_, hb⟩
  let row : ℕ × ℕ × ℕ → SepRow := fun t => (t.1, t.2.1, t.2.2, P.filter fun x => decide (mem t x))
  let T := (P ×ˢ P ×ˢ P).filter fun t => decide (need t)
  have hendsn {x : ℕ} (hx : x ∈ P) : x < n := lt_of_mem_ends hes hx
  have key : ∀ v a v' b, v ∈ P → a ∈ P → b ∈ P → v ≠ a → joined es v a = true →
      v' ≠ b → joined es v' b = true → wedgeOK es (T.map row) v a v' b = true := by
    intro v a v' b hv ha hb hva jva hvb jvb
    simp only [wedgeOK, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    by_cases e1 : v = v'
    · subst e1
      by_cases e2 : a = b
      · exact Or.inl (Or.inl (Or.inr e2))
      by_cases e3 : joined es a b = true
      · exact Or.inl (Or.inr e3)
      refine Or.inr ⟨row (v, a, b), List.mem_map.mpr ⟨(v, a, b), ?_, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hv, List.mem_product.mpr ⟨ha, hb⟩⟩, ?_⟩
      refine decide_eq_true ⟨hendsn hv, hendsn ha, hendsn hb, ?_, ?_, e2, ?_⟩
      · exact graph_adj.mpr ⟨fun h => hva (congrArg Fin.val h), jva⟩
      · exact graph_adj.mpr ⟨fun h => hvb (congrArg Fin.val h), jvb⟩
      · exact fun h => e3 (graph_adj.mp h).2
    · exact Or.inl (Or.inl (Or.inl e1))
  refine ⟨T.map row, ?_, ?_, ?_⟩
  · simp only [sepOK, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun e he f hf => ?_, ?_⟩
    · obtain ⟨he1, he2⟩ := mem_ends he
      obtain ⟨hf1, hf2⟩ := mem_ends hf
      have ne := (hes e he).2.2
      have nf := (hes f hf).2.2
      have je := joined_of_mem he
      have jf := joined_of_mem hf
      have je' : joined es e.2 e.1 = true := by rw [joined_comm]; exact je
      have jf' : joined es f.2 f.1 = true := by rw [joined_comm]; exact jf
      simp only [pairOK, Bool.and_eq_true]
      exact ⟨⟨⟨key _ _ _ _ he1 he2 hf2 ne je nf jf, key _ _ _ _ he1 he2 hf1 ne je (Ne.symm nf) jf'⟩,
        key _ _ _ _ he2 he1 hf2 (Ne.symm ne) je' nf jf⟩,
        key _ _ _ _ he2 he1 hf1 (Ne.symm ne) je' (Ne.symm nf) jf'⟩
    · intro r hr
      obtain ⟨⟨v, a, b⟩, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hP, hneed⟩ := List.mem_filter.mp ht
      obtain ⟨hv, ha, hb, h1, h2, h3, h4⟩ := of_decide_eq_true hneed
      obtain ⟨haS, hbS, hcl⟩ :=
        hS ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩ h1 h2 (fun h => h3 (congrArg Fin.val h)) h4
      obtain ⟨-, haP, -⟩ : v ∈ P ∧ a ∈ P ∧ b ∈ P := by
        simpa only [List.mem_product] using hP
      simp only [sepRowOK, row, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, List.all_eq_true, List.mem_filter]
      refine ⟨⟨⟨haP, hv, ha, hb, ha, haS⟩, ?_⟩, fun g hg => ?_⟩
      · rintro ⟨-, hm⟩
        obtain ⟨_, _, _, hx, hm⟩ := hm
        exact hbS hm
      · have step : ∀ x y, x ∈ P → y ∈ P → x ≠ y → joined es x y = true →
            closedStep es (v, a, b, P.filter fun x => decide (mem (v, a, b) x)) x y = true := by
          intro x y hx hy hxy jxy
          simp only [closedStep, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, List.mem_filter]
          by_cases hxS : x ∈ P ∧ mem (v, a, b) x
          · by_cases hal : allowed es v a b y = true
            · right
              refine ⟨hy, hv, ha, hb, hendsn hy, ?_⟩
              obtain ⟨_, _, _, hxn, hxm⟩ := hxS.2
              refine hcl ⟨x, hxn⟩ ⟨y, hendsn hy⟩ hxm
                (graph_adj.mpr ⟨fun h => hxy (congrArg Fin.val h), jxy⟩) ?_
              simp only [allowed, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not] at hal
              rcases hal with (rfl | rfl) | ⟨hyv, hj⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · refine Or.inr (Or.inr ⟨fun h => hyv (congrArg Fin.val h), fun h => ?_⟩)
                rw [(graph_adj.mp h).2] at hj
                exact Bool.noConfusion hj
            · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hal))
          · exact Or.inl (Or.inl hxS)
        obtain ⟨hg1, hg2⟩ := mem_ends hg
        have ng := (hes g hg).2.2
        have jg := joined_of_mem hg
        exact ⟨step _ _ hg1 hg2 ng jg,
          step _ _ hg2 hg1 (Ne.symm ng) (by rw [joined_comm]; exact jg)⟩
  · rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    simp [List.length_product, P, length_ends, pow_succ, pow_zero, Nat.mul_assoc]
  · intro r hr
    obtain ⟨⟨v, a, b⟩, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨-, hneed⟩ := List.mem_filter.mp ht
    obtain ⟨hv, ha, hb, -⟩ := of_decide_eq_true hneed
    refine ⟨hv, ha, hb, ?_, fun x hx => hendsn (List.mem_filter.mp hx).1⟩
    exact (List.length_filter_le _ _).trans (length_ends es).le

private theorem domino_of_domOK {n K : ℕ} {es : List (ℕ × ℕ)} {D : List DomRow}
    (h : domOK es D = true) (v : Fin n) :
    {s : Set (Fin n) | Maximal (Graph (n, es, K)).IsClique s ∧ v ∈ s}.ncard ≤ 2 := by
  apply (domino_iff v).mpr
  simp only [domOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrow, hok⟩ := h
  by_cases hv : ∃ e ∈ es, e.1 = v.val ∨ e.2 = v.val
  · obtain ⟨r, hr, hr1⟩ : ∃ r ∈ D, r.1 = v.val := by
      obtain ⟨e, he, h | h⟩ := hv
      · obtain ⟨r, hr, e1⟩ := (hrow e he).1
        exact ⟨r, hr, e1.trans h⟩
      · obtain ⟨r, hr, e1⟩ := (hrow e he).2
        exact ⟨r, hr, e1.trans h⟩
    have hd := hok r hr
    simp only [domRowOK, coverStep, cliqueOK, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd
    obtain ⟨⟨⟨⟨⟨hvA, hvB⟩, cA⟩, cB⟩, hcov⟩, hsep⟩ := hd
    have clique : ∀ L : List ℕ, (∀ x ∈ L, ∀ y ∈ L, x = y ∨ joined es x y = true) →
        (Graph (n, es, K)).IsClique {x : Fin n | x.val ∈ L} := by
      intro L hL x hx y hy hxy
      rcases hL _ hx _ hy with e | e
      · exact (hxy (Fin.ext e)).elim
      · exact graph_adj.mpr ⟨hxy, e⟩
    refine ⟨{x | x.val ∈ r.2.1}, {x | x.val ∈ r.2.2}, clique _ cA, clique _ cB,
      show v.val ∈ r.2.1 from hr1 ▸ hvA, show v.val ∈ r.2.2 from hr1 ▸ hvB, ?_, ?_⟩
    · intro u hu
      obtain ⟨g, hg, hg'⟩ := edge_of_adj hu
      rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (hcov g hg).1 with (h | h) | h
        · exact (h (h1.trans hr1.symm)).elim
        · exact Or.inl (show u.val ∈ r.2.1 from h2 ▸ h)
        · exact Or.inr (show u.val ∈ r.2.2 from h2 ▸ h)
      · rcases (hcov g hg).2 with (h | h) | h
        · exact (h (h1.trans hr1.symm)).elim
        · exact Or.inl (show u.val ∈ r.2.1 from h2 ▸ h)
        · exact Or.inr (show u.val ∈ r.2.2 from h2 ▸ h)
    · intro x hx y hy hxB hyA hxy
      rcases hsep _ hx _ hy with (h | h) | h
      · exact hxB h
      · exact hyA h
      · rw [(graph_adj.mp hxy).2] at h
        exact Bool.noConfusion h
  · refine ⟨{v}, {v}, isClique_singleton v, isClique_singleton v, rfl, rfl, ?_, ?_⟩
    · intro u hu
      obtain ⟨g, hg, hg'⟩ := edge_of_adj hu
      exact (hv ⟨g, hg, hg'.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩).elim
    · intro x hx y _ hxB _
      exact (hxB hx).elim

private theorem exists_domOK {n K : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hdom : ∀ v : Fin n,
      {s : Set (Fin n) | Maximal (Graph (n, es, K)).IsClique s ∧ v ∈ s}.ncard ≤ 2) :
    ∃ D : List DomRow, domOK es D = true ∧ D.length ≤ 2 * es.length ∧
      ∀ r ∈ D, r.1 < n ∧ r.2.1.length ≤ 2 * es.length ∧ r.2.2.length ≤ 2 * es.length ∧
        (∀ x ∈ r.2.1, x < n) ∧ ∀ x ∈ r.2.2, x < n := by
  classical
  set G := Graph (n, es, K)
  choose A B hA hB hvA hvB hcov hsep using fun v => (domino_iff (G := G) v).mp (hdom v)
  let P := ends es
  have hendsn {x : ℕ} (hx : x ∈ P) : x < n := lt_of_mem_ends hes hx
  let inA : ℕ → ℕ → Prop := fun v x => ∃ (hv : v < n) (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ A ⟨v, hv⟩
  let inB : ℕ → ℕ → Prop := fun v x => ∃ (hv : v < n) (hx : x < n), (⟨x, hx⟩ : Fin n) ∈ B ⟨v, hv⟩
  let row : ℕ → DomRow := fun v =>
    (v, P.filter fun x => decide (inA v x), P.filter fun x => decide (inB v x))
  refine ⟨P.map row, ?_, by simp [P, length_ends], ?_⟩
  · simp only [domOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    refine ⟨fun e he => ?_, fun r hr => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_ends he
      exact ⟨⟨row e.1, List.mem_map_of_mem h1, rfl⟩, ⟨row e.2, List.mem_map_of_mem h2, rfl⟩⟩
    obtain ⟨v, hvP, rfl⟩ := List.mem_map.mp hr
    have hv := hendsn hvP
    have memA : ∀ x, x ∈ (row v).2.1 ↔ x ∈ P ∧ ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ A ⟨v, hv⟩ := by
      intro x
      simp only [row, List.mem_filter, decide_eq_true_eq, inA]
      exact and_congr_right fun _ => ⟨fun ⟨_, hx, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨hv, hx, h⟩⟩
    have memB : ∀ x, x ∈ (row v).2.2 ↔ x ∈ P ∧ ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ B ⟨v, hv⟩ := by
      intro x
      simp only [row, List.mem_filter, decide_eq_true_eq, inB]
      exact and_congr_right fun _ => ⟨fun ⟨_, hx, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨hv, hx, h⟩⟩
    have hrow1 : (row v).1 = v := rfl
    have clique : ∀ (L : List ℕ) (C : Set (Fin n)), G.IsClique C →
        (∀ x, x ∈ L → ∃ hx : x < n, (⟨x, hx⟩ : Fin n) ∈ C) → cliqueOK es L = true := by
      intro L C hC hL
      simp only [cliqueOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      intro x hx y hy
      by_cases hxy : x = y
      · exact Or.inl hxy
      obtain ⟨hxn, hxC⟩ := hL x hx
      obtain ⟨hyn, hyC⟩ := hL y hy
      exact Or.inr (graph_adj.mp (hC hxC hyC fun h => hxy (congrArg Fin.val h))).2
    simp only [domRowOK, coverStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hrow1]
    refine ⟨⟨⟨⟨⟨(memA v).mpr ⟨hvP, hv, hvA _⟩, (memB v).mpr ⟨hvP, hv, hvB _⟩⟩,
      clique _ _ (hA _) fun x hx => ((memA x).mp hx).2⟩,
      clique _ _ (hB _) fun x hx => ((memB x).mp hx).2⟩, fun e he => ?_⟩, ?_⟩
    · have cover : ∀ x y, y ∈ P → y < n → x ≠ y → joined es x y = true →
          (¬x = v ∨ y ∈ (row v).2.1) ∨ y ∈ (row v).2.2 := by
        intro x y hyP hy hxy jxy
        by_cases hxv : x = v
        · subst hxv
          rcases hcov ⟨_, hv⟩ ⟨y, hy⟩
              (graph_adj.mpr ⟨fun h => hxy (congrArg Fin.val h), jxy⟩) with h | h
          · exact Or.inl (Or.inr ((memA y).mpr ⟨hyP, hy, h⟩))
          · exact Or.inr ((memB y).mpr ⟨hyP, hy, h⟩)
        · exact Or.inl (Or.inl hxv)
      obtain ⟨h1, h2⟩ := mem_ends he
      have ne := (hes e he).2.2
      have je := joined_of_mem he
      exact ⟨cover _ _ h2 (hendsn h2) ne je,
        cover _ _ h1 (hendsn h1) (Ne.symm ne) (by rw [joined_comm]; exact je)⟩
    · intro x hx y hy
      obtain ⟨hxP, hxn, hxA⟩ := (memA x).mp hx
      obtain ⟨hyP, hyn, hyB⟩ := (memB y).mp hy
      by_cases hxB : (⟨x, hxn⟩ : Fin n) ∈ B ⟨v, hv⟩
      · exact Or.inl (Or.inl ((memB x).mpr ⟨hxP, hxn, hxB⟩))
      by_cases hyA : (⟨y, hyn⟩ : Fin n) ∈ A ⟨v, hv⟩
      · exact Or.inl (Or.inr ((memA y).mpr ⟨hyP, hyn, hyA⟩))
      right
      have nadj := hsep _ _ hxA _ hyB hxB hyA
      have hxy : (⟨x, hxn⟩ : Fin n) ≠ ⟨y, hyn⟩ := fun h => hxB (h ▸ hyB)
      by_contra hj
      exact nadj (graph_adj.mpr ⟨hxy, Bool.eq_true_of_not_eq_false hj⟩)
  · intro r hr
    obtain ⟨v, hvP, rfl⟩ := List.mem_map.mp hr
    refine ⟨hendsn hvP, (List.length_filter_le _ _).trans (length_ends es).le,
      (List.length_filter_le _ _).trans (length_ends es).le,
      fun x hx => hendsn (List.mem_filter.mp hx).1, fun x hx => hendsn (List.mem_filter.mp hx).1⟩

private theorem check_sound {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, C, D, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hK⟩, hs⟩, hd⟩, hb⟩ := h
  exact ⟨⟨⟨(GraphColoring.Verification.sound hok).1, holeFree_of_sepOK hs, hK⟩,
    domino_of_domOK hd⟩, feasible_of_bagsOK hb⟩

private theorem check_complete {x : List Bool} {i : PathwidthChordalGraphsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : PathwidthChordalGraphsFeasible i) :
    ∃ c : Certificate, check i c = true ∧ (bitEncode c).length ≤ 1024 * (x.length + 1) ^ 5 := by
  obtain ⟨n, es, K⟩ := i
  have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hw.1.1.2 e he).1, (hw.1.1.2 e he).2.1, (hw.1.1.2 e he).2.2.1⟩
  obtain ⟨R, hR, hlen, hrow⟩ := exists_bagsOK_of_feasible (n := n) (K := K) (es := es) hes' hf
  obtain ⟨C, hC, hClen, hCrow⟩ := exists_sepOK (K := K) hes' hw.1.2.1
  obtain ⟨D, hD, hDlen, hDrow⟩ := exists_domOK (K := K) hes' hw.2
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    have h := (GraphColoring.Graph (n, es, n)).colorable_of_fintype
    rwa [Fintype.card_fin] at h
  obtain ⟨cs, hcs, hc, hb⟩ := GraphColoring.Verification.complete
    (n := n) (K := n) (es := es) hw.1.1 hcol
  refine ⟨(cs, C, D, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hcs, hw.1.2.2⟩, hC⟩, hD⟩, hR⟩
  set L := x.length with hL
  set M := L + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have hMM : M ≤ M ^ 2 := by nlinarith
  have he : es.length ≤ L := decoded_middle_list_length_le hx
  have hn : n.size ≤ L + 1 := by
    obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
    have hs := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [Option.some.inj hp] at hs
    simp only [hL, List.length_append, length_delimit]
    omega
  have hnat (v : ℕ) (hv : v < n) : (bitEncode v).length ≤ M := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hv.le).trans hn
  have hlist (l : List ℕ) (hl : l.length ≤ 2 * es.length) (hv : ∀ v ∈ l, v < n) :
      (bitEncode l).length ≤ 2 * M * (2 * M + 1) :=
    (list_nat_encode_length_le l (L + 1) fun v h => (Nat.size_le_size (hv v h).le).trans hn).trans
      (Nat.mul_le_mul (by omega) le_rfl)
  -- the colouring
  have hcolors := GraphColoring.Verification.witness_length_le cs _ hb
  rw [hc] at hcolors
  have h₁ : (bitEncode cs).length ≤ 15 * M ^ 5 := by
    have : (bitEncode cs).length ≤ L * (12 * L + 3) :=
      hcolors.trans (Nat.mul_le_mul he (by omega))
    have h5 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    nlinarith
  -- the separating sets
  have hsep : (bitEncode C).length ≤ 248 * M ^ 5 := by
    have hb1 := MinimumEquivalentDigraph.length_encode_list_le C (15 * M ^ 2) fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hCrow r hr
      change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
        (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
      simp only [List.length_append, length_delimit]
      have := hnat _ h1
      have := hnat _ h2
      have := hnat _ h3
      have := hlist _ h4 h5
      nlinarith
    have hCl : C.length ≤ 8 * M ^ 3 := by
      refine hClen.trans ?_
      calc (2 * es.length) ^ 3 ≤ (2 * M) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * M ^ 3 := by ring
    calc (bitEncode C).length ≤ C.length * (2 * (15 * M ^ 2) + 1) := hb1
      _ ≤ 8 * M ^ 3 * (31 * M ^ 2) := Nat.mul_le_mul hCl (by nlinarith)
      _ = 248 * M ^ 5 := by ring
  -- the domino rows
  have hdom : (bitEncode D).length ≤ 90 * M ^ 5 := by
    have hb2 := MinimumEquivalentDigraph.length_encode_list_le D (22 * M ^ 2) fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hDrow r hr
      change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
        bitEncode r.2.2)).length ≤ _
      simp only [List.length_append, length_delimit]
      have := hnat _ h1
      have := hlist _ h2 h4
      have := hlist _ h3 h5
      nlinarith
    have h3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    calc (bitEncode D).length ≤ D.length * (2 * (22 * M ^ 2) + 1) := hb2
      _ ≤ 2 * M * (45 * M ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = 90 * M ^ 3 := by ring
      _ ≤ 90 * M ^ 5 := by omega
  -- the bags
  have hbags : (bitEncode R).length ≤ 17 * M ^ 5 := by
    have hb3 := MinimumEquivalentDigraph.length_encode_list_le R (8 * M ^ 2) fun b h => by
      obtain ⟨ht, hl, hv⟩ := hrow b h
      have hs : b.1.size ≤ L := Nat.size_le.mpr ((ht.trans_le he).trans Nat.lt_two_pow_self)
      have hu := hlist b.2 hl hv
      change (delimit (bitEncode b.1) ++ bitEncode b.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      nlinarith
    have h3 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
    calc (bitEncode R).length ≤ R.length * (2 * (8 * M ^ 2) + 1) := hb3
      _ ≤ M * (17 * M ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = 17 * M ^ 3 := by ring
      _ ≤ 17 * M ^ 5 := by omega
  have h5 : 1 ≤ M ^ 5 := Nat.one_le_pow _ _ hM1
  change (delimit (bitEncode cs) ++ (delimit (bitEncode C) ++
    (delimit (bitEncode D) ++ bitEncode R))).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

/-! ### Reading the certificate on raw strings

In each loop the first argument is the context and the second is the current frame. Vertex
numbers are compared after decoding, even when their bit strings are noncanonical. -/

private abbrev Bits := List Bool

private def eqN (a b : Bits) : Bool := decide (decodeNat a = decodeNat b)

/- Context `delimit a ++ b`, frame an edge. -/
private def joinP (ab e : Bits) : Bool :=
  (eqN (firstFrame e) (firstFrame ab) && eqN (afterFrame e) (afterFrame ab)) ||
    (eqN (firstFrame e) (afterFrame ab) && eqN (afterFrame e) (firstFrame ab))

private def joinedRaw (E a b : Bits) : Bool := anyF joinP (delimit a ++ b) E

private def allowedRaw (E v a b y : Bits) : Bool :=
  eqN y a || eqN y b || (!eqN y v && !joinedRaw E v y)

/- The row `r` encodes `(v, a, b, S)`. -/
private def closedStepRaw (E r x y : Bits) : Bool :=
  let S := afterFrame (afterFrame (afterFrame r))
  !natMemRaw S x ||
    !allowedRaw E (firstFrame r) (firstFrame (afterFrame r))
      (firstFrame (afterFrame (afterFrame r))) y ||
    natMemRaw S y

/- Context `delimit E ++ r`, frame an edge. -/
private def edgeStepP (Er g : Bits) : Bool :=
  closedStepRaw (firstFrame Er) (afterFrame Er) (firstFrame g) (afterFrame g) &&
    closedStepRaw (firstFrame Er) (afterFrame Er) (afterFrame g) (firstFrame g)

/- Context the edge list `E`, frame a row. -/
private def sepRowRaw (E r : Bits) : Bool :=
  let S := afterFrame (afterFrame (afterFrame r))
  natMemRaw S (firstFrame (afterFrame r)) &&
    !natMemRaw S (firstFrame (afterFrame (afterFrame r))) && allF edgeStepP (delimit E ++ r) E

/- Context `delimit v ++ (delimit a ++ b)`, frame a row. -/
private def rowMatchP (vab r : Bits) : Bool :=
  eqN (firstFrame r) (firstFrame vab) &&
    eqN (firstFrame (afterFrame r)) (firstFrame (afterFrame vab)) &&
    eqN (firstFrame (afterFrame (afterFrame r))) (afterFrame (afterFrame vab))

private def wedgeRaw (E C v a v' b : Bits) : Bool :=
  !eqN v v' || eqN a b || joinedRaw E a b || anyF rowMatchP (delimit v ++ (delimit a ++ b)) C

private def pairRaw (E C e f : Bits) : Bool :=
  wedgeRaw E C (firstFrame e) (afterFrame e) (firstFrame f) (afterFrame f) &&
    wedgeRaw E C (firstFrame e) (afterFrame e) (afterFrame f) (firstFrame f) &&
    wedgeRaw E C (afterFrame e) (firstFrame e) (firstFrame f) (afterFrame f) &&
    wedgeRaw E C (afterFrame e) (firstFrame e) (afterFrame f) (firstFrame f)

/- Context `delimit (delimit E ++ C) ++ e`, frame an edge `f`. -/
private def innerP (ECe f : Bits) : Bool :=
  pairRaw (firstFrame (firstFrame ECe)) (afterFrame (firstFrame ECe)) (afterFrame ECe) f

/- Context `delimit E ++ C`, frame an edge `e`. -/
private def outerP (EC e : Bits) : Bool := allF innerP (delimit EC ++ e) (firstFrame EC)

private def sepRaw (E C : Bits) : Bool := allF outerP (delimit E ++ C) E && allF sepRowRaw E C

/- Context `delimit E ++ x`, frame `y`. -/
private def cliqueInnerP (Ex y : Bits) : Bool :=
  eqN (afterFrame Ex) y || joinedRaw (firstFrame Ex) (afterFrame Ex) y

/- Context `delimit E ++ L`, frame `x`. -/
private def cliqueOuterP (EL x : Bits) : Bool :=
  allF cliqueInnerP (delimit (firstFrame EL) ++ x) (afterFrame EL)

private def cliqueRaw (E L : Bits) : Bool := allF cliqueOuterP (delimit E ++ L) L

/- The row `r` encodes `(v, A, B)`. -/
private def coverStepRaw (r x y : Bits) : Bool :=
  !eqN x (firstFrame r) || natMemRaw (firstFrame (afterFrame r)) y ||
    natMemRaw (afterFrame (afterFrame r)) y

/- Context a row `r`, frame an edge. -/
private def domEdgeP (r e : Bits) : Bool :=
  coverStepRaw r (firstFrame e) (afterFrame e) && coverStepRaw r (afterFrame e) (firstFrame e)

/- Context `delimit (delimit E ++ (delimit A ++ B)) ++ x`, frame `y`. -/
private def domSepInnerP (ctx y : Bits) : Bool :=
  let EAB := firstFrame ctx
  natMemRaw (afterFrame (afterFrame EAB)) (afterFrame ctx) ||
    natMemRaw (firstFrame (afterFrame EAB)) y || !joinedRaw (firstFrame EAB) (afterFrame ctx) y

/- Context `delimit E ++ (delimit A ++ B)`, frame `x`. -/
private def domSepOuterP (EAB x : Bits) : Bool :=
  allF domSepInnerP (delimit EAB ++ x) (afterFrame (afterFrame EAB))

/- Context the edge list `E`, frame a row. -/
private def domRowRaw (E r : Bits) : Bool :=
  natMemRaw (firstFrame (afterFrame r)) (firstFrame r) &&
    natMemRaw (afterFrame (afterFrame r)) (firstFrame r) &&
    cliqueRaw E (firstFrame (afterFrame r)) && cliqueRaw E (afterFrame (afterFrame r)) &&
    allF domEdgeP r E && allF domSepOuterP (delimit E ++ afterFrame r) (firstFrame (afterFrame r))

/- Context a vertex `a`, frame a row. -/
private def rowAtP (a r : Bits) : Bool := eqN (firstFrame r) a

/- Context the row list `D`, frame an edge. -/
private def domCoverP (D e : Bits) : Bool :=
  anyF rowAtP (firstFrame e) D && anyF rowAtP (afterFrame e) D

private def domRaw (E D : Bits) : Bool := allF domCoverP D E && allF domRowRaw E D

private def readCheck (x w : Bits) : Bool :=
  let N := firstFrame x
  let E := firstFrame (afterFrame x)
  let K := afterFrame (afterFrame x)
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) (firstFrame w) &&
    decide (0 < decodeNat K) && sepRaw E (firstFrame (afterFrame w)) &&
    domRaw E (firstFrame (afterFrame (afterFrame w))) &&
    readBags E K (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PathwidthChordalGraphsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && readCheck q.1 q.2

/-! ### The raw checks agree with the decoded checks -/

private theorem contains_eq (l : List ℕ) (x : ℕ) : l.contains x = decide (x ∈ l) := by
  rw [Bool.eq_iff_iff]
  simp

private theorem edge_fields {e : Bits} {q : ℕ × ℕ} (h : bitDecode e = some q) :
    decodeNat (firstFrame e) = q.1 ∧ decodeNat (afterFrame e) = q.2 := by
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem sepRow_fields {r : Bits} {q : SepRow} (h : bitDecode r = some q) :
    decodeNat (firstFrame r) = q.1 ∧ decodeNat (firstFrame (afterFrame r)) = q.2.1 ∧
      decodeNat (firstFrame (afterFrame (afterFrame r))) = q.2.2.1 ∧
      bitDecode (afterFrame (afterFrame (afterFrame r))) = some q.2.2.2 := by
  obtain ⟨v, a, b, S⟩ := q
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  obtain ⟨h5, h6⟩ := decode_pair_fields h4
  exact ⟨Option.some.inj h1, Option.some.inj h3, Option.some.inj h5, h6⟩

private theorem domRow_fields {r : Bits} {q : DomRow} (h : bitDecode r = some q) :
    decodeNat (firstFrame r) = q.1 ∧ bitDecode (firstFrame (afterFrame r)) = some q.2.1 ∧
      bitDecode (afterFrame (afterFrame r)) = some q.2.2 := by
  obtain ⟨v, A, B⟩ := q
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  exact ⟨Option.some.inj h1, h3, h4⟩

private theorem joinedRaw_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (a b : Bits) : joinedRaw E a b = joined es (decodeNat a) (decodeNat b) := by
  rw [joinedRaw, anyF_decode hE (Q := fun e => decide (e = (decodeNat a, decodeNat b)) ||
    decide (e = (decodeNat b, decodeNat a)))]
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, joined]
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr rfl⟩
  · intro f q hf
    obtain ⟨h1, h2⟩ := edge_fields hf
    obtain ⟨q₁, q₂⟩ := q
    simp only [joinP, eqN, firstFrame_delimit, afterFrame_delimit, h1, h2, Prod.mk.injEq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private theorem allowedRaw_eq {E : Bits} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (v a b y : Bits) : allowedRaw E v a b y =
      allowed es (decodeNat v) (decodeNat a) (decodeNat b) (decodeNat y) := by
  simp only [allowedRaw, allowed, eqN, joinedRaw_eq hE]

private theorem sepRowRaw_eq {E r : Bits} {es : List (ℕ × ℕ)} {q : SepRow}
    (hE : bitDecode E = some es) (hr : bitDecode r = some q) : sepRowRaw E r = sepRowOK es q := by
  obtain ⟨h1, h2, h3, h4⟩ := sepRow_fields hr
  have step (x y : Bits) : closedStepRaw E r x y = closedStep es q (decodeNat x) (decodeNat y) := by
    simp only [closedStepRaw, closedStep, natMemRaw_eq h4, allowedRaw_eq hE, h1, h2, h3,
      contains_eq]
  unfold sepRowRaw sepRowOK
  simp only [natMemRaw_eq h4, h2, h3, contains_eq]
  congr 1
  refine allF_decode hE fun g p hg => ?_
  obtain ⟨g1, g2⟩ := edge_fields hg
  simp only [edgeStepP, firstFrame_delimit, afterFrame_delimit, step, g1, g2]

private theorem wedgeRaw_eq {E C : Bits} {es : List (ℕ × ℕ)} {cs : List SepRow}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) (v a v' b : Bits) :
    wedgeRaw E C v a v' b =
      wedgeOK es cs (decodeNat v) (decodeNat a) (decodeNat v') (decodeNat b) := by
  unfold wedgeRaw wedgeOK
  simp only [eqN, joinedRaw_eq hE]
  congr 1
  refine anyF_decode hC fun r q hr => ?_
  obtain ⟨h1, h2, h3, -⟩ := sepRow_fields hr
  simp only [rowMatchP, eqN, firstFrame_delimit, afterFrame_delimit, h1, h2, h3]

private theorem pairRaw_eq {E C e f : Bits} {es : List (ℕ × ℕ)} {cs : List SepRow}
    {p q : ℕ × ℕ} (hE : bitDecode E = some es) (hC : bitDecode C = some cs)
    (he : bitDecode e = some p) (hf : bitDecode f = some q) :
    pairRaw E C e f = pairOK es cs p q := by
  obtain ⟨e1, e2⟩ := edge_fields he
  obtain ⟨f1, f2⟩ := edge_fields hf
  simp only [pairRaw, pairOK, wedgeRaw_eq hE hC, e1, e2, f1, f2]

private theorem sepRaw_eq {E C : Bits} {es : List (ℕ × ℕ)} {cs : List SepRow}
    (hE : bitDecode E = some es) (hC : bitDecode C = some cs) : sepRaw E C = sepOK es cs := by
  unfold sepRaw sepOK
  congr 1
  · refine allF_decode hE fun e p he => ?_
    unfold outerP
    simp only [firstFrame_delimit]
    refine allF_decode hE fun f q hf => ?_
    simp only [innerP, firstFrame_delimit, afterFrame_delimit]
    exact pairRaw_eq hE hC he hf
  · exact allF_decode hC fun r q hr => sepRowRaw_eq hE hr

private theorem cliqueRaw_eq {E L : Bits} {es : List (ℕ × ℕ)} {l : List ℕ}
    (hE : bitDecode E = some es) (hL : bitDecode L = some l) : cliqueRaw E L = cliqueOK es l := by
  unfold cliqueRaw cliqueOK
  refine allF_decode hL fun x u hx => ?_
  unfold cliqueOuterP
  simp only [firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hL fun y w hy => ?_
  simp only [cliqueInnerP, eqN, firstFrame_delimit, afterFrame_delimit, joinedRaw_eq hE,
    (Option.some.inj hx : decodeNat x = u), (Option.some.inj hy : decodeNat y = w)]

private theorem domRowRaw_eq {E r : Bits} {es : List (ℕ × ℕ)} {q : DomRow}
    (hE : bitDecode E = some es) (hr : bitDecode r = some q) : domRowRaw E r = domRowOK es q := by
  obtain ⟨h1, hA, hB⟩ := domRow_fields hr
  unfold domRowRaw domRowOK
  simp only [natMemRaw_eq hA, natMemRaw_eq hB, h1, contains_eq, cliqueRaw_eq hE hA,
    cliqueRaw_eq hE hB]
  congr 1
  · congr 1
    refine allF_decode hE fun g p hg => ?_
    obtain ⟨g1, g2⟩ := edge_fields hg
    simp only [domEdgeP, coverStepRaw, coverStep, eqN, natMemRaw_eq hA, natMemRaw_eq hB, h1, g1,
      g2, contains_eq]
  · refine allF_decode hA fun x u hx => ?_
    unfold domSepOuterP
    simp only [afterFrame_delimit]
    refine allF_decode hB fun y w hy => ?_
    simp only [domSepInnerP, firstFrame_delimit, afterFrame_delimit, natMemRaw_eq hA,
      natMemRaw_eq hB, joinedRaw_eq hE, contains_eq, (Option.some.inj hx : decodeNat x = u),
      (Option.some.inj hy : decodeNat y = w)]

private theorem domRaw_eq {E D : Bits} {es : List (ℕ × ℕ)} {ds : List DomRow}
    (hE : bitDecode E = some es) (hD : bitDecode D = some ds) : domRaw E D = domOK es ds := by
  unfold domRaw domOK
  congr 1
  · refine allF_decode hE fun e p he => ?_
    obtain ⟨e1, e2⟩ := edge_fields he
    have at_eq (a : Bits) : anyF rowAtP a D = ds.any fun r => decide (r.1 = decodeNat a) :=
      anyF_decode hD fun r q hr => by
        simp only [rowAtP, eqN, (domRow_fields hr).1]
    simp only [domCoverP, at_eq, e1, e2]
  · exact allF_decode hD fun r q hr => domRowRaw_eq hE hr

private theorem readCheck_eq {x w : Bits} {i : PathwidthChordalGraphsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : readCheck x w = check i c := by
  obtain ⟨n, es, k⟩ := i
  obtain ⟨cs, C, D, R⟩ := c
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hx'
  obtain ⟨hcs, hw'⟩ := decode_pair_fields hw
  obtain ⟨hC, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hD, hR⟩ := decode_pair_fields hw''
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance)
      (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) =
      some (n, es, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, he, Option.map_some]
  simp only [readCheck, check, GraphColoring.Verification.gcCheck, hg, hcs, Option.some.inj hk,
    sepRaw_eq he hC, domRaw_eq he hD, readBags_eq he hk hR]

/-! ### Polynomial time on all inputs -/

private theorem polyEqN {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => eqN (a s) (b s) := polyNatEq ha hb

private theorem polyJoinedRaw {E a b : Bits → Bits} (hE : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => joinedRaw (E s) (a s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hP : IsPolyTime fun s => joinP (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyEqN (A.comp F) (F.comp F)) (polyEqN (A.comp A) (F.comp A)))
      (combine Bool.and (polyEqN (A.comp F) (F.comp A)) (polyEqN (A.comp A) (F.comp F)))
  exact polyAnyF hP (polyPack ha hb) hE

private theorem polyAllowedRaw {E v a b y : Bits → Bits} (hE : IsPolyTime E) (hv : IsPolyTime v)
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hy : IsPolyTime y) :
    IsPolyTime fun s => allowedRaw (E s) (v s) (a s) (b s) (y s) :=
  combine Bool.or (combine Bool.or (polyEqN hy ha) (polyEqN hy hb))
    (combine Bool.and (polyNotB (polyEqN hy hv)) (polyNotB (polyJoinedRaw hE hv hy)))

private theorem polyClosedStepRaw {E r x y : Bits → Bits} (hE : IsPolyTime E)
    (hr : IsPolyTime r) (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => closedStepRaw (E s) (r s) (x s) (y s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hS := ((hr.comp A).comp A).comp A
  exact combine Bool.or (combine Bool.or (polyNotB (polyNatMemRaw hS hx))
    (polyNotB (polyAllowedRaw hE (hr.comp F) ((hr.comp A).comp F)
      (((hr.comp A).comp A).comp F) hy))) (polyNatMemRaw hS hy)

private theorem polySepRowRaw {E r : Bits → Bits} (hE : IsPolyTime E) (hr : IsPolyTime r) :
    IsPolyTime fun s => sepRowRaw (E s) (r s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hS := ((hr.comp A).comp A).comp A
  have hstep : IsPolyTime fun s => edgeStepP (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyClosedStepRaw (F.comp F) (F.comp A) (A.comp F) (A.comp A))
      (polyClosedStepRaw (F.comp F) (F.comp A) (A.comp A) (A.comp F))
  exact combine Bool.and (combine Bool.and (polyNatMemRaw hS ((hr.comp A).comp F))
    (polyNotB (polyNatMemRaw hS (((hr.comp A).comp A).comp F))))
    (polyAllF hstep (polyPack hE hr) hE)

private theorem polyWedgeRaw {E C v a v' b : Bits → Bits} (hE : IsPolyTime E)
    (hC : IsPolyTime C) (hv : IsPolyTime v) (ha : IsPolyTime a) (hv' : IsPolyTime v')
    (hb : IsPolyTime b) : IsPolyTime fun s => wedgeRaw (E s) (C s) (v s) (a s) (v' s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hmatch : IsPolyTime fun s => rowMatchP (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyEqN (A.comp F) (F.comp F))
      (polyEqN ((A.comp A).comp F) ((F.comp A).comp F)))
      (polyEqN (((A.comp A).comp A).comp F) ((F.comp A).comp A))
  exact combine Bool.or (combine Bool.or (combine Bool.or (polyNotB (polyEqN hv hv'))
    (polyEqN ha hb)) (polyJoinedRaw hE ha hb))
    (polyAnyF hmatch (polyPack hv (polyPack ha hb)) hC)

private theorem polySepRaw {E C : Bits → Bits} (hE : IsPolyTime E) (hC : IsPolyTime C) :
    IsPolyTime fun s => sepRaw (E s) (C s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hpair {E C e f : Bits → Bits} (hE : IsPolyTime E) (hC : IsPolyTime C) (he : IsPolyTime e)
      (hf : IsPolyTime f) : IsPolyTime fun s => pairRaw (E s) (C s) (e s) (f s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyWedgeRaw hE hC (he.comp F) (he.comp A) (hf.comp F) (hf.comp A))
      (polyWedgeRaw hE hC (he.comp F) (he.comp A) (hf.comp A) (hf.comp F)))
      (polyWedgeRaw hE hC (he.comp A) (he.comp F) (hf.comp F) (hf.comp A)))
      (polyWedgeRaw hE hC (he.comp A) (he.comp F) (hf.comp A) (hf.comp F))
  have hinner : IsPolyTime fun s => innerP (firstFrame s) (afterFrame s) :=
    hpair ((F.comp F).comp F) ((F.comp F).comp A) (F.comp A) A
  have houter : IsPolyTime fun s => outerP (firstFrame s) (afterFrame s) :=
    polyAllF hinner (polyPack F A) (F.comp F)
  exact combine Bool.and (polyAllF houter (polyPack hE hC) hE) (polyAllF (polySepRowRaw F A) hE hC)

private theorem polyCliqueRaw {E L : Bits → Bits} (hE : IsPolyTime E) (hL : IsPolyTime L) :
    IsPolyTime fun s => cliqueRaw (E s) (L s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hinner : IsPolyTime fun s => cliqueInnerP (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyEqN (F.comp A) A) (polyJoinedRaw (F.comp F) (F.comp A) A)
  have houter : IsPolyTime fun s => cliqueOuterP (firstFrame s) (afterFrame s) :=
    polyAllF hinner (polyPack (F.comp F) A) (F.comp A)
  exact polyAllF houter (polyPack hE hL) hL

private theorem polyDomRowRaw {E r : Bits → Bits} (hE : IsPolyTime E) (hr : IsPolyTime r) :
    IsPolyTime fun s => domRowRaw (E s) (r s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hcover {r x y : Bits → Bits} (hr : IsPolyTime r) (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => coverStepRaw (r s) (x s) (y s) :=
    combine Bool.or (combine Bool.or (polyNotB (polyEqN hx (hr.comp F)))
      (polyNatMemRaw ((hr.comp A).comp F) hy)) (polyNatMemRaw ((hr.comp A).comp A) hy)
  have hedge : IsPolyTime fun s => domEdgeP (firstFrame s) (afterFrame s) :=
    combine Bool.and (hcover F (A.comp F) (A.comp A)) (hcover F (A.comp A) (A.comp F))
  have hinner : IsPolyTime fun s => domSepInnerP (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or
      (polyNatMemRaw (((F.comp F).comp A).comp A) (F.comp A))
      (polyNatMemRaw (((F.comp F).comp A).comp F) A))
      (polyNotB (polyJoinedRaw ((F.comp F).comp F) (F.comp A) A))
  have houter : IsPolyTime fun s => domSepOuterP (firstFrame s) (afterFrame s) :=
    polyAllF hinner (polyPack F A) ((F.comp A).comp A)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatMemRaw ((hr.comp A).comp F) (hr.comp F))
    (polyNatMemRaw ((hr.comp A).comp A) (hr.comp F)))
    (polyCliqueRaw hE ((hr.comp A).comp F))) (polyCliqueRaw hE ((hr.comp A).comp A)))
    (polyAllF hedge hr hE)) (polyAllF houter (polyPack hE (hr.comp A)) ((hr.comp A).comp F))

private theorem polyDomRaw {E D : Bits → Bits} (hE : IsPolyTime E) (hD : IsPolyTime D) :
    IsPolyTime fun s => domRaw (E s) (D s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hat : IsPolyTime fun s => rowAtP (firstFrame s) (afterFrame s) := polyEqN (A.comp F) F
  have hcov : IsPolyTime fun s => domCoverP (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF hat (A.comp F) F) (polyAnyF hat (A.comp A) F)
  exact combine Bool.and (polyAllF hcov hD hE) (polyAllF (polyDomRowRaw F A) hE hD)

private theorem polyReadCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => readCheck (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hN := hx.comp F
  have hE := (hx.comp A).comp F
  have hK := (hx.comp A).comp A
  have hC := (hw.comp A).comp F
  have hD := ((hw.comp A).comp A).comp F
  have hR := ((hw.comp A).comp A).comp A
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hgraph := polyPack hN (polyPack hE hN)
  have hgc := (StreamScan.polyPair hgraph (hw.comp F)).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hgc
    (polyNatLt (const []) hK)) (polySepRaw hE hC)) (polyDomRaw hE hD)) (polyReadBags hE hK hR)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have nat := polyDecodable_nat
  have nats := polyDecodable_list nat
  have pairs := polyDecodable_list (polyDecodable_prod nat nat)
  have hi : PolyDecodable PathwidthChordalGraphsInstance :=
    polyDecodable_prod nat (polyDecodable_prod pairs nat)
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod pairs (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nat
        (polyDecodable_prod nat nats))))
      (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod nat (polyDecodable_prod nats nats)))
        (polyDecodable_list (polyDecodable_prod nat nats))))
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyReadCheck hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **PATHWIDTH OF CHORDAL DOMINOES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pathwidthChordalDomino_mem_NP :
    pathwidthChordalDominoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1024 * (Polynomial.X + 1) ^ 5, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PathwidthChordalGraphsInstance) x with
  | none => simp [pathwidthChordalDominoDec, hx, verify]
  | some i =>
    simp only [pathwidthChordalDominoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode c, by simpa using hl, ?_⟩
      simp [verify, hx, readCheck_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        rwa [← readCheck_eq hx hw, ← show verify (x, w) = readCheck x w by simp [verify, hx, hw]]

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino
