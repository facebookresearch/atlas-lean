/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivisionDefs
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.PartitionIntoForestsMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.List.Enum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# FEEDBACK VERTEX SET on 2-subdivision graphs belongs to NP

The certificate lists paths `a - x - y - b` in the input labels, not a permutation of all
vertices. Internal vertices are private to each path, and the endpoint pairs describe a
simple graph. Isolated vertices need no records.

The GRAPH COLORING verifier checks that the edge list is simple. The certificate also
lists deleted vertices and gives ranks at both ends of the surviving edges. Adjacent
vertices have distinct ranks, and each vertex has at most one neighbor of lower rank.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory FeedbackVertexSet
open MinimumCutLinearArrangementTwoSubdivisionPlanar (IsTwoSubdivision twoSubdivisionEdges)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edge := ℕ × ℕ
private abbrev Row := Edge × Edge

private def Joined (E : List Edge) (e : Edge) : Prop := e ∈ E ∨ e.swap ∈ E

private def Meets (e : Edge) (u v : ℕ) : Prop := e = (u, v) ∨ e = (v, u)

private def Uses (p : Row) (e : Edge) : Prop :=
  Meets e p.1.1 p.2.1 ∨ Meets e p.2.1 p.2.2 ∨ Meets e p.2.2 p.1.2

-- A row `((a, b), (x, y))` denotes the path `a - x - y - b`. Repeating a whole row is
-- harmless. Sharing just one internal vertex is not.
@[mk_iff compatible_iff]
private structure Compatible (p r : Row) : Prop where
  distinct : p.1.1 ≠ p.1.2
  xy : p.2.1 ≠ r.2.2
  xa : p.2.1 ≠ r.1.1
  xb : p.2.1 ≠ r.1.2
  ya : p.2.2 ≠ r.1.1
  yb : p.2.2 ≠ r.1.2
  noReverse : p.1 ≠ r.1.swap
  unique : p.2.1 = r.2.1 ∨ p.2.2 = r.2.2 ∨ p.1 = r.1 → p = r

private def Valid (E : List Edge) (R : List Row) : Prop :=
  (∀ p ∈ R, ∀ r ∈ R, Compatible p r) ∧
  ∀ e, Joined E e ↔ ∃ p ∈ R, Uses p e

private theorem bounds {n K : ℕ} {E : List Edge} (hw : FeedbackVertexSet.WellFormed (n, E, K))
    {R : List Row} (hv : Valid E R) {p : Row} (hp : p ∈ R) :
    p.1.1 < n ∧ p.1.2 < n ∧ p.2.1 < n ∧ p.2.2 < n := by
  have lt (e : Edge) (h : Uses p e) : e.1 < n ∧ e.2 < n := by
    rcases (hv.2 e).2 ⟨p, hp, h⟩ with h | h
    · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
    · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩
  have a := lt (p.1.1, p.2.1) (.inl (.inl rfl))
  have b := lt (p.2.2, p.1.2) (.inr (.inr (.inl rfl)))
  exact ⟨a.1, b.2, a.2, b.1⟩

private def paths (m : ℕ) (L : List Edge) : List Row :=
  L.zipIdx.map fun (e, j) => (e, m + 2 * j, m + 2 * j + 1)

private theorem mem_paths {m : ℕ} {L : List Edge} {p : Row} :
    p ∈ paths m L ↔ ∃ j, ∃ hj : j < L.length, (L[j], m + 2 * j, m + 2 * j + 1) = p := by
  simp only [paths, List.mem_map, List.exists_mem_zipIdx']

private theorem paths_edges (m : ℕ) (L : List Edge) (e : Edge) :
    Joined (twoSubdivisionEdges m L) e ↔ ∃ p ∈ paths m L, Uses p e := by
  simp only [Joined, twoSubdivisionEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, paths, Uses, Meets, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]
  rw [← exists_or]
  simp only [← and_or_left, List.exists_mem_iff_getElem, List.getElem_map, List.length_map]
  exact exists_congr fun _ => exists_congr fun _ => by tauto

private theorem paths_bounds {m : ℕ} {L : List Edge} (h : FeedbackVertexSet.WellFormed (m, L, 0))
    {e : Edge} (he : Joined (twoSubdivisionEdges m L) e) :
    e.1 < m + 2 * L.length ∧ e.2 < m + 2 * L.length ∧ e.1 ≠ e.2 := by
  obtain ⟨p, hp, hu⟩ := (paths_edges m L e).1 he
  obtain ⟨j, hj, rfl⟩ := mem_paths.1 hp
  obtain ⟨ha, hb, -⟩ := h.2 _ (List.getElem_mem hj)
  rcases hu with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> dsimp <;> omega

private def renameEdge (f : ℕ → ℕ) (e : Edge) : Edge := (f e.1, f e.2)
private def renameRow (f : ℕ → ℕ) (p : Row) : Row := (renameEdge f p.1, renameEdge f p.2)

private theorem uses_rename (f : Equiv.Perm ℕ) (p : Row) (e : Edge) :
    Uses (renameRow f p) (renameEdge f e) ↔ Uses p e := by
  simp only [Uses, Meets, renameRow, renameEdge, Prod.ext_iff, f.injective.eq_iff]

-- A permutation taking the rows to the standard paths is a graph isomorphism exactly when
-- the rows cover all input edges and introduce no other edges.
private theorem iso_iff {n K m : ℕ} {E L : List Edge} {R : List Row}
    (hw : FeedbackVertexSet.WellFormed (n, E, K)) (hl : FeedbackVertexSet.WellFormed (m, L, 0))
    (σ : Fin n ≃ Fin (m + 2 * L.length)) (f : Equiv.Perm ℕ)
    (hf : ∀ u : Fin n, f u = (σ u).val) (hr : R.map (renameRow f) = paths m L) :
    (∀ u v, (edgeGraph (m + 2 * L.length) (twoSubdivisionEdges m L)).Adj (σ u) (σ v) ↔
      (edgeGraph n E).Adj u v) ↔ (∀ e, Joined E e ↔ ∃ p ∈ R, Uses p e) := by
  have conv (e : Edge) : (∃ p ∈ R, Uses p e) ↔
      Joined (twoSubdivisionEdges m L) (renameEdge f e) := by
    rw [paths_edges, ← hr]
    simp only [List.exists_mem_iff_getElem, List.getElem_map, List.length_map, uses_rename]
  simp_rw [conv]
  have adj (u v : Fin n) : (edgeGraph n E).Adj u v ↔ Joined E (u.val, v.val) := by
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro rfl
    rcases h with h | h <;> exact (hw.2 _ h).2.2.1 rfl
  have adj' (u v : Fin n) :
      (edgeGraph (m + 2 * L.length) (twoSubdivisionEdges m L)).Adj (σ u) (σ v) ↔
      Joined (twoSubdivisionEdges m L) (renameEdge f (u.val, v.val)) := by
    simp only [renameEdge, hf]
    exact ⟨fun h => h.2, fun h => ⟨fun he => (paths_bounds hl h).2.2 (congrArg Fin.val he), h⟩⟩
  simp_rw [adj, adj']
  refine ⟨fun h e => ?_, fun h u v => (h _).symm⟩
  constructor
  · intro he
    have b : e.1 < n ∧ e.2 < n := by
      rcases he with h | h
      · exact ⟨(hw.2 _ h).1, (hw.2 _ h).2.1⟩
      · exact ⟨(hw.2 _ h).2.1, (hw.2 _ h).1⟩
    exact (h ⟨_, b.1⟩ ⟨_, b.2⟩).2 he
  · intro he
    obtain ⟨ha, hb, -⟩ := paths_bounds hl he
    have back (a : ℕ) (ha : f a < m + 2 * L.length) : a < n := by
      obtain ⟨u, hu⟩ := σ.surjective ⟨_, ha⟩
      have : u.val = a := f.injective ((hf u).trans (congrArg Fin.val hu))
      exact this ▸ u.isLt
    exact (h ⟨_, back _ ha⟩ ⟨_, back _ hb⟩).1 he

-- Extend the numbering of the two internal positions of each path. All other labels below
-- `n`, including isolated vertices, then get numbers below `m`.
private theorem number {n K : ℕ} {E : List Edge} (hw : FeedbackVertexSet.WellFormed (n, E, K))
    {R : List Row} (hv : Valid E R) (hd : R.Nodup) :
    ∃ (m : ℕ) (f : Equiv.Perm ℕ), n = m + 2 * R.length ∧
      (∀ a, a < n → f a < n) ∧
      (∀ p ∈ R, f p.1.1 < m ∧ f p.1.2 < m) ∧
      ∀ j, ∀ hj : j < R.length, f R[j].2.1 = m + 2 * j ∧ f R[j].2.2 = m + 2 * j + 1 := by
  let src : Fin R.length × Bool → Fin n := fun (j, b) =>
    if b then ⟨(R.get j).2.2, (bounds hw hv (R.get_mem j)).2.2.2⟩
    else ⟨(R.get j).2.1, (bounds hw hv (R.get_mem j)).2.2.1⟩
  have hinj : Function.Injective src := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have h := hv.1 _ (R.get_mem i) _ (R.get_mem j)
    have h' := hv.1 _ (R.get_mem j) _ (R.get_mem i)
    cases b <;> cases c <;> simp only [src, Bool.false_eq_true, ↓reduceIte, Fin.mk.injEq] at he
    · exact Prod.ext (hd.injective_get (h.unique (.inl he))) rfl
    · exact (h.xy he).elim
    · exact (h'.xy he.symm).elim
    · exact Prod.ext (hd.injective_get (h.unique (.inr (.inl he)))) rfl
  have le : 2 * R.length ≤ n := by
    simpa [mul_comm] using Fintype.card_le_of_injective _ hinj
  let m := n - 2 * R.length
  have hn : n = m + 2 * R.length := by omega
  let dst : Fin R.length × Bool → Fin n := fun (j, b) =>
    ⟨m + 2 * j.val + b.toNat, by cases b <;> simp <;> omega⟩
  have inj : Function.Injective dst := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    cases b <;> cases c <;> simp [dst, Fin.ext_iff] at he ⊢ <;> omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair src dst hinj inj
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair Fin.val (fun v => (σ v).val)
    Fin.val_injective (Fin.val_injective.comp σ.injective)
  have lt (a : ℕ) (ha : a < n) : f a < n := (hf ⟨a, ha⟩).symm ▸ (σ ⟨a, ha⟩).isLt
  have atIndex (j : ℕ) (hj : j < R.length) :
      f R[j].2.1 = m + 2 * j ∧ f R[j].2.2 = m + 2 * j + 1 := by
    have h (b : Bool) := (hf (src (⟨j, hj⟩, b))).trans (congrArg Fin.val (hσ (⟨j, hj⟩, b)))
    exact ⟨h false, h true⟩
  refine ⟨m, f, hn, lt, ?_, atIndex⟩
  intro p hp
  have low (a : ℕ) (ha : a < n) (h : ∀ r ∈ R, r.2.1 ≠ a ∧ r.2.2 ≠ a) : f a < m := by
    by_contra! hge
    have := lt a ha
    let j := (f a - m) / 2
    have hj : j < R.length := by omega
    obtain ⟨hx, hy⟩ := atIndex j hj
    obtain ⟨h₁, h₂⟩ := h _ (List.getElem_mem hj)
    exact (show f R[j].2.1 = f a ∨ f R[j].2.2 = f a by omega).elim
      (fun h => h₁ (f.injective h)) (fun h => h₂ (f.injective h))
  obtain ⟨ha, hb, -⟩ := bounds hw hv hp
  refine ⟨low _ ha fun r hr => ?_, low _ hb fun r hr => ?_⟩
  · have h := hv.1 r hr p hp
    exact ⟨h.xa, h.ya⟩
  · have h := hv.1 r hr p hp
    exact ⟨h.xb, h.yb⟩

private theorem sound {n K : ℕ} {E : List Edge} (hw : FeedbackVertexSet.WellFormed (n, E, K))
    {T : List Row} (ht : Valid E T) : IsTwoSubdivision (edgeGraph n E) := by
  let R := T.dedup
  have hd : R.Nodup := List.nodup_dedup _
  have hv : Valid E R := by simpa only [Valid, R, List.mem_dedup] using ht
  obtain ⟨m, f, hn, lt, low, hidx⟩ := number hw hv hd
  let L := R.map fun p => renameEdge f p.1
  have hl : FeedbackVertexSet.WellFormed (m, L, 0) := by
    constructor
    · apply hd.map_on
      intro p hp r hr he
      have e : p.1 = r.1 := by simpa [renameEdge, Prod.ext_iff] using he
      exact (hv.1 p hp r hr).unique (.inr (.inr e))
    · intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      obtain ⟨ha, hb⟩ := low _ hp
      refine ⟨ha, hb, f.injective.ne (hv.1 _ hp _ hp).distinct, fun h => ?_⟩
      obtain ⟨r, hr, he⟩ := List.mem_map.1 h
      apply (hv.1 r hr p hp).noReverse
      simpa [renameEdge, Prod.ext_iff] using he
  have hr : R.map (renameRow f) = paths m L := by
    apply List.ext_getElem
    · simp [paths, L]
    intro j hj _
    obtain ⟨hx, hy⟩ := hidx j (by simpa using hj)
    simp [paths, L, renameRow, renameEdge, hx, hy]
  have eq : n = m + 2 * L.length := by simpa [L] using hn
  let g : Fin n → Fin n := fun u => ⟨f u, lt _ u.isLt⟩
  have hinj : Function.Injective g := fun _ _ h => Fin.ext (f.injective (congrArg Fin.val h))
  let σ := (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj)).trans (finCongr eq)
  exact ⟨m, L, hl, ⟨⟨σ, fun {u v} => (iso_iff hw hl σ f (fun _ => rfl) hr).2 hv.2 u v⟩⟩⟩

private theorem compatible_paths {m : ℕ} {L : List Edge}
    (hl : FeedbackVertexSet.WellFormed (m, L, 0)) {p r : Row}
    (hp : p ∈ paths m L) (hr : r ∈ paths m L) : Compatible p r := by
  obtain ⟨i, hi, rfl⟩ := mem_paths.1 hp
  obtain ⟨j, hj, rfl⟩ := mem_paths.1 hr
  obtain ⟨ha, hb, -, rev⟩ := hl.2 _ (List.getElem_mem hj)
  refine ⟨(hl.2 _ (List.getElem_mem hi)).2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · intro he
    change L[i] = (L[j].2, L[j].1) at he
    apply rev
    rw [← he]
    exact List.getElem_mem hi
  · intro h
    have : i = j := by
      rcases h with h | h | h
      · dsimp at h; omega
      · dsimp at h; omega
      · exact Fin.val_eq_of_eq (hl.1.injective_get (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
    subst j
    rfl

private theorem complete {n K : ℕ} {E : List Edge} (hw : FeedbackVertexSet.WellFormed (n, E, K))
    (hs : IsTwoSubdivision (edgeGraph n E)) : ∃ R, Valid E R ∧ R.length ≤ 2 * E.length := by
  obtain ⟨m, L, hl, ⟨σ⟩⟩ := hs
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_extending_pair Fin.val (fun v => (σ v).val)
    Fin.val_injective (Fin.val_injective.comp σ.injective)
  let R := (paths m L).map (renameRow f.symm)
  have hr : R.map (renameRow f) = paths m L := by
    simp [R, List.map_map, Function.comp_def, renameRow, renameEdge]
  have hv : Valid E R := by
    refine ⟨?_, (iso_iff hw hl σ.toEquiv f hf hr).1 (fun _ _ => σ.map_rel_iff)⟩
    intro p hp r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    simpa [compatible_iff, renameRow, renameEdge, Prod.ext_iff] using compatible_paths hl ha hb
  let ends := E.map Prod.fst ++ E.map Prod.snd
  have card : R.toFinset.card ≤ ends.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.2.1)
    · intro p hp
      have h := (hv.2 (p.2.1, p.2.2)).2 ⟨p, List.mem_toFinset.1 hp, .inr (.inl (.inl rfl))⟩
      apply List.mem_toFinset.2
      rcases h with h | h
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
    · intro p hp r hr he
      exact (hv.1 _ (List.mem_toFinset.1 hp) _ (List.mem_toFinset.1 hr)).unique (.inl he)
  refine ⟨R.toFinset.toList, by simpa only [Valid, Finset.mem_toList, List.mem_toFinset] using hv,
    ?_⟩
  rw [Finset.length_toList]
  simpa [ends, two_mul] using card.trans (List.toFinset_card_le ends)

/-! ## Checking the path decomposition -/

private def same (e d : Edge) : Bool := decide (e.1 = d.1) && decide (e.2 = d.2)

private def touch (u v : ℕ) (e : Edge) : Bool := same e (u, v) || same e (v, u)

private def covers (e : Edge) (p : Row) : Bool :=
  touch p.1.1 p.2.1 e || touch p.2.1 p.2.2 e || touch p.2.2 p.1.2 e

private def agree (p r : Row) : Bool :=
  !decide (p.1.1 = p.1.2) && !decide (p.2.1 = r.2.2) &&
    !decide (p.2.1 = r.1.1) && !decide (p.2.1 = r.1.2) &&
    !decide (p.2.2 = r.1.1) && !decide (p.2.2 = r.1.2) && !same p.1 r.1.swap &&
    (!(decide (p.2.1 = r.2.1) || decide (p.2.2 = r.2.2) || same p.1 r.1) ||
      (same p.1 r.1 && same p.2 r.2))

private def check (E : List Edge) (R : List Row) : Bool :=
  (R.all fun p => R.all (agree p)) &&
  (R.all fun p => E.any (touch p.1.1 p.2.1) && E.any (touch p.2.1 p.2.2) &&
    E.any (touch p.2.2 p.1.2)) && E.all fun e => R.any (covers e)

private theorem same_iff (e d : Edge) : same e d = true ↔ e = d := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]

private theorem agree_iff (p r : Row) : agree p r = true ↔ Compatible p r := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [agree, Bool.and_eq_true, Bool.or_eq_true, neg, same_iff, decide_eq_true_eq,
    compatible_iff, ← Prod.ext_iff, and_assoc, or_assoc, ne_eq]
  tauto

private theorem touch_iff (u v : ℕ) (E : List Edge) :
    E.any (touch u v) = true ↔ Joined E (u, v) := by
  simp only [List.any_eq_true, touch, Bool.or_eq_true, same_iff, and_or_left, exists_or,
    exists_eq_right, Joined, Prod.swap_prod_mk]

private theorem covers_iff (e : Edge) (p : Row) : covers e p = true ↔ Uses p e := by
  simp only [covers, touch, Bool.or_eq_true, same_iff, Uses, Meets, or_assoc]

private theorem check_iff (E : List Edge) (R : List Row) : check E R = true ↔ Valid E R := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, agree_iff, touch_iff]
  simp only [List.any_eq_true, covers_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    refine ⟨ha, fun e => ⟨?_, ?_⟩⟩
    · rintro (h | h)
      · exact hc _ h
      · obtain ⟨p, hp, hu⟩ := hc _ h
        refine ⟨p, hp, ?_⟩
        simpa only [Uses, Meets, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk, or_comm] using hu
    · rintro ⟨p, hp, hu⟩
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hb _ hp
      rcases hu with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
      · exact h₁
      · exact Or.symm h₁
      · exact h₂
      · exact Or.symm h₂
      · exact h₃
      · exact Or.symm h₃
  · rintro ⟨ha, hb⟩
    refine ⟨⟨ha, fun p hp => ?_⟩, fun e he => (hb e).1 (.inl he)⟩
    exact ⟨⟨(hb _).2 ⟨p, hp, .inl (.inl rfl)⟩, (hb _).2 ⟨p, hp, .inr (.inl (.inl rfl))⟩⟩,
      (hb _).2 ⟨p, hp, .inr (.inr (.inl rfl))⟩⟩

private theorem vertex_width {x : List Bool} {n K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance)) : n.size ≤ x.length := by
  have hn : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
  rw [← hn]
  obtain ⟨s, t, rfl, -⟩ := decoded_pair_parts hx
  rw [firstFrame_delimit, List.length_append, length_delimit]
  have := MinimumEquivalentDigraph.size_decodeNat_le s
  omega

private theorem length_bound {x : List Bool} {n K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance))
    {R : List Row} (hb : ∀ p ∈ R, p.1.1 < n ∧ p.1.2 < n ∧ p.2.1 < n ∧ p.2.2 < n)
    (hl : R.length ≤ 2 * E.length) : (bitEncode R).length ≤ 36 * (x.length + 1) ^ 2 := by
  have hs := vertex_width hx
  have elem (p : Row) (hp : p ∈ R) : (bitEncode p).length ≤ 9 * x.length + 4 := by
    obtain ⟨ha, hb, hu, hv⟩ := hb _ hp
    have := Nat.size_le_size ha.le
    have := Nat.size_le_size hb.le
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hv.le
    change (delimit (bitEncode p.1) ++ bitEncode p.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have total := MaximumLeafSpanningTree.length_encode_list_le R elem
  rw [show 2 * (9 * x.length + 4) + 1 = 18 * x.length + 9 by omega] at total
  have he := decoded_middle_list_length_le hx
  apply total.trans
  apply (Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_left 2 he))).trans
  nlinarith

/-! ## Raw bit strings and polynomial time -/

private abbrev Bits := List Bool

-- Read both fields of a pair using the same reader, for edges and pairs of edges.
private def both {α : Type} (f : Bits → α) (s : Bits) : α × α :=
  (f (firstFrame s), f (afterFrame s))

private theorem both_eq {α : Type} [BitstringEncoding α] {f : Bits → α}
    (hf : ∀ {x a}, bitDecode x = some a → f x = a)
    {s : Bits} {p : α × α} (h : bitDecode s = some p) : both f s = p := by
  rw [both, hf (decode_pair_fields h).1, hf (decode_pair_fields h).2]

private abbrev readEdge := both decodeNat
private abbrev readRow := both readEdge

private theorem readEdge_eq {s : Bits} {e : Edge} (h : bitDecode s = some e) : readEdge s = e :=
  both_eq (f := decodeNat) (fun h => Option.some.inj h) h

private theorem readRow_eq {s : Bits} {p : Row} (h : bitDecode s = some p) : readRow s = p :=
  both_eq readEdge_eq h

private def agreeRaw (s t : Bits) := agree (readRow s) (readRow t)
private def coversRaw (e s : Bits) := covers (readEdge e) (readRow s)
private def leftRaw (s e : Bits) := touch (readRow s).1.1 (readRow s).2.1 (readEdge e)
private def midRaw (s e : Bits) := touch (readRow s).2.1 (readRow s).2.2 (readEdge e)
private def rightRaw (s e : Bits) := touch (readRow s).2.2 (readRow s).1.2 (readEdge e)

private def pathRaw (es s : Bits) :=
  anyF leftRaw s es && anyF midRaw s es && anyF rightRaw s es

private def checkRaw (es rs : Bits) : Bool :=
  allF (fun t s => allF agreeRaw s t) rs rs && allF pathRaw es rs &&
    allF (fun t e => anyF coversRaw e t) rs es

private theorem checkRaw_eq {es rs : Bits} {E : List Edge} {R : List Row}
    (he : bitDecode es = some E) (hr : bitDecode rs = some R) : checkRaw es rs = check E R := by
  unfold checkRaw check
  congr 1
  · congr 1
    · refine allF_decode hr fun s p hp => allF_decode hr fun t r hr' => ?_
      simp only [agreeRaw, readRow_eq hp, readRow_eq hr']
    · refine allF_decode hr fun s p hp => ?_
      unfold pathRaw
      congr 1
      · congr 1
        · refine anyF_decode he fun e a ha => ?_
          simp only [leftRaw, readRow_eq hp, readEdge_eq ha]
        · refine anyF_decode he fun e a ha => ?_
          simp only [midRaw, readRow_eq hp, readEdge_eq ha]
      · refine anyF_decode he fun e a ha => ?_
        simp only [rightRaw, readRow_eq hp, readEdge_eq ha]
  · refine allF_decode he fun e a ha => anyF_decode hr fun s p hp => ?_
    simp only [coversRaw, readEdge_eq ha, readRow_eq hp]

private theorem polyTouch {u v a b : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime fun s =>
      touch (decodeNat (u s)) (decodeNat (v s)) (decodeNat (a s), decodeNat (b s)) :=
  combine Bool.or (combine Bool.and (polyNatEq ha hu) (polyNatEq hb hv))
    (combine Bool.and (polyNatEq ha hv) (polyNatEq hb hu))

private theorem polyAgree : IsPolyTime fun s => agreeRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := (F.comp F).comp F
  have b := (F.comp F).comp A
  have x := (F.comp A).comp F
  have y := (F.comp A).comp A
  have a' := (A.comp F).comp F
  have b' := (A.comp F).comp A
  have x' := (A.comp A).comp F
  have y' := (A.comp A).comp A
  have ends := combine Bool.and (polyNatEq a a') (polyNatEq b b')
  have rev := combine Bool.and (polyNatEq a b') (polyNatEq b a')
  have shared := combine Bool.or (combine Bool.or (polyNatEq x x') (polyNatEq y y')) ends
  have eq := combine Bool.and ends (combine Bool.and (polyNatEq x x') (polyNatEq y y'))
  have h₁ := combine Bool.and (polyNotB (polyNatEq a b)) (polyNotB (polyNatEq x y'))
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyNotB (polyNatEq x a')))
    (polyNotB (polyNatEq x b'))
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyNotB (polyNatEq y a')))
    (polyNotB (polyNatEq y b'))
  exact combine Bool.and (combine Bool.and h₃ (polyNotB rev)) (combine Bool.or (polyNotB shared) eq)

private theorem polyCheckRaw {E R : Bits → Bits} (he : IsPolyTime E) (hr : IsPolyTime R) :
    IsPolyTime fun s => checkRaw (E s) (R s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := (F.comp F).comp F
  have b := (F.comp F).comp A
  have x := (F.comp A).comp F
  have y := (F.comp A).comp A
  have left : IsPolyTime fun s => leftRaw (firstFrame s) (afterFrame s) :=
    polyTouch a x (A.comp F) (A.comp A)
  have mid : IsPolyTime fun s => midRaw (firstFrame s) (afterFrame s) :=
    polyTouch x y (A.comp F) (A.comp A)
  have right : IsPolyTime fun s => rightRaw (firstFrame s) (afterFrame s) :=
    polyTouch y b (A.comp F) (A.comp A)
  have path : IsPolyTime fun s => pathRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyAnyF left A F) (polyAnyF mid A F)) (polyAnyF right A F)
  have a' := (A.comp F).comp F
  have b' := (A.comp F).comp A
  have x' := (A.comp A).comp F
  have y' := (A.comp A).comp A
  have u := F.comp F
  have v := F.comp A
  have cover : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyTouch a' x' u v) (polyTouch x' y' u v))
      (polyTouch y' b' u v)
  exact combine Bool.and (combine Bool.and
    (polyAllF (P := fun t s => allF agreeRaw s t) (polyAllF polyAgree A F) hr hr)
    (polyAllF path he hr))
    (polyAllF (P := fun t e => anyF coversRaw e t) (polyAnyF cover A F) hr he)

/-! ## A sparse certificate for the surviving forest

Each row `((u,v),(i,j))` orients an edge from higher to lower rank. A child has only one
record. A parent that is itself a child must have the indicated rank; other parents can be
assigned rank zero. -/

open MaximumLeafSpanningTree (touches)

private def ranked (p r : Row) : Bool :=
  decide (p.2.2 < p.2.1) &&
    (!decide (p.1.1 = r.1.1) || (same p.1 r.1 && same p.2 r.2)) &&
    (!decide (p.1.2 = r.1.1) || decide (p.2.2 = r.2.1))

private theorem ranked_iff (p r : Row) : ranked p r = true ↔
    (p.2.2 < p.2.1 ∧ (p.1.1 = r.1.1 → p = r)) ∧ (p.1.2 = r.1.1 → p.2.2 = r.2.1) := by
  simp only [ranked, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, same_iff, ← Prod.ext_iff, or_iff_not_imp_left,
    not_not]

private def forestCheck (E : List Edge) (K : ℕ) (D : List ℕ) (T : List Row) : Bool :=
  !decide (K < D.length) && (T.all fun p => T.all (ranked p)) &&
    E.all fun e => D.any (fun a => touches a e) || T.any fun p => touch p.1.1 p.1.2 e

private theorem forestSound {n K : ℕ} {E : List Edge} {D : List ℕ} {T : List Row}
    (h : forestCheck E K D T = true) : FeedbackVertexSetFeasible (n, E, K) := by
  classical
  simp only [forestCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, ranked_iff, Bool.or_eq_true, List.any_eq_true, touches, touch, same_iff,
    decide_eq_true_eq] at h
  obtain ⟨⟨hk, ht⟩, he⟩ := h
  let S : Finset (Fin n) := D.toFinset.preimage Fin.val Fin.val_injective.injOn
  have hcard : S.card ≤ D.length := by
    rw [← Finset.card_image_of_injective S Fin.val_injective]
    apply le_trans _ (List.toFinset_card_le D)
    exact Finset.card_le_card (Finset.image_subset_iff.2 fun _ h => Finset.mem_preimage.1 h)
  let W := (↑Sᶜ : Set (Fin n))
  have clean (v : W) : v.val.val ∉ D := fun hv =>
    Finset.mem_compl.1 v.property (Finset.mem_preimage.2 (List.mem_toFinset.2 hv))
  let d (a : ℕ) := ((T.find? fun r => decide (r.1.1 = a)).map fun r => r.2.1).getD 0
  have rank (p : Row) (hp : p ∈ T) : d p.1.1 = p.2.1 ∧ d p.1.2 < p.2.1 := by
    constructor <;> unfold d
    · cases h : T.find? (fun r => decide (r.1.1 = p.1.1)) with
      | none => simpa using List.find?_eq_none.1 h _ hp
      | some r =>
        have eq : r.1.1 = p.1.1 := by simpa using List.find?_some h
        have := (ht r (List.mem_of_find?_eq_some h) p hp).1.2 eq
        subst r
        rfl
    · have hlt := (ht p hp p hp).1.1
      cases h : T.find? (fun r => decide (r.1.1 = p.1.2)) with
      | none => exact Nat.zero_lt_of_lt hlt
      | some r =>
        have eq : r.1.1 = p.1.2 := by simpa using List.find?_some h
        exact ((ht p hp r (List.mem_of_find?_eq_some h)).2 eq.symm).symm.trans_lt hlt
  refine ⟨S, hcard.trans hk, PartitionIntoForests.forestOfRanks (fun v => d v.val.val) ?_⟩
  let G := (edgeGraph n E).induce W
  have down (v w : W) (h : G.Adj v w) (le : d w.val.val ≤ d v.val.val) :
      ∃ p ∈ T, p.1 = (v.val.val, w.val.val) := by
    have pair : ∃ p ∈ T, Meets p.1 v.val.val w.val.val := by
      have aux (a b : W) (hab : (a.val.val, b.val.val) ∈ E) :
          ∃ p ∈ T, Meets p.1 a.val.val b.val.val := by
        rcases he _ hab with ⟨t, ht, h | h⟩ | ⟨p, hp, h | h⟩
        · subst t; exact (clean a ht).elim
        · subst t; exact (clean b ht).elim
        · exact ⟨p, hp, .inl h.symm⟩
        · exact ⟨p, hp, .inr (congrArg Prod.swap h.symm)⟩
      rcases h.2 with h | h
      · exact aux v w h
      · obtain ⟨p, hp, h⟩ := aux w v h
        exact ⟨p, hp, Or.symm h⟩
    obtain ⟨p, hp, hp'⟩ := pair
    rcases hp' with h | h
    · exact ⟨p, hp, h⟩
    · have ⟨hd, hl⟩ := rank p hp
      rw [h] at hd hl
      exact absurd le (not_le.mpr (hl.trans_eq hd.symm))
  intro v w z hw hz h₁ h₂
  obtain ⟨p, hp, ep⟩ := down v w hw h₁
  obtain ⟨r, hr, er⟩ := down v z hz h₂
  have e := (ht p hp r hr).1.2 (by rw [ep, er])
  exact Subtype.ext (Fin.ext (congrArg Prod.snd (ep.symm.trans (e ▸ er))))

private theorem existsSurvivorRanks {n : ℕ} {W : Set (Fin n)} {G : SimpleGraph W}
    (h : G.IsAcyclic) :
    ∃ d : W → ℕ, (∀ v, d v < n) ∧ (∀ v w, G.Adj v w → d v ≠ d w) ∧
      ∀ v w z, G.Adj v w → G.Adj v z → d w < d v → d z < d v → w = z := by
  classical
  obtain ⟨d, hd, hne, hu⟩ := FeedbackVertexSetBipartite.forest_depth h
  have hs : Fintype.card W ≤ n := by
    simpa using Fintype.card_le_of_injective (fun v : W => v.val) Subtype.val_injective
  exact ⟨d, fun v => (hd v).trans_le hs, hne, hu⟩

private theorem forestComplete {x : Bits} {n K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance))
    (hw : FeedbackVertexSet.WellFormed (n, E, K)) (hf : FeedbackVertexSetFeasible (n, E, K)) :
    ∃ (D : List ℕ) (T : List Row), forestCheck E K D T = true ∧
      (bitEncode D).length ≤ 4 * (x.length + 1) ^ 2 ∧
      (bitEncode T).length ≤ 36 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨S, hS, h⟩ := hf
  let W := (↑Sᶜ : Set (Fin n))
  let G := (edgeGraph n E).induce W
  obtain ⟨d, hd, hne, hu⟩ := existsSurvivorRanks (G := G) h
  let f (v : W) := v.val.val
  have inj : Function.Injective f := Fin.val_injective.comp Subtype.val_injective
  let ends := (E.map Prod.fst ++ E.map Prod.snd).toFinset
  have count : ends.card ≤ 2 * E.length := by
    simpa [ends, two_mul] using List.toFinset_card_le (E.map Prod.fst ++ E.map Prod.snd)
  let D := S.map Fin.valEmbedding ∩ ends
  let pairs := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2 ∧ d p.2 < d p.1
  let row (v w : W) : Row := ((f v, f w), (d v, d w))
  let T := pairs.image fun p => row p.1 p.2
  have mem (p : Row) : p ∈ T ↔ ∃ v w, (G.Adj v w ∧ d w < d v) ∧ row v w = p := by
    simp [T, pairs]
  have unique {p r : Row} (hp : p ∈ T) (hr : r ∈ T) :
      (p.2.2 < p.2.1 ∧ (p.1.1 = r.1.1 → p = r)) ∧ (p.1.2 = r.1.1 → p.2.2 = r.2.1) := by
    obtain ⟨a, b, ⟨hab, lb⟩, rfl⟩ := (mem _).1 hp
    obtain ⟨c, e, ⟨hce, le⟩, rfl⟩ := (mem _).1 hr
    refine ⟨⟨lb, fun he => ?_⟩, fun he => congrArg d (inj he)⟩
    have := inj he
    subst c
    exact congrArg (row a) (hu a b e hab hce lb le)
  refine ⟨D.toList, T.toList, ?_, ?_, ?_⟩
  · simp only [forestCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      List.all_eq_true, ranked_iff, Bool.or_eq_true, List.any_eq_true, Finset.mem_toList,
      Finset.length_toList]
    have hD : D.card ≤ S.card := (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.card_map _).le
    refine ⟨⟨hD.trans hS, fun _ hp _ hr => unique hp hr⟩, ?_⟩
    rintro ⟨a, b⟩ he
    obtain ⟨ha, hb, hab, -⟩ := hw.2 _ he
    by_cases h₁ : (⟨a, ha⟩ : Fin n) ∈ S
    · exact .inl ⟨a, Finset.mem_inter.2 ⟨Finset.mem_map.2 ⟨_, h₁, rfl⟩,
        List.mem_toFinset.2 (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he))⟩,
        by simp [touches]⟩
    by_cases h₂ : (⟨b, hb⟩ : Fin n) ∈ S
    · exact .inl ⟨b, Finset.mem_inter.2 ⟨Finset.mem_map.2 ⟨_, h₂, rfl⟩,
        List.mem_toFinset.2 (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he))⟩,
        by simp [touches]⟩
    let u : W := ⟨⟨a, ha⟩, Finset.mem_compl.2 h₁⟩
    let v : W := ⟨⟨b, hb⟩, Finset.mem_compl.2 h₂⟩
    have adj : G.Adj u v := ⟨fun h => hab (congrArg Fin.val h), .inl he⟩
    right
    rcases (hne _ _ adj).lt_or_gt with l | l
    · exact ⟨row v u, (mem _).2 ⟨v, u, ⟨adj.symm, l⟩, rfl⟩, by simp [touch, same, row, f, v, u]⟩
    · exact ⟨row u v, (mem _).2 ⟨u, v, ⟨adj, l⟩, rfl⟩, by simp [touch, same, row, f, u, v]⟩
  · have hD : D.card ≤ 2 * E.length := (Finset.card_le_card Finset.inter_subset_right).trans count
    have b := list_nat_encode_length_le D.toList x.length fun a ha => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_inter.1 (Finset.mem_toList.1 ha)).1
      exact (Nat.size_le_size v.isLt.le).trans (vertex_width hx)
    rw [Finset.length_toList] at b
    apply b.trans
    have hd := hD.trans (Nat.mul_le_mul_left 2 (decoded_middle_list_length_le hx))
    apply (Nat.mul_le_mul_right _ hd).trans
    nlinarith
  · apply length_bound hx
    · intro p hp
      obtain ⟨v, w, -, rfl⟩ := (mem _).1 (Finset.mem_toList.1 hp)
      exact ⟨v.val.isLt, w.val.isLt, hd v, hd w⟩
    · rw [Finset.length_toList]
      apply le_trans _ count
      apply Finset.card_le_card_of_injOn (fun p => p.1.1)
      · intro p hp
        obtain ⟨v, w, ⟨h, -⟩, rfl⟩ := (mem _).1 hp
        apply List.mem_toFinset.2
        rcases h.2 with h | h
        · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)
        · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) h)
      · exact fun _ hp _ hr => (unique hp hr).1.2

private abbrev Witness := List Edge × List ℕ × List Row

private def rankRaw (s t : Bits) := ranked (readRow s) (readRow t)
private def deletes (e a : Bits) := touches (decodeNat a) (readEdge e)
private def points (e p : Bits) := touch (readRow p).1.1 (readRow p).1.2 (readEdge e)
private def accounted (dt e : Bits) :=
  anyF deletes e (firstFrame dt) || anyF points e (afterFrame dt)

open MaximumLeafSpanningTree (gcInst gcCheck_eq)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

-- Use a coloring with as many colors as vertices to check the original simple edge list.
private def original (q : Bits × Bits) : Bool :=
  let es := firstFrame (afterFrame q.1)
  let dt := afterFrame q.2
  let ts := afterFrame dt
  (bitDecode (α := FeedbackVertexSetInstance) q.1).isSome &&
    (bitDecode (α := Witness) q.2).isSome &&
    gcCheck (gcInst (firstFrame q.1) es) (firstFrame q.2) &&
    !frameLt (afterFrame (afterFrame q.1)) (firstFrame dt) &&
    allF (fun t s => allF rankRaw s t) ts ts && allF accounted dt es

private theorem original_iff {x w : Bits} {n K : ℕ} {E C : List Edge} {D : List ℕ} {T : List Row}
    (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance))
    (hw : bitDecode w = some ((C, D, T) : Witness)) :
    original (x, w) = true ↔ GraphColoring.Verification.ok n n E C = true ∧
      forestCheck E K D T = true := by
  obtain ⟨hn, h⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h
  obtain ⟨hc, hdt⟩ := decode_pair_fields hw
  obtain ⟨hd, ht⟩ := decode_pair_fields hdt
  have hRank : allF (fun t s => allF rankRaw s t) (afterFrame (afterFrame w))
      (afterFrame (afterFrame w)) = T.all fun p => T.all (ranked p) := by
    refine allF_decode ht fun s p hp => allF_decode ht fun t r hr => ?_
    simp only [rankRaw, readRow_eq hp, readRow_eq hr]
  have hEdges : allF accounted (afterFrame w) (firstFrame (afterFrame x)) =
      E.all fun e => D.any (fun a => touches a e) || T.any fun p => touch p.1.1 p.1.2 e := by
    refine allF_decode he fun s e hse => ?_
    unfold accounted
    congr 1
    · refine anyF_decode hd fun b a ha => ?_
      simp only [deletes, readEdge_eq hse, Option.some.inj ha]
    · refine anyF_decode ht fun t p hp => ?_
      simp only [points, readEdge_eq hse, readRow_eq hp]
  simp only [original, hx, hw, Option.isSome_some, Bool.true_and, gcCheck_eq hn he hc,
    frameLt_decode hd, Option.some.inj hk, hRank, hEdges, forestCheck, Bool.and_eq_true, and_assoc]

private theorem polyRank : IsPolyTime fun s => rankRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := (F.comp F).comp F
  have b := (F.comp F).comp A
  have x := (F.comp A).comp F
  have y := (F.comp A).comp A
  have a' := (A.comp F).comp F
  have b' := (A.comp F).comp A
  have x' := (A.comp A).comp F
  have y' := (A.comp A).comp A
  have parents := combine Bool.and (polyNatEq a a') (polyNatEq b b')
  have ranks := combine Bool.and (polyNatEq x x') (polyNatEq y y')
  have consistent := combine Bool.or (polyNotB (polyNatEq a a')) (combine Bool.and parents ranks)
  exact combine Bool.and (combine Bool.and (polyNatLt y x) consistent)
    (combine Bool.or (polyNotB (polyNatEq b a')) (polyNatEq y x'))

private theorem polyOriginal : IsPolyTime original := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hdel : IsPolyTime fun s => deletes (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (F.comp F) A) (polyNatEq (F.comp A) A)
  have hpoint : IsPolyTime fun s => points (firstFrame s) (afterFrame s) :=
    polyTouch ((A.comp F).comp F) ((A.comp F).comp A) (F.comp F) (F.comp A)
  have hacc : IsPolyTime fun s => accounted (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hdel A (F.comp F)) (polyAnyF hpoint A (F.comp A))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := F.comp hu
  have w := A.comp hu
  have es := (x.comp A).comp F
  have ts := (w.comp A).comp A
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have he := polyDecodable_list hp
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod he polyDecodable_nat)
  have hw : PolyDecodable Witness := polyDecodable_prod he (polyDecodable_prod
    (polyDecodable_list polyDecodable_nat) (polyDecodable_list (polyDecodable_prod hp hp)))
  have hgc : IsPolyTime fun s => gcInst (firstFrame (StreamScan.unframeBits (firstFrame s)))
      (firstFrame (afterFrame (StreamScan.unframeBits (firstFrame s)))) := by
    simp only [gcInst, List.append_assoc]
    exact polyPack (x.comp F) (polyPack es (x.comp F))
  have hc := (StreamScan.polyPair hgc (w.comp F)).comp isPolyTime_gcCheck
  have hd := combine Bool.and (combine Bool.and (hi _ x) (hw _ w)) hc
  have hsize := polyNotB (polyFrameLt ((x.comp A).comp A) ((w.comp A).comp F))
  have ht := polyAllF (P := fun t s => allF rankRaw s t) (polyAllF polyRank A F) ts ts
  have h := combine Bool.and (combine Bool.and (combine Bool.and hd hsize) ht)
    (polyAllF hacc (w.comp A) es)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, original]

private theorem original_complete {x : Bits} {n K : ℕ} {E : List Edge}
    (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance))
    (hw : FeedbackVertexSet.WellFormed (n, E, K)) (hf : FeedbackVertexSetFeasible (n, E, K)) :
    ∃ w : Bits, w.length ≤ 72 * (x.length + 1) ^ 2 ∧ original (x, w) = true := by
  have hc : (edgeGraph n E).Colorable n := ⟨SimpleGraph.Coloring.mk id fun h => h.ne⟩
  obtain ⟨C, hC, hl, hb⟩ := GraphColoring.Verification.complete (n := n) (es := E) (K := n) hw hc
  obtain ⟨D, T, h, hd, ht⟩ := forestComplete hx hw hf
  refine ⟨bitEncode ((C, D, T) : Witness), ?_, (original_iff hx (bitDecode_bitEncode _)).2 ⟨hC, h⟩⟩
  have he := decoded_middle_list_length_le hx
  have len := GraphColoring.Verification.witness_length_le C (2 * E.length) hb
  rw [hl] at len
  have bound := len.trans (Nat.mul_le_mul he (show 6 * (2 * E.length) + 3 ≤ 12 * x.length + 3
    by omega))
  change (delimit (bitEncode C) ++ (delimit (bitEncode D) ++ bitEncode T)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem original_sound {x w : Bits} (h : original (x, w) = true) :
    ∃ i : FeedbackVertexSetInstance, bitDecode x = some i ∧ FeedbackVertexSet.WellFormed i ∧
      FeedbackVertexSetFeasible i := by
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none => simp [original, hx] at h
  | some i =>
    obtain ⟨n, E, K⟩ := i
    cases hw : bitDecode (α := Witness) w with
    | none => simp [original, hw] at h
    | some c =>
      obtain ⟨C, D, T⟩ := c
      obtain ⟨hc, hf⟩ := (original_iff hx hw).1 h
      exact ⟨_, rfl, (GraphColoring.Verification.sound hc).1, forestSound hf⟩

/-- There is a polynomial-time verifier such that for every string `x` decoding to a feedback
vertex set instance `(n, es, K)`, it accepts some certificate of length at most
`72 * (x.length + 1) ^ 2` exactly when `es` is a simple edge list on `Fin n` and deleting at
most `K` vertices leaves a forest. No subdivision hypothesis is needed. -/
public theorem exists_forest_verifier :
    ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
      ∀ (x : List Bool) (i : FeedbackVertexSetInstance), bitDecode x = some i →
        (FeedbackVertexSet.WellFormed i ∧ FeedbackVertexSetFeasible i ↔
          ∃ w : List Bool, w.length ≤ 72 * (x.length + 1) ^ 2 ∧ V (x, w) = true) := by
  refine ⟨original, polyOriginal, ?_⟩
  rintro x ⟨n, E, K⟩ hx
  refine ⟨fun h => original_complete hx h.1 h.2, ?_⟩
  rintro ⟨w, -, hw⟩
  obtain ⟨i, hi, hs⟩ := original_sound hw
  exact Option.some.inj (hi.symm.trans hx) ▸ hs

-- The first frame gives the path records; the remainder is the colored FVS certificate.
private def verify (V : Bits × Bits → Bool) (q : Bits × Bits) : Bool :=
  let k := afterFrame (afterFrame q.1)
  let rs := firstFrame q.2
  V (q.1, afterFrame q.2) && (undelimit q.2).isSome &&
    (bitDecode (α := List Row) rs).isSome && !k.isEmpty &&
    !decide (decodeNat (firstFrame q.1) < decodeNat k) &&
    checkRaw (firstFrame (afterFrame q.1)) rs

private theorem polyVerify {V : Bits × Bits → Bool} (hV : IsPolyTime V) :
    IsPolyTime (verify V) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hk := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hr := hw.comp polyFirstFrame
  have he := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hd : PolyDecodable (List Row) := polyDecodable_list (polyDecodable_prod hp hp)
  have h₁ := (StreamScan.polyPair hx (hw.comp polyAfterFrame)).comp hV
  have h₂ := combine Bool.and (combine Bool.and h₁ (hw.comp StreamScan.polyUndelimitIsSome))
    (hd _ hr)
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyNotB (hk.comp polyIsEmpty)))
    (polyNotB (polyNatLt (hx.comp polyFirstFrame) hk))
  have h := combine Bool.and h₃ (polyCheckRaw he hr)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

private theorem verify_iff {V : Bits × Bits → Bool} {x w : Bits} {n K : ℕ} {E : List Edge}
    {R : List Row} (hx : bitDecode x = some ((n, E, K) : FeedbackVertexSetInstance))
    (hr : bitDecode (firstFrame w) = some R) :
    verify V (x, w) = true ↔ V (x, afterFrame w) = true ∧ (undelimit w).isSome = true ∧
      0 < K ∧ K ≤ n ∧ Valid E R := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  have pos : 0 < K ↔ (afterFrame (afterFrame x)).isEmpty = false := by
    rw [Nat.pos_iff_ne_zero, ← (Option.some.inj hk : decodeNat _ = K), ne_eq,
      decodeNat_eq_zero_iff, ← List.isEmpty_iff, Bool.not_eq_true]
  simp only [verify, hr, Option.isSome_some, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Option.some.inj hn, Option.some.inj hk, not_lt, pos,
    checkRaw_eq he hr, check_iff, and_assoc, true_and]

/-- **FEEDBACK VERTEX SET on 2-subdivision graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetTwoSubdivision_mem_NP :
    feedbackVertexSetTwoSubdivisionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 145 * (Polynomial.X + 1) ^ 2, verify original,
    polyVerify polyOriginal, fun x => ?_⟩
  constructor
  · cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [feedbackVertexSetTwoSubdivisionDec, hx]
    | some i =>
      obtain ⟨n, E, K⟩ := i
      simp only [feedbackVertexSetTwoSubdivisionDec, hx, decide_eq_true_eq]
      rintro ⟨⟨hw, hK, hn, hsub⟩, hf⟩
      obtain ⟨R, hv, hl⟩ := complete hw hsub
      obtain ⟨w, hwlen, hw'⟩ := original_complete hx hw hf
      refine ⟨delimit (bitEncode R) ++ w, ?_, ?_⟩
      · have := length_bound hx (fun _ h => bounds hw hv h) hl
        have hpos : 0 < (x.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        simp [length_delimit]
        omega
      · rw [verify_iff (R := R) hx (by simp), afterFrame_delimit, undelimit_delimit]
        exact ⟨hw', rfl, hK, hn, hv⟩
  · rintro ⟨w, -, h⟩
    have h' := h
    simp only [verify, Bool.and_eq_true, and_assoc] at h'
    obtain ⟨⟨n, E, K⟩, hx, hw, hf⟩ := original_sound h'.1
    cases hr : bitDecode (α := List Row) (firstFrame w) with
    | none => simp [hr] at h'
    | some R =>
      obtain ⟨-, -, hK, hn, hv⟩ := (verify_iff hx hr).1 h
      simp only [feedbackVertexSetTwoSubdivisionDec, hx, decide_eq_true_eq]
      exact ⟨⟨hw, hK, hn, sound hw hv⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
