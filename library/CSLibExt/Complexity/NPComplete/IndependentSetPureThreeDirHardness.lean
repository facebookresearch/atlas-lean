/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal.Grid
import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal.Segments
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# INDEPENDENT SET on PURE-3-DIR graphs is NP-hard

SAT has a polynomial-time many-one reduction to INDEPENDENT SET on PURE-3-DIR graphs, with the
instances, the well-formedness condition and the encoding of
`CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirDefs`: every bit string is mapped to an
instance with the same answer. Membership in NP is proved in
`CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDirMemNP`.

The NP-completeness is Theorem 1 of Kratochvíl and Nešetřil (1990); the NP-hardness half is
formalized here. This formalisation makes no claim of independence or priority.

Source:
J. Kratochvíl and J. Nešetřil, "INDEPENDENT SET and CLIQUE problems in intersection-defined
classes of graphs", Commentationes Mathematicae Universitatis Carolinae 31(1) (1990), 85-93,
http://dml.cz/dmlcz/106821 (Theorem 1);
J. Kratochvíl and J. Matoušek, "Intersection graphs of segments", Journal of Combinatorial
Theory, Series B 62 (1994), 289-315, doi:10.1006/jctb.1994.1071 (recognition of PURE-k-DIR is
in NP);
ISGCI, *Information System on Graph Classes and their Inclusions*, class PURE-3-DIR (gc_868),
problem Independent set: NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open Internal

/-! ### The instance of a clause matrix -/

/-- The edges between the positions of adjacent nodes, each listed once. -/
private def edgesOf (v : List Node) : List (ℕ × ℕ) :=
  v.zipIdx.flatMap fun a => v.zipIdx.flatMap fun c =>
    if decide (a.2 < c.2) && adj a.1 c.1 then [(a.2, c.2)] else []

private theorem mem_edgesOf {v : List Node} {i j : ℕ} :
    (i, j) ∈ edgesOf v ↔ i < j ∧ ∃ (hi : i < v.length) (hj : j < v.length),
      adj v[i] v[j] = true := by
  simp only [edgesOf, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, i'⟩, ha, ⟨c, j'⟩, hc, h⟩
    dsimp only at ha hc h
    split_ifs at h with hh
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hi, hai⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hj, hcj⟩ := List.getElem?_eq_some_iff.mp hc
      refine ⟨hh.1, hi, hj, ?_⟩
      rw [hai, hcj]
      exact hh.2
    · simp at h
  · rintro ⟨hij, hi, hj, h⟩
    refine ⟨(v[i], i), List.getElem?_eq_getElem hi, (v[j], j), List.getElem?_eq_getElem hj, ?_⟩
    simp [hij, h]

private theorem edgesOf_nodup (v : List Node) : (edgesOf v).Nodup := by
  have hz : v.zipIdx.Pairwise (fun a c => a.2 ≠ c.2) := by
    have h := List.nodup_zipIdx_map_snd v
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h
    exact h
  have one : ∀ a c : Node × ℕ,
      (if decide (a.2 < c.2) && adj a.1 c.1 then [(a.2, c.2)] else []).Nodup :=
    fun a c => by split <;> simp
  have memv : ∀ (a c : Node × ℕ) (e : ℕ × ℕ),
      e ∈ (if decide (a.2 < c.2) && adj a.1 c.1 then [(a.2, c.2)] else []) →
        e = (a.2, c.2) := by
    intro a c e h
    split at h
    · exact List.mem_singleton.mp h
    · simp at h
  refine List.nodup_flatMap.mpr ⟨fun a _ => List.nodup_flatMap.mpr ⟨fun c _ => one a c, ?_⟩, ?_⟩
  · refine List.Pairwise.imp (fun {c c'} (hne : c.2 ≠ c'.2) => ?_) hz
    intro e he he'
    exact hne (Prod.mk.inj ((memv _ _ _ he).symm.trans (memv _ _ _ he'))).2
  · refine List.Pairwise.imp (fun {a a'} (hne : a.2 ≠ a'.2) => ?_) hz
    intro e he he'
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp he
    obtain ⟨c', _, hc'⟩ := List.mem_flatMap.mp he'
    exact hne (Prod.mk.inj ((memv _ _ _ hc).symm.trans (memv _ _ _ hc'))).1

/-- The instance built from the grid of `m` clauses over `n` variables. -/
private def build (m n : ℕ) (b : List Bool) : TriangleFreeIndependentSetInstance :=
  ((nodes m n b).length, edgesOf (nodes m n b), (cliques m n b).length)

private theorem graph_adj (v : List Node) (i j : Fin v.length) :
    (Cslib.Complexity.Karp.edgeGraph v.length (edgesOf v)).Adj i j ↔
      i ≠ j ∧ adj v[i] v[j] = true := by
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, mem_edgesOf, mem_edgesOf]
  constructor
  · rintro ⟨hne, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, by rw [adj_comm]; exact h⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact .inl ⟨hlt, i.isLt, j.isLt, h⟩
    · exact .inr ⟨hlt, j.isLt, i.isLt, by rw [adj_comm]; exact h⟩

private theorem build_wellFormed {m n : ℕ} (b : List Bool) (hm : 0 < m) :
    WellFormed (build m n b) := by
  refine ⟨⟨edgesOf_nodup _, ?_⟩, ?_, cliques_pos b hm, cliques_length_le m n b⟩
  · rintro ⟨i, j⟩ he
    obtain ⟨hlt, hi, hj, _⟩ := mem_edgesOf.mp he
    exact ⟨hi, hj, hlt.ne, fun hr => absurd (mem_edgesOf.mp hr).1 (by omega)⟩
  · exact isPureKDirGraph_of_nodes (nodes_nodup m n b) (fun _ ha => slot_lt ha)
      (fun _ ha _ hc h1 h2 => no_clash ha hc h1 h2) _ (graph_adj _)

private theorem card_filter (v : List Node) (σ : Node → Bool) :
    (Finset.univ.filter fun i : Fin v.length => σ v[i] = true).card = v.countP σ := by
  have h1 : (Finset.univ.filter fun i : Fin v.length => σ v[i] = true) =
      ((List.finRange v.length).filter fun i => σ v[i]).toFinset := by
    ext i
    simp
  rw [h1, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← List.countP_eq_length_filter]
  conv_rhs => rw [← List.map_getElem_finRange v]
  rw [List.countP_map]
  rfl

private theorem feasible_iff {m n : ℕ} {b : List Bool} :
    TriangleFreeIndependentSetFeasible (build m n b) ↔
      ∃ σ, Indep m n b σ ∧ Tight m n b σ := by
  classical
  let v := nodes m n b
  have hd : v.Nodup := nodes_nodup m n b
  change (∃ z : Finset (Fin v.length), (cliques m n b).length ≤ z.card ∧
      (Cslib.Complexity.Karp.edgeGraph v.length (edgesOf v)).IsIndepSet ↑z) ↔ _
  constructor
  · rintro ⟨z, hz, hind⟩
    let σ : Node → Bool := fun a => decide (∃ i ∈ z, v[i] = a)
    have hσ : ∀ i : Fin v.length, σ v[i] = true ↔ i ∈ z := by
      intro i
      simp only [σ, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, he⟩
        rwa [Fin.ext ((List.Nodup.getElem_inj_iff hd).mp he)] at hj
      · exact fun hi => ⟨i, hi, rfl⟩
    have hindep : Indep m n b σ := by
      intro a ha c hc hsa hsc
      by_contra hadj
      obtain ⟨i, hi, rfl⟩ := (by simpa [σ] using hsa : ∃ i ∈ z, v[i] = a)
      obtain ⟨j, hj, rfl⟩ := (by simpa [σ] using hsc : ∃ j ∈ z, v[j] = c)
      have h : adj v[i] v[j] = true := by simpa using hadj
      have hne : i ≠ j := by
        rintro rfl
        rw [adj_self] at h
        exact Bool.false_ne_true h
      exact hind hi hj hne ((graph_adj v i j).mpr ⟨hne, h⟩)
    refine ⟨σ, hindep, tight_of_count hindep ?_⟩
    rw [← card_filter]
    refine hz.trans (le_of_eq ?_)
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hσ i).symm
  · rintro ⟨σ, hi, ht⟩
    refine ⟨Finset.univ.filter fun i : Fin v.length => σ v[i] = true, ?_, ?_⟩
    · rw [card_filter]; exact count_of_tight ht
    · intro i hi' j hj' hne hadj
      have h1 := (Finset.mem_filter.mp hi').2
      have h2 := (Finset.mem_filter.mp hj').2
      have h3 := hi v[i] (List.getElem_mem _) v[j] (List.getElem_mem _) h1 h2
      rw [((graph_adj v i j).mp hadj).2] at h3
      exact Bool.noConfusion h3

private theorem accepts_iff {φ : CNF} {n : ℕ} (hφ : ∀ c ∈ φ, c.length ≤ n) :
    Accepts φ.length (2 * n) (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.range n).map x, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨k, hk, hh, hl⟩ := hx i hi
    have hk' := (getD_paddedBits hφ hi hk).mp hh
    refine ⟨k / 2, decide (k % 2 = 0), hk', ?_⟩
    simp only [litTrue_eq, decide_eq_true_eq] at hl
    rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, hl]
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
    obtain ⟨j, t, hj, ht⟩ := ha φ[i] (List.getElem_mem hi)
    have hjn : j < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1
      (hφ _ (List.getElem_mem hi))
    refine ⟨2 * j + (if t then 0 else 1), by split <;> omega, ?_, ?_⟩
    · rw [hitAt, getD_paddedBits hφ hi (by split <;> omega)]
      cases t <;> simpa [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
        show 2 * j / 2 = j by omega] using hj
    · cases t <;> simp [litTrue_eq, List.getD_eq_getElem?_getD, ht,
        show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega,
        show 2 * j / 2 = j by omega]

/-! ### Reading the padded input -/

private def leadStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [true])
  | _, _ => (false, [])

private def restStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [])
  | true, false => (false, [])
  | false, c => (false, [c])

/-- The leading run of ones. -/
private def lead (x : List Bool) : List Bool := StreamScan.scan leadStep (fun _ => []) true x

/-- What follows the first zero. -/
private def rest (x : List Bool) : List Bool := StreamScan.scan restStep (fun _ => []) true x

private theorem lead_rest (k : ℕ) (y : List Bool) :
    lead (List.replicate k true ++ false :: y) = List.replicate k true ∧
      rest (List.replicate k true ++ false :: y) = y := by
  have hy : ∀ z : List Bool, StreamScan.scan leadStep (fun _ => []) false z = [] ∧
      StreamScan.scan restStep (fun _ => []) false z = z := by
    intro z
    induction z with
    | nil => simp [StreamScan.scan]
    | cons c z ih =>
      refine ⟨?_, ?_⟩
      · simp only [StreamScan.scan, leadStep, List.nil_append]; exact ih.1
      · simp only [StreamScan.scan, restStep, List.singleton_append]; exact congrArg _ ih.2
  induction k with
  | zero => simpa [lead, rest, StreamScan.scan, leadStep, restStep] using hy y
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, lead, rest, StreamScan.scan, leadStep,
      restStep]
    exact ⟨congrArg _ ih.1, ih.2⟩

/-- The instance read from a padded input: a fixed yes-instance when there is no clause. -/
private def emit (x : List Bool) : TriangleFreeIndependentSetInstance :=
  if (lead (rest x)).length = 0 then (1, [], 1)
  else build (lead (rest x)).length (lead x).length (rest (rest x))

private def reduce (w : List Bool) : List Bool := bitEncode (emit (padDense w))

/-! ### Polynomial time -/

section Poly

open PolyRaw

private abbrev In3 := List Bool × List Bool × List Bool

private theorem poly_getD {α : Type} [BitstringEncoding α] {f : α → List Bool} {g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => (f a).getD (g a) false) := by
  refine (((hf.pair hg).comp dropTakeOne).comp (of_bits (FrameLoop.polyHead polyId))).congr ?_
  intro a
  simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
    List.getD_eq_getElem?_getD]

private theorem poly_le {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => decide (f a ≤ g a)) :=
  ((hf.pair (hg.comp succ)).comp natLt).congr fun a => by simp

private theorem poly_eq {α : Type} [BitstringEncoding α] {f g : α → ℕ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp natEq

/-- One `true` for each table entry equal to `q`. -/
private def tabHit (q : ℕ × ℕ × ℕ × ℕ) : List Bool :=
  entries.flatMap fun e => if decide (e.1 = q.1) && decide (e.2.1 = q.2.1) &&
    decide (e.2.2.1 = q.2.2.1) && decide (e.2.2.2 = q.2.2.2) then [true] else []

private theorem contains_eq (q : ℕ × ℕ × ℕ × ℕ) :
    entries.contains q = decide (0 < (tabHit q).length) := by
  have key : ∀ l : List (ℕ × ℕ × ℕ × ℕ), l.contains q = decide (0 < (l.flatMap fun e =>
      if decide (e.1 = q.1) && decide (e.2.1 = q.2.1) && decide (e.2.2.1 = q.2.2.1) &&
        decide (e.2.2.2 = q.2.2.2) then [true] else []).length) := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.contains_cons, ih, List.flatMap_cons, List.length_append]
      obtain ⟨e1, e2, e3, e4⟩ := e
      obtain ⟨q1, q2, q3, q4⟩ := q
      by_cases h : e1 = q1 ∧ e2 = q2 ∧ e3 = q3 ∧ e4 = q4
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp
      · have h' : ((q1, q2, q3, q4) == (e1, e2, e3, e4)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
          intro h''
          exact h ⟨h''.1.symm, h''.2.1.symm, h''.2.2.1.symm, h''.2.2.2.symm⟩
        rw [h']
        have h3 : (decide (e1 = q1) && decide (e2 = q2) && decide (e3 = q3) &&
            decide (e4 = q4)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          tauto
        simp [h3]
  exact key entries

private theorem poly_link : PolyRaw (fun p : Node × Node => link p.1 p.2) := by
  have a1 : PolyRaw (fun p : Node × Node => p.1.1) := fst.comp fst
  have a2 : PolyRaw (fun p : Node × Node => p.1.2.1) := fst.comp snd_fst
  have a3 : PolyRaw (fun p : Node × Node => p.1.2.2) := fst.comp snd_snd
  have c1 : PolyRaw (fun p : Node × Node => p.2.1) := snd.comp fst
  have c2 : PolyRaw (fun p : Node × Node => p.2.2.1) := snd.comp snd_fst
  have c3 : PolyRaw (fun p : Node × Node => p.2.2.2) := snd.comp snd_snd
  have hnear : PolyRaw (fun p : Node × Node => near p.1 p.2) :=
    boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (poly_le a1 (c1.natAdd (const 1)))
      (poly_le c1 (a1.natAdd (const 1)))) (poly_le a2 (c2.natAdd (const 1))))
      (poly_le c2 (a2.natAdd (const 1)))
  have hq : PolyRaw (fun p : Node × Node =>
      (p.1.2.2, p.2.2.2, p.2.1 + 1 - p.1.1, p.2.2.1 + 1 - p.1.2.1)) :=
    a3.pair (c3.pair (((c1.natAdd (const 1)).natSub a1).pair ((c2.natAdd (const 1)).natSub a2)))
  have ht : PolyRaw (fun q : ℕ × ℕ × ℕ × ℕ => tabHit q) := by
    refine listFlatMap (h := fun _ : ℕ × ℕ × ℕ × ℕ => entries)
      (f := fun (q e : ℕ × ℕ × ℕ × ℕ) => if decide (e.1 = q.1) && decide (e.2.1 = q.2.1) &&
        decide (e.2.2.1 = q.2.2.1) && decide (e.2.2.2 = q.2.2.2) then [true] else [])
      (const _) ?_
    have e1 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.2.1) := snd.comp fst
    have e2 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.2.2.1) := snd.comp snd_fst
    have e3 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.2.2.2.1) :=
      snd.comp (snd.comp snd_fst)
    have e4 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.2.2.2.2) :=
      snd.comp (snd.comp snd_snd)
    have q1 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.1.1) := fst.comp fst
    have q2 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.1.2.1) := fst.comp snd_fst
    have q3 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.1.2.2.1) :=
      fst.comp (snd.comp snd_fst)
    have q4 : PolyRaw (fun r : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) => r.1.2.2.2) :=
      fst.comp (snd.comp snd_snd)
    exact ite (boolOp (· && ·) (boolOp (· && ·) (boolOp (· && ·) (poly_eq e1 q1) (poly_eq e2 q2))
      (poly_eq e3 q3)) (poly_eq e4 q4)) (const _) nil
  have hc : PolyRaw (fun p : Node × Node =>
      entries.contains (p.1.2.2, p.2.2.2, p.2.1 + 1 - p.1.1, p.2.2.1 + 1 - p.1.2.1)) :=
    ((const 0).pair ((hq.comp ht).comp length) |>.comp natLt).congr fun p => (contains_eq _).symm
  refine (boolOp (· && ·) hnear hc).congr fun p => ?_
  unfold link
  rfl

private theorem poly_adj : PolyRaw (fun p : Node × Node => adj p.1 p.2) :=
  boolOp (· || ·) poly_link ((snd.pair fst).comp poly_link)

private abbrev Ctx := (List Node × (Node × ℕ)) × (Node × ℕ)

private def edgeTest (r : Ctx) : List (ℕ × ℕ) :=
  if decide (r.1.2.2 < r.2.2) && adj r.1.2.1 r.2.1 then [(r.1.2.2, r.2.2)] else []

private theorem poly_edgeTest : PolyRaw edgeTest := by
  have ha : PolyRaw (fun r : Ctx => r.1.2) := fst.comp snd
  have hc : PolyRaw (fun r : Ctx => r.2) := snd
  have hi : PolyRaw (fun r : Ctx => r.1.2.2) := ha.comp snd
  have hj : PolyRaw (fun r : Ctx => r.2.2) := hc.comp snd
  have hlt : PolyRaw (fun r : Ctx => decide (r.1.2.2 < r.2.2)) := (hi.pair hj).comp natLt
  have hadj : PolyRaw (fun r : Ctx => adj r.1.2.1 r.2.1) :=
    (((ha.comp fst).pair (hc.comp fst)).comp poly_adj).congr fun _ => rfl
  have hb : PolyRaw (fun r : Ctx => decide (r.1.2.2 < r.2.2) && adj r.1.2.1 r.2.1) :=
    boolOp (· && ·) hlt hadj
  have hs : PolyRaw (fun r : Ctx => [(r.1.2.2, r.2.2)]) := singleton (hi.pair hj)
  exact (ite hb hs nil).congr fun r => by unfold edgeTest; rfl

private theorem poly_edgesOf : PolyRaw edgesOf := by
  have hzi : PolyRaw (fun q : List Node × (Node × ℕ) => q.1.zipIdx) :=
    fst.comp (zipIdx (δ := Node))
  have hin : PolyRaw (fun q : List Node × (Node × ℕ) => q.1.zipIdx.flatMap fun c =>
      edgeTest (q, c)) :=
    listFlatMap (h := fun q : List Node × (Node × ℕ) => q.1.zipIdx)
      (f := fun (q : List Node × (Node × ℕ)) (c : Node × ℕ) => edgeTest (q, c)) hzi
      (poly_edgeTest.congr fun _ => rfl)
  have hout := listFlatMap (h := fun v : List Node => v.zipIdx)
    (f := fun (v : List Node) (a : Node × ℕ) => v.zipIdx.flatMap fun c => edgeTest ((v, a), c))
    (zipIdx (δ := Node)) hin
  exact hout.congr fun v => by unfold edgesOf edgeTest; rfl

private theorem poly_cliques : PolyRaw (fun p : In3 => cliques p.1.length p.2.1.length p.2.2) := by
  have hcaps : PolyRaw (fun p : In3 => capCliques p.2.1.length) := by
    refine listMap (h := fun p : In3 => List.range p.2.1.length) (f := fun _ j =>
      [((0 : ℕ), 2 * j + 1, (7 : ℕ)), (0, 2 * j + 2, 4)]) (snd_fst.comp rangeLength) ?_
    have hj : PolyRaw (fun q : In3 × ℕ => q.2) := snd
    exact cons ((const 0).pair ((((const 2).natMul hj).natAdd (const 1)).pair (const 7)))
      (singleton ((const 0).pair ((((const 2).natMul hj).natAdd (const 2)).pair (const 4))))
  have hrows : PolyRaw (fun p : In3 =>
      (List.range p.1.length).flatMap (rowCliques (2 * p.2.1.length) p.2.2)) := by
    refine listFlatMap (h := fun p : In3 => List.range p.1.length)
      (f := fun p i => rowCliques (2 * p.2.1.length) p.2.2 i) (fst.comp rangeLength) ?_
    have hi : PolyRaw (fun q : In3 × ℕ => q.2) := snd
    have hw : PolyRaw (fun q : In3 × ℕ => 2 * q.1.2.1.length) :=
      (const 2).natMul (fst.comp (snd_fst.comp length))
    have hr : PolyRaw (fun q : In3 × ℕ => List.range (2 * q.1.2.1.length)) :=
      ((fst.comp (snd_fst.comp (append PolyRaw.id PolyRaw.id))).comp rangeLength).congr
        fun q => by simp [two_mul]
    have hcells : PolyRaw (fun q : In3 × ℕ => (List.range (2 * q.1.2.1.length)).flatMap
        (cellCliques (2 * q.1.2.1.length) q.1.2.2 q.2)) := by
      refine listFlatMap (h := fun q : In3 × ℕ => List.range (2 * q.1.2.1.length))
        (f := fun q k => cellCliques (2 * q.1.2.1.length) q.1.2.2 q.2 k) hr ?_
      have ri : PolyRaw (fun r : (In3 × ℕ) × ℕ => r.1.2) := fst.comp snd
      have rk : PolyRaw (fun r : (In3 × ℕ) × ℕ => r.2) := snd
      have rw' : PolyRaw (fun r : (In3 × ℕ) × ℕ => 2 * r.1.1.2.1.length) := fst.comp hw
      have rb : PolyRaw (fun r : (In3 × ℕ) × ℕ => r.1.1.2.2) := fst.comp (fst.comp snd_snd)
      have hslot : PolyRaw (fun r : (In3 × ℕ) × ℕ =>
          rungSlot (2 * r.1.1.2.1.length) r.1.1.2.2 r.1.2 r.2) :=
        ite (poly_getD rb ((ri.natMul rw').natAdd rk)) (const 3) (const 2)
      have I1 := ri.natAdd (const 1)
      have K1 := rk.natAdd (const 1)
      exact cons (cons (I1.pair (K1.pair (const 0))) (cons (I1.pair (K1.pair (const 1)))
        (singleton (I1.pair (K1.pair hslot))))) (singleton (cons (I1.pair (K1.pair (const 4)))
          (singleton (I1.pair (K1.pair (const 5))))))
    exact cons (singleton ((hi.natAdd (const 1)).pair ((const 0).pair (const 0))))
      (cons (singleton ((hi.natAdd (const 1)).pair ((hw.natAdd (const 1)).pair (const 6))))
        hcells)
  exact hcaps.append hrows

private theorem emit_poly : PolyRaw emit := by
  have hlead : PolyRaw lead := of_bits (StreamScan.polyScan _ _ _)
  have hrest : PolyRaw rest := of_bits (StreamScan.polyScan _ _ _)
  have hin : PolyRaw (fun x : List Bool => (lead (rest x), lead x, rest (rest x))) :=
    (hrest.comp hlead).pair (hlead.pair (hrest.comp hrest))
  have hbuild : PolyRaw (fun p : In3 => build p.1.length p.2.1.length p.2.2) := by
    have hv : PolyRaw (fun p : In3 => nodes p.1.length p.2.1.length p.2.2) :=
      poly_cliques.comp flatten
    exact (hv.comp length).pair ((hv.comp poly_edgesOf).pair (poly_cliques.comp length))
  have hcond : PolyRaw (fun x : List Bool => decide ((lead (rest x)).length = 0)) :=
    poly_eq ((hrest.comp hlead).comp length) (const 0)
  refine (ite hcond (const ((1, [], 1) : TriangleFreeIndependentSetInstance))
    (hin.comp hbuild)).congr fun x => ?_
  simp [emit]

end Poly

private theorem reduce_poly : IsPolyTime reduce := by
  have h := isPolyTime_padDense.comp (emit_poly.isPolyTime.comp
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
      (α := TriangleFreeIndependentSetInstance)))
  unfold reduce
  simpa only [Function.comp_def] using h

/-! ### Correctness -/

private theorem one_yes :
    WellFormed (1, [], 1) ∧ TriangleFreeIndependentSetFeasible (1, [], 1) := by
  refine ⟨⟨⟨by simp, by simp⟩, ?_, by decide, le_rfl⟩, ⟨Finset.univ, by simp, ?_⟩⟩
  · refine ⟨fun _ => 0, fun _ => (0, 0), fun _ => (1, 0), fun _ => 0, fun _ => ⟨by norm_num,
      by norm_num⟩, fun u v h _ => absurd (Subsingleton.elim u v) h,
      fun u v h => absurd (Subsingleton.elim u v) h⟩
  · intro u _ v _ h
    exact absurd (Subsingleton.elim u v) h

private theorem reduce_correct (w : List Bool) :
    denseSatDec w = independentSetPureThreeDirDec (reduce w) := by
  rw [Bool.eq_iff_iff]
  simp only [denseSatDec, independentSetPureThreeDirDec, reduce, bitDecode_bitEncode,
    decide_eq_true_eq]
  change (∃ a, cnfSat (decodeCNF w) a) ↔ _
  by_cases h : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, h]
    have he : emit [] = (1, [], 1) := by simp [emit, lead, rest, StreamScan.scan]
    rw [hp, he, h]
    exact ⟨fun _ => one_yes, fun _ => ⟨[], by simp [cnfSat]⟩⟩
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [h])
    have hout : emit (padDense w) = build (decodeCNF w).length (w.length / 2)
        (paddedBits (w.length / 2) (decodeCNF w)) := by
      simp only [padDense, show (decodeCNF w).isEmpty = false by simp [h], Bool.false_eq_true,
        ↓reduceIte, emit, (lead_rest _ _).1, (lead_rest _ _).2, List.length_replicate,
        hm.ne']
    rw [hout, ← accepts_iff (decodeCNF_clause_length_le w)]
    constructor
    · intro hacc
      exact ⟨build_wellFormed _ hm, feasible_iff.mpr (tight_of_accepts hacc)⟩
    · rintro ⟨_, hf⟩
      obtain ⟨σ, hi, ht⟩ := feasible_iff.mp hf
      exact accepts_of_tight hi ht

/-- **SAT reduces to INDEPENDENT SET on PURE-3-DIR graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kratochvíl and Nešetřil (1990), Theorem 1; Kratochvíl and
Matoušek (1994); ISGCI (gc_868). -/
public theorem satDec_polyManyOneRed_independentSetPureThreeDir :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetPureThreeDirDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard Cslib.CookLevin.satDec
    SatVerifier.Machine.cook_levin_SAT_np_complete.1).trans ⟨reduce, reduce_poly, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir
