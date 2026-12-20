/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsDefs
import CSLibExt.Complexity.NPComplete.MaxCutCertificate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SIMPLE MAX CUT for circle graphs belongs to NP

The certificate has two parts.

* The cut: `K` distinct edges of the input with a proper 2-coloring of the graph they form, checked
  with the GRAPH COLORING verifier, which also checks the input edge list (with `n` colors); this
  is the check `MaxCut.Verification.cutOk` of `MaxCutCertificate`.
* A chord model of the vertices that are endpoints of edges: rows `(v, a, b)` giving the vertex
  `v` the chord with endpoints `a < b`. Every endpoint of an edge has a row; rows of distinct
  vertices have four distinct endpoints; and two rows cross (their endpoints interleave) exactly
  when their vertices are joined by an edge.

No isolated vertex needs a row: the binary count `n` may exceed every polynomial in the input
length. In the soundness proof each vertex `v` without a row gets the chord
`(t + 2 v, t + 2 v + 1)`, where `t` exceeds every endpoint of the rows; it crosses no chord.
In the completeness proof the rows renumber the endpoints of a chord model by their
ranks, so the certificate is quadratic in the input length. The verifier iterates over the
supplied lists, never up to the binary bound `n`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance)
open MaxCut.Verification (cutOk cutOk_sound cutOk_complete cutRaw cutRaw_eq polyCutRaw)
open SimpleMaxCutCoBipartite (coords coords_eq occurs occurs_eq polyOccurs)
open Cslib.Complexity.Karp (edgeGraph)
open DominatingSetCircleGraph (circleGraph)
open PathwidthCircleGraphs (IsCircleGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Rows := List Row
private abbrev Certificate := Pairs × Pairs × Pairs × Rows

/-! ### The check on decoded data -/

/-- The chord `c` crosses the chord `d` from the left: `c.1 < d.1 < c.2 < d.2`. -/
private def cross (c d : ℕ × ℕ) : Bool :=
  decide (c.1 < d.1) && decide (d.1 < c.2) && decide (c.2 < d.2)

/-- The chords `c` and `d` share no endpoint. -/
private def apart (c d : ℕ × ℕ) : Bool :=
  !decide (c.1 = d.1) && !decide (c.1 = d.2) && !decide (c.2 = d.1) && !decide (c.2 = d.2)

/-- The vertices `u` and `v` are joined by an edge of `E`, in either orientation. -/
private def edge (E : Pairs) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ E) || decide ((v, u) ∈ E)

/-- Two rows of distinct vertices have distinct endpoints, and two rows cross exactly when their
vertices are joined. -/
private def agree (E : Pairs) (r s : Row) : Bool :=
  (decide (r.1 = s.1) || apart r.2 s.2) && ((cross r.2 s.2 || cross s.2 r.2) == edge E r.1 s.1)

/-- Some row of `M` belongs to the vertex `u`. -/
private def covered (M : Rows) (u : ℕ) : Bool :=
  M.any fun r => decide (r.1 = u)

/-- The chord model: every endpoint of an edge has a row, every row has endpoints `a < b`, and
every two rows agree. -/
private def modelOk (E : Pairs) (M : Rows) : Bool :=
  E.all (fun e => covered M e.1 && covered M e.2) &&
    M.all fun r => decide (r.2.1 < r.2.2) && M.all (agree E r)

private def accepts (n : ℕ) (E : Pairs) (K : ℕ) (C T W : Pairs) (M : Rows) : Bool :=
  cutOk n K E C T W && modelOk E M

private theorem cross_iff (c d : ℕ × ℕ) :
    cross c d = true ↔ c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2 := by
  simp [cross, and_assoc]

private theorem apart_iff (c d : ℕ × ℕ) :
    apart c d = true ↔ c.1 ≠ d.1 ∧ c.1 ≠ d.2 ∧ c.2 ≠ d.1 ∧ c.2 ≠ d.2 := by
  simp [apart, and_assoc]

private theorem covered_iff (M : Rows) (u : ℕ) : covered M u = true ↔ ∃ r ∈ M, r.1 = u := by
  simp [covered]

/-! ### Soundness of the chord model -/

/-- A bound above every endpoint of every row. -/
private def top (M : Rows) : ℕ := (M.map fun r => r.2.1 + r.2.2).sum + 1

private theorem lt_top {M : Rows} {r : Row} (h : r ∈ M) : r.2.1 < top M ∧ r.2.2 < top M := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : Row => r.2.1 + r.2.2) h)
  unfold top
  omega

/-- The chord of the vertex `v`: that of its first row, or a short chord past every row. -/
private def chordOf (M : Rows) (v : ℕ) : ℕ × ℕ :=
  ((M.find? fun r => decide (r.1 = v)).map Prod.snd).getD (top M + 2 * v, top M + 2 * v + 1)

private theorem chordOf_spec (M : Rows) (v : ℕ) :
    (∃ r ∈ M, r.1 = v ∧ chordOf M v = r.2) ∨
      ((∀ r ∈ M, r.1 ≠ v) ∧ chordOf M v = (top M + 2 * v, top M + 2 * v + 1)) := by
  rcases h : M.find? (fun r => decide (r.1 = v)) with _ | r
  · exact Or.inr ⟨fun r hr => by simpa using List.find?_eq_none.mp h r hr, by simp [chordOf, h]⟩
  · exact Or.inl ⟨r, List.mem_of_find?_eq_some h, by simpa using List.find?_some h,
      by simp [chordOf, h]⟩

private theorem model_parts {E : Pairs} {M : Rows} (hm : modelOk E M = true) :
    (∀ e ∈ E, (∃ r ∈ M, r.1 = e.1) ∧ ∃ r ∈ M, r.1 = e.2) ∧
      ∀ r ∈ M, r.2.1 < r.2.2 ∧ ∀ s ∈ M, agree E r s = true := by
  simp only [modelOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, covered_iff] at hm
  exact hm

private theorem chordOf_lt {E : Pairs} {M : Rows} (hm : modelOk E M = true) (v : ℕ) :
    (chordOf M v).1 < (chordOf M v).2 := by
  rcases chordOf_spec M v with ⟨r, hr, -, hc⟩ | ⟨-, hc⟩
  · rw [hc]
    exact ((model_parts hm).2 r hr).1
  · rw [hc]
    omega

private theorem chordOf_apart {E : Pairs} {M : Rows} (hm : modelOk E M = true) {u v : ℕ}
    (huv : u ≠ v) : (chordOf M u).1 ≠ (chordOf M v).1 ∧ (chordOf M u).1 ≠ (chordOf M v).2 ∧
      (chordOf M u).2 ≠ (chordOf M v).1 ∧ (chordOf M u).2 ≠ (chordOf M v).2 := by
  rcases chordOf_spec M u with ⟨r, hr, hru, hc⟩ | ⟨-, hc⟩ <;>
    rcases chordOf_spec M v with ⟨s, hs, hsv, hd⟩ | ⟨-, hd⟩ <;> rw [hc, hd]
  · have h := ((model_parts hm).2 r hr).2 s hs
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1 with h' | h'
    · exact absurd (hru.symm.trans (h'.trans hsv)) huv
    · exact (apart_iff _ _).mp h'
  · have := lt_top hr
    omega
  · have := lt_top hs
    omega
  · omega

/-- At a vertex without a row there is no edge, and its short chord crosses no chord. -/
private theorem no_row {E : Pairs} {M : Rows} (hm : modelOk E M = true) {u : ℕ}
    (hu : ∀ r ∈ M, r.1 ≠ u) (v : ℕ) : edge E u v = false := by
  have hcov := (model_parts hm).1
  simp only [edge, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro he
    obtain ⟨r, hr, h⟩ := (hcov _ he).1
    exact hu r hr h
  · intro he
    obtain ⟨r, hr, h⟩ := (hcov _ he).2
    exact hu r hr h

private theorem chordOf_cross {E : Pairs} {M : Rows} (hm : modelOk E M = true) (u v : ℕ) :
    (cross (chordOf M u) (chordOf M v) || cross (chordOf M v) (chordOf M u)) =
      edge E u v := by
  have hsymm : edge E u v = edge E v u := by simp only [edge, Bool.or_comm]
  rcases chordOf_spec M u with ⟨r, hr, hru, hc⟩ | ⟨hu, hc⟩
  · rcases chordOf_spec M v with ⟨s, hs, hsv, hd⟩ | ⟨hv, hd⟩
    · have h := ((model_parts hm).2 r hr).2 s hs
      simp only [agree, Bool.and_eq_true, beq_iff_eq] at h
      rw [hc, hd, h.2, hru, hsv]
    · rw [hsymm, no_row hm hv, hd]
      simp only [Bool.or_eq_false_iff, cross, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · rw [no_row hm hu, hc]
    simp only [Bool.or_eq_false_iff, cross, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

private theorem disjoint_of_ne {a b c d : ℕ} (h₁ : a ≠ c) (h₂ : a ≠ d) (h₃ : b ≠ c)
    (h₄ : b ≠ d) : List.Disjoint [a, b] [c, d] := by
  intro x hx hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> contradiction

/-- A passing chord model, with short chords for the vertices without a row, is a chord model of
the input graph. -/
private theorem isCircleGraph_of_model {n : ℕ} {E : Pairs} {M : Rows}
    (hm : modelOk E M = true) : IsCircleGraph (edgeGraph n E) := by
  let C := (List.range n).map (chordOf M)
  have hlen : C.length = n := by simp [C]
  refine ⟨C, ?_, ?_, ⟨⟨finCongr hlen.symm, fun {a b} => ?_⟩⟩⟩
  · intro c hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
    exact chordOf_lt hm v
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => ?_, ?_⟩
    · have : c.1 ≠ c.2 := by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp ‹c ∈ C›
        exact (chordOf_lt hm v).ne
      simp [this]
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp fun {u v} h => ?_
      obtain ⟨h₁, h₂, h₃, h₄⟩ := chordOf_apart hm (Nat.ne_of_lt h)
      exact disjoint_of_ne h₁ h₂ h₃ h₄
  · have hget (j : Fin n) : C[(finCongr hlen.symm j : Fin C.length)] = chordOf M j.val := by
      simp [C]
    simp only [circleGraph, edgeGraph, SimpleGraph.fromRel_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, hget]
    refine and_congr_right fun _ => ?_
    have h := Bool.eq_iff_iff.mp (chordOf_cross hm a.val b.val)
    simp only [Bool.or_eq_true, cross_iff, edge, decide_eq_true_eq] at h
    exact h

private theorem accepts_sound {n K : ℕ} {E C T W : Pairs} {M : Rows}
    (h : accepts n E K C T W M = true) :
    WellFormed (n, E, K) ∧ MaxCut.MaxCutFeasible (n, E, K) := by
  simp only [accepts, Bool.and_eq_true] at h
  obtain ⟨he, hk, hf⟩ := cutOk_sound h.1
  exact ⟨⟨he, isCircleGraph_of_model h.2, hk⟩, hf⟩

/-! ### Completeness -/

private theorem ne_of_disjoint {a b c d : ℕ} (h : List.Disjoint [a, b] [c, d]) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d :=
  ⟨fun e => h (a := a) (by simp) (by simp [e]), fun e => h (a := a) (by simp) (by simp [e]),
    fun e => h (a := b) (by simp) (by simp [e]), fun e => h (a := b) (by simp) (by simp [e])⟩

/-- Distinct chords of a chord model with distinct endpoints share no endpoint. -/
private theorem endpoints_ne {C : List (ℕ × ℕ)} (h : (C.flatMap fun c => [c.1, c.2]).Nodup)
    {j k : Fin C.length} (hjk : j ≠ k) :
    C[j].1 ≠ C[k].1 ∧ C[j].1 ≠ C[k].2 ∧ C[j].2 ≠ C[k].1 ∧ C[j].2 ≠ C[k].2 := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h).2
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · exact ne_of_disjoint (hp j k j.isLt k.isLt hlt)
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := ne_of_disjoint (hp k j k.isLt j.isLt hlt)
    exact ⟨Ne.symm h₁, Ne.symm h₃, Ne.symm h₂, Ne.symm h₄⟩

/-- A chord model renumbered by ranks: rows for the endpoints of the edges, with endpoints below
`4 |E|`. -/
private theorem model_complete {n K : ℕ} {E : Pairs} (hwf : MaxCut.WellFormed (n, E, K))
    (hc : IsCircleGraph (edgeGraph n E)) :
    ∃ M : Rows, modelOk E M = true ∧ M.length = 2 * E.length ∧
      ∀ r ∈ M, r.1 < n ∧ r.2.1 < 4 * E.length ∧ r.2.2 < 4 * E.length := by
  classical
  obtain ⟨C, hlt, hnd, ⟨φ⟩⟩ := hc
  let ch : ℕ → ℕ × ℕ := fun v => if h : v < n then C[φ ⟨v, h⟩] else (0, 0)
  let ends : List ℕ := E.flatMap fun e => [e.1, e.2]
  let S : Finset ℕ := (ends.flatMap fun v => [(ch v).1, (ch v).2]).toFinset
  let rank : ℕ → ℕ := fun t => (S.filter (· < t)).card
  let M : Rows := ends.map fun v => (v, rank (ch v).1, rank (ch v).2)
  have hends : ∀ v ∈ ends, v < n := by
    intro v hv
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.mp hv
    have hb := hwf.2 e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hb.1
    · exact hb.2.1
  have hmemS : ∀ v ∈ ends, (ch v).1 ∈ S ∧ (ch v).2 ∈ S := fun v hv => by
    simp only [S, List.mem_toFinset, List.mem_flatMap]
    exact ⟨⟨v, hv, by simp⟩, ⟨v, hv, by simp⟩⟩
  have hScard : S.card ≤ 4 * E.length := by
    refine (List.toFinset_card_le _).trans ?_
    simp [ends, List.length_flatMap, Nat.mul_comm]
    omega
  have hrank : ∀ t ∈ S, rank t < S.card := fun t ht =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩)
  have hmono : ∀ s ∈ S, ∀ t ∈ S, (rank s < rank t ↔ s < t) := by
    intro s hs t ht
    constructor
    · intro h
      by_contra h'
      have : rank t ≤ rank s := Finset.card_le_card fun y hy => by
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_of_lt_of_le hy.2 (not_lt.mp h')⟩
      omega
    · intro hst
      refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.trans hst⟩
      · have := hsub (Finset.mem_filter.2 ⟨hs, hst⟩)
        simp at this
  have hinj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → rank s ≠ rank t := by
    intro s hs t ht hst h
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · exact absurd h (Nat.ne_of_lt ((hmono s hs t ht).mpr hlt))
    · exact absurd h (Nat.ne_of_gt ((hmono t ht s hs).mpr hlt))
  have hch_lt : ∀ v < n, (ch v).1 < (ch v).2 := fun v hv => by
    simp only [ch, hv, ↓reduceDIte]
    exact hlt _ (List.getElem_mem _)
  have hch_ne : ∀ u < n, ∀ v < n, u ≠ v → (ch u).1 ≠ (ch v).1 ∧ (ch u).1 ≠ (ch v).2 ∧
      (ch u).2 ≠ (ch v).1 ∧ (ch u).2 ≠ (ch v).2 := by
    intro u hu v hv huv
    simp only [ch, hu, hv, ↓reduceDIte]
    refine endpoints_ne hnd fun h => huv ?_
    exact congrArg Fin.val (φ.injective h)
  have hadj : ∀ u < n, ∀ v < n, u ≠ v → (((u, v) ∈ E ∨ (v, u) ∈ E) ↔
      ((ch u).1 < (ch v).1 ∧ (ch v).1 < (ch u).2 ∧ (ch u).2 < (ch v).2) ∨
        ((ch v).1 < (ch u).1 ∧ (ch u).1 < (ch v).2 ∧ (ch v).2 < (ch u).2)) := by
    intro u hu v hv huv
    have hφ : φ ⟨u, hu⟩ ≠ φ ⟨v, hv⟩ := fun h => huv (congrArg Fin.val (φ.injective h))
    have h := φ.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
    simp only [circleGraph, edgeGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.mk.injEq, huv,
      not_false_eq_true, true_and] at h
    simp only [ch, hu, hv, ↓reduceDIte]
    exact h.symm.trans (and_iff_right hφ)
  have hrow : ∀ r ∈ M, ∃ v ∈ ends, r = (v, rank (ch v).1, rank (ch v).2) := fun r hr => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact ⟨v, hv, rfl⟩
  have hcross : ∀ u ∈ ends, ∀ v ∈ ends,
      cross (rank (ch u).1, rank (ch u).2) (rank (ch v).1, rank (ch v).2) = true ↔
        (ch u).1 < (ch v).1 ∧ (ch v).1 < (ch u).2 ∧ (ch u).2 < (ch v).2 := by
    intro u hu v hv
    obtain ⟨hu₁, hu₂⟩ := hmemS u hu
    obtain ⟨hv₁, hv₂⟩ := hmemS v hv
    rw [cross_iff]
    exact and_congr (hmono _ hu₁ _ hv₁) (and_congr (hmono _ hv₁ _ hu₂) (hmono _ hu₂ _ hv₂))
  refine ⟨M, ?_, by simp [M, ends, List.length_flatMap, Nat.mul_comm], ?_⟩
  · simp only [modelOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, covered_iff]
    refine ⟨fun e he => ⟨⟨_, List.mem_map_of_mem (f := fun v => (v, rank (ch v).1,
      rank (ch v).2)) (List.mem_flatMap.mpr ⟨e, he, by simp⟩), rfl⟩, ⟨_, List.mem_map_of_mem
      (f := fun v => (v, rank (ch v).1, rank (ch v).2)) (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
      rfl⟩⟩, fun r hr => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hrow r hr
    obtain ⟨hu₁, hu₂⟩ := hmemS u hu
    refine ⟨(hmono _ hu₁ _ hu₂).mpr (hch_lt u (hends u hu)), fun s hs => ?_⟩
    obtain ⟨v, hv, rfl⟩ := hrow s hs
    obtain ⟨hv₁, hv₂⟩ := hmemS v hv
    simp only [agree, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases huv : u = v
    · subst huv
      refine ⟨Or.inl rfl, ?_⟩
      have hloop : edge E u u = false := by
        simp only [edge, Bool.or_self, decide_eq_false_iff_not]
        exact fun he => (hwf.2 _ he).2.2.1 rfl
      rw [hloop]
      simp only [cross, Bool.or_self, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hch_ne u (hends u hu) v (hends v hv) huv
      refine ⟨Or.inr ((apart_iff _ _).mpr ⟨hinj _ hu₁ _ hv₁ h₁, hinj _ hu₁ _ hv₂ h₂,
        hinj _ hu₂ _ hv₁ h₃, hinj _ hu₂ _ hv₂ h₄⟩), ?_⟩
      rw [Bool.eq_iff_iff, Bool.or_eq_true, hcross u hu v hv, hcross v hv u hu]
      simp only [edge, Bool.or_eq_true, decide_eq_true_eq]
      exact (hadj u (hends u hu) v (hends v hv) huv).symm
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := hrow r hr
    obtain ⟨hv₁, hv₂⟩ := hmemS v hv
    exact ⟨hends v hv, (hrank _ hv₁).trans_le hScard, (hrank _ hv₂).trans_le hScard⟩

/-! ### The certificate is short -/

open ResourceConstrainedScheduling (size_decodeNat_le length_encode_loads_le)

private theorem rows_length_le (L : Rows) (B : ℕ)
    (h : ∀ r ∈ L, r.1.size ≤ B ∧ r.2.1.size ≤ B ∧ r.2.2.size ≤ B) :
    (bitEncode L).length ≤ L.length * (10 * B + 5) := by
  induction L with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons r L ih =>
    have hr := h r (by simp)
    have hL := ih fun q hq => h q (by simp [hq])
    change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul]
    omega

private theorem size_le_of_lt {a b : ℕ} (h : a < b) : a.size ≤ b :=
  Nat.size_le.2 (h.trans Nat.lt_two_pow_self)

private theorem accepts_complete {x : List Bool} {n K : ℕ} {E : Pairs}
    (hx : bitDecode x = some ((n, E, K) : MaxCutInstance)) (hw : WellFormed (n, E, K))
    (hf : MaxCut.MaxCutFeasible (n, E, K)) :
    ∃ (C T W : Pairs) (M : Rows), accepts n E K C T W M = true ∧
      (bitEncode (C, T, W, M)).length ≤ 1000 * (x.length + 1) ^ 2 := by
  obtain ⟨he, hc, hk⟩ := hw
  change 0 < K at hk
  obtain ⟨C, T, W, hcut, ht, -, hCl, hWl, hCb, hWb⟩ := cutOk_complete he hk hf
  obtain ⟨M, hM, hMl, hMb⟩ := model_complete he hc
  refine ⟨C, T, W, M, ?_, ?_⟩
  · simp only [accepts, Bool.and_eq_true]
    exact ⟨hcut, hM⟩
  · have hel : E.length ≤ x.length := decoded_middle_list_length_le hx
    have htl := ht.length_le
    have hns : n.size ≤ x.length + 1 := by
      obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
      have hnp : decodeNat p = n := Option.some.inj hp
      have := size_decodeNat_le p
      rw [hnp] at this
      simp only [List.length_append, length_delimit]
      omega
    have hvs : ∀ v < n, v.size ≤ x.length + 1 := fun v hv =>
      (Nat.size_le_size hv.le).trans hns
    set L := x.length + 1 with hL
    have bC := length_encode_loads_le C (4 * L) fun p h => by
      have := hCb p h
      exact ⟨(size_le_of_lt this.1).trans (by omega), (size_le_of_lt this.2).trans (by omega)⟩
    have bW := length_encode_loads_le W (4 * L) fun p h => by
      have := hWb p h
      exact ⟨(size_le_of_lt this.1).trans (by omega), (size_le_of_lt this.2).trans (by omega)⟩
    have bT := length_encode_loads_le T (4 * L) fun p h => by
      have hp := he.2 _ (ht.subset h)
      exact ⟨(hvs _ hp.1).trans (by omega), (hvs _ hp.2.1).trans (by omega)⟩
    have bM := rows_length_le M (4 * L) fun r h => by
      have hr := hMb r h
      exact ⟨(hvs _ hr.1).trans (by omega), (size_le_of_lt hr.2.1).trans (by omega),
        (size_le_of_lt hr.2.2).trans (by omega)⟩
    rw [hCl] at bC
    rw [hWl] at bW
    rw [hMl] at bM
    change (delimit (bitEncode C) ++ (delimit (bitEncode T) ++
      (delimit (bitEncode W) ++ bitEncode M))).length ≤ _
    simp only [List.length_append, length_delimit]
    have h1 : E.length * (6 * (4 * L) + 3) ≤ L * (27 * L) := by nlinarith
    have h2 : T.length * (6 * (4 * L) + 3) ≤ L * (27 * L) := by nlinarith
    have h3 : 2 * E.length * (10 * (4 * L) + 5) ≤ L * (90 * L) := by nlinarith
    nlinarith

/-! ### Reading the certificate on arbitrary encodings -/

private abbrev Word := List Bool

private theorem row_eq {p : Word} {r : Row} (h : bitDecode p = some r) :
    decodeNat (firstFrame p) = r.1 ∧ coords (afterFrame p) = r.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, coords_eq (decode_pair_fields h).2⟩

/-- Some row of `M` has the vertex `decodeNat u`. -/
private def coveredRaw (u M : Word) : Bool :=
  anyF (fun u r => decide (decodeNat (firstFrame r) = decodeNat u)) u M

private theorem coveredRaw_eq {M : Word} {ms : Rows} (hm : bitDecode M = some ms) (u : Word) :
    coveredRaw u M = covered ms (decodeNat u) := by
  unfold coveredRaw covered
  exact anyF_decode hm fun _ _ h => by rw [(row_eq h).1]

private def coverRaw (M e : Word) : Bool :=
  coveredRaw (firstFrame e) M && coveredRaw (afterFrame e) M

/-- The check `agree` on the context `delimit r ++ E` and a row `s`. -/
private def agreeRaw (ctx s : Word) : Bool :=
  let r := firstFrame ctx
  let E := afterFrame ctx
  (decide (decodeNat (firstFrame r) = decodeNat (firstFrame s)) ||
      apart (coords (afterFrame r)) (coords (afterFrame s))) &&
    ((cross (coords (afterFrame r)) (coords (afterFrame s)) ||
        cross (coords (afterFrame s)) (coords (afterFrame r))) ==
      (occurs E (delimit (firstFrame r) ++ firstFrame s) ||
        occurs E (delimit (firstFrame s) ++ firstFrame r)))

/-- The check on one row `r` on the context `delimit E ++ M`. -/
private def rowRaw (ctx r : Word) : Bool :=
  decide ((coords (afterFrame r)).1 < (coords (afterFrame r)).2) &&
    allF agreeRaw (delimit r ++ firstFrame ctx) (afterFrame ctx)

private theorem rows_eq {E M : Word} {es : Pairs} {ms : Rows} (he : bitDecode E = some es)
    (hm : bitDecode M = some ms) : allF rowRaw (delimit E ++ M) M =
      ms.all fun r => decide (r.2.1 < r.2.2) && ms.all (agree es r) := by
  refine allF_decode hm fun a u ha => ?_
  obtain ⟨hk, hc⟩ := row_eq ha
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, hc]
  congr 1
  refine allF_decode hm fun b v hb => ?_
  obtain ⟨hk', hc'⟩ := row_eq hb
  simp only [agreeRaw, agree, firstFrame_delimit, afterFrame_delimit, occurs_eq he, coords, hk,
    hk', ← hc, ← hc', edge]

private def fields (N E K C T W M : Word) : Bool :=
  cutRaw N E K C T W && (allF coverRaw M E && allF rowRaw (delimit E ++ M) M)

-- Check an encoded instance and a certificate of a cut and a chord model.
public def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let r := afterFrame w
  let s := afterFrame r
  (bitDecode (α := MaxCutInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame r) (firstFrame s) (afterFrame s)

private theorem verify_eq {x w : Word} {n K : ℕ} {es cs ts ws : Pairs} {ms : Rows}
    (hx : bitDecode x = some (n, es, K)) (hw : bitDecode w = some (cs, ts, ws, ms)) :
    verify (x, w) = accepts n es K cs ts ws ms := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hs⟩ := decode_pair_fields hw
  obtain ⟨ht, hu⟩ := decode_pair_fields hs
  obtain ⟨hw', hm⟩ := decode_pair_fields hu
  have hcov : allF coverRaw (afterFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame x)) = es.all fun e => covered ms e.1 && covered ms e.2 :=
    allF_decode he fun _ _ h => by
      simp only [coverRaw, coveredRaw_eq hm, ← coords_eq h, coords]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, fields,
    cutRaw_eq hn he hk hc ht hw', hcov, rows_eq he hm, accepts, modelOk]

/-! ### Polynomial time on the actual bit strings -/

private theorem polyCross {c d : Word → Word} (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun z => cross (coords (c z)) (coords (d z)) := by
  unfold cross coords
  exact combine Bool.and (combine Bool.and (polyNatLt (hc.comp polyFirstFrame)
    (hd.comp polyFirstFrame)) (polyNatLt (hd.comp polyFirstFrame) (hc.comp polyAfterFrame)))
    (polyNatLt (hc.comp polyAfterFrame) (hd.comp polyAfterFrame))

private theorem polyApart {c d : Word → Word} (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun z => apart (coords (c z)) (coords (d z)) := by
  unfold apart coords
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNotB (polyNatEq (hc.comp polyFirstFrame) (hd.comp polyFirstFrame)))
    (polyNotB (polyNatEq (hc.comp polyFirstFrame) (hd.comp polyAfterFrame))))
    (polyNotB (polyNatEq (hc.comp polyAfterFrame) (hd.comp polyFirstFrame))))
    (polyNotB (polyNatEq (hc.comp polyAfterFrame) (hd.comp polyAfterFrame)))

private theorem polyCoveredRaw {u M : Word → Word} (hu : IsPolyTime u) (hM : IsPolyTime M) :
    IsPolyTime fun z => coveredRaw (u z) (M z) :=
  polyAnyF (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hu hM

private theorem polyRow : IsPolyTime fun z => rowRaw (firstFrame z) (afterFrame z) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have a := f.comp f
  have b := r.comp f
  have e := f.comp r
  have hc : IsPolyTime fun z => agreeRaw (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.or (polyNatEq (a.comp f) b) (polyApart (a.comp r) (r.comp r)))
      (combine (· == ·) (combine Bool.or (polyCross (a.comp r) (r.comp r))
        (polyCross (r.comp r) (a.comp r)))
        (combine Bool.or (polyOccurs e (polyPack (a.comp f) b))
          (polyOccurs e (polyPack b (a.comp f)))))
  exact combine Bool.and (polyNatLt ((r.comp r).comp f) ((r.comp r).comp r))
    (polyAllF hc (polyPack r a) e)

private theorem polyFields {N E K C T W M : Word → Word} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (ht : IsPolyTime T)
    (hw : IsPolyTime W) (hm : IsPolyTime M) :
    IsPolyTime fun z => fields (N z) (E z) (K z) (C z) (T z) (W z) (M z) := by
  have cov := polyAllF (P := coverRaw) (combine Bool.and
    (polyCoveredRaw (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
    (polyCoveredRaw (polyAfterFrame.comp polyAfterFrame) polyFirstFrame)) hm he
  exact combine Bool.and (polyCutRaw hn he hk hc ht hw)
    (combine Bool.and cov (polyAllF polyRow (polyPack he hm) hm))

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have r := w.comp polyAfterFrame
  have s := r.comp polyAfterFrame
  have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have cert := polyDecodable_prod pairs (polyDecodable_prod pairs (polyDecodable_prod pairs rows))
  have body := polyFields (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame) (r.comp polyFirstFrame)
    (s.comp polyFirstFrame) (s.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) body) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **SIMPLE MAX CUT for circle graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleMaxCutCircleGraphs_mem_NP :
    simpleMaxCutCircleGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaxCutInstance) x with
  | none => simp [simpleMaxCutCircleGraphsDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [simpleMaxCutCircleGraphsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, T, W, M, h, hl⟩ := accepts_complete hx hw hf
      exact ⟨bitEncode (C, T, W, M), by simpa using hl,
        (verify_eq hx (bitDecode_bitEncode (C, T, W, M))).trans h⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨C, T, W, M⟩ := c
        exact accepts_sound ((verify_eq hx hw).symm.trans h)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs
