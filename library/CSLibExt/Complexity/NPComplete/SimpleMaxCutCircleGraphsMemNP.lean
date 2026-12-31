/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphsDefs
import CSLibExt.Complexity.NPComplete.MaxCutCertificate
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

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
ranks, so the length of the certificate built there is quadratic in the input length. The check
iterates over the supplied lists, never up to the binary bound `n`.

The verifier is the test `check` on the decoded instance and certificate. It is a raw
polynomial-time map (`polyRaw_check`), so its soundness and completeness give membership in NP by
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`. On bit strings, `verify` decodes both
parts and runs `check`.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs

open MetaMathlibExt BitstringEncoding
open MaxCut (MaxCutInstance)
open MaxCut.Verification (cutOk cutOk_sound cutOk_complete cutRaw_eq polyCutRaw)
open Cslib.Complexity.Karp (edgeGraph)
open DominatingSetCircleGraph (circleGraph)
open PathwidthCircleGraphs (IsCircleGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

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

/-- The check of a certificate `(C, T, W, M)` against an instance `(n, E, K)`: the cut check
`cutOk` of `C`, `T` and `W`, and the chord model `M`. -/
private def check (z : MaxCutInstance × Certificate) : Bool :=
  cutOk z.1.1 z.1.2.2 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2.1 && modelOk z.1.2.1 z.2.2.2.2

/-- Given a pair of bit strings, accept when the first decodes as an instance `(n, E, K)`, the
second decodes as a certificate of a cut and a chord model, and the certificate passes both the
cut check and the chord model check for that instance; reject when either string fails to
decode. -/
public def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaxCutInstance × Certificate) (delimit q.1 ++ q.2)).elim false check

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

private theorem check_sound (i : MaxCutInstance) (c : Certificate) (h : check (i, c) = true) :
    WellFormed i ∧ MaxCut.MaxCutFeasible i := by
  simp only [check, Bool.and_eq_true] at h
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

/-! ### Length of the constructed certificate -/

/-- A well-formed instance `i = (n, E, K)` with a cut of at least `K` edges has an accepted
certificate of encoded length at most `200 * (l + 1) ^ 2`, where `l` is the encoded length of
`i`. -/
private theorem check_complete (i : MaxCutInstance)
    (h : WellFormed i ∧ MaxCut.MaxCutFeasible i) : ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ 200 * ((bitEncode i).length + 1) ^ 2 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨he, hc, hk⟩, hf⟩ := h
  obtain ⟨C, T, W, hcut, ht, -, hCl, hWl, hCb, hWb⟩ := cutOk_complete he hk hf
  obtain ⟨M, hM, hMl, hMb⟩ := model_complete he hc
  refine ⟨(C, T, W, M), by simp [check, hcut, hM], ?_⟩
  have hL := length_bitEncode_prod ((n, E, K) : MaxCutInstance)
  have hE := length_bitEncode_prod (E, K)
  have hel := length_le_length_bitEncode E
  have htl := ht.length_le
  have bT := length_bitEncode_sublist ht
  simp only [BinaryNatEncoding.length_bitEncode] at hL hE
  set L := (bitEncode ((n, E, K) : MaxCutInstance)).length
  have hs : ∀ a < 4 * E.length, a.size ≤ 4 * L := fun a _ => (size_le_self a).trans (by omega)
  have pairs (l : Pairs) (hl : l.length ≤ L)
      (h : ∀ p ∈ l, p.1 < 4 * E.length ∧ p.2 < 4 * E.length) :
      (bitEncode l).length ≤ L * (24 * L + 3) := by
    refine (length_bitEncode_list_le (m := 12 * L + 1) fun p hp => ?_).trans
      (Nat.mul_le_mul hl (by omega))
    have := hs _ (h p hp).1
    have := hs _ (h p hp).2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have bC := pairs C (by omega) fun p h => by have := hCb p h; omega
  have bW := pairs W (by omega) fun p h => by have := hWb p h; omega
  have bM : (bitEncode M).length ≤ 2 * L * (40 * L + 5) := by
    refine (length_bitEncode_list_le (m := 20 * L + 2) fun r h => ?_).trans
      (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨h₁, h₂, h₃⟩ := hMb r h
    have := Nat.size_le_size h₁.le
    have := hs _ h₂
    have := hs _ h₃
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  simp only [length_bitEncode_prod]
  nlinarith

/-! ### Polynomial time -/

private theorem polyRaw_check : PolyRaw check := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  -- On encodings the cut check is `cutRaw` of the encoded fields.
  have hcut : PolyRaw fun z : MaxCutInstance × Certificate =>
      cutOk z.1.1 z.1.2.2 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2.1 := by
    refine ⟨_, polyBit (polyCutRaw (f.comp f) ((f.comp r).comp f) ((f.comp r).comp r) (r.comp f)
      ((r.comp r).comp f) (((r.comp r).comp r).comp f)), fun z => ?_⟩
    simp only [Function.comp_apply, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit,
      cutRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _) (bitDecode_bitEncode _)
        (bitDecode_bitEncode _) (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
    rfl
  refine hcut.and_comp ?_
  unfold modelOk covered agree cross apart edge
  simp only [Bool.beq_eq_decide_eq]
  fun_prop

/-- **SIMPLE MAX CUT for circle graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem simpleMaxCutCircleGraphs_mem_NP :
    simpleMaxCutCircleGraphsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_prod cp (polyCanonical_prod cp
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))))))
    (polyDecodable_prod dp (polyDecodable_prod dp (polyDecodable_prod dp
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))))))
    (fun x => ?_) polyRaw_check check_sound (Polynomial.C 200 * (Polynomial.X + 1) ^ 2)
    (by simpa using check_complete)
  unfold simpleMaxCutCircleGraphsDec
  cases bitDecode (α := MaxCutInstance) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircleGraphs
