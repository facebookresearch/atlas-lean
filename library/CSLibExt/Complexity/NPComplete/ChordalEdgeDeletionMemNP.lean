/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.InducedCycleComponents
import MathlibExt.Data.List.ToChunksUniform

/-!
# CHORDAL EDGE DELETION belongs to NP

This module proves that CHORDAL EDGE DELETION belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The certificate on decoded data -/

-- A row of a certificate: a vertex `b`, labels `(u, λ)` of vertices, and pairs `(a, λ)` that list
-- the labels touched by the neighbors `a` of `b`.
private abbrev VertexRow := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

-- A certificate lists the deleted edges and the rows of the remaining graph.
private abbrev Witness := List (ℕ × ℕ) × List VertexRow

-- `u` and `v` are the two ends of an entry of `es`.
private def joined (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ es) || decide ((v, u) ∈ es)

-- Adjacency after deleting the edges `ds` from the edges `es`.
private def adjAfter (es ds : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  joined es u v && !joined ds u v

-- `u` is `b` or adjacent to `b` after the deletion.
private def near (es ds : List (ℕ × ℕ)) (b u : ℕ) : Bool :=
  decide (u = b) || adjAfter es ds b u

-- A listed edge survives the deletion.
private def kept (ds : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := !joined ds e.1 e.2

-- Some entry of `L` starts with `u`.
private def labeled {β : Type} (L : List (ℕ × β)) (u : ℕ) : Bool :=
  L.any fun p => decide (p.1 = u)

-- Every label of `u` in `L` equals every label of `v`.
private def agree (L : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  L.all fun p => !decide (p.1 = u) || L.all fun q => !decide (q.1 = v) || decide (p.2 = q.2)

-- The labels of a row agree along every kept edge whose ends both lie away from the row's vertex
-- and its neighbors.
private def labelsOk (es ds : List (ℕ × ℕ)) (r : VertexRow) : Bool :=
  es.all fun e => !(kept ds e && !near es ds r.1 e.1 && !near es ds r.1 e.2) ||
    labeled r.2.1 e.1 && labeled r.2.1 e.2 && agree r.2.1 e.1 e.2

-- If `a` is a neighbor of the row's vertex and `x` lies away from that vertex and its neighbors,
-- then `x` is labeled and `(a, λ)` is listed for every label `λ` of `x`.
private def touchOk (es ds : List (ℕ × ℕ)) (r : VertexRow) (a x : ℕ) : Bool :=
  !(adjAfter es ds r.1 a && !near es ds r.1 x) ||
    labeled r.2.1 x &&
      r.2.1.all fun p => !decide (p.1 = x) ||
        r.2.2.any fun q => decide (q.1 = a) && decide (q.2 = p.2)

-- `touchOk` holds in both directions along every kept edge.
private def touchesOk (es ds : List (ℕ × ℕ)) (r : VertexRow) : Bool :=
  es.all fun e => !kept ds e || touchOk es ds r e.1 e.2 && touchOk es ds r e.2 e.1

-- Neighbors listed with a common label are equal or adjacent after the deletion.
private def cliquesOk (es ds : List (ℕ × ℕ)) (r : VertexRow) : Bool :=
  r.2.2.all fun p => r.2.2.all fun q =>
    !decide (p.2 = q.2) || (decide (p.1 = q.1) || adjAfter es ds p.1 q.1)

-- Both ends of every kept edge have a row.
private def rowsCover (es ds : List (ℕ × ℕ)) (rs : List VertexRow) : Bool :=
  es.all fun e => !kept ds e || labeled rs e.1 && labeled rs e.2

-- Check the simple edge list directly, without requiring a coloring of the input graph.
private def check (p : ChordalEdgeDeletionInstance × Witness) : Bool :=
  let es := p.1.2.1
  let ds := p.2.1
  let rs := p.2.2
  decide (es.dedup = es) &&
    es.all (fun e => decide (e.1 < p.1.1) && decide (e.2 < p.1.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) &&
    !decide (p.1.2.2 < ds.length) && rowsCover es ds rs &&
    rs.all fun r => labelsOk es ds r && touchesOk es ds r && cliquesOk es ds r

private theorem polyRaw_check : PolyRaw check := by
  unfold check rowsCover labelsOk touchesOk cliquesOk touchOk kept near adjAfter joined
    labeled agree
  fun_prop

/-! ### Reading the decoded checks -/

private theorem check_iff {i : ChordalEdgeDeletionInstance} {c : Witness} :
    check (i, c) = true ↔ WellFormed i ∧ c.1.length ≤ i.2.2 ∧ rowsCover i.2.1 c.1 c.2 = true ∧
      ∀ r ∈ c.2, labelsOk i.2.1 c.1 r = true ∧ touchesOk i.2.1 c.1 r = true ∧
        cliquesOk i.2.1 c.1 r = true := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self, not_lt, and_assoc]

private theorem joined_iff {es : List (ℕ × ℕ)} {u v : ℕ} :
    joined es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [joined, Bool.or_eq_true, decide_eq_true_eq]

private theorem joined_comm (es : List (ℕ × ℕ)) (u v : ℕ) : joined es u v = joined es v u :=
  Bool.or_comm _ _

private theorem adjAfter_comm (es ds : List (ℕ × ℕ)) (u v : ℕ) :
    adjAfter es ds u v = adjAfter es ds v u := by
  rw [adjAfter, adjAfter, joined_comm es, joined_comm ds]

-- An adjacency after the deletion comes from a kept edge.
private theorem exists_kept {es ds : List (ℕ × ℕ)} {u v : ℕ} (h : adjAfter es ds u v = true) :
    ∃ e ∈ es, kept ds e = true ∧ (e = (u, v) ∨ e = (v, u)) := by
  simp only [adjAfter, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases joined_iff.1 h.1 with he | he
  · exact ⟨_, he, by simp [kept, h.2], Or.inl rfl⟩
  · exact ⟨_, he, by simp [kept, joined_comm ds, h.2], Or.inr rfl⟩

-- A kept edge is an adjacency after the deletion.
private theorem adjAfter_of_kept {es ds : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ es)
    (hk : kept ds e = true) : adjAfter es ds e.1 e.2 = true := by
  simp only [kept, Bool.not_eq_true'] at hk
  simp [adjAfter, hk, joined_iff.2 (Or.inl he)]

private theorem labeled_iff {β : Type} {L : List (ℕ × β)} {u : ℕ} :
    labeled L u = true ↔ ∃ p ∈ L, p.1 = u := by
  simp [labeled]

private theorem agree_iff {L : List (ℕ × ℕ)} {u v : ℕ} :
    agree L u v = true ↔ ∀ p ∈ L, p.1 = u → ∀ q ∈ L, q.1 = v → p.2 = q.2 := by
  simp only [agree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, ← imp_iff_not_or]

private theorem labelsOk_iff {es ds : List (ℕ × ℕ)} {r : VertexRow} :
    labelsOk es ds r = true ↔ ∀ e ∈ es, kept ds e = true → near es ds r.1 e.1 = false →
      near es ds r.1 e.2 = false → (∃ p ∈ r.2.1, p.1 = e.1) ∧ (∃ p ∈ r.2.1, p.1 = e.2) ∧
        ∀ p ∈ r.2.1, p.1 = e.1 → ∀ q ∈ r.2.1, q.1 = e.2 → p.2 = q.2 := by
  simp only [labelsOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    Bool.and_eq_false_imp, labeled_iff, agree_iff]
  refine forall₂_congr fun e he => ?_
  constructor
  · intro h hk h1 h2
    rcases h with h | h
    · simp [hk, h1, h2] at h
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · intro h
    by_cases hk : kept ds e = true
    · by_cases h1 : near es ds r.1 e.1 = false
      · by_cases h2 : near es ds r.1 e.2 = false
        · obtain ⟨a, b, c⟩ := h hk h1 h2
          exact Or.inr ⟨⟨a, b⟩, c⟩
        · left
          simp only [Bool.not_eq_false] at h2
          simp [hk, h2]
      · left
        simp only [Bool.not_eq_false] at h1
        simp [hk, h1]
    · left
      simp only [Bool.not_eq_true] at hk
      simp [hk]

private theorem touchOk_iff {es ds : List (ℕ × ℕ)} {r : VertexRow} {a x : ℕ} :
    touchOk es ds r a x = true ↔ (adjAfter es ds r.1 a = true → near es ds r.1 x = false →
      (∃ p ∈ r.2.1, p.1 = x) ∧ ∀ p ∈ r.2.1, p.1 = x → ∃ q ∈ r.2.2, q.1 = a ∧ q.2 = p.2) := by
  simp only [touchOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, labeled_iff,
    List.all_eq_true, List.any_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or]
  constructor
  · rintro (h | h) ha hx
    · simp [ha, hx] at h
    · exact h
  · intro h
    by_cases ha : adjAfter es ds r.1 a = true
    · by_cases hx : near es ds r.1 x = false
      · exact Or.inr (h ha hx)
      · left
        simp only [Bool.not_eq_false] at hx
        simp [ha, hx]
    · left
      simp only [Bool.not_eq_true] at ha
      simp [ha]

private theorem touchesOk_iff {es ds : List (ℕ × ℕ)} {r : VertexRow} :
    touchesOk es ds r = true ↔ ∀ e ∈ es, kept ds e = true →
      touchOk es ds r e.1 e.2 = true ∧ touchOk es ds r e.2 e.1 = true := by
  simp only [touchesOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    ← Bool.not_eq_true, ← imp_iff_not_or]

private theorem cliquesOk_iff {es ds : List (ℕ × ℕ)} {r : VertexRow} :
    cliquesOk es ds r = true ↔ ∀ p ∈ r.2.2, ∀ q ∈ r.2.2, p.2 = q.2 →
      p.1 = q.1 ∨ adjAfter es ds p.1 q.1 = true := by
  simp only [cliquesOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or]

private theorem rowsCover_iff {es ds : List (ℕ × ℕ)} {rs : List VertexRow} :
    rowsCover es ds rs = true ↔ ∀ e ∈ es, kept ds e = true →
      (∃ r ∈ rs, r.1 = e.1) ∧ ∃ r ∈ rs, r.1 = e.2 := by
  simp only [rowsCover, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    labeled_iff, ← Bool.not_eq_true, ← imp_iff_not_or]

/-! ### Soundness -/

private theorem sound {i : ChordalEdgeDeletionInstance} {c : Witness} (h : check (i, c) = true) :
    WellFormed i ∧ ChordalEdgeDeletionFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨ds, rs⟩ := c
  obtain ⟨hwf, hK, hcov, hrows⟩ := check_iff.mp h
  dsimp only at hK hcov hrows
  refine ⟨hwf, ?_⟩
  obtain ⟨-, hsimple⟩ := hwf
  have hG (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
    SimpleGraph.fromRel_adj _ _ _
  -- The graph after the deletion.
  let H : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => adjAfter es ds u v = true
  have hH (u v : Fin n) : H.Adj u v ↔ adjAfter es ds u v = true := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · rwa [adjAfter_comm]
    · intro h
      refine ⟨fun huv => ?_, Or.inl h⟩
      subst huv
      obtain ⟨e, he, -, rfl | rfl⟩ := exists_kept h <;> exact (hsimple _ he).2.2.1 rfl
  have hnear (b u : Fin n) : near es ds b u = false ↔ u ≠ b ∧ ¬ H.Adj b u := by
    simp only [near, Bool.or_eq_false_iff, decide_eq_false_iff_not, hH, Bool.not_eq_true,
      Fin.val_inj]
  refine ⟨H, fun u v huv => ?_, ?_, ?_⟩
  · -- The deletion only removes edges.
    obtain ⟨e, he, -, rfl | rfl⟩ := exists_kept ((hH u v).1 huv)
    · exact (hG u v).2 ⟨huv.ne, Or.inl he⟩
    · exact (hG u v).2 ⟨huv.ne, Or.inr he⟩
  · -- At most `K` edges are deleted.
    let φ : Sym2 (Fin n) → Sym2 ℕ := Sym2.map Fin.val
    have hsub : φ '' ((Graph (n, es, K)).edgeSet \ H.edgeSet) ⊆
        ↑(ds.map fun d => s(d.1, d.2)).toFinset := by
      rintro _ ⟨e, ⟨he, hne⟩, rfl⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he hne
        obtain ⟨-, huv⟩ := (hG u v).1 he
        have hj : joined ds u v = true := by
          by_contra hj
          rw [Bool.not_eq_true] at hj
          refine hne ((hH u v).2 ?_)
          simp [adjAfter, hj, joined_iff, huv]
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
        rcases joined_iff.1 hj with hd | hd
        · exact ⟨_, hd, by simp [φ]⟩
        · exact ⟨_, hd, by simp [φ, Sym2.eq_swap]⟩
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
    calc (φ '' ((Graph (n, es, K)).edgeSet \ H.edgeSet)).ncard
        ≤ (↑(ds.map fun d => s(d.1, d.2)).toFinset : Set (Sym2 ℕ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ ds.length := by
          rw [Set.ncard_coe_finset]
          exact (List.toFinset_card_le _).trans (by simp)
      _ ≤ K := hK
  · -- No induced cycle of length at least `4` survives.
    rw [SimpleGraph.forall_not_isIndContained_cycleGraph_iff]
    intro b a c hba hbc hac hne x y hax hcy hxy
    -- The row of `b`.
    obtain ⟨e₀, he₀, hk₀, he₀'⟩ := exists_kept ((hH b a).1 hba)
    obtain ⟨r, hr, hrb⟩ : ∃ r ∈ rs, r.1 = b := by
      obtain ⟨h1, h2⟩ := rowsCover_iff.1 hcov e₀ he₀ hk₀
      rcases he₀' with rfl | rfl
      · exact h1
      · exact h2
    obtain ⟨hlab, htch, hcl⟩ := hrows r hr
    rw [labelsOk_iff] at hlab
    rw [touchesOk_iff] at htch
    rw [cliquesOk_iff] at hcl
    -- Every neighbor of a vertex away from `b` that touches a neighbor of `b` is labeled, and
    -- each of its labels is listed with that neighbor.
    have htouch (a' : Fin n) (x' : Fin n) (ha' : H.Adj b a') (hx' : x' ≠ b ∧ ¬ H.Adj b x')
        (hax' : H.Adj a' x') : (∃ p ∈ r.2.1, p.1 = x') ∧
          ∀ p ∈ r.2.1, p.1 = x' → ∃ q ∈ r.2.2, q.1 = a' ∧ q.2 = p.2 := by
      obtain ⟨e, he, hk, rfl | rfl⟩ := exists_kept ((hH a' x').1 hax')
      · exact touchOk_iff.1 (htch _ he hk).1 (by rw [hrb]; exact (hH b a').1 ha')
          (by rw [hrb]; exact (hnear b x').2 hx')
      · exact touchOk_iff.1 (htch _ he hk).2 (by rw [hrb]; exact (hH b a').1 ha')
          (by rw [hrb]; exact (hnear b x').2 hx')
    obtain ⟨⟨p₀, hp₀, hp₀x⟩, -⟩ := htouch a x hba x.2 hax
    -- The label of `x` spreads along walks away from `b` and its neighbors.
    have hspread : ∀ u, (H.induce {v | v ≠ b ∧ ¬ H.Adj b v}).Reachable x u →
        ∃ p ∈ r.2.1, p.1 = (u : Fin n) ∧ p.2 = p₀.2 := by
      intro u hu
      rw [SimpleGraph.reachable_iff_reflTransGen] at hu
      induction hu with
      | refl => exact ⟨p₀, hp₀, hp₀x, rfl⟩
      | @tail u v _ hstep ih =>
        obtain ⟨p, hp, hp1, hp2⟩ := ih
        have huv : H.Adj u v := hstep
        obtain ⟨e, he, hk, he'⟩ := exists_kept ((hH u v).1 huv)
        have hu := (hnear b u).2 u.2
        have hv := (hnear b v).2 v.2
        rw [← hrb] at hu hv
        rcases he' with rfl | rfl
        · obtain ⟨-, ⟨q, hq, hq1⟩, hagree⟩ := hlab _ he hk hu hv
          exact ⟨q, hq, hq1, (hagree p hp hp1 q hq hq1).symm.trans hp2⟩
        · obtain ⟨⟨q, hq, hq1⟩, -, hagree⟩ := hlab _ he hk hv hu
          exact ⟨q, hq, hq1, (hagree q hq hq1 p hp hp1).trans hp2⟩
    obtain ⟨p₁, hp₁, hp₁y, hp₁l⟩ := hspread y hxy
    obtain ⟨q₀, hq₀, hq₀a, hq₀l⟩ := (htouch a x hba x.2 hax).2 p₀ hp₀ hp₀x
    obtain ⟨q₁, hq₁, hq₁c, hq₁l⟩ := (htouch c y hbc y.2 hcy).2 p₁ hp₁ hp₁y
    rcases hcl q₀ hq₀ q₁ hq₁ (by rw [hq₀l, hq₁l, hp₁l]) with h | h
    · exact hne (Fin.ext (by rw [← hq₀a, ← hq₁c, h]))
    · exact hac ((hH a c).2 (by rwa [← hq₀a, ← hq₁c]))

/-! ### Completeness -/

-- Deleting the listed edges that `H` lacks leaves exactly the adjacency of `H`.
private theorem adjAfter_filter {n : ℕ} {es : List (ℕ × ℕ)} {H : SimpleGraph (Fin n)}
    {keep : ℕ × ℕ → Bool}
    (hkeep : ∀ e : ℕ × ℕ, keep e = true ↔
      ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩)
    (hle : ∀ u v : Fin n, H.Adj u v → joined es u v = true) (u v : Fin n) :
    adjAfter es (es.filter fun e => !keep e) u v = true ↔ H.Adj u v := by
  have hd : joined (es.filter fun e => !keep e) u v = true ↔
      joined es u v = true ∧ ¬ H.Adj u v := by
    simp only [joined_iff, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, hkeep]
    constructor
    · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
      · exact ⟨Or.inl h, fun ha => hn ⟨u.isLt, v.isLt, ha⟩⟩
      · exact ⟨Or.inr h, fun ha => hn ⟨v.isLt, u.isLt, ha.symm⟩⟩
    · rintro ⟨h | h, hn⟩
      · exact Or.inl ⟨h, fun ⟨_, _, ha⟩ => hn ha⟩
      · exact Or.inr ⟨h, fun ⟨_, _, ha⟩ => hn ha.symm⟩
  rw [adjAfter, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hd]
  constructor
  · rintro ⟨h, hn⟩
    by_contra ha
    exact hn ⟨h, ha⟩
  · intro ha
    exact ⟨hle u v ha, fun h => h.2 ha⟩

-- No more listed edges than `K` are missing from `H`.
private theorem length_deleted_le {n K : ℕ} {es : List (ℕ × ℕ)} (hwf : WellFormed (n, es, K))
    {H : SimpleGraph (Fin n)} {keep : ℕ × ℕ → Bool}
    (hkeep : ∀ e : ℕ × ℕ, keep e = true ↔
      ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩)
    (hcard : ((Graph (n, es, K)).edgeSet \ H.edgeSet).ncard ≤ K) :
    (es.filter fun e => !keep e).length ≤ K := by
  obtain ⟨hnd, hsimple⟩ := hwf
  have hsub : (es.filter fun e => !keep e) ⊆ es := fun _ h => (List.mem_filter.1 h).1
  have hnd' : ((es.filter fun e => !keep e).map fun d => s(d.1, d.2)).Nodup := by
    refine (hnd.filter _).map_on fun d hd d' hd' h => ?_
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have hd'' : (d.2, d.1) = d' := Prod.ext h2 h1
      exact absurd (hd'' ▸ hsub hd') (hsimple d (hsub hd)).2.2.2
  have hG (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
    SimpleGraph.fromRel_adj _ _ _
  have himage : (↑((es.filter fun e => !keep e).map fun d => s(d.1, d.2)).toFinset :
      Set (Sym2 ℕ)) ⊆ Sym2.map Fin.val '' ((Graph (n, es, K)).edgeSet \ H.edgeSet) := by
    intro z hz
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    have hde := hsub hd
    obtain ⟨h1, h2, hne, -⟩ := hsimple d hde
    refine ⟨s(⟨d.1, h1⟩, ⟨d.2, h2⟩), ⟨?_, ?_⟩, by simp⟩
    · rw [SimpleGraph.mem_edgeSet, hG]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl hde⟩
    · rw [SimpleGraph.mem_edgeSet]
      intro ha
      have hk := (List.mem_filter.1 hd).2
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hkeep] at hk
      exact hk ⟨h1, h2, ha⟩
  calc (es.filter fun e => !keep e).length
      = (↑((es.filter fun e => !keep e).map fun d => s(d.1, d.2)).toFinset :
          Set (Sym2 ℕ)).ncard := by
        rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd', List.length_map]
    _ ≤ (Sym2.map Fin.val '' ((Graph (n, es, K)).edgeSet \ H.edgeSet)).ncard :=
        Set.ncard_le_ncard himage ((Set.toFinite _).image _)
    _ = ((Graph (n, es, K)).edgeSet \ H.edgeSet).ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)
    _ ≤ K := hcard

-- A list of pairs of numbers of size at most `m` has an encoding of length at most
-- `(6 m + 3)` per entry.
private theorem length_encode_pairs_le (L : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ q ∈ L, q.1.size ≤ m ∧ q.2.size ≤ m) :
    (bitEncode L).length ≤ L.length * (6 * m + 3) := by
  refine (length_bitEncode_list_le (l := L) (m := 3 * m + 1) fun q hq => ?_).trans
    (le_of_eq (by ring))
  rw [BinaryNatEncoding.bitEncode_pair_nat_length]
  have := h q hq
  omega

private theorem exists_witness {i : ChordalEdgeDeletionInstance}
    (hw : WellFormed i) (hf : ChordalEdgeDeletionFeasible i) :
    ∃ c : Witness, check (i, c) = true ∧
      (bitEncode c).length ≤ 300 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨H, hle, hcard, hchord⟩ := hf
  obtain ⟨hnd, hsimple⟩ := hw
  have hG (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) :=
    SimpleGraph.fromRel_adj _ _ _
  have hle' (u v : Fin n) (h : H.Adj u v) : joined es u v = true :=
    joined_iff.2 ((hG u v).1 (hle h)).2
  -- The deleted edges: the listed edges that `H` lacks.
  let keep : ℕ × ℕ → Bool := fun e =>
    decide (∃ (h₁ : e.1 < n) (h₂ : e.2 < n), H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩)
  have hkeep (e : ℕ × ℕ) : keep e = true ↔
      ∃ (h₁ : e.1 < n) (h₂ : e.2 < n), H.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ := decide_eq_true_iff
  set ds := es.filter fun e => !keep e with hds
  have hadj (u v : Fin n) : adjAfter es ds u v = true ↔ H.Adj u v :=
    adjAfter_filter hkeep hle' u v
  have hdsK : ds.length ≤ K := length_deleted_le ⟨hnd, hsimple⟩ hkeep hcard
  have hnear (b u : Fin n) : near es ds b u = false ↔ u ≠ b ∧ ¬ H.Adj b u := by
    simp only [near, Bool.or_eq_false_iff, decide_eq_false_iff_not, ← hadj, Bool.not_eq_true,
      Fin.val_inj]
  -- Labels: the least vertex joined to `u` away from `b` and its neighbors.
  let S : Fin n → Set (Fin n) := fun b => {v | v ≠ b ∧ ¬ H.Adj b v}
  have hex (b u : Fin n) (hu : u ∈ S b) : ∃ w : ℕ, ∃ (hw : w < n) (hwS : (⟨w, hw⟩ : Fin n) ∈ S b),
      (H.induce (S b)).Reachable ⟨u, hu⟩ ⟨⟨w, hw⟩, hwS⟩ := ⟨u, u.isLt, hu, .refl _⟩
  let lab : Fin n → Fin n → ℕ := fun b u => if hu : u ∈ S b then Nat.find (hex b u hu) else 0
  have hlab_le (b u : Fin n) : lab b u ≤ u := by
    by_cases hu : u ∈ S b
    · simp only [lab, hu, ↓reduceDIte]
      exact Nat.find_min' _ ⟨u.isLt, hu, .refl _⟩
    · simp [lab, hu]
  have hlab (b u v : Fin n) (hu : u ∈ S b) (hv : v ∈ S b) :
      lab b u = lab b v ↔ (H.induce (S b)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    simp only [lab, hu, hv, ↓reduceDIte]
    constructor
    · intro h
      obtain ⟨hw, hwS, hr⟩ := Nat.find_spec (hex b u hu)
      obtain ⟨hw', hwS', hr'⟩ := Nat.find_spec (hex b v hv)
      have he : (⟨⟨Nat.find (hex b u hu), hw⟩, hwS⟩ : S b) =
          ⟨⟨Nat.find (hex b v hv), hw'⟩, hwS'⟩ := Subtype.ext (Fin.ext h)
      rw [he] at hr
      exact hr.trans hr'.symm
    · intro h
      apply le_antisymm
      · obtain ⟨hw', hwS', hr'⟩ := Nat.find_spec (hex b v hv)
        exact Nat.find_min' _ ⟨hw', hwS', h.trans hr'⟩
      · obtain ⟨hw, hwS, hr⟩ := Nat.find_spec (hex b u hu)
        exact Nat.find_min' _ ⟨hw, hwS, h.symm.trans hr⟩
  let labN : ℕ → ℕ → ℕ := fun b u => if h : b < n ∧ u < n then lab ⟨b, h.1⟩ ⟨u, h.2⟩ else 0
  have hlabN_le (b u : ℕ) : labN b u ≤ n := by
    simp only [labN]
    split_ifs with h
    · exact (hlab_le _ _).trans h.2.le
    · exact Nat.zero_le _
  -- The ends of the listed edges, and the listed edges in both orientations.
  let ends : List ℕ := es.flatMap fun e => [e.1, e.2]
  have hends {u : ℕ} : u ∈ ends ↔ ∃ e ∈ es, u = e.1 ∨ u = e.2 := by
    simp only [ends, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
  have hlt {u : ℕ} (hu : u ∈ ends) : u < n := by
    obtain ⟨e, he, rfl | rfl⟩ := hends.1 hu
    · exact (hsimple e he).1
    · exact (hsimple e he).2.1
  let pairs : List (ℕ × ℕ) := es.flatMap fun e => [(e.1, e.2), (e.2, e.1)]
  have hpairs {p : ℕ × ℕ} : p ∈ pairs ↔ ∃ e ∈ es, p = (e.1, e.2) ∨ p = (e.2, e.1) := by
    simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
  have hpends {p : ℕ × ℕ} (hp : p ∈ pairs) : p.1 ∈ ends ∧ p.2 ∈ ends := by
    obtain ⟨e, he, rfl | rfl⟩ := hpairs.1 hp
    · exact ⟨hends.2 ⟨e, he, Or.inl rfl⟩, hends.2 ⟨e, he, Or.inr rfl⟩⟩
    · exact ⟨hends.2 ⟨e, he, Or.inr rfl⟩, hends.2 ⟨e, he, Or.inl rfl⟩⟩
  let tch : ℕ → List (ℕ × ℕ) := fun b =>
    (pairs.filter fun p => adjAfter es ds b p.1 && !near es ds b p.2 && adjAfter es ds p.1 p.2).map
      fun p => (p.1, labN b p.2)
  let rs : List VertexRow := ends.map fun b => (b, ends.map fun u => (u, labN b u), tch b)
  refine ⟨(ds, rs), check_iff.mpr ⟨⟨hnd, hsimple⟩, hdsK, ?_, ?_⟩, ?_⟩
  · rw [rowsCover_iff]
    intro e he _
    exact ⟨⟨_, List.mem_map.2 ⟨e.1, hends.2 ⟨e, he, Or.inl rfl⟩, rfl⟩, rfl⟩,
      ⟨_, List.mem_map.2 ⟨e.2, hends.2 ⟨e, he, Or.inr rfl⟩, rfl⟩, rfl⟩⟩
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    have hbn := hlt hb
    have hlabB (u : Fin n) : labN b u = lab ⟨b, hbn⟩ u := by
      simp only [labN, hbn, u.isLt, and_self, ↓reduceDIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [labelsOk_iff]
      intro e he hk h1 h2
      have hU : (⟨e.1, (hsimple e he).1⟩ : Fin n) ∈ S ⟨b, hbn⟩ := (hnear _ _).1 h1
      have hV : (⟨e.2, (hsimple e he).2.1⟩ : Fin n) ∈ S ⟨b, hbn⟩ := (hnear _ _).1 h2
      have hUV := (hadj ⟨e.1, (hsimple e he).1⟩ ⟨e.2, (hsimple e he).2.1⟩).1
        (adjAfter_of_kept he hk)
      refine ⟨⟨_, List.mem_map.2 ⟨e.1, hends.2 ⟨e, he, Or.inl rfl⟩, rfl⟩, rfl⟩,
        ⟨_, List.mem_map.2 ⟨e.2, hends.2 ⟨e, he, Or.inr rfl⟩, rfl⟩, rfl⟩, ?_⟩
      intro p hp hp1 q hq hq1
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hq
      dsimp only at hp1 hq1 ⊢
      rw [hp1, hq1, hlabB ⟨e.1, (hsimple e he).1⟩, hlabB ⟨e.2, (hsimple e he).2.1⟩]
      exact (hlab _ _ _ hU hV).2
        (SimpleGraph.Adj.reachable (show (H.induce (S ⟨b, hbn⟩)).Adj ⟨_, hU⟩ ⟨_, hV⟩ from hUV))
    · rw [touchesOk_iff]
      intro e he hk
      have hlat (a x : ℕ) (hp : (a, x) ∈ pairs) (hax : adjAfter es ds a x = true) :
          touchOk es ds (b, ends.map fun u => (u, labN b u), tch b) a x = true := by
        rw [touchOk_iff]
        intro ha hx
        dsimp only at ha hx ⊢
        refine ⟨⟨_, List.mem_map.2 ⟨x, (hpends hp).2, rfl⟩, rfl⟩, ?_⟩
        intro p hp' hp1
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp'
        dsimp only at hp1 ⊢
        rw [hp1]
        refine ⟨(a, labN b x), List.mem_map.2 ⟨(a, x), List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩, rfl, rfl⟩
        simp [ha, hx, hax]
      exact ⟨hlat _ _ (hpairs.2 ⟨e, he, Or.inl rfl⟩) (adjAfter_of_kept he hk),
        hlat _ _ (hpairs.2 ⟨e, he, Or.inr rfl⟩)
          (by rw [adjAfter_comm]; exact adjAfter_of_kept he hk)⟩
    · rw [cliquesOk_iff]
      intro p hp q hq hpq
      obtain ⟨⟨a, x⟩, hax, rfl⟩ := List.mem_map.1 hp
      obtain ⟨⟨c, y⟩, hcy, rfl⟩ := List.mem_map.1 hq
      rw [List.mem_filter] at hax hcy
      obtain ⟨hax, hc₁⟩ := hax
      obtain ⟨hcy, hc₂⟩ := hcy
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc₁ hc₂
      obtain ⟨⟨hba, hbx⟩, hax'⟩ := hc₁
      obtain ⟨⟨hbc, hby⟩, hcy'⟩ := hc₂
      dsimp only at hpq hba hbx hax' hbc hby hcy' ⊢
      have ha := hlt (hpends hax).1
      have hx := hlt (hpends hax).2
      have hc := hlt (hpends hcy).1
      have hy := hlt (hpends hcy).2
      have hX : (⟨x, hx⟩ : Fin n) ∈ S ⟨b, hbn⟩ := (hnear _ _).1 hbx
      have hY : (⟨y, hy⟩ : Fin n) ∈ S ⟨b, hbn⟩ := (hnear _ _).1 hby
      have hreach := (hlab _ _ _ hX hY).1 (by rw [← hlabB, ← hlabB]; exact hpq)
      by_contra hcon
      simp only [not_or] at hcon
      have key := (SimpleGraph.forall_not_isIndContained_cycleGraph_iff H).1 hchord
        ((hadj ⟨b, hbn⟩ ⟨a, ha⟩).1 hba) ((hadj ⟨b, hbn⟩ ⟨c, hc⟩).1 hbc)
        (fun h => hcon.2 ((hadj ⟨a, ha⟩ ⟨c, hc⟩).2 h)) (fun h => hcon.1 (congrArg Fin.val h))
      exact key (x := ⟨⟨x, hx⟩, hX⟩) (y := ⟨⟨y, hy⟩, hY⟩) ((hadj ⟨a, ha⟩ ⟨x, hx⟩).1 hax')
        ((hadj ⟨c, hc⟩ ⟨y, hy⟩).1 hcy') hreach
  · -- The length of the certificate.
    set y := (bitEncode ((n, es, K) : ChordalEdgeDeletionInstance)).length + 1 with hy
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hy
    have hes : es.length ≤ y := (length_le_length_bitEncode es).trans (by omega)
    have hn : n.size ≤ y := by omega
    have hsz {m : ℕ} (hm : m ≤ n) : m.size ≤ y := (Nat.size_le_size hm).trans hn
    have hy1 : 1 ≤ y := by omega
    have hends_len : ends.length ≤ 2 * y :=
      (List.length_flatMap_of_const_length (k := 2) _ es (fun _ _ => rfl)).le.trans
        (Nat.mul_le_mul_left 2 hes)
    have htch_len (b : ℕ) : (tch b).length ≤ 2 * y := by
      rw [List.length_map]
      apply (List.length_filter_le _ _).trans
      exact (List.length_flatMap_of_const_length (k := 2) _ es (fun _ _ => rfl)).le.trans
        (Nat.mul_le_mul_left 2 hes)
    have hdsl : (bitEncode ds).length ≤ y :=
      (length_bitEncode_sublist (l₂ := es) List.filter_sublist).trans (by omega)
    -- The rows.
    have hrow : ∀ ρ ∈ rs, (bitEncode ρ).length ≤ 58 * y ^ 2 := by
      intro ρ hρ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hρ
      have e3 := length_encode_pairs_le (ends.map fun u => (u, labN b u)) y fun q hq => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
        exact ⟨hsz (hlt hu).le, hsz (hlabN_le b u)⟩
      have e4 := length_encode_pairs_le (tch b) y fun q hq => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact ⟨hsz (hlt (hpends (List.mem_filter.1 hq').1).1).le, hsz (hlabN_le b q'.2)⟩
      rw [List.length_map] at e3
      have e5 : (bitEncode b).length ≤ y := by
        rw [BinaryNatEncoding.length_bitEncode]
        exact hsz (hlt hb).le
      simp only [length_bitEncode_prod]
      have h6 := Nat.mul_le_mul_right (6 * y + 3) hends_len
      have h7 := Nat.mul_le_mul_right (6 * y + 3) (htch_len b)
      nlinarith
    have hrs : (bitEncode rs).length ≤ 234 * y ^ 3 := by
      have e6 := length_bitEncode_list_le hrow
      have hrl : rs.length ≤ 2 * y := by rw [List.length_map]; exact hends_len
      have h8 := Nat.mul_le_mul_right (2 * (58 * y ^ 2) + 1) hrl
      nlinarith
    simp only [length_bitEncode_prod]
    nlinarith [show y ≤ y ^ 3 from Nat.le_self_pow (by decide) y]

/-! ### Membership -/

/-- **CHORDAL EDGE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chordalEdgeDeletion_mem_NP :
    chordalEdgeDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cp cp))))
    (polyDecodable_prod dp (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dp dp))))
    (P := fun i => WellFormed i ∧ ChordalEdgeDeletionFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => sound) (Polynomial.C 300 * (Polynomial.X + 1) ^ 3) (fun i hi => ?_)
  · cases hx : bitDecode (α := ChordalEdgeDeletionInstance) x <;> simp [chordalEdgeDeletionDec, hx]
  · simpa using exists_witness hi.1 hi.2

end MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
