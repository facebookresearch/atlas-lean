/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChordalEdgeDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Combinatorics.SimpleGraph.InducedCycleComponents

/-!
# CHORDAL EDGE DELETION belongs to NP

This module proves that CHORDAL EDGE DELETION belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open KAnonymity (bitDecode_pair)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)
open GraphColoring.Verification (gcCheck ok isPolyTime_gcCheck)

/-! ### The certificate on decoded data -/

-- A row of a certificate: a vertex `b`, labels `(u, λ)` of vertices, and pairs `(a, λ)` that list
-- the labels touched by the neighbors `a` of `b`.
private abbrev VertexRow := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

-- A certificate: colors of the edge endpoints (they show that the edge list is simple), the
-- deleted edges, and the rows.
private abbrev Witness := List (ℕ × ℕ) × List (ℕ × ℕ) × List VertexRow

-- Some entry of `es` is the pair `(u, v)`.
private def hasPair (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => decide (e.1 = u) && decide (e.2 = v)

-- `u` and `v` are the two ends of an entry of `es`.
private def joined (es : List (ℕ × ℕ)) (u v : ℕ) : Bool := hasPair es u v || hasPair es v u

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

-- The certificate condition on decoded data: the colors certify a simple edge list, at most `K`
-- edges are deleted, the rows cover the ends of the kept edges, and every row passes its checks.
private def Accepts (i : ChordalEdgeDeletionInstance) (c : Witness) : Prop :=
  ok i.1 i.1 i.2.1 c.1 = true ∧ c.2.1.length ≤ i.2.2 ∧ rowsCover i.2.1 c.2.1 c.2.2 = true ∧
    ∀ r ∈ c.2.2, labelsOk i.2.1 c.2.1 r = true ∧ touchesOk i.2.1 c.2.1 r = true ∧
      cliquesOk i.2.1 c.2.1 r = true

/-! ### Reading the decoded checks -/

private theorem hasPair_iff {es : List (ℕ × ℕ)} {u v : ℕ} :
    hasPair es u v = true ↔ (u, v) ∈ es := by
  simp only [hasPair, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, fun h => ⟨_, h, rfl, rfl⟩⟩
  rintro ⟨⟨p, q⟩, he, rfl, rfl⟩
  exact he

private theorem joined_iff {es : List (ℕ × ℕ)} {u v : ℕ} :
    joined es u v = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  simp only [joined, Bool.or_eq_true, hasPair_iff]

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

private theorem sound {i : ChordalEdgeDeletionInstance} {c : Witness} (h : Accepts i c) :
    WellFormed i ∧ ChordalEdgeDeletionFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, ds, rs⟩ := c
  obtain ⟨hok, hK, hcov, hrows⟩ := h
  dsimp only at hok hK hcov hrows
  have hwf : WellFormed (n, es, K) := (GraphColoring.Verification.sound hok).1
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

private theorem length_ends (l : List (ℕ × ℕ)) :
    (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem length_pairs (l : List (ℕ × ℕ)) :
    (l.flatMap fun e => [(e.1, e.2), (e.2, e.1)]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

-- A list of pairs of numbers of size at most `m` has an encoding of length at most
-- `(6 m + 3)` per entry.
private theorem length_encode_pairs_le (L : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ q ∈ L, q.1.size ≤ m ∧ q.2.size ≤ m) :
    (bitEncode L).length ≤ L.length * (6 * m + 3) := by
  refine (length_encode_list_le L (3 * m + 1) fun q hq => ?_).trans (le_of_eq (by ring))
  change (delimit (bitEncode q.1) ++ bitEncode q.2).length ≤ 3 * m + 1
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := h q hq
  omega

private theorem exists_witness {x : List Bool} {i : ChordalEdgeDeletionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : ChordalEdgeDeletionFeasible i) :
    ∃ c : Witness, Accepts i c ∧ (bitEncode c).length ≤ 300 * (x.length + 1) ^ 3 := by
  classical
  obtain ⟨n, es, K⟩ := i
  obtain ⟨H, hle, hcard, hchord⟩ := hf
  obtain ⟨hnd, hsimple⟩ := hw
  obtain ⟨cs, hok, hcl, hcb⟩ := GraphColoring.Verification.complete (n := n) (K := n) (es := es)
    ⟨hnd, hsimple⟩ (by
      have h := SimpleGraph.colorable_of_fintype (GraphColoring.Graph (n, es, n))
      rwa [Fintype.card_fin] at h)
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
  refine ⟨(cs, ds, rs), ⟨hok, hdsK, ?_, ?_⟩, ?_⟩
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
    set y := x.length + 1 with hy
    obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
    have hes : es.length ≤ y := (decoded_fst_list_length_le hr).trans (by
      simp only [hy, List.length_append, length_delimit]
      omega)
    have hn : n.size ≤ y := by
      have := size_decodeNat_le p
      rw [show decodeNat p = n from Option.some.inj hp] at this
      simp only [hy, List.length_append, length_delimit]
      omega
    have hsz {m : ℕ} (hm : m ≤ n) : m.size ≤ y := (Nat.size_le_size hm).trans hn
    have hy1 : 1 ≤ y := by omega
    have hends_len : ends.length ≤ 2 * y := by rw [length_ends]; omega
    have htch_len (b : ℕ) : (tch b).length ≤ 2 * y := by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [length_pairs]; omega)
    -- The colors.
    have hcs : (bitEncode cs).length ≤ 15 * y ^ 2 := by
      have e1 := GraphColoring.Verification.witness_length_le cs (2 * es.length) hcb
      rw [hcl] at e1
      nlinarith
    -- The deleted edges.
    have hdsl : (bitEncode ds).length ≤ 9 * y ^ 2 := by
      have e2 := length_encode_pairs_le ds y fun d hd => by
        have hd' := (List.mem_filter.1 hd).1
        exact ⟨hsz (hsimple d hd').1.le, hsz (hsimple d hd').2.1.le⟩
      have hdl : ds.length ≤ y := (List.length_filter_le _ _).trans hes
      nlinarith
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
      change (delimit (bitEncode b) ++ (delimit (bitEncode (ends.map fun u => (u, labN b u))) ++
        bitEncode (tch b))).length ≤ 58 * y ^ 2
      simp only [List.length_append, length_delimit]
      have h6 := Nat.mul_le_mul_right (6 * y + 3) hends_len
      have h7 := Nat.mul_le_mul_right (6 * y + 3) (htch_len b)
      nlinarith
    have hrs : (bitEncode rs).length ≤ 234 * y ^ 3 := by
      have e6 := length_encode_list_le rs (58 * y ^ 2) hrow
      have hrl : rs.length ≤ 2 * y := by rw [List.length_map]; exact hends_len
      have h8 := Nat.mul_le_mul_right (2 * (58 * y ^ 2) + 1) hrl
      nlinarith
    change (delimit (bitEncode cs) ++ (delimit (bitEncode ds) ++ bitEncode rs)).length ≤
      300 * y ^ 3
    simp only [List.length_append, length_delimit]
    have h9 : y ^ 2 ≤ y ^ 3 := Nat.pow_le_pow_right hy1 (by norm_num)
    have h10 : 1 ≤ y ^ 3 := Nat.one_le_pow _ _ hy1
    nlinarith

/-! ### The checks on bit strings -/

-- The three fields of an encoded triple.
private def f₁ (s : List Bool) : List Bool := firstFrame s
private def f₂ (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def f₃ (s : List Bool) : List Bool := afterFrame (afterFrame s)

-- `hasPair`, `joined`, `adjAfter`, `near`, `kept`, `labeled` and `agree` on encodings.
private def rHasPair (E u v : List Bool) : Bool :=
  anyF (fun c e => decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) (delimit u ++ v) E

private def rJoined (E u v : List Bool) : Bool := rHasPair E u v || rHasPair E v u

private def rAdj (E D u v : List Bool) : Bool := rJoined E u v && !rJoined D u v

private def rNear (E D b u : List Bool) : Bool :=
  decide (decodeNat u = decodeNat b) || rAdj E D b u

private def rKept (D e : List Bool) : Bool := !rJoined D (firstFrame e) (afterFrame e)

private def rLabeled (L u : List Bool) : Bool :=
  anyF (fun c p => decide (decodeNat (firstFrame p) = decodeNat c)) u L

private def rAgree (L u v : List Bool) : Bool :=
  allF (fun c p => !decide (decodeNat (firstFrame p) = decodeNat (f₁ c)) ||
      allF (fun c' q => !decide (decodeNat (firstFrame q) = decodeNat (firstFrame c')) ||
          decide (decodeNat (afterFrame c') = decodeNat (afterFrame q)))
        (delimit (f₂ c) ++ afterFrame p) (f₃ c))
    (delimit u ++ (delimit v ++ L)) L

-- `touchOk` on encodings, for the encoded row `r`.
private def rTouch (E D r a x : List Bool) : Bool :=
  !(rAdj E D (f₁ r) a && !rNear E D (f₁ r) x) ||
    rLabeled (f₂ r) x &&
      allF (fun c p => !decide (decodeNat (firstFrame p) = decodeNat (f₁ c)) ||
          anyF (fun c' q => decide (decodeNat (firstFrame q) = decodeNat (firstFrame c')) &&
              decide (decodeNat (afterFrame q) = decodeNat (afterFrame c')))
            (delimit (f₂ c) ++ afterFrame p) (f₃ c))
        (delimit x ++ (delimit a ++ f₃ r)) (f₂ r)

-- The checks of a row at one encoded edge `e`, and at two encoded listed pairs `p` and `q`.
private def labelsAt (E D r e : List Bool) : Bool :=
  !(rKept D e && !rNear E D (f₁ r) (firstFrame e) && !rNear E D (f₁ r) (afterFrame e)) ||
    rLabeled (f₂ r) (firstFrame e) && rLabeled (f₂ r) (afterFrame e) &&
      rAgree (f₂ r) (firstFrame e) (afterFrame e)

private def touchesAt (E D r e : List Bool) : Bool :=
  !rKept D e ||
    rTouch E D r (firstFrame e) (afterFrame e) && rTouch E D r (afterFrame e) (firstFrame e)

private def cliqueAt (E D p q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
    (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
      rAdj E D (firstFrame p) (firstFrame q))

-- All checks of the encoded row `r`.
private def rRowOk (E D r : List Bool) : Bool :=
  allF (fun c e => labelsAt (f₁ c) (f₂ c) (f₃ c) e) (delimit E ++ (delimit D ++ r)) E &&
    allF (fun c e => touchesAt (f₁ c) (f₂ c) (f₃ c) e) (delimit E ++ (delimit D ++ r)) E &&
    allF (fun c p => allF (fun c' q => cliqueAt (f₁ c') (f₂ c') (f₃ c') q)
        (delimit (f₁ c) ++ (delimit (f₂ c) ++ p)) (f₃ (f₃ c)))
      (delimit E ++ (delimit D ++ r)) (f₃ r)

private def coverAt (D R e : List Bool) : Bool :=
  !rKept D e || rLabeled R (firstFrame e) && rLabeled R (afterFrame e)

-- The condition `Accepts`, read off an encoding of the instance followed by the certificate.
private def checks (z : List Bool) : Bool :=
  gcCheck (delimit (f₁ (firstFrame z)) ++ (delimit (f₂ (firstFrame z)) ++ f₁ (firstFrame z)))
      (f₁ (afterFrame z)) &&
    (!frameLt (f₃ (firstFrame z)) (f₂ (afterFrame z)) &&
    (allF (fun c e => coverAt (firstFrame c) (afterFrame c) e)
        (delimit (f₂ (afterFrame z)) ++ f₃ (afterFrame z)) (f₂ (firstFrame z)) &&
      allF (fun c r => rRowOk (firstFrame c) (afterFrame c) r)
        (delimit (f₂ (firstFrame z)) ++ f₂ (afterFrame z)) (f₃ (afterFrame z))))

/-! ### The checks are polynomial-time -/

private theorem f₁_mk (a b c : List Bool) : f₁ (delimit a ++ (delimit b ++ c)) = a := by
  simp [f₁]
private theorem f₂_mk (a b c : List Bool) : f₂ (delimit a ++ (delimit b ++ c)) = b := by
  simp [f₂]
private theorem f₃_mk (a b c : List Bool) : f₃ (delimit a ++ (delimit b ++ c)) = c := by
  simp [f₃]

private theorem isPolyTime_checks : IsPolyTime checks := by
  have pFF : IsPolyTime fun s => firstFrame (firstFrame s) := polyFirstFrame.comp polyFirstFrame
  have pFA : IsPolyTime fun s => firstFrame (afterFrame s) := polyAfterFrame.comp polyFirstFrame
  have pAF : IsPolyTime fun s => afterFrame (firstFrame s) := polyFirstFrame.comp polyAfterFrame
  have pAA : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have p₁ : IsPolyTime f₁ := polyFirstFrame
  have p₂ : IsPolyTime f₂ := pFA
  have p₃ : IsPolyTime f₃ := pAA
  have hPair {E u v : List Bool → List Bool} (hE : IsPolyTime E) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s => rHasPair (E s) (u s) (v s) := by
    unfold rHasPair
    refine polyAnyF ?_ (polyPack hu hv) hE
    exact combine Bool.and (polyNatEq pFA pFF) (polyNatEq pAA pAF)
  have hJoin {E u v : List Bool → List Bool} (hE : IsPolyTime E) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s => rJoined (E s) (u s) (v s) := by
    unfold rJoined
    exact combine Bool.or (hPair hE hu hv) (hPair hE hv hu)
  have hAdj {E D u v : List Bool → List Bool} (hE : IsPolyTime E) (hD : IsPolyTime D)
      (hu : IsPolyTime u) (hv : IsPolyTime v) :
      IsPolyTime fun s => rAdj (E s) (D s) (u s) (v s) := by
    unfold rAdj
    exact combine Bool.and (hJoin hE hu hv) (polyNotB (hJoin hD hu hv))
  have hNear {E D b u : List Bool → List Bool} (hE : IsPolyTime E) (hD : IsPolyTime D)
      (hb : IsPolyTime b) (hu : IsPolyTime u) :
      IsPolyTime fun s => rNear (E s) (D s) (b s) (u s) := by
    unfold rNear
    exact combine Bool.or (polyNatEq hu hb) (hAdj hE hD hb hu)
  have hKept {D e : List Bool → List Bool} (hD : IsPolyTime D) (he : IsPolyTime e) :
      IsPolyTime fun s => rKept (D s) (e s) := by
    unfold rKept
    exact polyNotB (hJoin hD (he.comp polyFirstFrame) (he.comp polyAfterFrame))
  have hLab {L u : List Bool → List Bool} (hL : IsPolyTime L) (hu : IsPolyTime u) :
      IsPolyTime fun s => rLabeled (L s) (u s) := by
    unfold rLabeled
    refine polyAnyF ?_ hu hL
    exact polyNatEq pFA polyFirstFrame
  have hAgree {L u v : List Bool → List Bool} (hL : IsPolyTime L) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s => rAgree (L s) (u s) (v s) := by
    unfold rAgree
    refine polyAllF ?_ (polyPack hu (polyPack hv hL)) hL
    refine combine Bool.or (polyNotB (polyNatEq pFA (polyFirstFrame.comp p₁))) ?_
    refine polyAllF ?_ (polyPack (polyFirstFrame.comp p₂) pAA) (polyFirstFrame.comp p₃)
    exact combine Bool.or (polyNotB (polyNatEq pFA pFF)) (polyNatEq pAF pAA)
  have hTouch {E D r a x : List Bool → List Bool} (hE : IsPolyTime E) (hD : IsPolyTime D)
      (hr : IsPolyTime r) (ha : IsPolyTime a) (hx : IsPolyTime x) :
      IsPolyTime fun s => rTouch (E s) (D s) (r s) (a s) (x s) := by
    unfold rTouch
    refine combine Bool.or (polyNotB (combine Bool.and (hAdj hE hD (hr.comp p₁) ha)
      (polyNotB (hNear hE hD (hr.comp p₁) hx)))) (combine Bool.and (hLab (hr.comp p₂) hx) ?_)
    refine polyAllF ?_ (polyPack hx (polyPack ha (hr.comp p₃))) (hr.comp p₂)
    refine combine Bool.or (polyNotB (polyNatEq pFA (polyFirstFrame.comp p₁))) ?_
    refine polyAnyF ?_ (polyPack (polyFirstFrame.comp p₂) pAA) (polyFirstFrame.comp p₃)
    exact combine Bool.and (polyNatEq pFA pFF) (polyNatEq pAA pAF)
  -- The checks of a row, with the context `delimit E ++ (delimit D ++ r)` in the first frame.
  have c₁ : IsPolyTime fun s => f₁ (firstFrame s) := polyFirstFrame.comp p₁
  have c₂ : IsPolyTime fun s => f₂ (firstFrame s) := polyFirstFrame.comp p₂
  have c₃ : IsPolyTime fun s => f₃ (firstFrame s) := polyFirstFrame.comp p₃
  have r₁ : IsPolyTime fun s => f₁ (f₃ (firstFrame s)) := c₃.comp p₁
  have r₂ : IsPolyTime fun s => f₂ (f₃ (firstFrame s)) := c₃.comp p₂
  have hlab : IsPolyTime fun s => labelsAt (f₁ (firstFrame s)) (f₂ (firstFrame s))
      (f₃ (firstFrame s)) (afterFrame s) := by
    unfold labelsAt
    exact combine Bool.or (polyNotB (combine Bool.and (combine Bool.and
        (hKept c₂ polyAfterFrame) (polyNotB (hNear c₁ c₂ r₁ pFA)))
        (polyNotB (hNear c₁ c₂ r₁ pAA))))
      (combine Bool.and (combine Bool.and (hLab r₂ pFA) (hLab r₂ pAA)) (hAgree r₂ pFA pAA))
  have htch : IsPolyTime fun s => touchesAt (f₁ (firstFrame s)) (f₂ (firstFrame s))
      (f₃ (firstFrame s)) (afterFrame s) := by
    unfold touchesAt
    exact combine Bool.or (polyNotB (hKept c₂ polyAfterFrame))
      (combine Bool.and (hTouch c₁ c₂ c₃ pFA pAA) (hTouch c₁ c₂ c₃ pAA pFA))
  have hcl : IsPolyTime fun s => cliqueAt (f₁ (firstFrame s)) (f₂ (firstFrame s))
      (f₃ (firstFrame s)) (afterFrame s) := by
    unfold cliqueAt
    exact combine Bool.or (polyNotB (polyNatEq (c₃.comp polyAfterFrame) pAA))
      (combine Bool.or (polyNatEq (c₃.comp polyFirstFrame) pFA)
        (hAdj c₁ c₂ (c₃.comp polyFirstFrame) pFA))
  have hRow {E D r : List Bool → List Bool} (hE : IsPolyTime E) (hD : IsPolyTime D)
      (hr : IsPolyTime r) : IsPolyTime fun s => rRowOk (E s) (D s) (r s) := by
    have hctx := polyPack hE (polyPack hD hr)
    unfold rRowOk
    refine combine Bool.and (combine Bool.and (polyAllF hlab hctx hE) (polyAllF htch hctx hE)) ?_
    refine polyAllF ?_ hctx (hr.comp p₃)
    exact polyAllF hcl (polyPack c₁ (polyPack c₂ polyAfterFrame)) (c₃.comp p₃)
  -- The checks of the whole input.
  have x₁ : IsPolyTime fun z => f₁ (firstFrame z) := polyFirstFrame.comp p₁
  have x₂ : IsPolyTime fun z => f₂ (firstFrame z) := polyFirstFrame.comp p₂
  have x₃ : IsPolyTime fun z => f₃ (firstFrame z) := polyFirstFrame.comp p₃
  have w₁ : IsPolyTime fun z => f₁ (afterFrame z) := polyAfterFrame.comp p₁
  have w₂ : IsPolyTime fun z => f₂ (afterFrame z) := polyAfterFrame.comp p₂
  have w₃ : IsPolyTime fun z => f₃ (afterFrame z) := polyAfterFrame.comp p₃
  have hcov : IsPolyTime fun s =>
      coverAt (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) := by
    unfold coverAt
    exact combine Bool.or (polyNotB (hKept pFF polyAfterFrame))
      (combine Bool.and (hLab pAF pFA) (hLab pAF pAA))
  have hgc : IsPolyTime fun z => gcCheck (delimit (f₁ (firstFrame z)) ++
      (delimit (f₂ (firstFrame z)) ++ f₁ (firstFrame z))) (f₁ (afterFrame z)) :=
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
      (polyPack x₁ (polyPack x₂ x₁)) w₁).comp isPolyTime_gcCheck
  have hcover : IsPolyTime fun z => allF (fun c e => coverAt (firstFrame c) (afterFrame c) e)
      (delimit (f₂ (afterFrame z)) ++ f₃ (afterFrame z)) (f₂ (firstFrame z)) :=
    polyAllF hcov (polyPack w₂ w₃) x₂
  have hrow : IsPolyTime fun s =>
      rRowOk (firstFrame (firstFrame s)) (afterFrame (firstFrame s)) (afterFrame s) :=
    hRow pFF pAF polyAfterFrame
  have hrows : IsPolyTime fun z => allF (fun c r => rRowOk (firstFrame c) (afterFrame c) r)
      (delimit (f₂ (firstFrame z)) ++ f₂ (afterFrame z)) (f₃ (afterFrame z)) :=
    polyAllF hrow (polyPack x₂ w₂) w₃
  exact combine Bool.and hgc
    (combine Bool.and (polyNotB (polyFrameLt x₃ w₂)) (combine Bool.and hcover hrows))

/-! ### The checks on bit strings read the decoded checks -/

private theorem triple_fields {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {x : List Bool} {a : α} {b : β} {c : γ}
    (h : bitDecode x = some (a, b, c)) : bitDecode (α := α) (f₁ x) = some a ∧
      bitDecode (α := β) (f₂ x) = some b ∧ bitDecode (α := γ) (f₃ x) = some c := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₂, h₃⟩ := decode_pair_fields h₂
  exact ⟨h₁, h₂, h₃⟩

section Decoded

variable {E D : List Bool} {es ds : List (ℕ × ℕ)}
  (hE : bitDecode (α := List (ℕ × ℕ)) E = some es)
  (hD : bitDecode (α := List (ℕ × ℕ)) D = some ds)
include hE

private theorem rHasPair_eq (u v : List Bool) :
    rHasPair E u v = hasPair es (decodeNat u) (decodeNat v) :=
  anyF_decode hE fun b a hb => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁, Option.some.inj h₂]

private theorem rJoined_eq (u v : List Bool) :
    rJoined E u v = joined es (decodeNat u) (decodeNat v) := by
  rw [rJoined, joined, rHasPair_eq hE, rHasPair_eq hE]

include hD

private theorem rAdj_eq (u v : List Bool) :
    rAdj E D u v = adjAfter es ds (decodeNat u) (decodeNat v) := by
  simp only [rAdj, adjAfter, rJoined_eq hE, rJoined_eq hD]

private theorem rNear_eq (b u : List Bool) :
    rNear E D b u = near es ds (decodeNat b) (decodeNat u) := by
  simp only [rNear, near, rAdj_eq hE hD]

omit hE in
private theorem rKept_eq {e : List Bool} {a : ℕ × ℕ} (he : bitDecode e = some a) :
    rKept D e = kept ds a := by
  rw [rKept, kept, rJoined_eq hD, Option.some.inj (decode_pair_fields he).1,
    Option.some.inj (decode_pair_fields he).2]

end Decoded

private theorem rLabeled_eq {β : Type} [BitstringEncoding β] {L : List Bool} {ls : List (ℕ × β)}
    (hL : bitDecode (α := List (ℕ × β)) L = some ls) (u : List Bool) :
    rLabeled L u = labeled ls (decodeNat u) :=
  anyF_decode hL fun b a hb => by
    obtain ⟨h₁, -⟩ := decode_pair_fields hb
    simp only [Option.some.inj h₁]

private theorem rAgree_eq {L : List Bool} {ls : List (ℕ × ℕ)}
    (hL : bitDecode (α := List (ℕ × ℕ)) L = some ls) (u v : List Bool) :
    rAgree L u v = agree ls (decodeNat u) (decodeNat v) :=
  allF_decode hL fun b a hb => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
    have hin : allF (fun c' q => !decide (decodeNat (firstFrame q) = decodeNat (firstFrame c')) ||
          decide (decodeNat (afterFrame c') = decodeNat (afterFrame q)))
        (delimit v ++ afterFrame b) L =
        ls.all fun q => !decide (q.1 = decodeNat v) || decide (a.2 = q.2) :=
      allF_decode hL fun b' a' hb' => by
        obtain ⟨h₁', h₂'⟩ := decode_pair_fields hb'
        simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁',
          Option.some.inj h₂', Option.some.inj h₂]
    simp only [f₁_mk, f₂_mk, f₃_mk]
    rw [hin]
    simp only [Option.some.inj h₁]

section VertexRow

variable {E D r : List Bool} {es ds : List (ℕ × ℕ)} {row : VertexRow}
  (hE : bitDecode (α := List (ℕ × ℕ)) E = some es)
  (hD : bitDecode (α := List (ℕ × ℕ)) D = some ds) (hr : bitDecode (α := VertexRow) r = some row)
include hE hD hr

private theorem rTouch_eq (a x : List Bool) :
    rTouch E D r a x = touchOk es ds row (decodeNat a) (decodeNat x) := by
  obtain ⟨hb, hl, ht⟩ := triple_fields (a := row.1) (b := row.2.1) (c := row.2.2) hr
  have hin : allF (fun c p => !decide (decodeNat (firstFrame p) = decodeNat (f₁ c)) ||
        anyF (fun c' q => decide (decodeNat (firstFrame q) = decodeNat (firstFrame c')) &&
            decide (decodeNat (afterFrame q) = decodeNat (afterFrame c')))
          (delimit (f₂ c) ++ afterFrame p) (f₃ c))
      (delimit x ++ (delimit a ++ f₃ r)) (f₂ r) =
      row.2.1.all fun p => !decide (p.1 = decodeNat x) ||
        row.2.2.any fun q => decide (q.1 = decodeNat a) && decide (q.2 = p.2) :=
    allF_decode hl fun b p hb' => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb'
      simp only [f₁_mk, f₂_mk, f₃_mk]
      rw [anyF_decode (Q := fun q : ℕ × ℕ => decide (q.1 = decodeNat a) && decide (q.2 = p.2)) ht
        fun b' q hq => by
          obtain ⟨h₁', h₂'⟩ := decode_pair_fields hq
          simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj h₁',
            Option.some.inj h₂', Option.some.inj h₂]]
      simp only [Option.some.inj h₁]
  rw [rTouch, hin, rAdj_eq hE hD, rNear_eq hE hD, rLabeled_eq hl, Option.some.inj hb, touchOk]

private theorem labelsAt_eq {e : List Bool} {a : ℕ × ℕ} (he : bitDecode e = some a) :
    labelsAt E D r e = (!(kept ds a && !near es ds row.1 a.1 && !near es ds row.1 a.2) ||
      labeled row.2.1 a.1 && labeled row.2.1 a.2 && agree row.2.1 a.1 a.2) := by
  obtain ⟨hb, hl, -⟩ := triple_fields (a := row.1) (b := row.2.1) (c := row.2.2) hr
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [labelsAt, rKept_eq hD he, rNear_eq hE hD, rNear_eq hE hD, rLabeled_eq hl, rLabeled_eq hl,
    rAgree_eq hl, Option.some.inj hb, Option.some.inj h₁, Option.some.inj h₂]

private theorem touchesAt_eq {e : List Bool} {a : ℕ × ℕ} (he : bitDecode e = some a) :
    touchesAt E D r e =
      (!kept ds a || touchOk es ds row a.1 a.2 && touchOk es ds row a.2 a.1) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [touchesAt, rKept_eq hD he, rTouch_eq hE hD hr, rTouch_eq hE hD hr, Option.some.inj h₁,
    Option.some.inj h₂]

omit hr in
private theorem cliqueAt_eq {p q : List Bool} {a b : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) : cliqueAt E D p q =
      (!decide (a.2 = b.2) || (decide (a.1 = b.1) || adjAfter es ds a.1 b.1)) := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  obtain ⟨h₁', h₂'⟩ := decode_pair_fields hq
  rw [cliqueAt, rAdj_eq hE hD]
  simp only [Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₁', Option.some.inj h₂']

private theorem rRowOk_eq :
    rRowOk E D r = (labelsOk es ds row && touchesOk es ds row && cliquesOk es ds row) := by
  obtain ⟨-, -, ht⟩ := triple_fields (a := row.1) (b := row.2.1) (c := row.2.2) hr
  have e₁ : allF (fun c e => labelsAt (f₁ c) (f₂ c) (f₃ c) e) (delimit E ++ (delimit D ++ r)) E =
      labelsOk es ds row :=
    allF_decode hE fun b a hb => by
      simp only [f₁_mk, f₂_mk, f₃_mk]
      exact labelsAt_eq hE hD hr hb
  have e₂ : allF (fun c e => touchesAt (f₁ c) (f₂ c) (f₃ c) e)
      (delimit E ++ (delimit D ++ r)) E = touchesOk es ds row :=
    allF_decode hE fun b a hb => by
      simp only [f₁_mk, f₂_mk, f₃_mk]
      exact touchesAt_eq hE hD hr hb
  have e₃ : allF (fun c p => allF (fun c' q => cliqueAt (f₁ c') (f₂ c') (f₃ c') q)
        (delimit (f₁ c) ++ (delimit (f₂ c) ++ p)) (f₃ (f₃ c)))
      (delimit E ++ (delimit D ++ r)) (f₃ r) = cliquesOk es ds row :=
    allF_decode ht fun b p hb => by
      simp only [f₁_mk, f₂_mk, f₃_mk]
      exact allF_decode ht fun b' q hb' => by
        simp only [f₁_mk, f₂_mk, f₃_mk]
        exact cliqueAt_eq hE hD hb hb'
  rw [rRowOk, e₁, e₂, e₃]

end VertexRow

private theorem checks_iff {z : List Bool} {i : ChordalEdgeDeletionInstance} {c : Witness}
    (h : bitDecode z = some (i, c)) : checks z = true ↔ Accepts i c := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨cs, ds, rs⟩ := c
  obtain ⟨hx, hw⟩ := decode_pair_fields h
  obtain ⟨hN, hE, hK⟩ := triple_fields hx
  obtain ⟨hC, hD, hR⟩ := triple_fields hw
  have e₁ : gcCheck (delimit (f₁ (firstFrame z)) ++ (delimit (f₂ (firstFrame z)) ++
      f₁ (firstFrame z))) (f₁ (afterFrame z)) = ok n n es cs := by
    simp [gcCheck, bitDecode_pair, hN, hE, hC]
  have e₂ : allF (fun c e => coverAt (firstFrame c) (afterFrame c) e)
      (delimit (f₂ (afterFrame z)) ++ f₃ (afterFrame z)) (f₂ (firstFrame z)) =
      rowsCover es ds rs :=
    allF_decode hE fun b a hb => by
      obtain ⟨h₁, h₂⟩ := decode_pair_fields hb
      simp only [coverAt, firstFrame_delimit, afterFrame_delimit, rKept_eq hD hb,
        rLabeled_eq hR, Option.some.inj h₁, Option.some.inj h₂]
  have e₃ : allF (fun c r => rRowOk (firstFrame c) (afterFrame c) r)
      (delimit (f₂ (firstFrame z)) ++ f₂ (afterFrame z)) (f₃ (afterFrame z)) =
      rs.all fun r => labelsOk es ds r && touchesOk es ds r && cliquesOk es ds r :=
    allF_decode hR fun b a hb => by
      simp only [firstFrame_delimit, afterFrame_delimit]
      exact rRowOk_eq hE hD hb
  unfold checks
  rw [e₁, e₂, e₃, frameLt_decode hD, Option.some.inj hK]
  simp only [Accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, and_assoc]

/-! ### Membership -/

-- The verifier of NP membership: an instance and a certificate that decode and pass `checks`.
private def verifier (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ChordalEdgeDeletionInstance × Witness) (delimit q.1 ++ q.2)).isSome &&
    checks (delimit q.1 ++ q.2)

/-- **CHORDAL EDGE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem chordalEdgeDeletion_mem_NP :
    chordalEdgeDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hp := polyDecodable_list (polyDecodable_prod hn hn)
  have hData : PolyDecodable (ChordalEdgeDeletionInstance × Witness) := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod hp hn))
    (polyDecodable_prod hp (polyDecodable_prod hp
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hp hp)))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hjoin := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, verifier,
    polyFromRaw (hjoin.comp (combine Bool.and (hData _ Cslib.Complexity.isPolyTime_id)
      isPolyTime_checks)) fun q => ?_, fun x => ?_⟩
  · obtain ⟨u, w⟩ := q
    have he : bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, id_eq, verifier]
  cases hx : bitDecode (α := ChordalEdgeDeletionInstance) x with
  | none => simp [chordalEdgeDeletionDec, verifier, hx, bitDecode_pair]
  | some i =>
    simp only [chordalEdgeDeletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hlen⟩ := exists_witness hx hw hf
      have hd : bitDecode (α := ChordalEdgeDeletionInstance × Witness)
          (delimit x ++ bitEncode c) = some (i, c) := by
        simp [bitDecode_pair, hx, bitDecode_bitEncode]
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [verifier, hd, Option.isSome_some, Bool.true_and]
      exact (checks_iff hd).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Witness) w with
      | none => simp [verifier, bitDecode_pair, hx, hc] at hv
      | some c =>
        have hd : bitDecode (α := ChordalEdgeDeletionInstance × Witness)
            (delimit x ++ w) = some (i, c) := by
          simp [bitDecode_pair, hx, hc]
        simp only [verifier, hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checks_iff hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ChordalEdgeDeletion
