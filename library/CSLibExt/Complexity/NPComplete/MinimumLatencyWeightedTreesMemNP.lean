/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTreesDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin

/-!
# Minimum latency on weighted trees belongs to NP

Split a tour at successive first visits and erase loops in each piece. This works even
without acyclicity: edge lengths are nonnegative. The certificate gives the resulting
walk with timestamps, and a table in vertex order with a visit time for each vertex and
suffix sums of these times. It suffices to check *some* visit per vertex, since the
first can only be earlier. The walk certifies connectivity, so the edge count also
certifies the tree condition and rules out repeated edges.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (polyNatAdd frames_of_decode size_decodeNat_le
  length_encode_list_le)

section Shortening

variable {i : MinimumLatencyWeightedTreesInstance} {r v w u : Fin i.1}

private theorem cost_cons (h : (Graph i).Adj r v) (p : (Graph i).Walk v w) :
    walkLength i (.cons h p) = edgeLength i s(r, v) + walkLength i p := by
  simp [walkLength]

private theorem arrival_cons (h : (Graph i).Adj r v) (p : (Graph i).Walk v w)
    (hne : r ≠ u) (hu : u ∈ p.support) :
    walkLength i ((p.cons h).takeUntil u (List.mem_cons_of_mem _ hu)) =
      edgeLength i s(r, v) + walkLength i (p.takeUntil u hu) := by
  rw [Walk.takeUntil_cons hu hne, cost_cons]

-- Split just before the first requested vertex. All requested arrival times split exactly.
private theorem first_request (p : (Graph i).Walk r w) (S : Finset (Fin i.1))
    (hne : S.Nonempty) (h : ∀ a ∈ S, a ∈ p.support) :
    ∃ v ∈ S, ∃ q : (Graph i).Walk r v, ∃ t : (Graph i).Walk v w,
      ∀ a, ∀ ha : a ∈ S, ∃ ht : a ∈ t.support,
        walkLength i q + walkLength i (t.takeUntil a ht) =
          walkLength i (p.takeUntil a (h a ha)) := by
  induction p with
  | @nil r =>
    obtain ⟨a, ha⟩ := hne
    have he : a = r := by simpa using h a ha
    subst a
    exact ⟨r, ha, .nil, .nil, fun b hb => ⟨h b hb, Nat.zero_add _⟩⟩
  | @cons r v w e p ih =>
    by_cases hr : r ∈ S
    · exact ⟨r, hr, .nil, .cons e p, fun b hb => ⟨h b hb, Nat.zero_add _⟩⟩
    have h' : ∀ a ∈ S, a ∈ p.support := by
      intro a ha
      exact (List.mem_cons.mp (h a ha)).resolve_left (by rintro rfl; contradiction)
    obtain ⟨b, hb, q, t, ht⟩ := ih h'
    refine ⟨b, hb, .cons e q, t, fun a ha => ?_⟩
    obtain ⟨hm, he⟩ := ht a ha
    refine ⟨hm, ?_⟩
    rw [cost_cons, Nat.add_assoc, he, arrival_cons e p (by rintro rfl; contradiction) (h' a ha)]

private theorem arrival_append (p : (Graph i).Walk r v) (q : (Graph i).Walk v w)
    (hu : u ∈ q.support) :
    ∃ h : u ∈ (p.append q).support,
      walkLength i ((p.append q).takeUntil u h) ≤
        walkLength i p + walkLength i (q.takeUntil u hu) := by
  induction p with
  | nil => exact ⟨hu, (Nat.zero_add _).symm.le⟩
  | @cons r a b e p ih =>
    obtain ⟨hm, hle⟩ := ih q hu
    refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
    by_cases he : r = u
    · subst u
      simp [walkLength]
    change walkLength i (((p.append q).cons e).takeUntil u (List.mem_cons_of_mem _ hm)) ≤ _
    rw [arrival_cons e _ he hm, cost_cons, Nat.add_assoc]
    exact Nat.add_le_add_left hle _

private theorem shorten (S : Finset (Fin i.1)) (p : (Graph i).Walk r w)
    (h : ∀ a ∈ S, a ∈ p.support) (K : ℕ)
    (hb : ∀ a, ∀ ha : a ∈ S, walkLength i (p.takeUntil a (h a ha)) ≤ K) :
    ∃ v, ∃ q : (Graph i).Walk r v, q.length ≤ S.card * (i.1 - 1) ∧ walkLength i q ≤ K ∧
      ∀ a, ∀ ha : a ∈ S, ∃ hq : a ∈ q.support,
        walkLength i (q.takeUntil a hq) ≤ walkLength i (p.takeUntil a (h a ha)) := by
  induction S using Finset.strongInductionOn generalizing r K with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨r, .nil, by simp, Nat.zero_le _, by simp⟩
    obtain ⟨b, hbs, P, T, ht⟩ := first_request p S hne h
    have hP : walkLength i P ≤ K := by
      obtain ⟨_, he⟩ := ht b hbs
      exact (Nat.le_add_right _ _).trans (he.le.trans (hb b hbs))
    have hT : ∀ a ∈ S.erase b, a ∈ T.support := fun a ha =>
      (ht a (Finset.mem_of_mem_erase ha)).choose
    have hB : ∀ a, ∀ ha : a ∈ S.erase b, walkLength i (T.takeUntil a (hT a ha)) ≤
        K - walkLength i P := by
      intro a ha
      obtain ⟨_, he⟩ := ht a (Finset.mem_of_mem_erase ha)
      have := he.le.trans (hb a (Finset.mem_of_mem_erase ha))
      omega
    obtain ⟨c, Q, hq, hcost, htime⟩ := ih _ (Finset.erase_ssubset hbs) T hT _ hB
    have hshort : walkLength i P.bypass ≤ walkLength i P :=
      (P.edges_bypass_sublist_edges.map (edgeLength i)).sum_le_sum (by simp)
    refine ⟨c, P.bypass.append Q, ?_, ?_, fun a ha => ?_⟩
    · have hl := P.bypass_isPath.length_lt
      rw [Fintype.card_fin] at hl
      rw [Walk.length_append, ← Finset.card_erase_add_one hbs, Nat.add_mul, one_mul]
      omega
    · simp only [walkLength, Walk.edges_append, List.map_append, List.sum_append] at *
      omega
    · obtain ⟨hm, he⟩ := ht a ha
      have hqa : ∃ hq : a ∈ Q.support, walkLength i (Q.takeUntil a hq) ≤
          walkLength i (T.takeUntil a hm) := by
        by_cases hab : a = b
        · subst a
          exact ⟨Q.start_mem_support, by simp [walkLength]⟩
        exact htime a (Finset.mem_erase.mpr ⟨hab, ha⟩)
      obtain ⟨hq', hle⟩ := hqa
      obtain ⟨hmem, harr⟩ := arrival_append P.bypass Q hq'
      exact ⟨hmem, harr.trans ((Nat.add_le_add hshort hle).trans he.le)⟩

end Shortening

/-! ### Recovering a simple tree from a spanning walk and an edge count -/

private abbrev Row := ℕ × ℕ × ℕ
private abbrev Rows := List Row
private abbrev Inst := MinimumLatencyWeightedTreesInstance

private def key (e : Row) := s(e.1, e.2.1)

private def valid (n : ℕ) (e : Row) : Bool :=
  decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1) && decide (0 < e.2.2)

private theorem valid_iff {n : ℕ} {e : Row} : valid n e ↔
    e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ 1 ≤ e.2.2 := by
  simp [valid, and_assoc, Nat.succ_le_iff]

private theorem adj_key {i : Inst} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ∃ e ∈ i.2.1, s(u.val, v.val) = key e := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj, List.mem_map,
    Prod.mk.injEq, key, Sym2.eq_iff]
  grind

private theorem card_keys {i : Inst} (hv : ∀ e ∈ i.2.1, valid i.1 e) :
    (i.2.1.map key).toFinset.card = Nat.card (Graph i).edgeSet := by
  classical
  have he : (i.2.1.map key).toFinset = (Graph i).edgeFinset.image (Sym2.map Fin.val) := by
    ext z
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨e, hm, rfl⟩
      obtain ⟨hu, hw, hn, -⟩ := valid_iff.mp (hv e hm)
      refine ⟨s(⟨e.1, hu⟩, ⟨e.2.1, hw⟩), ?_, rfl⟩
      rw [mem_edgeSet, adj_key]
      exact ⟨fun h => hn (congrArg Fin.val h), e, hm, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      induction a using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨-, e, hm, h⟩ := adj_key.mp ((Graph i).mem_edgeSet.mp ha)
        exact ⟨e, hm, h.symm⟩
  rw [he, Finset.card_image_of_injective _ (Sym2.map.injective Fin.val_injective),
    edgeFinset_card, Nat.card_eq_fintype_card]

private theorem keys_of_wf {i : Inst} (hw : WellFormed i) :
    (∀ e ∈ i.2.1, valid i.1 e) ∧ (i.2.1.map key).Nodup ∧ i.2.1.length + 1 = i.1 := by
  have hv : ∀ e ∈ i.2.1, valid i.1 e := by
    intro e he
    obtain ⟨a, b, c, -⟩ := hw.1.2 e he
    exact valid_iff.mpr ⟨a, b, c, hw.2.1 e he⟩
  have hd : (i.2.1.map key).Nodup := by
    have h := hw.1.1.map_on (f := fun e => s(e.1, e.2)) (by
      intro x hx y hy he
      rcases Sym2.eq_iff.mp he with h | h
      · exact Prod.ext h.1 h.2
      obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hx
      exact absurd (show (e.2.1, e.1) ∈ _ from (show y = (e.2.1, e.1) from
        Prod.ext h.2.symm h.1.symm) ▸ hy) (hw.1.2 e hm).2.2.2)
    rw [List.map_map] at h
    exact h
  refine ⟨hv, hd, ?_⟩
  have hc := (isTree_iff_connected_and_card.mp hw.2.2.1).2
  rw [← card_keys hv, List.toFinset_card_of_nodup hd, List.length_map, Nat.card_fin] at hc
  exact hc

private theorem wf_of_connected {i : Inst} (hv : ∀ e ∈ i.2.1, valid i.1 e)
    (hn : i.2.1.length + 1 = i.1) (hr : i.2.2.1 < i.1) (hc : (Graph i).Connected) :
    WellFormed i ∧ (i.2.1.map key).Nodup := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, ← card_keys hv] at h
  have he : (i.2.1.map key).toFinset.card = (i.2.1.map key).length := by
    refine (List.toFinset_card_le _).antisymm ?_
    rw [List.length_map]
    omega
  have hd : (i.2.1.map key).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (i.2.1.map key : Multiset (Sym2 ℕ)))).mp he
  have ht : (Graph i).IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_fin, ← card_keys hv, he, List.length_map]
    exact ⟨hc, hn⟩
  refine ⟨⟨⟨?_, ?_⟩, fun e hm => (valid_iff.mp (hv e hm)).2.2.2, ht, hr⟩, hd⟩
  · apply List.Nodup.of_map (fun p : ℕ × ℕ => s(p.1, p.2))
    rw [List.map_map]
    exact hd
  · intro e he
    obtain ⟨a, b, ne, -⟩ := valid_iff.mp (hv e he)
    refine ⟨a, b, ne, ?_⟩
    intro hmem
    obtain ⟨f, hf, hf'⟩ := List.mem_map.mp hmem
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hf'
    have hef := (List.nodup_map_iff_inj_on (List.Nodup.of_map key hd)).mp hd e he f hf
      (Sym2.eq_iff.mpr (.inr ⟨h₂.symm, h₁.symm⟩))
    exact ne (hef ▸ h₁)

private theorem length_of_key {i : Inst} (hd : (i.2.1.map key).Nodup) {u v : Fin i.1}
    {e : Row} (he : e ∈ i.2.1) (hk : s(u.val, v.val) = key e) :
    edgeLength i s(u, v) = e.2.2 := by
  let P : Row → Bool := fun f => decide (s(u.val, v.val) = key f)
  have hex : (i.2.1.find? P).isSome := List.find?_isSome.mpr ⟨e, he, decide_eq_true hk⟩
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hex
  have hkey : s(u.val, v.val) = key f := of_decide_eq_true (List.find?_some (p := P) hf)
  have hfe := (List.nodup_map_iff_inj_on (List.Nodup.of_map key hd)).mp hd f
    (List.mem_of_find?_eq_some hf) e he (hkey.symm.trans hk)
  change ((i.2.1.find? P).map fun f => f.2.2).getD 0 = _
  rw [hf, hfe]
  rfl

/-! ### The decoded certificate -/

-- Both lists use triples: the edge list contains endpoints and lengths, the certificate
-- lists use a vertex, a time and a suffix sum (unused in the walk).
private def chain (step : Row → Row → Bool) (last : Row → Bool) : Rows → Bool
  | [] => false
  | [a] => last a
  | a :: b :: l => step a b && chain step last (b :: l)

private def usesEdge (a b e : Row) : Bool :=
  ((decide (a.1 = e.1) && decide (b.1 = e.2.1)) ||
    (decide (a.1 = e.2.1) && decide (b.1 = e.1))) && decide (a.2.1 + e.2.2 = b.2.1)

private def step (E : Rows) (a b : Row) : Bool := E.any (usesEdge a b)

private def addTime (a b : Row) : Bool :=
  decide (a.1 < b.1) && decide (a.2.1 + b.2.2 = a.2.2)

private def visited (W : Rows) (a : Row) : Bool :=
  W.any fun b => decide (a.1 = b.1) && decide (a.2.1 = b.2.1)

private def check (i : Inst) (W D : Rows) : Bool :=
  i.2.1.all (valid i.1) && decide (i.2.1.length + 1 = i.1) &&
    decide (i.2.2.1 < i.1) && decide (D.length = i.1) &&
    decide ((W.headD (0, 0, 0)).1 = i.2.2.1) && decide ((W.headD (0, 0, 0)).2.1 = 0) &&
    chain (step i.2.1) (fun _ => true) W && D.all (visited W) &&
    !decide (i.2.2.2 < (D.headD (0, 0, 0)).2.2) &&
    chain addTime (fun a => decide (a.2.1 = a.2.2)) D

private theorem step_iff {E : Rows} {a b : Row} : step E a b ↔
    ∃ e ∈ E, s(a.1, b.1) = key e ∧ a.2.1 + e.2.2 = b.2.1 := by
  simp [step, usesEdge, key]

-- First obtain the walk and its support. Only its timing needs uniqueness of edge keys,
-- which follows later from connectivity.
private theorem walk_sound {i : Inst} (hv : ∀ e ∈ i.2.1, valid i.1 e) (a : Row) (l : Rows)
    (ha : a.1 < i.1) (h : chain (step i.2.1) (fun _ => true) (a :: l)) :
    ∃ v, ∃ p : (Graph i).Walk ⟨a.1, ha⟩ v, ∀ b ∈ a :: l, ∃ u : Fin i.1, u.val = b.1 ∧
      ∃ hu : u ∈ p.support, (i.2.1.map key).Nodup →
        a.2.1 + walkLength i (p.takeUntil u hu) ≤ b.2.1 := by
  induction l generalizing a with
  | nil =>
    refine ⟨_, .nil, fun b hb => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨⟨b.1, ha⟩, rfl, List.mem_cons_self, fun _ => by simp [walkLength]⟩
  | cons b l ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, he, hk, heq⟩ := step_iff.mp hs
    obtain ⟨h₁, h₂, hn, -⟩ := valid_iff.mp (hv e he)
    have hb : b.1 < i.1 := by rcases Sym2.eq_iff.mp hk with g | g <;> omega
    have hab : (Graph i).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      refine adj_key.mpr ⟨?_, e, he, hk⟩
      intro he'
      have : a.1 = b.1 := congrArg Fin.val he'
      rcases Sym2.eq_iff.mp hk with g | g <;> omega
    obtain ⟨v, p, hp⟩ := ih b hb ht
    refine ⟨v, .cons hab p, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨⟨c.1, ha⟩, rfl, List.mem_cons_self, fun _ => by simp [walkLength]⟩
    obtain ⟨u, hu, hm, hh⟩ := hp c hc
    refine ⟨u, hu, List.mem_cons_of_mem _ hm, fun hd => ?_⟩
    have hb' := hh hd
    by_cases hu' : (⟨a.1, ha⟩ : Fin i.1) = u
    · subst u
      simp [walkLength]
      omega
    rw [arrival_cons hab p hu' hm, length_of_key hd he hk, ← Nat.add_assoc, heq]
    exact hb'

private theorem ledger_sound {a : Row} {l : Rows}
    (h : chain addTime (fun e => decide (e.2.1 = e.2.2)) (a :: l)) :
    ((a :: l).map Prod.fst).Pairwise (· < ·) ∧ ((a :: l).map fun e => e.2.1).sum = a.2.2 := by
  induction l generalizing a with
  | nil => simpa [chain] using h
  | cons b l ih =>
    simp only [chain, addTime, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hs⟩ := ih h.2
    refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1.1
      exact lt_trans h.1.1 ((List.pairwise_cons.mp hp).1 _ hc)
    · rw [List.map_cons, List.sum_cons, hs, h.1.2]

private theorem check_sound {i : Inst} {W D : Rows} (h : check i W D) :
    WellFormed i ∧ MinimumLatencyWeightedTreesFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hn⟩, hr⟩, hlen⟩, hroot⟩, hz⟩, hw⟩, hver⟩, hK⟩, hd⟩ := h
  cases W with
  | nil => simp [chain] at hw
  | cons a l =>
    cases D with
    | nil => simp [chain] at hd
    | cons d ds =>
      simp only [List.headD_cons] at hroot hz hK
      obtain ⟨v, p, hp⟩ := walk_sound hv a l (hroot ▸ hr) hw
      obtain ⟨hs, hsum⟩ := ledger_sound hd
      have hh : ∀ b ∈ d :: ds, ∃ u : Fin i.1, u.val = b.1 ∧ ∃ hu : u ∈ p.support,
          (i.2.1.map key).Nodup → walkLength i (p.takeUntil u hu) ≤ b.2.1 := by
        intro b hb
        obtain ⟨c, hc, he, ht⟩ := (show ∃ c ∈ a :: l, b.1 = c.1 ∧ b.2.1 = c.2.1 by
          simpa [visited] using hver b hb)
        obtain ⟨u, hu, hm, ht'⟩ := hp c hc
        exact ⟨u, hu.trans he.symm, hm, fun hnd => by simpa [hz, ht] using ht' hnd⟩
      have hperm : ((d :: ds).map Prod.fst).Perm (List.range i.1) := by
        apply (List.subperm_of_subset (hs.imp ne_of_lt) ?_).perm_of_length_le
        · simp only [List.length_map, List.length_range, hlen, le_refl]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        obtain ⟨u, hu, -⟩ := hh b hb
        exact List.mem_range.mpr (hu ▸ u.isLt)
      have hall : ∀ u, u ∈ p.support := by
        intro u
        obtain ⟨b, hb, he⟩ := List.mem_map.mp (hperm.mem_iff.mpr (List.mem_range.mpr u.isLt))
        obtain ⟨w, hw, hm, -⟩ := hh b hb
        exact Fin.ext (hw.trans he) ▸ hm
      have hc : (Graph i).Connected := (connected_iff_exists_forall_reachable _).mpr
        ⟨_, fun u => (p.takeUntil u (hall u)).reachable⟩
      obtain ⟨hwf, hnd⟩ := wf_of_connected hv hn hr hc
      refine ⟨hwf, _, hroot, v, p, hall, ?_⟩
      let f (k : ℕ) := if hk : k < i.1 then walkLength i (p.takeUntil ⟨k, hk⟩ (hall _)) else 0
      change ∑ u : Fin i.1, walkLength i (p.takeUntil u (hall u)) ≤ _
      have hle : ∀ b ∈ d :: ds, f b.1 ≤ b.2.1 := by
        intro b hb
        obtain ⟨u, hu, hm, ht⟩ := hh b hb
        simpa [f, ← hu, u.isLt] using ht hnd
      have ht : ((d :: ds).map fun b => f b.1).sum ≤ ((d :: ds).map fun b => b.2.1).sum :=
        Multiset.sum_map_le_sum_map (s := (d :: ds : Multiset Row))
          (fun b => f b.1) (fun b => b.2.1) hle
      have he := (hperm.map f).sum_eq
      rw [List.map_map, Function.comp_def] at he
      rw [he, ← List.sum_toFinset f List.nodup_range, List.toFinset_range,
        ← Fin.sum_univ_eq_sum_range] at ht
      simpa [f] using ht.trans (hsum.le.trans hK)

/-! ### A short certificate for every feasible instance -/

private def Bounded (n K : ℕ) (L : Rows) : Prop :=
  ∀ a ∈ L, a.1 < n ∧ a.2.1 ≤ K ∧ a.2.2 ≤ K

private theorem walk_complete {i : Inst} (hd : (i.2.1.map key).Nodup) {r v : Fin i.1}
    (p : (Graph i).Walk r v) (t K : ℕ) (h : t + walkLength i p ≤ K) :
    ∃ l : Rows, let W := (r.val, t, 0) :: l
               l.length = p.length ∧ Bounded i.1 K W ∧ chain (step i.2.1) (fun _ => true) W ∧
               ∀ u, ∀ hu : u ∈ p.support, (u.val, t + walkLength i (p.takeUntil u hu), 0) ∈ W := by
  induction p generalizing t with
  | @nil r =>
    refine ⟨[], rfl, ?_, rfl, ?_⟩
    · simpa [Bounded, r.isLt, walkLength] using h
    · intro u hu
      have : u = r := by simpa using hu
      subst u
      simp [walkLength]
  | @cons r u v e p ih =>
    rw [cost_cons, ← Nat.add_assoc] at h
    obtain ⟨l, hl, hb, hchain, hmem⟩ := ih (t + edgeLength i s(r, u)) h
    refine ⟨(u.val, t + edgeLength i s(r, u), 0) :: l, by simp [hl], ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨r.isLt, by dsimp; omega, Nat.zero_le _⟩
      exact hb a ha
    · rw [chain, Bool.and_eq_true]
      refine ⟨step_iff.mpr ?_, hchain⟩
      obtain ⟨_, f, hf, hk⟩ := adj_key.mp e
      exact ⟨f, hf, hk, by simp only [length_of_key hd hf hk]⟩
    · intro a ha
      by_cases he : r = a
      · subst a
        simp [walkLength]
      have hm := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [arrival_cons e p he hm, ← Nat.add_assoc]
      exact List.mem_cons_of_mem _ (hmem a hm)

private def ledger (f : ℕ → ℕ) : List ℕ → Rows
  | [] => []
  | a :: l => (a, f a, f a + (l.map f).sum) :: ledger f l

private theorem ledger_spec (f : ℕ → ℕ) (l : List ℕ) :
    (ledger f l).length = l.length ∧ ((ledger f l).headD (0, 0, 0)).2.2 = (l.map f).sum ∧
    ∀ a ∈ ledger f l, a.1 ∈ l ∧ a.2.1 = f a.1 ∧ a.2.1 ≤ a.2.2 ∧ a.2.2 ≤ (l.map f).sum := by
  induction l with
  | nil => simp [ledger]
  | cons x l ih =>
    refine ⟨by simp [ledger, ih.1], by simp [ledger], ?_⟩
    intro a ha
    rw [ledger] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    obtain ⟨hm, he, hl, hu⟩ := ih.2.2 a ha
    exact ⟨List.mem_cons_of_mem _ hm, he, hl, hu.trans (by simp)⟩

private theorem ledger_chain (f : ℕ → ℕ) {l : List ℕ} (hne : l ≠ [])
    (hs : l.Pairwise (· < ·)) : chain addTime (fun a => decide (a.2.1 = a.2.2)) (ledger f l) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp [ledger, chain]
    | cons b l =>
      have h := ih (by simp) (List.pairwise_cons.mp hs).2
      have hab := (List.pairwise_cons.mp hs).1 _ List.mem_cons_self
      simpa [ledger, chain, addTime, hab] using h

private theorem check_complete {i : Inst} (hw : WellFormed i)
    (hf : MinimumLatencyWeightedTreesFeasible i) :
    ∃ W D : Rows, check i W D ∧ W.length ≤ i.1 * i.1 + 1 ∧ D.length = i.1 ∧
      Bounded i.1 i.2.2.2 W ∧ Bounded i.1 i.2.2.2 D := by
  obtain ⟨hv, hd, hn⟩ := keys_of_wf hw
  obtain ⟨r, hr, v, p, hp, hcost⟩ := hf
  have hb (u : Fin i.1) : walkLength i (p.takeUntil u (hp u)) ≤ i.2.2.2 :=
    (Finset.single_le_sum (f := fun u => walkLength i (p.takeUntil u (hp u)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans hcost
  obtain ⟨w, q, hlen, hq, hh⟩ := shorten Finset.univ p (fun u _ => hp u) _ (fun u _ => hb u)
  have hmem (u : Fin i.1) := (hh u (Finset.mem_univ _)).choose
  let f (k : ℕ) := if h : k < i.1 then walkLength i (q.takeUntil ⟨k, h⟩ (hmem _)) else 0
  have hsum : ((List.range i.1).map f).sum ≤ i.2.2.2 := by
    rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_le_sum ?_).trans hcost
    intro u _
    simpa [f] using (hh u (Finset.mem_univ _)).choose_spec
  obtain ⟨l, hl, hbw, hc, ht⟩ := walk_complete hd q 0 i.2.2.2 (by simpa)
  let W := (r.val, 0, 0) :: l
  let D := ledger f (List.range i.1)
  obtain ⟨hld, hhd, hrow⟩ := ledger_spec f (List.range i.1)
  have hlD : D.length = i.1 := hld.trans List.length_range
  have hvisit : D.all (visited W) := by
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨hm, he, -⟩ := hrow a ha
    have hlt := List.mem_range.mp hm
    let u : Fin i.1 := ⟨a.1, hlt⟩
    refine List.any_eq_true.mpr ⟨_, ht u (hmem u), ?_⟩
    simp [he, f, u, hlt]
  have hne : List.range i.1 ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  refine ⟨W, D, ?_, ?_, hlD, hbw, ?_⟩
  · have hs : ¬ i.2.2.2 < (D.headD (0, 0, 0)).2.2 := not_lt.mpr (hhd.le.trans hsum)
    simp only [check, List.all_eq_true.mpr hv, hn, hw.2.2.2, hlD, decide_true, hvisit, hs,
      decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [W, hr], hc⟩,
      ledger_chain f hne List.pairwise_lt_range⟩
  · simp only [W, List.length_cons, hl, Finset.card_univ, Fintype.card_fin] at *
    exact Nat.add_le_add_right (hlen.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) _
  · intro a ha
    obtain ⟨hm, _, ht, hu⟩ := hrow a ha
    exact ⟨List.mem_range.mp hm, ht.trans (hu.trans hsum), hu.trans hsum⟩

/-! ### Reading the checks on the actual encoding -/

private abbrev Bits := List Bool

private def row (x : Bits) : Row :=
  (decodeNat (firstFrame x), decodeNat (firstFrame (afterFrame x)),
    decodeNat (afterFrame (afterFrame x)))

private def moveRaw (c e : Bits) : Bool :=
  usesEdge (row (firstFrame c)) (row (afterFrame c)) (row e)

private def stepRaw (E a b : Bits) : Bool := anyF moveRaw (delimit a ++ b) E

private def matchesRaw (a b : Bits) : Bool :=
  decide ((row a).1 = (row b).1) && decide ((row a).2.1 = (row b).2.1)

private def visitRaw (W a : Bits) : Bool := anyF matchesRaw a W

-- Shift the list by one frame. An empty payload cannot represent a triple; it marks
-- the end of the shifted copy, so the last record gets its own check.
private def chainRaw (link : Bits → Bits → Bits → Bool) (last : Row → Bool) (c L : Bits) : Bool :=
  all2 (fun k a b => if b.isEmpty then last (row a) else link k a b) c L
    (afterFrame L ++ delimit [])

private def raw (N E R K W D : Bits) : Bool :=
  allF (fun n e => valid (decodeNat n) (row e)) N E && frameCountEq N (delimit [] ++ E) &&
    decide (decodeNat R < decodeNat N) && frameCountEq N D &&
    decide ((row (firstFrame W)).1 = decodeNat R) && decide ((row (firstFrame W)).2.1 = 0) &&
    chainRaw stepRaw (fun _ => true) E W && allF visitRaw W D &&
    !decide (decodeNat K < (row (firstFrame D)).2.2) &&
    chainRaw (fun _ a b => addTime (row a) (row b)) (fun a => decide (a.2.1 = a.2.2)) [] D

private def rawCheck (x w : Bits) : Bool :=
  raw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (afterFrame w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Rows × Rows) q.2).isSome &&
    rawCheck q.1 q.2

private theorem row_eq {x : Bits} {a : Row} (h : bitDecode x = some a) : row x = a := by
  obtain ⟨u, v, l⟩ := a
  obtain ⟨hu, ht⟩ := decode_pair_fields h
  obtain ⟨hv, hl⟩ := decode_pair_fields ht
  exact Prod.ext (Option.some.inj hu) (Prod.ext (Option.some.inj hv) (Option.some.inj hl))

private theorem row_head {L : Bits} {l : Rows} (h : bitDecode L = some l) :
    row (firstFrame L) = l.headD (0, 0, 0) := by
  obtain ⟨bs, rfl, hh⟩ := frames_of_decode h
  cases hh with
  | nil => rfl
  | cons ha _ => simpa using row_eq ha

private theorem chainRaw_eq {L : Bits} {l : Rows} (h : bitDecode L = some l)
    {link : Bits → Bits → Bits → Bool} {test : Row → Row → Bool} {c : Bits} (last : Row → Bool)
    (hl : ∀ a b, link c a b = test (row a) (row b)) :
    chainRaw link last c L = chain test last l := by
  let P := fun (k a b : Bits) => if b.isEmpty then last (row a) else link k a b
  have go : ∀ {b : Bits} {bs : List Bits} {e : Row} {es : Rows}, bitDecode b = some e →
      List.Forall₂ (fun q r => bitDecode (α := Row) q = some r) bs es →
      ((b :: bs).zip (bs ++ [[]])).all (fun p => P c p.1 p.2) = chain test last (e :: es) := by
    intro b bs e es hb hbs
    induction hbs generalizing b e with
    | nil => simp [P, chain, row_eq hb]
    | @cons a f as fs ha _ ih =>
      have hn : a ≠ [] := by rintro rfl; cases ha
      rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih ha, chain]
      simp [P, hn, hl, row_eq hb, row_eq ha]
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | nil => simpa [chainRaw, P, chain] using all2_frames P c [] [[]]
  | @cons b e bs es hb hrest =>
    have hshift : afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten := by simp
    unfold chainRaw
    rw [hshift, all2_frames]
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      decide_true, Bool.true_and] using go hb hrest

private theorem rawCheck_eq {x w : Bits} {i : Inst} {W D : Rows}
    (hx : bitDecode x = some i) (hw : bitDecode w = some (W, D)) : rawCheck x w = check i W D := by
  obtain ⟨n, E, r, K⟩ := i
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hr, hK⟩ := decode_pair_fields hk
  obtain ⟨hW, hD⟩ := decode_pair_fields hw
  have hvalid := allF_decode (P := fun n e => valid (decodeNat n) (row e)) (Q := valid n)
    (c := firstFrame x) he (by intro b a h; rw [row_eq h, Option.some.inj hn])
  have hcount : frameCountEq (firstFrame x) (delimit [] ++ firstFrame (afterFrame x)) =
      decide (E.length + 1 = n) := by
    obtain ⟨bs, hb, hf⟩ := frames_of_decode he
    rw [hb, show delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten by rfl]
    simp only [frameCountEq, undelimitBlocks_flatten_delimit, List.length_cons,
      hf.length_eq, Option.some.inj hn]
  have hstep := chainRaw_eq (link := stepRaw) (test := step E) (c := firstFrame (afterFrame x))
    hW (fun _ => true) (by
      intro a b
      exact anyF_decode (P := moveRaw) (c := delimit a ++ b) he
        (fun y e hy => by simp [moveRaw, row_eq hy]))
  have hvisit := allF_decode (P := visitRaw) (Q := visited W) (c := firstFrame w) hD (by
    intro a e ha
    apply anyF_decode (P := matchesRaw) (c := a) hW
    intro b f hb
    simp [matchesRaw, row_eq ha, row_eq hb])
  have hledger := chainRaw_eq (link := fun _ a b => addTime (row a) (row b)) (test := addTime)
    (c := []) hD (fun a => decide (a.2.1 = a.2.2)) (fun _ _ => rfl)
  simp only [rawCheck, raw, check, hvalid, hcount, Option.some.inj hn, Option.some.inj hr,
    Option.some.inj hK, frameCountEq_decode hD, row_head hW, row_head hD, hstep, hvisit, hledger]

/-! ### Polynomial time via nested loops over frames and binary addition checks -/

open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyMove : IsPolyTime fun s => moveRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := F.comp F
  have b := F.comp A
  exact combine Bool.and
    (combine Bool.or
      (combine Bool.and (polyNatEq (a.comp F) (A.comp F))
        (polyNatEq (b.comp F) ((A.comp A).comp F)))
      (combine Bool.and (polyNatEq (a.comp F) ((A.comp A).comp F))
        (polyNatEq (b.comp F) (A.comp F))))
    (polyNatAdd ((a.comp A).comp F) ((A.comp A).comp A) ((b.comp A).comp F))

private theorem polyWalk {E W : Bits → Bits} (hE : IsPolyTime E) (hW : IsPolyTime W) :
    IsPolyTime fun s => chainRaw stepRaw (fun _ => true) (E s) (W s) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  have h : IsPolyTime fun _ : Bits => true := polyNatEq (polyConst []) (polyConst [])
  exact polyAll2 (polyIteB (b.comp polyIsEmpty) h
    (polyAnyF polyMove (polyPack a b) polyFirstFrame)) hE hW
    (polyAppend (hW.comp polyAfterFrame) (polyConst (delimit [])))

private theorem polyLedger {D : Bits → Bits} (hD : IsPolyTime D) :
    IsPolyTime fun s => chainRaw (fun _ a b => addTime (row a) (row b))
      (fun a => decide (a.2.1 = a.2.2)) [] (D s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := A.comp F
  have b := A.comp A
  have t := (a.comp A).comp F
  have m := (a.comp A).comp A
  exact polyAll2 (polyIteB (b.comp polyIsEmpty) (polyNatEq t m)
    (combine Bool.and (polyNatLt (a.comp F) (b.comp F)) (polyNatAdd t ((b.comp A).comp A) m)))
    (polyConst []) hD (polyAppend (hD.comp A) (polyConst (delimit [])))

private theorem polyRaw {N E R K W D : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hr : IsPolyTime R) (hk : IsPolyTime K) (hw : IsPolyTime W) (hd : IsPolyTime D) :
    IsPolyTime fun s => raw (N s) (E s) (R s) (K s) (W s) (D s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := A.comp F
  have b := (A.comp A).comp F
  have z := polyConst []
  have hv : IsPolyTime fun s => valid (decodeNat (firstFrame s)) (row (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt a F) (polyNatLt b F))
      (polyNotB (polyNatEq a b))) (polyNatLt z ((A.comp A).comp A))
  have hm : IsPolyTime fun s => matchesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (F.comp F) a) (polyNatEq ((F.comp A).comp F) b)
  have hvisit : IsPolyTime fun s => visitRaw (firstFrame s) (afterFrame s) := polyAnyF hm A F
  have hvalid := polyAllF (P := fun n e => valid (decodeNat n) (row e)) hv hn he
  have hgraph := combine Bool.and (combine Bool.and hvalid
    (polyFrameCountEq hn (polyAppend (polyConst (delimit [])) he))) (polyNatLt hr hn)
  have hstart := combine Bool.and (combine Bool.and
    (combine Bool.and hgraph (polyFrameCountEq hn hd)) (polyNatEq ((hw.comp F).comp F) hr))
    (polyNatEq (((hw.comp F).comp A).comp F) z)
  have hpath := combine Bool.and (combine Bool.and hstart (polyWalk he hw)) (polyAllF hvisit hw hd)
  exact combine Bool.and (combine Bool.and hpath
    (polyNotB (polyNatLt hk (((hd.comp F).comp A).comp A)))) (polyLedger hd)

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have X := F.comp hu
  have W := A.comp hu
  have hnn := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hrows : PolyDecodable Rows := polyDecodable_list (polyDecodable_prod polyDecodable_nat hnn)
  have hi : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod hrows hnn)
  have hc : PolyDecodable (Rows × Rows) := polyDecodable_prod hrows hrows
  have h := combine Bool.and (combine Bool.and (hi _ X) (hc _ W))
    (polyRaw (X.comp F) ((X.comp A).comp F) (((X.comp A).comp A).comp F)
      (((X.comp A).comp A).comp A) (W.comp F) (W.comp A))
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, rawCheck]

/-! ### Certificate size and membership -/

private theorem certificate_size {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) {W D : Rows} (hl : W.length ≤ i.1 * i.1 + 1) (hd : D.length = i.1)
    (hb : Bounded i.1 i.2.2.2 W) (hc : Bounded i.1 i.2.2.2 D) :
    (bitEncode (W, D)).length ≤ 100 * (x.length + 1) ^ 3 := by
  have hcount := (keys_of_wf hw).2.2
  obtain ⟨n, E, r, K⟩ := i
  dsimp only at hcount hl hd hb hc
  have hn : n ≤ x.length + 1 := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
    omega
  have hk : K.size ≤ x.length + 1 := by
    have h := (decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).2).2
    rw [← Option.some.inj h]
    exact (size_decodeNat_le _).trans (Nat.add_le_add_right ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _))) _)
  have bound (L : Rows) (h : Bounded n K L) :
      (bitEncode L).length ≤ L.length * (2 * (5 * (x.length + 1) + 2) + 1) := by
    apply length_encode_list_le
    rintro ⟨u, t, s⟩ hm
    obtain ⟨hu, ht, hs⟩ := h _ hm
    have h₁ := Nat.size_le.mpr (hu.trans (hn.trans_lt Nat.lt_two_pow_self))
    have h₂ := (Nat.size_le_size ht).trans hk
    have h₃ := (Nat.size_le_size hs).trans hk
    change (delimit (bitEncode u) ++ (delimit (bitEncode t) ++ bitEncode s)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at h₁ h₂ h₃
    omega
  have hW := (bound W hb).trans (Nat.mul_le_mul_right _ (hl.trans
    (Nat.add_le_add_right (Nat.mul_le_mul hn hn) _)))
  have hD := (bound D hc).trans (Nat.mul_le_mul_right _ (hd.le.trans hn))
  change (delimit (bitEncode W) ++ bitEncode D).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **MINIMUM LATENCY ON WEIGHTED TREES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumLatencyWeightedTrees_mem_NP :
    minimumLatencyWeightedTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [minimumLatencyWeightedTreesDec, hx, verify]
  | some i =>
    simp only [minimumLatencyWeightedTreesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨W, D, h, hl, hd, hb, hc⟩ := check_complete hw hf
      refine ⟨bitEncode (W, D), ?_, ?_⟩
      · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
          certificate_size hx hw hl hd hb hc
      · simp [verify, hx, rawCheck_eq hx (bitDecode_bitEncode (W, D)), h]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hd⟩, h⟩ := hv
      obtain ⟨⟨W, D⟩, hw⟩ := Option.isSome_iff_exists.mp hd
      rw [rawCheck_eq hx hw] at h
      exact check_sound h

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees
