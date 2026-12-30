/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.List.Perm.Subperm

/-!
# Steiner tree belongs to NP

The certificate lists selected edges with suffix sums, and vertices with ranks. Every terminal
has a rank and every ranked vertex other than the first terminal has a neighbour of lower rank
along a selected edge. Distances in the component of the first terminal supply such ranks; only
terminals and edge endpoints need records, even when the vertex count is large in binary.

To test distinctness on noncanonical input, the certificate also lists the indices of the edges
and the terminals. The verifier checks these lists and compares values at distinct positions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumLeafSpanningTree (mem_of_pairwise length_encode_list_le)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)

private abbrev Bits := List Bool
public abbrev Edge := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × Edge
private abbrev Ranks := List (ℕ × ℕ)
private abbrev Index := ℕ × List ℕ
private abbrev Cert := Index × Index × List Entry × Ranks

/-! ### Local conditions on the selected edges and ranks -/

@[expose] public def joins (u v : ℕ) (e : Edge) : Prop :=
  (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)

private def valid (n : ℕ) (e : Edge) : Prop :=
  e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2

private theorem wellFormed_iff (i : SteinerTreeInstance) : WellFormed i ↔
    (∀ e ∈ i.2.1, valid i.1 e) ∧ i.2.1.Pairwise (fun e f => ¬joins e.1 e.2.1 f) ∧
      i.2.2.1.Nodup ∧ ∀ t ∈ i.2.2.1, t < i.1 := by
  have hs : Std.Symm (fun e f : Edge => ¬joins e.1 e.2.1 f) :=
    ⟨by intro a b; simp only [joins]; tauto⟩
  constructor
  · rintro ⟨hnd, hv, hu, ht⟩
    refine ⟨hv, List.Pairwise.imp_of_mem (R := (· ≠ ·)) ?_ hnd, ht⟩
    intro e f he hf hne h
    exact hne (hu f hf e he h).symm
  · rintro ⟨hv, hp, ht⟩
    refine ⟨hp.imp ?_, hv, ?_, ht⟩
    · rintro a b h rfl
      exact h (.inl ⟨rfl, rfl⟩)
    · intro e he f hf h
      by_contra hne
      exact hp.forall hf he (Ne.symm hne) h

private def link (a b : Entry) : Prop := a.2.2.2 + b.1 = a.1

private def cost (T : List Edge) : ℕ := (T.map fun e => e.2.2).sum

private def tag : List Edge → List Entry
  | [] => []
  | e :: T => (cost (e :: T), e) :: tag T

private theorem tag_spec (T : List Edge) :
    (tag T).map Prod.snd = T ∧ ((tag T).headD (0, 0, 0, 0)).1 = cost T ∧
    (tag T ++ [(0, 0, 0, 0)]).IsChain link ∧ ∀ a ∈ tag T, a.1 ≤ cost T := by
  induction T with
  | nil => simp [tag, cost]
  | cons e T ih =>
    have hc : cost (e :: T) = e.2.2 + cost T := by simp [cost]
    have hlink : ∀ a ∈ tag T, a.1 ≤ cost (e :: T) := fun a ha =>
      (ih.2.2.2 a ha).trans (by omega)
    refine ⟨by simp [tag, ih.1], rfl, ?_, by rw [tag, List.forall_mem_cons]; exact ⟨le_rfl, hlink⟩⟩
    have hh := ih.2.1
    have hi := ih.2.2.1
    rw [tag, List.cons_append]
    cases ht : tag T with
    | nil => simp [ht] at hh; simp [link, hc, ← hh]
    | cons a l =>
      rw [ht, List.headD_cons] at hh
      rw [ht] at hi
      exact List.isChain_cons_cons.mpr ⟨by simp [link, hh, hc], hi⟩

private theorem cost_of_chain (C : List Entry) (h : (C ++ [(0, 0, 0, 0)]).IsChain link) :
    cost (C.map Prod.snd) = (C.headD (0, 0, 0, 0)).1 := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    have he : cost ((a :: C).map Prod.snd) = a.2.2.2 + cost (C.map Prod.snd) := by simp [cost]
    rw [he, List.headD_cons]
    cases C with
    | nil => exact (List.isChain_cons_cons.mp h).1
    | cons b C =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.mp h
      rw [ih ht, List.headD_cons]
      exact hab

private def ranked (R : List ℕ) (T : List Edge) (D : Ranks) : Prop :=
  (∀ t ∈ R, ∃ d ∈ D, d.1 = t) ∧
    ∀ d ∈ D, d.1 = R.headD 0 ∨ ∃ p ∈ D, p.2 < d.2 ∧ ∃ e ∈ T, joins d.1 p.1 e

public theorem adj_iff {i : SteinerTreeInstance} {T : List Edge} {u v : Fin i.1} :
    (Graph i T).Adj u v ↔ u ≠ v ∧ ∃ e ∈ T, joins u v e := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, joins]
  grind

private theorem ranked_sound {i : SteinerTreeInstance} {T : List Edge} {D : Ranks}
    (hv : ∀ e ∈ T, valid i.1 e) (hr : ranked i.2.2.1 T D)
    (hR : ∀ t ∈ i.2.2.1, t < i.1) (a : ℕ) (ha : a ∈ i.2.2.1) (ha' : a < i.1)
    (b : ℕ) (hb : b ∈ i.2.2.1) (hb' : b < i.1) :
    (Graph i T).Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  have hroot : i.2.2.1.headD 0 < i.1 := by
    apply hR
    cases he : i.2.2.1 with
    | nil => simp [he] at ha
    | cons => simp
  let r : Fin i.1 := ⟨_, hroot⟩
  have reach : ∀ d ∈ D, ∀ hd : d.1 < i.1, (Graph i T).Reachable ⟨d.1, hd⟩ r := by
    intro d
    induction d using WellFounded.induction (measure (Prod.snd : ℕ × ℕ → ℕ)).wf with
    | h d ih =>
      intro hd hd'
      rcases hr.2 d hd with h | ⟨p, hp, hlt, e, he, hj⟩
      · rw [show (⟨d.1, hd'⟩ : Fin i.1) = r from Fin.ext h]
      obtain ⟨hu, hv', hne, -⟩ := hv e he
      have hp' : p.1 < i.1 := by rcases hj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
      have hadj : (Graph i T).Adj ⟨d.1, hd'⟩ ⟨p.1, hp'⟩ := by
        refine adj_iff.mpr ⟨?_, e, he, hj⟩
        simp only [ne_eq, Fin.mk.injEq]
        rcases hj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      exact hadj.reachable.trans (ih p hlt hp hp')
  obtain ⟨d, hd, rfl⟩ := hr.1 a ha
  obtain ⟨p, hp, rfl⟩ := hr.1 b hb
  exact (reach d hd ha').trans (reach p hp hb').symm

private theorem ranked_complete {i : SteinerTreeInstance} {T : List Edge}
    (hR : ∀ t ∈ i.2.2.1, t < i.1)
    (hr : ∀ a ∈ i.2.2.1, ∀ ha : a < i.1, ∀ b ∈ i.2.2.1, ∀ hb : b < i.1,
      (Graph i T).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ D : Ranks, ranked i.2.2.1 T D ∧ D.length ≤ i.2.2.1.length + 2 * T.length ∧
      ∀ d ∈ D, d.1 < i.1 ∧ d.2 < i.1 := by
  classical
  by_cases hem : i.2.2.1 = []
  · exact ⟨[], by simp [ranked, hem]⟩
  have hm : i.2.2.1.headD 0 ∈ i.2.2.1 := by
    cases he : i.2.2.1 with
    | nil => contradiction
    | cons => simp
  let r : Fin i.1 := ⟨_, hR _ hm⟩
  let G := Graph i T
  let V := i.2.2.1 ++ T.map Prod.fst ++ T.map (fun e => e.2.1)
  let record (a : ℕ) : Option (ℕ × ℕ) :=
    if ha : a < i.1 then
      if G.Reachable ⟨a, ha⟩ r then some (a, G.dist ⟨a, ha⟩ r) else none
    else none
  let D := V.filterMap record
  have mem (v : Fin i.1) (hv : v.val ∈ V) (h : G.Reachable v r) :
      (v.val, G.dist v r) ∈ D :=
    List.mem_filterMap.mpr ⟨v.val, hv, by simp [record, v.isLt, h]⟩
  have spec : ∀ d ∈ D, ∃ v : Fin i.1, G.Reachable v r ∧ d = (v.val, G.dist v r) := by
    intro d hd
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp hd
    unfold record at ha
    split_ifs at ha with hl h
    exact ⟨⟨a, hl⟩, h, (Option.some.inj ha).symm⟩
  refine ⟨D, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    exact ⟨_, mem ⟨t, hR t ht⟩ (by simp [V, ht]) (hr t ht _ _ hm _), rfl⟩
  · intro d hd
    obtain ⟨v, h, rfl⟩ := spec d hd
    obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
    cases w with
    | nil => exact .inl rfl
    | @cons _ u _ hadj w =>
      obtain ⟨_, e, he, hj⟩ := adj_iff.mp hadj
      have hu : u.val ∈ V := by
        rcases hj with ⟨_, h⟩ | ⟨h, _⟩
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
      refine .inr ⟨_, mem u hu w.reachable, ?_, e, he, hj⟩
      exact (SimpleGraph.dist_le w).trans_lt (by simpa using hw.le)
  · apply (List.length_filterMap_le record V).trans
    simp only [V, List.length_append, List.length_map]
    omega
  · intro d hd
    obtain ⟨v, h, rfl⟩ := spec d hd
    obtain ⟨p, hp, hl⟩ := h.exists_path_of_dist
    exact ⟨v.isLt, by simpa [hl] using hp.length_lt⟩

/-! ### Reading predicate checks on frames -/

private theorem all_iff {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → a ∈ as → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ as, Q a := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  simp only [allF, hb]
  clear hx hb
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => simp
  | cons ha ht ih =>
    rw [List.all_cons, Bool.and_eq_true, List.forall_mem_cons, h _ _ ha (by simp)]
    exact and_congr_right' (ih fun b a hba ha => h b a hba (List.mem_cons_of_mem _ ha))

private theorem any_iff {α : Type} [BitstringEncoding α] {x c : Bits} {as : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode x = some as)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ as, Q a := by
  classical
  rw [anyF_decode hx (Q := fun a => decide (Q a)) (fun b a ha =>
    Bool.eq_iff_iff.mpr ((h b a ha).trans decide_eq_true_iff.symm))]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem first_value {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (hx : bitDecode x = some as) (f : Bits → ℕ) (g : α → ℕ) (z : α) (hz : f [] = g z)
    (h : ∀ b a, bitDecode b = some a → f b = g a) : f (firstFrame x) = g (as.headD z) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  rw [blocks_decode_sound hb]
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => exact hz
  | cons ha _ => simpa using h _ _ ha

-- Read consecutive pairs, supplying the final right-hand entry separately.
private def chainRaw (P : Bits → Bits → Bool) (x z : Bits) : Bool :=
  x.isEmpty || all2 (fun _ => P) [] x (afterFrame x ++ delimit z)

private theorem chain_iff {α : Type} [BitstringEncoding α] {x z : Bits} {as : List α} {a : α}
    {P : Bits → Bits → Bool} {Q : α → α → Prop} (hx : bitDecode x = some as)
    (hz : bitDecode z = some a)
    (h : ∀ b c u v, bitDecode b = some u → bitDecode c = some v → (P b c = true ↔ Q u v)) :
    chainRaw P x z = true ↔ (as ++ [a]).IsChain Q := by
  classical
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have he := blocks_decode_sound hb
  cases List.mapM_eq_some_iff_forall₂.mp hm with
  | nil => simp [he, chainRaw]
  | @cons b u bs us _ ht =>
    have hy : bitDecode (α := List α) (afterFrame x ++ delimit z) = some (us ++ [a]) := by
      have hy' : afterFrame x ++ delimit z = ((bs ++ [z]).map delimit).flatten := by
        simp [he]
      rw [hy']
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit, Option.bind_some]
      exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append ht (.cons hz .nil))
    have hne : x.isEmpty = false := by
      rw [he, List.map_cons, List.flatten_cons]
      cases b <;> rfl
    rw [chainRaw, hne, Bool.false_or, all2_decode hx hy (Q := fun u v => decide (Q u v))
      (fun b c u v hu hv => Bool.eq_iff_iff.mpr ((h b c u v hu hv).trans decide_eq_true_iff.symm)),
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp

private def indices (n : ℕ) : Index := (n, List.range n)

private def pairRaw (P : Bits → Bits → Bool) (x w : Bits) : Bool :=
  frameCountEq (firstFrame w) x && (frameCountEq (firstFrame w) (afterFrame w) &&
    (chainRaw (fun i j => decide (decodeNat i < decodeNat j)) (afterFrame w) (firstFrame w) &&
      allF (fun c i => allF (fun d j =>
        !decide (decodeNat (firstFrame d) < decodeNat j) ||
          P (frameAt (firstFrame d) (afterFrame d)) (frameAt j (afterFrame d)))
        (delimit i ++ firstFrame c) (afterFrame c)) (delimit x ++ afterFrame w) (afterFrame w)))

private theorem pair_iff {α : Type} [BitstringEncoding α] {x w : Bits} {as : List α} {I : Index}
    {P : Bits → Bits → Bool} {Q : α → α → Prop} (hx : bitDecode x = some as)
    (hw : bitDecode w = some I)
    (h : ∀ b c u v, bitDecode b = some u → bitDecode c = some v → (P b c = true ↔ Q u v)) :
    pairRaw P x w = true ↔ I.1 = as.length ∧ I.2.length = I.1 ∧
      (I.2 ++ [I.1]).IsChain (· < ·) ∧ as.Pairwise Q := by
  obtain ⟨m, L⟩ := I
  obtain ⟨hm, hL⟩ := decode_pair_fields hw
  have hchain := chain_iff (P := fun i j => decide (decodeNat i < decodeNat j))
    (Q := (· < ·)) hL hm (fun b c u v hu hv => by
      rw [Option.some.inj hu, Option.some.inj hv, decide_eq_true_eq])
  simp only [pairRaw, Bool.and_eq_true, frameCountEq_decode hx, frameCountEq_decode hL,
    decide_eq_true_eq, Option.some.inj hm, hchain]
  rw [eq_comm (a := as.length)]
  refine and_congr_right fun hl => and_congr_right fun hlen => and_congr_right fun hc => ?_
  have hp := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)
  have hb : ∀ i ∈ L, i < as.length := fun i hi => hl ▸ hp.2.2 i hi m (by simp)
  have hcvr : ∀ i : ℕ, i < as.length → i ∈ L := fun _ hi =>
    mem_of_pairwise hp.1 hb (hlen.trans hl) hi
  let At (i j : ℕ) := ∀ hi : i < as.length, ∀ hj : j < as.length, i < j → Q as[i] as[j]
  refine Iff.trans (b := ∀ i ∈ L, ∀ j ∈ L, At i j) (all_iff hL ?_) ?_
  · intro b i hi hiL
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine all_iff hL ?_
    intro c j hj hjL
    have ei : decodeNat b = i := Option.some.inj hi
    have ej : decodeNat c = j := Option.some.inj hj
    subst i j
    have bi := hb _ hiL
    have bj := hb _ hjL
    simp only [firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, h _ _ _ _ (frameAt_decode hx bi) (frameAt_decode hx bj), At]
    exact ⟨fun hh _ _ hlt => hh.resolve_left (not_not.mpr hlt),
      fun hh => or_iff_not_imp_left.mpr fun hlt => hh bi bj (not_not.mp hlt)⟩
  · rw [List.pairwise_iff_getElem]
    exact ⟨fun hh i j hi hj => hh i (hcvr i hi) j (hcvr j hj) hi hj,
      fun hh i _ j _ => hh i j⟩

/-! ### The verifier on the actual bitstrings -/

private def edge (b : Bits) : Edge :=
  (decodeNat (firstFrame b), decodeNat (firstFrame (afterFrame b)),
    decodeNat (afterFrame (afterFrame b)))

private theorem edge_eq {b : Bits} {e : Edge} (h : bitDecode b = some e) : edge b = e := by
  obtain ⟨u, v, w⟩ := e
  obtain ⟨hu, h'⟩ := decode_pair_fields h
  obtain ⟨hv, hw⟩ := decode_pair_fields h'
  exact Prod.ext (Option.some.inj hu) (Prod.ext (Option.some.inj hv) (Option.some.inj hw))

private def joined (u v : ℕ) (e : Edge) : Bool :=
  (decide (e.1 = u) && decide (e.2.1 = v)) || (decide (e.1 = v) && decide (e.2.1 = u))

private def validRaw (n b : Bits) : Bool :=
  decide ((edge b).1 < decodeNat n) && decide ((edge b).2.1 < decodeNat n) &&
    !decide ((edge b).1 = (edge b).2.1) && decide (decodeNat [] < (edge b).2.2)

private def separate (b c : Bits) : Bool := !joined (edge b).1 (edge b).2.1 (edge c)

private def distinct (b c : Bits) : Bool := !decide (decodeNat b = decodeNat c)

private def inputRaw (n E R I J : Bits) : Bool :=
  allF validRaw n E && (pairRaw separate E I &&
    (pairRaw distinct R J && allF (fun a t => decide (decodeNat t < decodeNat a)) n R))

private def enumerates (I : Index) (m : ℕ) : Prop :=
  I.1 = m ∧ I.2.length = I.1 ∧ (I.2 ++ [I.1]).IsChain (· < ·)

private theorem input_iff {n E R I J : Bits} {i : SteinerTreeInstance} {p q : Index}
    (hn : bitDecode n = some i.1) (hE : bitDecode E = some i.2.1)
    (hR : bitDecode R = some i.2.2.1) (hI : bitDecode I = some p) (hJ : bitDecode J = some q) :
    inputRaw n E R I J = true ↔ WellFormed i ∧ enumerates p i.2.1.length ∧
      enumerates q i.2.2.1.length := by
  have h₁ : allF validRaw n E = true ↔ ∀ e ∈ i.2.1, valid i.1 e := by
    refine all_iff hE fun b e hb _ => ?_
    simp [validRaw, edge_eq hb, valid, Option.some.inj hn, and_assoc, show decodeNat [] = 0 by rfl]
  have h₂ := pair_iff (P := separate) (Q := fun e f => ¬joins e.1 e.2.1 f) hE hI
    (fun b c e f hb hc => by
      simp only [separate, Bool.not_eq_true', ← Bool.not_eq_true, edge_eq hb, edge_eq hc,
        joined, joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq])
  have h₃ := pair_iff (P := distinct) (Q := (· ≠ ·)) hR hJ (fun b c e f hb hc => by
    simp [distinct, Option.some.inj hb, Option.some.inj hc])
  have h₄ : allF (fun a t => decide (decodeNat t < decodeNat a)) n R = true ↔
      ∀ t ∈ i.2.2.1, t < i.1 := by
    refine all_iff hR fun b t hb _ => ?_
    rw [Option.some.inj hb, Option.some.inj hn, decide_eq_true_eq]
  simp only [inputRaw, Bool.and_eq_true, h₁, h₂, h₃, h₄, wellFormed_iff, List.Nodup, enumerates]
  tauto

private def matchEdge (a b : Bits) : Bool :=
  decide ((edge a).1 = (edge b).1) && decide ((edge a).2.1 = (edge b).2.1) &&
    decide ((edge a).2.2 = (edge b).2.2)

private def plusRaw (b c : Bits) : Bool :=
  decide ((edge (afterFrame b)).2.2 + decodeNat (firstFrame c) = decodeNat (firstFrame b))

private def selectionRaw (E K C : Bits) : Bool :=
  allF (fun es a => anyF matchEdge (afterFrame a) es) E C &&
    (chainRaw plusRaw C (bitEncode ((0, 0, 0, 0) : Entry)) &&
      !decide (decodeNat K < decodeNat (firstFrame (firstFrame C))))

private theorem selection_iff {E K C : Bits} {es : List Edge} {k : ℕ} {cs : List Entry}
    (hE : bitDecode E = some es) (hK : bitDecode K = some k) (hC : bitDecode C = some cs) :
    selectionRaw E K C = true ↔ cs.map Prod.snd ⊆ es ∧
      (cs ++ [(0, 0, 0, 0)]).IsChain link ∧ (cs.headD (0, 0, 0, 0)).1 ≤ k := by
  have hs : allF (fun es a => anyF matchEdge (afterFrame a) es) E C = true ↔
      ∀ a ∈ cs, a.2 ∈ es := by
    refine all_iff hC ?_
    rintro b ⟨v, e⟩ hb _
    have he := (decode_pair_fields hb).2
    rw [any_iff hE (Q := fun f => e = f) (fun c f hc => by
      simp [matchEdge, edge_eq he, edge_eq hc, Prod.ext_iff, and_assoc])]
    simp
  have hc := chain_iff (P := plusRaw) (Q := link) hC
    (bitDecode_bitEncode ((0, 0, 0, 0) : Entry)) (by
      rintro b c ⟨v, e⟩ ⟨w, f⟩ hb hc
      obtain ⟨hv, he⟩ := decode_pair_fields hb
      simp only [plusRaw, link, edge_eq he, Option.some.inj hv,
        Option.some.inj (decode_pair_fields hc).1, decide_eq_true_eq])
  have hh := first_value hC (fun b => decodeNat (firstFrame b)) Prod.fst (0, 0, 0, 0) rfl
    (by rintro b ⟨v, e⟩ hb; exact Option.some.inj (decode_pair_fields hb).1)
  simp only [selectionRaw, Bool.and_eq_true, hs, hc, Bool.not_eq_true', Option.some.inj hK,
    hh, decide_eq_false_iff_not, not_lt, List.subset_def, List.forall_mem_map]

-- A rank record has a predecessor of smaller rank along some selected edge.
private def neighbour (a b : Bits) : Bool :=
  joined (decodeNat (firstFrame a)) (decodeNat (afterFrame a)) (edge (afterFrame b))

private def lower (c p : Bits) : Bool :=
  decide (decodeNat (afterFrame p) < decodeNat (afterFrame (firstFrame c))) &&
    anyF neighbour (delimit (firstFrame (firstFrame c)) ++ firstFrame p) (afterFrame c)

private def rooted (c d : Bits) : Bool :=
  decide (decodeNat (firstFrame d) = decodeNat (firstFrame c)) ||
    anyF lower (delimit d ++ firstFrame (afterFrame c)) (afterFrame (afterFrame c))

private def rankRaw (R C D : Bits) : Bool :=
  allF (fun ds t => anyF (fun a d => decide (decodeNat (firstFrame d) = decodeNat a)) t ds) D R &&
    allF rooted (delimit (firstFrame R) ++ (delimit C ++ D)) D

private theorem rank_iff {R C D : Bits} {rs : List ℕ} {cs : List Entry} {ds : Ranks}
    (hR : bitDecode R = some rs) (hC : bitDecode C = some cs) (hD : bitDecode D = some ds) :
    rankRaw R C D = true ↔ ranked rs (cs.map Prod.snd) ds := by
  rw [rankRaw, Bool.and_eq_true, ranked]
  apply and_congr
  · refine all_iff hR fun t a ht _ => any_iff hD ?_
    rintro d ⟨v, l⟩ hd
    simp only [Option.some.inj (decode_pair_fields hd).1, Option.some.inj ht, decide_eq_true_eq]
  · have hr := first_value hR decodeNat id 0 rfl (fun _ _ h => Option.some.inj h)
    refine all_iff hD ?_
    rintro d ⟨v, l⟩ hd _
    obtain ⟨hv, hl⟩ := decode_pair_fields hd
    simp only [rooted, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      decide_eq_true_eq, Option.some.inj hv, hr, id_eq]
    refine or_congr Iff.rfl (any_iff hD ?_)
    rintro p ⟨u, j⟩ hp
    obtain ⟨hu, hj⟩ := decode_pair_fields hp
    simp only [lower, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      decide_eq_true_eq, Option.some.inj hj, Option.some.inj hl]
    have hm : (∃ e ∈ cs.map Prod.snd, joins v u e) ↔ ∃ a ∈ cs, joins v u a.2 := by
      constructor
      · rintro ⟨e, he, hj⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact ⟨a, ha, hj⟩
      · rintro ⟨a, ha, hj⟩
        exact ⟨a.2, List.mem_map_of_mem ha, hj⟩
    rw [hm]
    refine and_congr_right' (any_iff hC ?_)
    rintro b ⟨w, e⟩ hb
    simp only [neighbour, joined, joins, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj hv, Option.some.inj hu, edge_eq (decode_pair_fields hb).2,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

private def raw (x w : Bits) : Bool :=
  let E := firstFrame (afterFrame x)
  let R := firstFrame (afterFrame (afterFrame x))
  let C := firstFrame (afterFrame (afterFrame w))
  inputRaw (firstFrame x) E R (firstFrame w) (firstFrame (afterFrame w)) &&
    (selectionRaw E (afterFrame (afterFrame (afterFrame x))) C &&
      rankRaw R C (afterFrame (afterFrame (afterFrame w))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := SteinerTreeInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && raw q.1 q.2

private theorem verify_iff {x w : Bits} {i : SteinerTreeInstance} {p q : Index} {cs : List Entry}
    {ds : Ranks} (hx : bitDecode x = some i) (hw : bitDecode w = some (p, q, cs, ds)) :
    verify (x, w) = true ↔ (WellFormed i ∧ enumerates p i.2.1.length ∧
      enumerates q i.2.2.1.length) ∧ (cs.map Prod.snd ⊆ i.2.1 ∧
      (cs ++ [(0, 0, 0, 0)]).IsChain link ∧ (cs.headD (0, 0, 0, 0)).1 ≤ i.2.2.2) ∧
      ranked i.2.2.1 (cs.map Prod.snd) ds := by
  obtain ⟨n, es, rs, k⟩ := i
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hx''⟩ := decode_pair_fields hx'
  obtain ⟨hr, hk⟩ := decode_pair_fields hx''
  obtain ⟨hp, hw'⟩ := decode_pair_fields hw
  obtain ⟨hq, hw''⟩ := decode_pair_fields hw'
  obtain ⟨hc, hd⟩ := decode_pair_fields hw''
  simp only [verify, raw, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    input_iff (i := (n, es, rs, k)) hn he hr hp hq, selection_iff he hk hc, rank_iff hr hc hd]

/-! ### Polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit unframeBits
  polyBlocks unframeBits_encode)

private theorem polyChain {P : Bits → Bits → Bool}
    (hP : ∀ {u v : Bits → Bits}, IsPolyTime u → IsPolyTime v → IsPolyTime fun s => P (u s) (v s))
    {x z : Bits → Bits} (hx : IsPolyTime x) (hz : IsPolyTime z) :
    IsPolyTime fun s => chainRaw P (x s) (z s) := by
  have ha := polyAfterFrame
  exact combine Bool.or (hx.comp polyIsEmpty) (polyAll2 (P := fun _ => P)
    (hP (ha.comp polyFirstFrame) (ha.comp ha)) (polyConst []) hx
    (polyAppend (hx.comp ha) (hz.comp polyDelimit)))

private theorem polyPairRaw {P : Bits → Bits → Bool}
    (hP : ∀ {u v : Bits → Bits}, IsPolyTime u → IsPolyTime v → IsPolyTime fun s => P (u s) (v s))
    {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => pairRaw P (x s) (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hi := hw.comp a
  have hm := hw.comp f
  have hinner : IsPolyTime fun s =>
      !decide (decodeNat (firstFrame (firstFrame s)) < decodeNat (afterFrame s)) ||
        P (frameAt (firstFrame (firstFrame s)) (afterFrame (firstFrame s)))
          (frameAt (afterFrame s) (afterFrame (firstFrame s))) :=
    combine Bool.or (polyNotB (polyNatLt (f.comp f) a))
      (hP (polyFrameAt (f.comp f) (f.comp a)) (polyFrameAt a (f.comp a)))
  let inner := fun d j => !decide (decodeNat (firstFrame d) < decodeNat j) ||
    P (frameAt (firstFrame d) (afterFrame d)) (frameAt j (afterFrame d))
  let outer := fun c i => allF inner (delimit i ++ firstFrame c) (afterFrame c)
  have houter : IsPolyTime fun s => outer (firstFrame s) (afterFrame s) :=
    polyAllF (P := inner) hinner (polyPack a (f.comp f)) (f.comp a)
  exact combine Bool.and (polyFrameCountEq hm hx) (combine Bool.and (polyFrameCountEq hm hi)
    (combine Bool.and (polyChain (P := fun i j => decide (decodeNat i < decodeNat j))
      polyNatLt hi hm) (polyAllF (P := outer) houter (polyPack hx hi) hi)))

private theorem polyJoined {u v e : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (he : IsPolyTime e) :
    IsPolyTime fun s => joined (decodeNat (u s)) (decodeNat (v s)) (edge (e s)) := by
  have h₁ := he.comp polyFirstFrame
  have h₂ := (he.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.or (combine Bool.and (polyNatEq h₁ hu) (polyNatEq h₂ hv))
    (combine Bool.and (polyNatEq h₁ hv) (polyNatEq h₂ hu))

private theorem polyInput {n E R I J : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime E)
    (hr : IsPolyTime R) (hi : IsPolyTime I) (hj : IsPolyTime J) :
    IsPolyTime fun s => inputRaw (n s) (E s) (R s) (I s) (J s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₁ := a.comp f
  have h₂ := (a.comp a).comp f
  have hv : IsPolyTime fun s => validRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt h₁ f) (polyNatLt h₂ f))
      (polyNotB (polyNatEq h₁ h₂))) (polyNatLt (polyConst []) ((a.comp a).comp a))
  have hp := polyPairRaw (P := separate) (fun hu hv =>
    polyNotB (polyJoined (hu.comp f) ((hu.comp a).comp f) hv)) he hi
  have hq := polyPairRaw (P := distinct) (fun hu hv => polyNotB (polyNatEq hu hv)) hr hj
  exact combine Bool.and (polyAllF hv hn he) (combine Bool.and hp (combine Bool.and hq
    (polyAllF (P := fun b t => decide (decodeNat t < decodeNat b)) (polyNatLt a f) hn hr)))

private theorem polySelection {E K C : Bits → Bits} (he : IsPolyTime E) (hk : IsPolyTime K)
    (hc : IsPolyTime C) : IsPolyTime fun s => selectionRaw (E s) (K s) (C s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hm : IsPolyTime fun s => matchEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
      (polyNatEq ((f.comp a).comp f) ((a.comp a).comp f)))
      (polyNatEq ((f.comp a).comp a) ((a.comp a).comp a))
  have hs := polyAllF (P := fun es b => anyF matchEdge (afterFrame b) es)
    (polyAnyF hm (a.comp a) f) he hc
  have hl := polyChain (P := plusRaw) (fun hb hd =>
    polyNatAdd (((hb.comp a).comp a).comp a) (hd.comp f) (hb.comp f)) hc
    (polyConst (bitEncode ((0, 0, 0, 0) : Entry)))
  exact combine Bool.and hs (combine Bool.and hl (polyNotB (polyNatLt hk ((hc.comp f).comp f))))

private theorem polyRank {R C D : Bits → Bits} (hr : IsPolyTime R) (hc : IsPolyTime C)
    (hd : IsPolyTime D) : IsPolyTime fun s => rankRaw (R s) (C s) (D s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hn : IsPolyTime fun s => neighbour (firstFrame s) (afterFrame s) :=
    polyJoined (f.comp f) (f.comp a) (a.comp a)
  have hl : IsPolyTime fun s => lower (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (a.comp a) ((f.comp f).comp a))
      (polyAnyF hn (polyPack ((f.comp f).comp f) (a.comp f)) (f.comp a))
  have ht : IsPolyTime fun s => rooted (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (a.comp f) (f.comp f))
      (polyAnyF hl (polyPack a ((f.comp a).comp f)) ((f.comp a).comp a))
  let eq := fun b d => decide (decodeNat (firstFrame d) = decodeNat b)
  exact combine Bool.and (polyAllF (P := fun ds t => anyF eq t ds)
    (polyAnyF (P := eq) (polyNatEq (a.comp f) f) a f) hd hr)
    (polyAllF ht (polyPack (hr.comp f) (polyPack hc hd)) hd)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hu
  have w := a.comp hu
  have e := (x.comp a).comp f
  have r := ((x.comp a).comp a).comp f
  have c := ((w.comp a).comp a).comp f
  have h := combine Bool.and (polyInput (x.comp f) e r (w.comp f) ((w.comp a).comp f))
    (combine Bool.and (polySelection e (((x.comp a).comp a).comp a) c)
      (polyRank r c (((w.comp a).comp a).comp a)))
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have p := polyDecodable_prod n n
  have t := polyDecodable_prod n p
  have j := polyDecodable_prod n l
  have hX : PolyDecodable SteinerTreeInstance := polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list t) (polyDecodable_prod l n))
  have hW : PolyDecodable Cert := polyDecodable_prod j (polyDecodable_prod j
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n t)) (polyDecodable_list p)))
  refine polyFromRaw (combine Bool.and (combine Bool.and (hX _ x) (hW _ w)) h) ?_
  rintro ⟨u, v⟩
  have he : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, raw]

/-! ### Size and correctness of the certificate -/

private theorem indices_ok (m : ℕ) : enumerates (indices m) m := by
  refine ⟨rfl, List.length_range, List.isChain_iff_pairwise.mpr ?_⟩
  rw [List.pairwise_append]
  exact ⟨List.pairwise_lt_range, List.pairwise_singleton _ _, by simp [indices]⟩

private theorem indices_size {m n : ℕ} (h : m ≤ n) :
    (bitEncode (indices m)).length ≤ 3 * (n + 1) ^ 2 := by
  have hr := bounded_nat_list_encode_length_le (List.range m) m (by simp)
    (fun _ hi => List.mem_range.mp hi)
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode m) ++ bitEncode (List.range m)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem short {x : Bits} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {T : List Edge} (hs : T.Sublist i.2.1) (hk : cost T ≤ i.2.2.2)
    {D : Ranks} (hl : D.length ≤ i.2.2.1.length + 2 * T.length)
    (hd : ∀ d ∈ D, d.1 < i.1 ∧ d.2 < i.1) :
    (bitEncode (indices i.2.1.length, indices i.2.2.1.length, tag T, D)).length ≤
      100 * (x.length + 1) ^ 2 := by
  have hsize : i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 ∧
      i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length := by
    obtain ⟨n, es, rs, k⟩ := i
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hb
    obtain ⟨e, f, rfl, he, hf⟩ := decoded_pair_parts hd
    have hn := size_decodeNat_le a
    have hk := size_decodeNat_le f
    rw [Option.some.inj ha] at hn
    rw [Option.some.inj hf] at hk
    have := decoded_list_length_le hc
    have := decoded_list_length_le he
    simp only [List.length_append, length_delimit]
    omega
  obtain ⟨hn, hK, he, hr⟩ := hsize
  have hv (v : ℕ) (h : v < i.1) : v.size ≤ x.length + 1 := (Nat.size_le_size h.le).trans hn
  have hd' : (bitEncode D).length ≤ 27 * (x.length + 1) ^ 2 := by
    have hdl : D.length ≤ 3 * x.length := by have := hs.length_le; omega
    refine (length_encode_list_le D (B := 3 * (x.length + 1) + 1) ?_).trans ?_
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := hd _ hab
      change (delimit (bitEncode a) ++ bitEncode b).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.length_bitEncode]
      have := hv a ha
      have := hv b hb
      omega
    · nlinarith
  have ht : (bitEncode (tag T)).length ≤ 21 * (x.length + 1) ^ 2 := by
    have htl : (tag T).length ≤ x.length := by
      rw [← List.length_map (f := Prod.snd), (tag_spec T).1]
      exact hs.length_le.trans he
    refine (length_encode_list_le (tag T) (B := 7 * (x.length + 1) + 3) ?_).trans ?_
    · rintro ⟨s, u, v, w⟩ ha
      have hem : (u, v, w) ∈ T := (tag_spec T).1 ▸ List.mem_map_of_mem (f := Prod.snd) ha
      obtain ⟨hu, hv', -⟩ := hw.2.1 _ (hs.subset hem)
      have hw' : w ≤ cost T := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e => e.2.2) hem)
      have hwK := (Nat.size_le_size (hw'.trans hk)).trans hK
      have hsK := (Nat.size_le_size (((tag_spec T).2.2.2 _ ha).trans hk)).trans hK
      have := hv u hu
      have := hv v hv'
      change (delimit (bitEncode s) ++ (delimit (bitEncode u) ++
        (delimit (bitEncode v) ++ bitEncode w))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      dsimp only at hsK
      omega
    · nlinarith
  have hI := indices_size he
  have hJ := indices_size hr
  change (delimit (bitEncode (indices i.2.1.length)) ++
    (delimit (bitEncode (indices i.2.2.1.length)) ++
      (delimit (bitEncode (tag T)) ++ bitEncode D))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

private theorem sound {x w : Bits} {i : SteinerTreeInstance} (hx : bitDecode x = some i)
    (hv : verify (x, w) = true) : WellFormed i ∧ SteinerTreeFeasible i := by
  cases hw : bitDecode (α := Cert) w with
  | none => simp [verify, hw] at hv
  | some c =>
    obtain ⟨p, q, C, D⟩ := c
    obtain ⟨⟨hi, -⟩, ⟨hs, hc, hk⟩, hr⟩ := (verify_iff hx hw).mp hv
    -- Reorder the certificate into input order and discard duplicates, never increasing cost.
    let T := i.2.1.filter fun e => decide (e ∈ C.map Prod.snd)
    have hm (e : Edge) : e ∈ T ↔ e ∈ C.map Prod.snd := by
      simp only [T, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hs h, h⟩⟩
    have ht : T.Sublist i.2.1 := List.filter_sublist
    have hsub : T.Subperm (C.map Prod.snd) := (hi.1.filter _).subperm fun e he => (hm e).mp he
    obtain ⟨l, hl, hle⟩ := hsub
    have hcost : cost T ≤ cost (C.map Prod.snd) := by
      unfold cost
      rw [← (hl.map (fun e => e.2.2)).sum_eq]
      exact (hle.map _).sum_le_sum fun _ _ => Nat.zero_le _
    have hD : ranked i.2.2.1 T D := by simpa only [ranked, hm] using hr
    exact ⟨hi, T, ht, hcost.trans ((cost_of_chain C hc).le.trans hk), hi.2.2.2.2,
      ranked_sound (fun e he => hi.2.1 e (ht.subset he)) hD hi.2.2.2.2⟩

/-- **STEINER TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem steinerTree_mem_NP :
    steinerTreeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SteinerTreeInstance) x with
  | none => simp [steinerTreeDec, hx, verify]
  | some i =>
    simp only [steinerTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, T, hs, hk, hR, hr⟩
      obtain ⟨D, hd, hl, hb⟩ := ranked_complete (i := i) hR hr
      refine ⟨bitEncode (indices i.2.1.length, indices i.2.2.1.length, tag T, D),
        by simpa using short hx hw hs hk hl hb, ?_⟩
      rw [verify_iff hx (bitDecode_bitEncode _), (tag_spec T).1, (tag_spec T).2.1]
      exact ⟨⟨hw, indices_ok _, indices_ok _⟩, ⟨hs.subset, (tag_spec T).2.2.1, hk⟩, hd⟩
    · rintro ⟨w, -, hv⟩
      exact sound hx hv

end MetaMathlibExt.Complexity.NPComplete.SteinerTree
