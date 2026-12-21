/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusRoutingMinGridDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# BUS ROUTING (minimization, grid) belongs to NP

The certificate contains the grid dimensions, the interior vertices of the path and one
row per weighted closure pair, as in BUS ROUTING. Each row records a key, a decreasing index
and the two suffix sums at that row and immediately after it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid

open MetaMathlibExt BitstringEncoding ComplexityTheory
open BusRouting (BusRoutingInstance Arc Edge Weight Row Cert Valid Closed Key Link Match
  Reads Tests input fixed marker certificate rows_spec wellFormed_iff matched_keys matched_sum
  unique_keys weight_eq short)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Bits := List Bool
private abbrev GridCert := (ℕ × ℕ) × Cert

/-! ### The grid test -/

private def GridArc (n w : ℕ) (a : Edge) : Prop :=
  a.1 < n ∧ ((a.1 % w + 1 < w ∧ a.2 = a.1 + 1) ∨
    (a.1 + w < n ∧ a.2 = a.1 + w))

private theorem label_lt {h w r c : ℕ} (hr : r < h) (hc : c < w) : r * w + c < h * w := by
  have hle := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hr)
  rw [Nat.succ_mul] at hle
  omega

private theorem gridArc_iff {h w : ℕ} (hw : 0 < w) (a : Edge) :
    GridArc (h * w) w a ↔ IsGridArc h w a := by
  constructor
  · rintro ⟨hu, ha⟩
    have hl : a.1 / w * w + a.1 % w = a.1 := by
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div a.1 w
    refine ⟨a.1 / w, (Nat.div_lt_iff_lt_mul hw).2 hu, a.1 % w, Nat.mod_lt a.1 hw, ?_⟩
    rcases ha with he | hs
    · exact .inl ⟨he.1, Prod.ext hl.symm (he.2.trans (congrArg (· + 1) hl).symm)⟩
    · refine .inr ⟨?_, Prod.ext hl.symm ?_⟩
      · by_contra! hle
        have hh := Nat.mul_le_mul_right w hle
        rw [Nat.add_mul, Nat.one_mul] at hh
        omega
      · rw [Nat.add_mul, Nat.one_mul]
        omega
  · rintro ⟨r, hr, c, hc, ⟨he, rfl⟩ | ⟨hs, rfl⟩⟩
    · refine ⟨label_lt hr hc, .inl ⟨?_, rfl⟩⟩
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hc] using he
    · refine ⟨label_lt hr hc, .inr ⟨?_, ?_⟩⟩
      · simpa [Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using label_lt hs hc
      · simp [Nat.add_mul, Nat.add_comm, Nat.add_left_comm]

private def Outgoing (i : BusRoutingInstance) (w u : ℕ) : Prop :=
  (u % w + 1 < w → Arc i.2.1 u (u + 1)) ∧
  (u + w < i.1 → Arc i.2.1 u (u + w))

private def GridCheck (i : BusRoutingInstance) (h w : ℕ) : Prop :=
  0 < h ∧ 0 < w ∧ i.1 = h * w ∧ i.2.2.1 = 0 ∧ i.2.2.2.1 + 1 = i.1 ∧
    (∀ a ∈ i.2.1, GridArc i.1 w a) ∧ Outgoing i w 0 ∧ ∀ a ∈ i.2.1, Outgoing i w a.2

private theorem gridCheck_iff (i : BusRoutingInstance) (h w : ℕ) :
    GridCheck i h w ↔ 0 < h ∧ 0 < w ∧ i.1 = h * w ∧
      (∀ a, a ∈ i.2.1 ↔ IsGridArc h w a) ∧ i.2.2.1 = 0 ∧ i.2.2.2.1 = h * w - 1 := by
  constructor
  · rintro ⟨hh, hw, hn, hs, ht, hin, hstart, hnext⟩
    refine ⟨hh, hw, hn, fun a => ⟨fun ha => (gridArc_iff hw a).mp (hn ▸ hin a ha), ?_⟩,
      hs, by omega⟩
    let Present := fun u : ℕ => u = 0 ∨ ∃ a ∈ i.2.1, a.2 = u
    have outgoing {u} (hu : Present u) : Outgoing i w u := by
      obtain rfl | ⟨a, ha, rfl⟩ := hu
      · exact hstart
      · exact hnext a ha
    have first (r : ℕ) (hr : r < h) : Present (r * w) := by
      induction r with
      | zero => exact .inl (Nat.zero_mul _)
      | succ r ih =>
        rw [Nat.succ_mul]
        have hu : r * w + w < i.1 := by
          rw [hn, ← Nat.succ_mul]
          exact Nat.mul_lt_mul_of_pos_right hr hw
        exact .inr ⟨(r * w, r * w + w), (outgoing (ih (by omega))).2 hu, rfl⟩
    have cell (r : ℕ) (hr : r < h) (c : ℕ) (hc : c < w) : Present (r * w + c) := by
      induction c with
      | zero => simpa only [Nat.add_zero] using first r hr
      | succ c ih =>
        have hc' : c < w := by omega
        have he : (r * w + c) % w + 1 < w := by
          simpa [Nat.add_mod, Nat.mod_eq_of_lt hc'] using hc
        exact .inr ⟨(r * w + c, r * w + c + 1), (outgoing (ih hc')).1 he, by omega⟩
    intro ha
    have hArc := (gridArc_iff hw a).mpr ha
    obtain ⟨r, hr, c, hc, he⟩ := ha
    have hu : Present a.1 := by
      rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact cell r hr c hc
    obtain ⟨_, ⟨he, hv⟩ | ⟨he, hv⟩⟩ := hArc
    · change (a.1, a.2) ∈ i.2.1
      rw [hv]
      exact (outgoing hu).1 he
    · change (a.1, a.2) ∈ i.2.1
      rw [hv]
      exact (outgoing hu).2 (hn.symm ▸ he)
  · rintro ⟨hh, hw, hn, ha, hs, ht⟩
    have hnpos := Nat.mul_pos hh hw
    have hin (a : Edge) (hm : a ∈ i.2.1) : GridArc i.1 w a :=
      hn.symm ▸ (gridArc_iff hw a).mpr ((ha a).mp hm)
    have outgoing (u : ℕ) (hu : u < i.1) : Outgoing i w u := by
      refine ⟨fun he => ?_, fun hS => ?_⟩
      · have hArc : GridArc i.1 w (u, u + 1) := ⟨hu, .inl ⟨he, rfl⟩⟩
        exact (ha _).mpr ((gridArc_iff hw _).mp (hn ▸ hArc))
      · have hArc : GridArc i.1 w (u, u + w) := ⟨hu, .inr ⟨hS, rfl⟩⟩
        exact (ha _).mpr ((gridArc_iff hw _).mp (hn ▸ hArc))
    refine ⟨hh, hw, hn, hs, by omega, hin, outgoing 0 (by omega), fun a hm => outgoing a.2 ?_⟩
    obtain ⟨hsrc, ⟨he, hv⟩ | ⟨hS, hv⟩⟩ := hin a hm
    · rw [hv]
      have hlt : (a.1 + 1) % w = a.1 % w + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt he]
      have hle : a.1 + 1 ≤ i.1 := by omega
      by_contra! hge
      have heq : a.1 + 1 = h * w := by omega
      rw [heq, Nat.mul_mod_left] at hlt
      omega
    · exact hv.symm ▸ hS

/-! ### The path and weight test -/

private def routePath (i : BusRoutingInstance) (q : List ℕ) : List ℕ :=
  if i.2.2.1 = i.2.2.2.1 then [i.2.2.1] else i.2.2.1 :: q ++ [i.2.2.2.1]

private def Walk (i : BusRoutingInstance) (q : List ℕ) : Prop :=
  i.2.2.1 = i.2.2.2.1 ∨ List.Forall₂ (Arc i.2.1) (i.2.2.1 :: q) (q ++ [i.2.2.2.1])

private def RouteCheck (i : BusRoutingInstance) (c : Cert) : Prop :=
  Valid i ∧ Walk i c.1 ∧
    List.Forall₂ (Match (routePath i c.1)) i.2.2.2.2.1 c.2.2 ∧
    List.Forall₂ Link (c.2.1 :: c.2.2) (c.2.2 ++ [marker 0 0]) ∧ BusRouting.Unique c.2.2 ∧
    ¬ i.2.2.2.2.2 < c.2.1.2.2.2

private theorem path_of_walk {i : BusRoutingInstance} (hw : BusRouting.WellFormed i)
    {q : List ℕ} (ha : Walk i q) :
    DirectedTwoDisjointConnectingPaths.IsDirectedPath i.2.1 i.2.2.1 i.2.2.2.1 (routePath i q) := by
  by_cases h : i.2.2.1 = i.2.2.2.1
  · simp [routePath, h, DirectedTwoDisjointConnectingPaths.IsDirectedPath]
  · have hc := List.isChain_cons_append_singleton_iff_forall₂.mpr (ha.resolve_left h)
    have hp := (hc.imp fun _ _ he => Relation.TransGen.single he).pairwise
    rw [routePath, ite_eq_right h]
    refine ⟨rfl, List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩, hp.imp ?_, hc⟩
    rintro a b hab rfl
    exact hw.1.2.1 a hab

private theorem route_sound {i : BusRoutingInstance} {c : Cert} (h : RouteCheck i c) :
    BusRouting.WellFormed i ∧ BusRoutingMinGridFeasible i := by
  obtain ⟨hv, ha, hm, hl, hu, hb⟩ := h
  have hw := (wellFormed_iff i).mpr ⟨hv, (matched_keys hm).symm ▸ unique_keys hl hu⟩
  have hp := path_of_walk hw ha
  refine ⟨hw, routePath i c.1, hp, ?_⟩
  rw [weight_eq hw hp.2.2.2, ← matched_sum hm hl]
  exact Nat.le_of_not_lt hb

private theorem route_complete {i : BusRoutingInstance} (hw : BusRouting.WellFormed i)
    (hf : BusRoutingMinGridFeasible i) : ∃ q : List ℕ, q.length ≤ i.2.1.length ∧
      (∀ x ∈ q, x < i.1) ∧ RouteCheck i (certificate q i.2.2.2.2.1 (routePath i q)) := by
  obtain ⟨p, ⟨hs, ht, hn, hc⟩, hb⟩ := hf
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hs
  have recover : ∃ q, i.2.2.1 :: l = routePath i q ∧ Walk i q ∧ List.Sublist q l := by
    cases l with
    | nil =>
      have he : i.2.2.1 = i.2.2.2.1 := by simpa using ht
      exact ⟨[], by simp [routePath, he], .inl he, List.Sublist.slnil⟩
    | cons a as =>
      rw [List.getLast?_cons_of_ne_nil (by simp)] at ht
      obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp ht
      rw [hq] at hn hc ⊢
      have he : i.2.2.1 ≠ i.2.2.2.1 := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
      refine ⟨q, by simp [routePath, he], ?_, List.sublist_append_left _ _⟩
      exact .inr (List.isChain_cons_append_singleton_iff_forall₂.mp hc)
  obtain ⟨q, he, ha, hq⟩ := recover
  have hsub : i.2.2.1 :: l ⊆ i.2.2.1 :: i.2.1.map Prod.snd := by
    apply hc.induction
    · intro x y hxy _
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) hxy)
    · intro _
      exact List.mem_cons_self
  have hlen := (hn.subperm hsub).length_le
  have hqLen := hq.length_le
  refine ⟨q, by simp at hlen; omega, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp (hsub (List.mem_cons_of_mem _ (hq.subset hv))) with he | hm
    · exact he.symm ▸ hw.1.1.2.1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact (hw.1.1.1 a ha).2
  · have hcost := weight_eq hw hc
    rw [he] at hcost hb
    rw [hcost] at hb
    obtain ⟨hm, hl⟩ := rows_spec (routePath i q) i.2.2.2.2.1
    have hd := hw.2.1
    rw [matched_keys hm] at hd
    exact ⟨((wellFormed_iff i).mp hw).1, ha, hm, hl _ (Nat.lt_succ_self _) rfl,
      fun _ hr _ hs eq => congrArg (fun r : Row => r.2.1) (List.inj_on_of_nodup_map hd hr hs eq),
      Nat.not_lt.mpr hb⟩

/-! ### Polynomial time -/

private theorem readNatOp {σ : Type} [BitstringEncoding σ] {f g : σ → ℕ}
    {op : ℕ × ℕ → ℕ} (hf : Reads f) (hg : Reads g) (ho : PolyRaw op) :
    Reads (fun x => op (f x, g x)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  obtain ⟨C, hC, eC⟩ := polyCanonical_nat
  obtain ⟨O, hO, eO⟩ := ho
  exact ⟨_, (polyPack (hF.comp hC) (hG.comp hC)).comp hO, fun s x hx => by
    simp only [Function.comp_apply, eC _ _ (eF s x hx), eC _ _ (eG s x hx),
      ← PolyRaw.encode_pair, eO, bitDecode_bitEncode]⟩

private theorem readIf {σ α : Type} [BitstringEncoding σ] [BitstringEncoding α]
    {p : σ → Prop} [DecidablePred p] {f g : σ → α} (hp : Tests p) (hf : Reads f) (hg : Reads g) :
    Reads (fun x => if p x then f x else g x) := by
  obtain ⟨P, hP, eP⟩ := hp
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, polyIte hP hF hG, fun s x hx => ?_⟩
  by_cases h : P s = true
  · simp [h, (eP s x hx).mp h, eF s x hx]
  · simp [h, mt (eP s x hx).mpr h, eG s x hx]

private theorem outgoing_test {σ : Type} [BitstringEncoding σ] {i : σ → BusRoutingInstance}
    {w u : σ → ℕ} (hi : Reads i) (hw : Reads w) (hu : Reads u) :
    Tests (fun x => Outgoing (i x) (w x) (u x)) := by
  have east := readNatOp hu (fixed 1) BinaryNatArith.natAdd_raw
  have south := readNatOp hu hw BinaryNatArith.natAdd_raw
  have col := readNatOp (readNatOp hu hw BinaryNatArith.natMod_raw) (fixed 1)
    BinaryNatArith.natAdd_raw
  exact ((col.lt hw).imp (hi.snd.fst.arc hu east)).and
    ((south.lt hi.fst).imp (hi.snd.fst.arc hu south))

private theorem grid_test {σ : Type} [BitstringEncoding σ] {i : σ → BusRoutingInstance}
    {h w : σ → ℕ} (hi : Reads i) (hh : Reads h) (hw : Reads w) :
    Tests (fun x => GridCheck (i x) (h x) (w x)) := by
  have a := (input (σ × Edge)).snd
  have east := readNatOp a.fst (fixed 1) BinaryNatArith.natAdd_raw
  have south := readNatOp a.fst hw.up BinaryNatArith.natAdd_raw
  have col := readNatOp (readNatOp a.fst hw.up BinaryNatArith.natMod_raw) (fixed 1)
    BinaryNatArith.natAdd_raw
  have inside : Tests (fun x : σ × Edge => GridArc (i x.1).1 (w x.1) x.2) :=
    (a.fst.lt hi.fst.up).and (((col.lt hw.up).and (a.snd.eq east)).or
      ((south.lt hi.fst.up).and (a.snd.eq south)))
  have n := hi.fst.eq (readNatOp hh hw BinaryNatArith.natMul_raw)
  have s := hi.snd.snd.fst.eq (fixed 0)
  have t := (readNatOp hi.snd.snd.snd.fst (fixed 1) BinaryNatArith.natAdd_raw).eq hi.fst
  exact ((fixed 0).lt hh).and <| ((fixed 0).lt hw).and <| n.and <| s.and <| t.and <|
    (hi.snd.fst.all inside).and <| (outgoing_test hi hw (fixed 0)).and <|
      hi.snd.fst.all (outgoing_test hi.up hw.up a.snd)

private theorem route_test {σ : Type} [BitstringEncoding σ] {i : σ → BusRoutingInstance}
    {c : σ → Cert} (hi : Reads i) (hc : Reads c) : Tests (fun x => RouteCheck (i x) (c x)) := by
  have s := hi.snd.snd.fst
  have t := hi.snd.snd.snd.fst
  have p := s.cons hc.fst
  have rp : Reads (fun x => routePath (i x) (c x).1) :=
    readIf (s.eq t) (s.cons (fixed [])) (p.snoc t)
  have l := hc.snd.snd
  have arc := (input (σ × ℕ × ℕ)).snd
  have matchRow := (input (σ × Weight × Row)).snd
  have link := (input (σ × Row × Row)).snd
  have walk := (s.eq t).or (p.zip (hc.fst.snoc t) (p := fun x => Arc (i x).2.1)
    (hi.snd.fst.up.arc arc.fst arc.snd))
  have scores := hi.snd.snd.snd.snd.fst.zip l (p := fun x => Match (routePath (i x) (c x).1))
    (rp.up.matchRow matchRow.fst matchRow.snd)
  have links := (hc.snd.fst.cons l).zip (l.snoc (fixed (marker 0 0))) (p := fun _ => Link)
    ((link.snd.snd.fst.lt link.fst.snd.fst).and (link.fst.snd.snd.snd.eq link.snd.snd.snd.fst))
  exact hi.valid.and <| walk.and <| scores.and <| links.and <|
    l.unique.and (hi.snd.snd.snd.snd.snd.lt hc.snd.fst.snd.snd.snd).not

private def decideAll {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    Decidable (∀ a ∈ l, p a) :=
  decidable_of_iff (l.all (fun a => decide (p a)) = true) (by simp [List.all_eq_true])

private def decideAny {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    Decidable (∃ a ∈ l, p a) :=
  decidable_of_iff (l.any (fun a => decide (p a)) = true) (by simp [List.any_eq_true])

private instance instDecidableForall₂ {α β : Type} (p : α → β → Prop) [∀ a b, Decidable (p a b)]
    (xs : List α) (ys : List β) : Decidable (List.Forall₂ p xs ys) := by
  letI := decideAll (xs.zip ys) (fun ab => p ab.1 ab.2)
  apply decidable_of_iff (xs.length = ys.length ∧ ∀ ab ∈ xs.zip ys, p ab.1 ab.2)
  simp only [List.forall₂_iff_zip, Prod.forall]

private instance instDecidableGridArc (n w : ℕ) (a : Edge) : Decidable (GridArc n w a) := by
  unfold GridArc
  infer_instance

private instance instDecidableOutgoing (i : BusRoutingInstance) (w u : ℕ) :
    Decidable (Outgoing i w u) := by
  unfold Outgoing Arc
  infer_instance

private instance instDecidableGridCheck (i : BusRoutingInstance) (h w : ℕ) :
    Decidable (GridCheck i h w) := by
  letI := decideAll i.2.1 (GridArc i.1 w)
  letI := decideAll i.2.1 (fun a => Outgoing i w a.2)
  unfold GridCheck
  infer_instance

private instance instDecidableArc (A : List Edge) (u v : ℕ) : Decidable (Arc A u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ A))

private instance instDecidableClosed (A : List Edge) (W : List Weight) :
    Decidable (Closed A W) := by
  letI (u v : ℕ) : Decidable (Key W u v) := instDecidableArc _ _ _
  letI := decideAll A (fun a => Key W a.1 a.2)
  letI (e : Weight) := decideAny A (fun a => a.2 = e.1.2 ∧ Key W e.1.1 a.1)
  letI (e : Weight) := decideAll W (fun f => e.1.2 = f.1.1 → Key W e.1.1 f.1.2)
  letI := decideAll W (fun e => e.1.1 ≠ e.1.2 ∧
    (Arc A e.1.1 e.1.2 ∨ ∃ a ∈ A, a.2 = e.1.2 ∧ Key W e.1.1 a.1) ∧
    ∀ f ∈ W, e.1.2 = f.1.1 → Key W e.1.1 f.1.2)
  unfold Closed
  infer_instance

private instance instDecidableValid (i : BusRoutingInstance) : Decidable (Valid i) := by
  letI := decideAll i.2.1 (fun a => a.1 < i.1 ∧ a.2 < i.1)
  letI := decideAll i.2.2.2.2.1 (fun e => e.1.1 < i.1 ∧ e.1.2 < i.1)
  unfold Valid
  infer_instance

private instance instDecidableRouteCheck (i : BusRoutingInstance) (c : Cert) :
    Decidable (RouteCheck i c) := by
  letI (p : List ℕ) (e : Weight) (r : Row) : Decidable (Match p e r) := by
    unfold Match
    infer_instance
  letI (r s : Row) : Decidable (Link r s) := by
    unfold Link
    infer_instance
  letI (r : Row) := decideAll c.2.2 (fun s => r.1 = s.1 → r.2.1 = s.2.1)
  letI := decideAll c.2.2 (fun r => ∀ s ∈ c.2.2, r.1 = s.1 → r.2.1 = s.2.1)
  unfold RouteCheck Walk BusRouting.Unique
  infer_instance

private def verify (x : Bits × Bits) : Bool :=
  match bitDecode (α := BusRoutingInstance) x.1, bitDecode (α := GridCert) x.2 with
  | some i, some c => decide (GridCheck i c.1.1 c.1.2 ∧ RouteCheck i c.2)
  | _, _ => false

private theorem poly_verify : IsPolyTime verify := by
  have i := (input (BusRoutingInstance × GridCert)).fst
  have c := (input (BusRoutingInstance × GridCert)).snd
  obtain ⟨g, hg, eg⟩ := (grid_test i c.fst.fst c.fst.snd).and (route_test i c.snd)
  have nat := polyDecodable_nat
  have edge := polyDecodable_prod nat nat
  have inst : PolyDecodable BusRoutingInstance := polyDecodable_prod nat (polyDecodable_prod
    (polyDecodable_list edge) (polyDecodable_prod nat (polyDecodable_prod nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod edge nat)) nat))))
  have row := polyDecodable_prod edge (polyDecodable_prod nat edge)
  have cert : PolyDecodable GridCert := polyDecodable_prod edge (polyDecodable_prod
    (polyDecodable_list nat) (polyDecodable_prod row (polyDecodable_list row)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have dec := IsPolyTime.combine Bool.and (inst _ hx) (cert _ hw)
  apply polyFromRaw (IsPolyTime.combine Bool.and dec ((polyPack hx hw).comp hg))
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  cases hx : bitDecode (α := BusRoutingInstance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := GridCert) w with
    | none => simp [verify, hx, hw]
    | some c =>
      have e := eg (delimit x ++ w) (i, c) (by simp [KAnonymity.bitDecode_pair, hx, hw])
      rw [Bool.eq_iff_iff]
      simpa [verify, hx, hw] using e

private theorem short_grid {x : Bits} {i : BusRoutingInstance} (hx : bitDecode x = some i)
    (hw : BusRouting.WellFormed i) {h w : ℕ} (hh : 0 < h) (hw' : 0 < w) (hn : i.1 = h * w)
    {q : List ℕ} (hl : q.length ≤ i.2.1.length) (hq : ∀ v ∈ q, v < i.1) :
    (bitEncode (((h, w), certificate q i.2.2.2.2.1 (routePath i q)) : GridCert)).length ≤
      73 * (x.length + 1) ^ 2 := by
  have hsize := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
  rw [Option.some.inj (decode_pair_fields hx).1] at hsize
  have hframe := length_frames x
  have hnSize : i.1.size ≤ x.length + 1 := by omega
  have hH : h.size ≤ x.length + 1 := (Nat.size_le_size (by
    rw [hn]; simpa using Nat.mul_le_mul_left h (show 1 ≤ w by omega))).trans hnSize
  have hW : w.size ≤ x.length + 1 := (Nat.size_le_size (by
    rw [hn]; simpa using Nat.mul_le_mul_right w (show 1 ≤ h by omega))).trans hnSize
  have hc := short hx hw hl hq (routePath i q)
  change (delimit (bitEncode (h, w)) ++ bitEncode (certificate q i.2.2.2.2.1
    (routePath i q))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  nlinarith

/-- **BUS ROUTING (minimization, grid) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem busRoutingMinGrid_mem_NP :
    busRoutingMinGridDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 73 * (Polynomial.X + 1) ^ 2, verify, poly_verify, fun x => ?_⟩
  cases hx : bitDecode (α := BusRoutingInstance) x with
  | none => simp [busRoutingMinGridDec, verify, hx]
  | some i =>
    simp only [busRoutingMinGridDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, h, w, hh, hw', hn, ha, hs, ht⟩, hf⟩
      obtain ⟨q, hl, hq, hc⟩ := route_complete hw hf
      refine ⟨bitEncode (((h, w), certificate q i.2.2.2.2.1 (routePath i q)) : GridCert), ?_, ?_⟩
      · simpa using short_grid hx hw hh hw' hn hl hq
      · exact (by simpa [verify, hx] using And.intro ((gridCheck_iff i h w).mpr
          ⟨hh, hw', hn, ha, hs, ht⟩) hc)
    · rintro ⟨b, -, hb⟩
      cases hd : bitDecode (α := GridCert) b with
      | none => simp [verify, hx, hd] at hb
      | some c =>
        obtain ⟨hg, hc⟩ : GridCheck i c.1.1 c.1.2 ∧ RouteCheck i c.2 := by
          simpa [verify, hx, hd] using hb
        obtain ⟨hw, hf⟩ := route_sound hc
        exact ⟨⟨hw, c.1.1, c.1.2, (gridCheck_iff _ _ _).mp hg⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.BusRoutingMinGrid
