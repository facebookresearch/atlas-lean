/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PairedDominationDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import Mathlib.Data.Finset.Preimage

/-!
# PAIRED DOMINATION is NP-complete

`MetaMathlibExt.Complexity.NPComplete.PairedDomination.pairedDomination_npComplete` proves
NP membership by polynomially bounded certificates recording matching partners, and NP-hardness
by a polynomial-time reduction from VERTEX COVER. The reduction adds a forced matched pair,
a partner for each original vertex, and a vertex for each edge that must be covered.

Source: T. W. Haynes and P. J. Slater, "Paired-domination in graphs", Networks 32(3) (1998),
199-206 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PairedDomination

open MetaMathlibExt.BitstringEncoding

private def Certificate (i : PairedDominationInstance) (ps : List (ℕ × ℕ)) : Prop :=
  ps.length ≤ i.2.2 ∧
    (∀ p ∈ ps, p.1 < i.1 ∧ p.2 < i.1 ∧ p.1 ≠ p.2 ∧
      (p ∈ i.2.1 ∨ p.swap ∈ i.2.1) ∧ p.swap ∈ ps ∧
      ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2) ∧
    ∀ v < i.1, ∃ p ∈ ps, p.1 ≠ v ∧ ((p.1, v) ∈ i.2.1 ∨ (v, p.1) ∈ i.2.1)

private theorem feasible_of_certificate {i : PairedDominationInstance}
    {ps : List (ℕ × ℕ)} (h : Certificate i ps) : PairedDominationFeasible i := by
  classical
  let S := Finset.univ.filter fun u : Fin i.1 => u.val ∈ ps.map Prod.fst
  have mem (u : Fin i.1) : u ∈ S ↔ u.val ∈ ps.map Prod.fst := by simp [S]
  let M : (Graph i).Subgraph :=
    { verts := ↑S
      Adj u v := (u.val, v.val) ∈ ps
      adj_sub := fun {u v} huv =>
        ⟨fun he => (h.2.1 _ huv).2.2.1 (congrArg Fin.val he), (h.2.1 _ huv).2.2.2.1⟩
      edge_vert := fun {u v} huv => (mem u).mpr (List.mem_map_of_mem huv)
      symm := ⟨fun _ _ huv => (h.2.1 _ huv).2.2.2.2.1⟩ }
  refine ⟨S, ?_, ?_, M, rfl, ?_⟩
  · have hc : S.card ≤ (ps.map Prod.fst).toFinset.card :=
      Finset.card_le_card_of_injOn Fin.val
        (fun u hu => List.mem_toFinset.mpr ((mem u).mp hu)) Fin.val_injective.injOn
    exact hc.trans ((List.toFinset_card_le _).trans (by simpa using h.1))
  · intro v
    obtain ⟨p, hp, hne, ha⟩ := h.2.2 v v.isLt
    let u : Fin i.1 := ⟨p.1, (h.2.1 p hp).1⟩
    exact Or.inr ⟨u, (mem u).mpr (List.mem_map_of_mem hp),
      fun he => hne (congrArg Fin.val he), ha⟩
  · intro u hu
    obtain ⟨p, hp, hpu⟩ := List.mem_map.mp ((mem u).mp hu)
    let v : Fin i.1 := ⟨p.2, (h.2.1 p hp).2.1⟩
    refine ⟨v, ?_, ?_⟩
    · change (u.val, p.2) ∈ ps
      simpa only [← hpu] using hp
    · intro w hw
      apply Fin.ext
      exact ((h.2.1 p hp).2.2.2.2.2 (u.val, w.val) hw hpu).symm

private theorem certificate_of_feasible {i : PairedDominationInstance}
    (h : PairedDominationFeasible i) :
    ∃ ps : List (ℕ × ℕ), Certificate i ps ∧ ps.length ≤ i.1 := by
  classical
  obtain ⟨S, hk, hd, M, hS, hm⟩ := h
  have hsMem (u : Fin i.1) (hu : u ∈ S) : u ∈ M.verts := by
    simpa only [hS, Finset.mem_coe] using hu
  let f (u : {u // u ∈ S}) : Fin i.1 := (hm (hsMem u.val u.property)).choose
  have hf (u : {u // u ∈ S}) : M.Adj u.val (f u) :=
    (hm (hsMem u.val u.property)).choose_spec.1
  have hmem (u : {u // u ∈ S}) : f u ∈ S := by
    simpa only [hS, Finset.mem_coe] using (hf u).snd_mem
  have hinv (u : {u // u ∈ S}) : f ⟨f u, hmem u⟩ = u.val :=
    hm.eq_of_adj_left (hf _) (hf u).symm
  let ps := S.attach.toList.map fun u => (u.val.val, (f u).val)
  have entry (u : {u // u ∈ S}) : (u.val.val, (f u).val) ∈ ps :=
    List.mem_map.mpr ⟨u, by simp, rfl⟩
  have size : ps.length = S.card := by simp [ps]
  refine ⟨ps, ⟨size ▸ hk, ?_, ?_⟩, size ▸ ?_⟩
  · intro p hp
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    have ha := M.adj_sub (hf u)
    refine ⟨u.val.isLt, (f u).isLt, ?_, ha.2, ?_, ?_⟩
    · exact fun he => ha.1 (Fin.ext he)
    · simpa only [Prod.swap_prod_mk, hinv] using entry ⟨f u, hmem u⟩
    · intro q hq he
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
      have huv : u = v := Subtype.ext (Fin.ext he)
      subst v
      rfl
  · intro v hv
    rcases hd ⟨v, hv⟩ with hs | ⟨u, hu, ha⟩
    · let u : {u // u ∈ S} := ⟨⟨v, hv⟩, hs⟩
      let w : {u // u ∈ S} := ⟨f u, hmem u⟩
      have ha := M.adj_sub (hf u).symm
      exact ⟨_, entry w, fun he => ha.1 (Fin.ext he), ha.2⟩
    · exact ⟨_, entry ⟨u, hu⟩, fun he => ha.1 (Fin.ext he), ha.2⟩
  · simpa using Finset.card_le_univ S

private theorem vertex_count_le {i : PairedDominationInstance}
    (h : PairedDominationFeasible i) : i.1 ≤ 2 * i.2.1.length := by
  obtain ⟨ps, hc, _⟩ := certificate_of_feasible h
  let endpoints := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset
  have cover : Finset.range i.1 ⊆ endpoints := by
    intro v hv
    obtain ⟨p, _, _, ha | ha⟩ := hc.2.2 v (Finset.mem_range.mp hv)
    · exact List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.mem_map_of_mem ha)))
    · exact List.mem_toFinset.mpr (List.mem_append.mpr (.inl (List.mem_map_of_mem ha)))
  have hc := (Finset.card_le_card cover).trans (List.toFinset_card_le _)
  simpa only [Finset.card_range, List.length_append, List.length_map, two_mul] using hc

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private theorem rawAll {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {l : α → List β} {f : α → β → Bool}
    (hl : PolyRaw l) (hf : PolyRaw fun p : α × β => f p.1 p.2) :
    PolyRaw fun a => (l a).all (f a) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp Bool.and PolyRaw.fst PolyRaw.snd)
    (Polynomial.C 1) (fun b l => by simp [PolyRaw.encode_bool])
  have he (bs : List Bool) (b : Bool) : bs.foldl Bool.and b = (b && bs.all id) := by
    induction bs generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  apply ((PolyRaw.const true).pair (hl.listMap hf) |>.comp hfold).congr
  intro a
  simp [he]

private theorem rawAny {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] {l : α → List β} {f : α → β → Bool}
    (hl : PolyRaw l) (hf : PolyRaw fun p : α × β => f p.1 p.2) :
    PolyRaw fun a => (l a).any (f a) := by
  have hfold := PolyRaw.foldl (PolyRaw.boolOp Bool.or PolyRaw.fst PolyRaw.snd)
    (Polynomial.C 1) (fun b l => by simp [PolyRaw.encode_bool])
  have he (bs : List Bool) (b : Bool) : bs.foldl Bool.or b = (b || bs.any id) := by
    induction bs generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.or_assoc]
  apply ((PolyRaw.const false).pair (hl.listMap hf) |>.comp hfold).congr
  intro a
  simp [he]

private abbrev Pairs := List (ℕ × ℕ)

private def occurs (es : Pairs) (p : ℕ × ℕ) : Bool :=
  es.any fun q => decide (p.1 = q.1) && decide (p.2 = q.2)

private theorem rawOccurs {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {es : α → Pairs} {p : α → ℕ × ℕ} (he : PolyRaw es) (hp : PolyRaw p) :
    PolyRaw fun a => occurs (es a) (p a) := by
  apply rawAny he
  exact PolyRaw.boolOp Bool.and
    (((PolyRaw.fst.comp hp).comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)
      |>.comp PolyRaw.natEq)
    (((PolyRaw.fst.comp hp).comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
      |>.comp PolyRaw.natEq)

private theorem occurs_iff (es : Pairs) (p : ℕ × ℕ) : occurs es p = true ↔ p ∈ es := by
  simp only [occurs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    ← Prod.ext_iff]
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩

private def arc (es : Pairs) (u v : ℕ) : Bool :=
  !decide (u = v) && (occurs es (u, v) || occurs es (v, u))

private theorem rawArc {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {es : α → Pairs} {u v : α → ℕ} (he : PolyRaw es) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun a => arc (es a) (u a) (v a) :=
  PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp (fun b _ => !b) (hu.pair hv |>.comp PolyRaw.natEq) (PolyRaw.const false))
    (PolyRaw.boolOp Bool.or (rawOccurs he (hu.pair hv)) (rawOccurs he (hv.pair hu)))

private theorem arc_iff (es : Pairs) (u v : ℕ) :
    arc es u v = true ↔ u ≠ v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  simp [arc, occurs_iff]

private def recordCheck (n : ℕ) (es ps : Pairs) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < n) && decide (p.2 < n) && arc es p.1 p.2 && occurs ps p.swap &&
    ps.all fun q => !decide (p.1 = q.1) || decide (p.2 = q.2)

private theorem rawRecord {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {n : α → ℕ} {es ps : α → Pairs} {p : α → ℕ × ℕ}
    (hn : PolyRaw n) (he : PolyRaw es) (hs : PolyRaw ps) (hp : PolyRaw p) :
    PolyRaw fun a => recordCheck (n a) (es a) (ps a) (p a) := by
  have ha := hp.comp PolyRaw.fst
  have hb := hp.comp PolyRaw.snd
  apply PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and (ha.pair hn |>.comp PolyRaw.natLt)
        (hb.pair hn |>.comp PolyRaw.natLt)) (rawArc he ha hb))
      (rawOccurs hs (hb.pair ha)))
  apply rawAll hs
  exact PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp (fun b _ => !b)
      ((PolyRaw.fst.comp ha).pair (PolyRaw.snd.comp PolyRaw.fst) |>.comp PolyRaw.natEq)
      (PolyRaw.const false))
    ((PolyRaw.fst.comp hb).pair (PolyRaw.snd.comp PolyRaw.snd) |>.comp PolyRaw.natEq)

private def dominationCheck (n : ℕ) (es ps : Pairs) : Bool :=
  (List.range (es ++ es).length).all fun v => !decide (v < n) ||
    ps.any fun p => arc es p.1 v

private theorem rawDomination {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {n : α → ℕ} {es ps : α → Pairs}
    (hn : PolyRaw n) (he : PolyRaw es) (hs : PolyRaw ps) :
    PolyRaw fun a => dominationCheck (n a) (es a) (ps a) := by
  apply rawAll ((he.append he).comp PolyRaw.rangeLength)
  apply PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp (fun b _ => !b)
      (PolyRaw.snd.pair (PolyRaw.fst.comp hn) |>.comp PolyRaw.natLt) (PolyRaw.const false))
  apply rawAny (PolyRaw.fst.comp hs)
  exact rawArc (PolyRaw.fst.comp (PolyRaw.fst.comp he))
    (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd)

private theorem rawGraph : PolyRaw fun q : GraphColoring.GraphColoringInstance × Pairs =>
    GraphColoring.Verification.ok q.1.1 q.1.2.2 q.1.2.1 q.2 := by
  open Cslib.Complexity.PolynomialEncoding.StreamScan in
  have h := (polyPair FrameLoop.polyFirstFrame FrameLoop.polyAfterFrame).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  refine ⟨_, h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro q
  change bitEncode (GraphColoring.Verification.gcCheck
    (FrameLoop.firstFrame (bitEncode q)) (FrameLoop.afterFrame (bitEncode q))) = _
  rw [PolyRaw.encode_prod q, FrameLoop.firstFrame_delimit, FrameLoop.afterFrame_delimit,
    GraphColoring.Verification.gcCheck, bitDecode_bitEncode, bitDecode_bitEncode]

private def evenCheck (k : ℕ) : Bool := decide (k % 2 = 0)

private theorem evenCheck_iff (k : ℕ) : evenCheck k = true ↔ Even k := by
  simp only [evenCheck, decide_eq_true_eq, Nat.even_iff]

private theorem rawEven : PolyRaw evenCheck := by
  exact (((PolyRaw.id.pair (PolyRaw.const 2)).comp BinaryNatArith.natMod_raw).pair
    (PolyRaw.const 0)).comp PolyRaw.natEq

private def check (q : PairedDominationInstance × (Pairs × Pairs)) : Bool :=
  let (i, cs, ps) := q
  GraphColoring.Verification.ok i.1 i.1 i.2.1 cs &&
    decide (0 < i.2.2) && evenCheck i.2.2 && !decide ((i.2.1 ++ i.2.1).length < i.1) &&
    !decide (i.2.2 < ps.length) && ps.all (recordCheck i.1 i.2.1 ps) &&
    dominationCheck i.1 i.2.1 ps

private theorem rawCheck : PolyRaw check := by
  have hn : PolyRaw fun q : PairedDominationInstance × (Pairs × Pairs) => q.1.1 :=
    PolyRaw.fst.comp PolyRaw.fst
  have he : PolyRaw fun q : PairedDominationInstance × (Pairs × Pairs) => q.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hk : PolyRaw fun q : PairedDominationInstance × (Pairs × Pairs) => q.1.2.2 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have hc : PolyRaw fun q : PairedDominationInstance × (Pairs × Pairs) => q.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have hs : PolyRaw fun q : PairedDominationInstance × (Pairs × Pairs) => q.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hnot {f : PairedDominationInstance × (Pairs × Pairs) → Bool} (h : PolyRaw f) :
      PolyRaw fun q => !(f q) := PolyRaw.boolOp (fun b _ => !b) h (PolyRaw.const false)
  have hgraph := ((hn.pair (he.pair hn)).pair hc).comp rawGraph
  have hpos := (PolyRaw.const 0 |>.pair hk).comp PolyRaw.natLt
  have hsize := hnot (((he.append he).comp PolyRaw.length).pair hn |>.comp PolyRaw.natLt)
  have hbudget := hnot (hk.pair (hs.comp PolyRaw.length) |>.comp PolyRaw.natLt)
  have hrecords := rawAll (f := fun q p => recordCheck q.1.1 q.1.2.1 q.2.2 p)
    hs (rawRecord (PolyRaw.fst.comp hn) (PolyRaw.fst.comp he)
      (PolyRaw.fst.comp hs) PolyRaw.snd)
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and hgraph hpos) (hk.comp rawEven)) hsize) hbudget) hrecords)
    (rawDomination hn he hs)

private theorem check_iff (i : PairedDominationInstance) (cs ps : Pairs) :
    check (i, cs, ps) = true ↔
      GraphColoring.Verification.ok i.1 i.1 i.2.1 cs = true ∧
      0 < i.2.2 ∧ Even i.2.2 ∧ i.1 ≤ 2 * i.2.1.length ∧ Certificate i ps := by
  have records : ps.all (recordCheck i.1 i.2.1 ps) = true ↔
      ∀ p ∈ ps, p.1 < i.1 ∧ p.2 < i.1 ∧ p.1 ≠ p.2 ∧
        (p ∈ i.2.1 ∨ p.swap ∈ i.2.1) ∧ p.swap ∈ ps ∧
        ∀ q ∈ ps, p.1 = q.1 → p.2 = q.2 := by
    simp only [List.all_eq_true, recordCheck, Bool.and_eq_true, decide_eq_true_eq,
      arc_iff, occurs_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      imp_iff_not_or, and_assoc, Prod.swap, Prod.mk.eta]
  have dom (hn : i.1 ≤ 2 * i.2.1.length) : dominationCheck i.1 i.2.1 ps = true ↔
      ∀ v < i.1, ∃ p ∈ ps, p.1 ≠ v ∧ ((p.1, v) ∈ i.2.1 ∨ (v, p.1) ∈ i.2.1) := by
    simp only [dominationCheck, List.all_eq_true, List.mem_range, List.length_append,
      List.any_eq_true, arc_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h v hv
      exact (h v (by omega)).resolve_left (not_not_intro hv)
    · intro h v _
      by_cases hv : v < i.1
      · exact Or.inr (h v hv)
      · exact Or.inl hv
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, evenCheck_iff,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.length_append, ← two_mul,
    records, and_assoc, Certificate]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hn => and_congr_right fun _ => and_congr_right fun _ => dom hn

private theorem check_sound {i : PairedDominationInstance} {cs ps : Pairs}
    (h : check (i, cs, ps) = true) : WellFormed i ∧ PairedDominationFeasible i := by
  obtain ⟨hg, hk, he, _, hc⟩ := (check_iff i cs ps).mp h
  refine ⟨⟨(GraphColoring.Verification.sound hg).1, ?_, hk, he⟩,
    feasible_of_certificate hc⟩
  intro v
  obtain ⟨p, hp, hne, ha⟩ := hc.2.2 v v.isLt
  refine ⟨⟨p.1, (hc.2.1 p hp).1⟩, ?_⟩
  exact ⟨fun hv => hne (congrArg Fin.val hv.symm), ha.symm⟩

private theorem check_complete {i : PairedDominationInstance}
    (hw : WellFormed i) (hf : PairedDominationFeasible i) :
    ∃ cs ps : Pairs, check (i, cs, ps) = true ∧ cs.length = i.2.1.length ∧
      ps.length ≤ 2 * i.2.1.length ∧
      (∀ p ∈ cs, p.1 < 2 * i.2.1.length ∧ p.2 < 2 * i.2.1.length) ∧
      ∀ p ∈ ps, p.1 < 2 * i.2.1.length ∧ p.2 < 2 * i.2.1.length := by
  have hn := vertex_count_le hf
  have coloring : GraphColoring.GraphColoringFeasible (i.1, i.2.1, i.1) :=
    ⟨SimpleGraph.Coloring.mk id fun h => h.1⟩
  obtain ⟨cs, hcs, hcl, hcb⟩ :=
    GraphColoring.Verification.complete (n := i.1) (K := i.1) (es := i.2.1) hw.1 coloring
  obtain ⟨ps, hp, hpl⟩ := certificate_of_feasible hf
  refine ⟨cs, ps, (check_iff i cs ps).mpr ⟨hcs, hw.2.2.1, hw.2.2.2, hn, hp⟩,
    hcl, hpl.trans hn, hcb, ?_⟩
  intro p h
  exact ⟨(hp.2.1 p h).1.trans_le hn, (hp.2.1 p h).2.1.trans_le hn⟩

private def verify (q : List Bool × List Bool) : Bool :=
  ((bitDecode (α := PairedDominationInstance) q.1).bind fun i =>
    (bitDecode (α := Pairs × Pairs) q.2).map fun c => check (i, c)).getD false

private theorem polyVerify : IsPolyTime verify := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ci := polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat)
  have dp := FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
  have di := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod dp FrameLoop.polyDecodable_nat)
  have hd := rawCheck.decodeElim (polyCanonical_prod ci (polyCanonical_prod cp cp))
    (FrameLoop.polyDecodable_prod di (FrameLoop.polyDecodable_prod dp dp)) false
  have hj : PolyRaw fun q : List Bool × List Bool => delimit q.1 ++ q.2 :=
    (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit)).append PolyRaw.snd
  convert hj.isPolyTime.comp hd using 1
  funext q
  change verify q = (bitDecode (α := PairedDominationInstance × (Pairs × Pairs))
    (delimit q.1 ++ q.2)).elim false check
  conv_rhs =>
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some]
  unfold verify
  cases bitDecode (α := PairedDominationInstance) q.1 <;>
    cases bitDecode (α := Pairs × Pairs) q.2 <;> rfl

private theorem pairedDomination_mem_NP : pairedDominationDec ∈ NP := by
  let bound : Polynomial ℕ := Polynomial.C 60 * (Polynomial.X + 1) ^ 2
  refine ⟨bound, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PairedDominationInstance) x with
  | none => simp [pairedDominationDec, verify, hx]
  | some i =>
    simp only [pairedDominationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, ps, hc, hcl, hpl, hcb, hpb⟩ := check_complete hw hf
      refine ⟨bitEncode (cs, ps), ?_, ?_⟩
      · have hm := decoded_middle_list_length_le hx
        have hs := GraphColoring.Verification.witness_length_le cs _ hcb
        have hp := GraphColoring.Verification.witness_length_le ps _ hpb
        rw [PolyRaw.encode_pair, List.length_append, length_delimit]
        simp only [bound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        rw [hcl] at hs
        have hp' := hp.trans (Nat.mul_le_mul_right (6 * (2 * i.2.1.length) + 3) hpl)
        nlinarith
      · simpa only [verify, hx, bitDecode_bitEncode, Option.bind_some, Option.map_some,
          Option.getD_some] using hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Pairs × Pairs) w with
      | none => simp [verify, hx, hw] at hv
      | some c =>
        apply check_sound (cs := c.1) (ps := c.2)
        simpa only [verify, hx, hw, Option.bind_some, Option.map_some, Option.getD_some] using hv

private def choiceEdges (n : ℕ) : Pairs := (List.range n).map fun v => (0, 3 + v)

private def mateEdges (n : ℕ) : Pairs := (List.range n).map fun v => (0, 3 + n + v)

private def pairEdges (n : ℕ) : Pairs := (List.range n).map fun v => (3 + v, 3 + n + v)

private def clientEdges (n : ℕ) (es : Pairs) (side : Bool) : Pairs :=
  es.zipIdx.map fun p => (3 + if side then p.1.2 else p.1.1, 3 + 2 * n + p.2)

private def reductionInstance (n k : ℕ) (es : Pairs) : PairedDominationInstance :=
  (3 + 2 * n + es.length,
    [(0, 1), (1, 2)] ++ choiceEdges n ++ mateEdges n ++ pairEdges n ++
      clientEdges n es false ++ clientEdges n es true,
    2 * (k + 1))

private theorem choiceEdges_mem (n a b : ℕ) :
    (a, b) ∈ choiceEdges n ↔ a = 0 ∧ 3 ≤ b ∧ b < 3 + n := by
  simp only [choiceEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    omega
  · rintro ⟨rfl, hb, hbn⟩
    exact ⟨b - 3, by omega, rfl, by omega⟩

private theorem mateEdges_mem (n a b : ℕ) :
    (a, b) ∈ mateEdges n ↔ a = 0 ∧ 3 + n ≤ b ∧ b < 3 + 2 * n := by
  simp only [mateEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    omega
  · rintro ⟨rfl, hb, hbn⟩
    exact ⟨b - (3 + n), by omega, rfl, by omega⟩

private theorem pairEdges_mem (n a b : ℕ) :
    (a, b) ∈ pairEdges n ↔ 3 ≤ a ∧ a < 3 + n ∧ b = a + n := by
  simp only [pairEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩
    omega
  · rintro ⟨ha, han, rfl⟩
    exact ⟨a - 3, by omega, by omega, by omega⟩

private theorem clientEdges_mem (n a b : ℕ) (es : Pairs) (side : Bool) :
    (a, b) ∈ clientEdges n es side ↔ ∃ j : Fin es.length,
      a = 3 + (if side then es[j].2 else es[j].1) ∧ b = 3 + 2 * n + j.val := by
  simp only [clientEdges, List.mem_map, List.mem_zipIdx_iff_getElem?,
    List.getElem?_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨p, j⟩, h, ha, hb⟩
    obtain ⟨hj, hp⟩ := h
    refine ⟨⟨j, hj⟩, ?_, hb.symm⟩
    change a = 3 + if side then es[j].2 else es[j].1
    rw [hp]
    exact ha.symm
  · rintro ⟨j, ha, hb⟩
    exact ⟨(es[j], j.val), ⟨j.isLt, rfl⟩, ha.symm, hb.symm⟩

private theorem reduction_edge (n k a b : ℕ) (es : Pairs) :
    (a, b) ∈ (reductionInstance n k es).2.1 ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
      (a = 0 ∧ 3 ≤ b ∧ b < 3 + n) ∨
      (a = 0 ∧ 3 + n ≤ b ∧ b < 3 + 2 * n) ∨
      (3 ≤ a ∧ a < 3 + n ∧ b = a + n) ∨
      ∃ j : Fin es.length, (a = 3 + es[j].1 ∨ a = 3 + es[j].2) ∧
        b = 3 + 2 * n + j.val := by
  simp only [reductionInstance, List.mem_append, List.mem_cons, List.not_mem_nil,
    Prod.mk.injEq, or_false, choiceEdges_mem, mateEdges_mem, pairEdges_mem, clientEdges_mem,
    Bool.false_eq_true, ↓reduceIte]
  aesop

private theorem reduction_edge_bounds {n k a b : ℕ} {es : Pairs}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (h : (a, b) ∈ (reductionInstance n k es).2.1) :
    a < b ∧ b < (reductionInstance n k es).1 := by
  change a < b ∧ b < 3 + 2 * n + es.length
  rcases (reduction_edge n k a b es).mp h with h | h | h | h | h | ⟨j, h, hb⟩
  all_goals first | omega | have := he es[j] (List.getElem_mem j.isLt); have := j.isLt; omega

private theorem reduction_adj {n k : ℕ} {es : Pairs}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (a b : Fin (reductionInstance n k es).1) :
    (Graph (reductionInstance n k es)).Adj a b ↔
      (a.val, b.val) ∈ (reductionInstance n k es).2.1 ∨
      (b.val, a.val) ∈ (reductionInstance n k es).2.1 := by
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro hab
    subst b
    rcases h with h | h <;> exact (reduction_edge_bounds he h).1.false

set_option maxHeartbeats 1200000 in
-- The certificate cases require a larger arithmetic-tactic budget.
private theorem cover_to_feasible {n k : ℕ} {es : Pairs}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (C : Finset ℕ) (hb : ∀ v ∈ C, v < n) (hk : C.card ≤ k)
    (hc : ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C) :
    PairedDominationFeasible (reductionInstance n k es) := by
  let ps : Pairs := [(0, 1), (1, 0)] ++
    C.toList.flatMap fun v => [(3 + v, 3 + n + v), (3 + n + v, 3 + v)]
  have mem (a b : ℕ) : (a, b) ∈ ps ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      ∃ v ∈ C, (a = 3 + v ∧ b = 3 + n + v) ∨ (a = 3 + n + v ∧ b = 3 + v) := by
    simp only [ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, Finset.mem_toList, Prod.mk.injEq]
    aesop
  have hlength : ps.length = 2 + 2 * C.card := by
    simp only [ps, List.length_append, List.length_cons, List.length_nil,
      List.length_flatMap, List.map_const', Finset.length_toList,
      List.sum_replicate, smul_eq_mul]
    omega
  apply feasible_of_certificate (ps := ps)
  refine ⟨?_, ?_, ?_⟩
  · change ps.length ≤ 2 * (k + 1)
    omega
  · rintro ⟨a, b⟩ hp
    have hp' := (mem a b).mp hp
    have hrev : (b, a) ∈ ps := by
      apply (mem b a).mpr
      rcases hp' with h | h | ⟨v, hv, h⟩
      · exact .inr (.inl ⟨h.2, h.1⟩)
      · exact .inl ⟨h.2, h.1⟩
      · exact .inr (.inr ⟨v, hv, h.elim (fun h => .inr ⟨h.2, h.1⟩)
          (fun h => .inl ⟨h.2, h.1⟩)⟩)
    have uniq : ∀ q ∈ ps, a = q.1 → b = q.2 := by
      rintro ⟨c, d⟩ hq hac
      have hq' := (mem c d).mp hq
      rcases hp' with h | h | ⟨v, hv, h⟩ <;>
        rcases hq' with g | g | ⟨w, hw, g⟩
      all_goals first
        | omega
        | have := hb _ hw; omega
        | have := hb _ hv; omega
        | have := hb _ hv; have := hb _ hw; omega
    have bounds : a < (reductionInstance n k es).1 ∧
        b < (reductionInstance n k es).1 ∧ a ≠ b := by
      change a < 3 + 2 * n + es.length ∧ b < 3 + 2 * n + es.length ∧ a ≠ b
      rcases hp' with h | h | ⟨v, hv, h⟩ <;> first | omega | have := hb _ hv; omega
    have edge : (a, b) ∈ (reductionInstance n k es).2.1 ∨
        (b, a) ∈ (reductionInstance n k es).2.1 := by
      rw [reduction_edge, reduction_edge]
      rcases hp' with h | h | ⟨v, hv, h⟩ <;> first | omega | have := hb _ hv; omega
    exact ⟨bounds.1, bounds.2.1, bounds.2.2, edge, hrev, uniq⟩
  · intro v hv
    change v < 3 + 2 * n + es.length at hv
    have use (a b : ℕ) (hp : (a, b) ∈ ps)
        (ha : (a, v) ∈ (reductionInstance n k es).2.1 ∨
          (v, a) ∈ (reductionInstance n k es).2.1) :
        ∃ p ∈ ps, p.1 ≠ v ∧ ((p.1, v) ∈ (reductionInstance n k es).2.1 ∨
          (v, p.1) ∈ (reductionInstance n k es).2.1) := by
      refine ⟨(a, b), hp, ?_, ha⟩
      rcases ha with ha | ha
      · exact (reduction_edge_bounds he ha).1.ne
      · exact (reduction_edge_bounds he ha).1.ne'
    by_cases hv0 : v = 0
    · apply use 1 0 ((mem 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩)))
      rw [reduction_edge, reduction_edge]
      omega
    by_cases hv2 : v = 2
    · apply use 1 0 ((mem 1 0).mpr (.inr (.inl ⟨rfl, rfl⟩)))
      rw [reduction_edge, reduction_edge]
      omega
    by_cases hsmall : v < 3 + 2 * n
    · apply use 0 1 ((mem 0 1).mpr (.inl ⟨rfl, rfl⟩))
      rw [reduction_edge, reduction_edge]
      omega
    let j : Fin es.length := ⟨v - (3 + 2 * n), by omega⟩
    have hj : v = 3 + 2 * n + j.val := by dsimp [j]; omega
    have hcover := hc es[j] (List.getElem_mem j.isLt)
    rcases hcover with hc | hc
    · apply use (3 + es[j].1) (3 + n + es[j].1)
        ((mem _ _).mpr (.inr (.inr ⟨_, hc, .inl ⟨rfl, rfl⟩⟩)))
      exact .inl ((reduction_edge ..).mpr
        (.inr (.inr (.inr (.inr (.inr ⟨j, .inl rfl, hj⟩))))))
    · apply use (3 + es[j].2) (3 + n + es[j].2)
        ((mem _ _).mpr (.inr (.inr ⟨_, hc, .inl ⟨rfl, rfl⟩⟩)))
      exact .inl ((reduction_edge ..).mpr
        (.inr (.inr (.inr (.inr (.inr ⟨j, .inr rfl, hj⟩))))))

private theorem matching_card_bound {V : Type} {G : SimpleGraph V}
    (M : G.Subgraph) (hm : M.IsMatching) (S A : Finset V) (hS : M.verts = ↑S)
    (hAS : A ⊆ S) (hA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (r : V) (hr : r ∈ S) (hrA : r ∉ A) (hrf : ∀ v, M.Adj r v → v ∉ A) :
    2 * A.card + 2 ≤ S.card := by
  classical
  let f (u : V) : V := if h : u ∈ M.verts then (hm h).choose else u
  have adj (u : V) (hu : u ∈ S) : M.Adj u (f u) := by
    have hv : u ∈ M.verts := by simpa only [hS, Finset.mem_coe] using hu
    simpa only [f, dite_eq_left hv] using (hm hv).choose_spec.1
  have closed (u : V) (hu : u ∈ S) : f u ∈ S := by
    simpa only [hS, Finset.mem_coe] using (adj u hu).snd_mem
  have inv (u : V) (hu : u ∈ S) : f (f u) = u :=
    hm.eq_of_adj_left (adj (f u) (closed u hu)) (adj u hu).symm
  have inj {u v : V} (hu : u ∈ S) (hv : v ∈ S) (he : f u = f v) : u = v := by
    simpa only [inv u hu, inv v hv] using congrArg f he
  have disjoint : Disjoint A (A.image f) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hv
    exact hA v hvA (f v) hu (M.adj_sub (adj v (hAS hvA)))
  have hfA : f r ∉ A := hrf _ (adj r hr)
  have hrB : r ∉ A.image f := by
    intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    have hf : f r = u := he ▸ inv u (hAS hu)
    exact hfA (hf.symm ▸ hu)
  have hfB : f r ∉ A.image f := by
    intro h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    exact hrA ((inj (hAS hu) hr he) ▸ hu)
  have hrne : r ≠ f r := (M.adj_sub (adj r hr)).ne
  have hcard : (A.image f).card = A.card :=
    Finset.card_image_iff.mpr fun u hu v hv he => inj (hAS hu) (hAS hv) he
  have sub : insert r (insert (f r) (A ∪ A.image f)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl | rfl | hu | hu
    · exact hr
    · exact closed r hr
    · exact hAS hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact closed v (hAS hv)
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [hrne, hrA, hrB]),
    Finset.card_insert_of_notMem (by simp [hfA, hfB]), Finset.card_union_of_disjoint disjoint,
    hcard] at count
  omega

set_option maxHeartbeats 1200000 in
-- The neighborhood cases require a larger arithmetic-tactic budget.
private theorem feasible_to_cover {n k : ℕ} {es : Pairs}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hf : PairedDominationFeasible (reductionInstance n k es)) :
    ∃ C : Finset ℕ, (∀ v ∈ C, v < n) ∧ C.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ C ∨ e.2 ∈ C := by
  classical
  let i := reductionInstance n k es
  let root : Fin i.1 := ⟨1, by simp [i, reductionInstance]; omega⟩
  let leaf : Fin i.1 := ⟨2, by simp [i, reductionInstance]; omega⟩
  have leafNeighbor (v : Fin i.1) (h : (Graph i).Adj leaf v) : v = root := by
    have h := (reduction_adj he leaf v).mp h
    rw [reduction_edge, reduction_edge] at h
    apply Fin.ext
    change v.val = 1
    dsimp only [leaf] at h
    rcases h with (h | h | h | h | h | ⟨j, h, h'⟩) |
      (h | h | h | h | h | ⟨j, h, h'⟩) <;> omega
  have rootNeighbor (v : Fin i.1) (h : (Graph i).Adj root v) : v.val = 0 ∨ v.val = 2 := by
    have h := (reduction_adj he root v).mp h
    rw [reduction_edge, reduction_edge] at h
    dsimp only [root] at h
    rcases h with (h | h | h | h | h | ⟨j, h, h'⟩) |
      (h | h | h | h | h | ⟨j, h, h'⟩) <;> omega
  have independent (u v : Fin i.1) (hu : 3 ≤ u.val ∧ u.val < 3 + n)
      (hv : 3 ≤ v.val ∧ v.val < 3 + n) : ¬ (Graph i).Adj u v := by
    intro h
    have h := (reduction_adj he u v).mp h
    rw [reduction_edge, reduction_edge] at h
    rcases h with (h | h | h | h | h | ⟨j, h, h'⟩) |
      (h | h | h | h | h | ⟨j, h, h'⟩) <;> omega
  have clientNeighbor (j : Fin es.length) (v u : Fin i.1)
      (hv : v.val = 3 + 2 * n + j.val) (h : (Graph i).Adj u v) :
      u.val = 3 + es[j].1 ∨ u.val = 3 + es[j].2 := by
    have h := (reduction_adj he u v).mp h
    rw [reduction_edge, reduction_edge] at h
    rcases h with (h | h | h | h | h | ⟨l, h, h'⟩) |
      (h | h | h | h | h | ⟨l, h, h'⟩)
    all_goals first
      | omega
      | have hlj : l = j := Fin.ext (by omega)
        subst l
        exact h
      | have hl := he es[l] (List.getElem_mem l.isLt)
        omega
  obtain ⟨S, hk, hd, M, hS, hm⟩ := hf
  have hr : root ∈ S := by
    rcases hd leaf with hl | ⟨u, hu, ha⟩
    · have hmleaf : leaf ∈ M.verts := by simpa only [hS, Finset.mem_coe] using hl
      obtain ⟨u, hu, _⟩ := hm hmleaf
      have hur := leafNeighbor u (M.adj_sub hu)
      simpa only [hur, hS, Finset.mem_coe] using hu.snd_mem
    · exact (leafNeighbor u ha.symm) ▸ hu
  let A := S.filter fun v => 3 ≤ v.val ∧ v.val < 3 + n
  have hA (v : Fin i.1) : v ∈ A ↔ v ∈ S ∧ 3 ≤ v.val ∧ v.val < 3 + n := by simp [A]
  have haS : A ⊆ S := Finset.filter_subset _ _
  have hcount := matching_card_bound M hm S A hS haS
    (fun u hu v hv => independent u v ((hA u).mp hu).2 ((hA v).mp hv).2)
    root hr (by simp [A, root]) (by
      intro v hv hmem
      have h := rootNeighbor v (M.adj_sub hv)
      have h' := ((hA v).mp hmem).2
      omega)
  let C := A.image fun v => v.val - 3
  refine ⟨C, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have := ((hA u).mp hu).2
    omega
  · have hc : C.card ≤ A.card := Finset.card_image_le
    change S.card ≤ 2 * (k + 1) at hk
    omega
  · intro e he'
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he'
    let z : Fin i.1 := ⟨3 + 2 * n + j, by dsimp [i, reductionInstance]; omega⟩
    have chosen : ∃ u ∈ S, (Graph i).Adj u z := by
      rcases hd z with hz | h
      · have hmz : z ∈ M.verts := by simpa only [hS, Finset.mem_coe] using hz
        obtain ⟨u, hu, _⟩ := hm hmz
        exact ⟨u, by simpa only [hS, Finset.mem_coe] using hu.snd_mem,
          (M.adj_sub hu).symm⟩
      · exact h
    obtain ⟨u, hu, huz⟩ := chosen
    have heval : es[(⟨j, hj⟩ : Fin es.length)] = e := hj'
    have hor := clientNeighbor ⟨j, hj⟩ z u rfl huz
    rw [heval] at hor
    have hb := he e he'
    have huA : u ∈ A := (hA u).mpr ⟨hu, by omega, by omega⟩
    have huC : u.val - 3 ∈ C := Finset.mem_image_of_mem _ huA
    rcases hor with hor | hor
    · exact .inl (by simpa only [hor, Nat.add_sub_cancel_left] using huC)
    · exact .inr (by simpa only [hor, Nat.add_sub_cancel_left] using huC)

set_option maxHeartbeats 1200000 in
-- The disjoint edge families require a larger arithmetic-tactic budget.
private theorem reduction_wellFormed {n k : ℕ} {es : Pairs}
    (he : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (reductionInstance n k es) := by
  have cn : (choiceEdges n).Nodup := (List.nodup_range (n := n)).map (by
    intro a b h
    have := congrArg Prod.snd h
    change 3 + a = 3 + b at this
    omega)
  have mn : (mateEdges n).Nodup := (List.nodup_range (n := n)).map (by
    intro a b h
    have := congrArg Prod.snd h
    change 3 + n + a = 3 + n + b at this
    omega)
  have pn : (pairEdges n).Nodup := (List.nodup_range (n := n)).map (by
    intro a b h
    have := congrArg Prod.fst h
    change 3 + a = 3 + b at this
    omega)
  have cln (side : Bool) : (clientEdges n es side).Nodup := by
    rw [← List.ofFn_get (clientEdges n es side), List.nodup_ofFn]
    intro a b h
    apply Fin.ext
    have hh := congrArg Prod.snd h
    change ((clientEdges n es side)[a.val]).2 = ((clientEdges n es side)[b.val]).2 at hh
    simp only [clientEdges, List.getElem_map, List.getElem_zipIdx] at hh
    omega
  have ends (j : Fin es.length) : es[j].1 < es[j].2 ∧ es[j].2 < n :=
    he es[j] (List.getElem_mem j.isLt)
  have nodup : (reductionInstance n k es).2.1.Nodup := by
    dsimp only [reductionInstance]
    rw [List.nodup_append, List.nodup_append, List.nodup_append,
      List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨⟨by decide, cn, ?_⟩, mn, ?_⟩, pn, ?_⟩, cln false, ?_⟩, cln true, ?_⟩
    all_goals
      rintro ⟨a, b⟩ ha _ hb rfl
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        choiceEdges_mem, mateEdges_mem, pairEdges_mem, clientEdges_mem,
        Bool.false_eq_true, ↓reduceIte] at ha hb
    · omega
    · omega
    · omega
    · obtain ⟨j, ha', hb'⟩ := hb
      have := ends j
      omega
    · obtain ⟨j, ha', hb'⟩ := hb
      have hj := ends j
      rcases ha with ha | ⟨l, ha, hb⟩
      · omega
      · have hlj : l = j := Fin.ext (by omega)
        subst l
        omega
  refine ⟨⟨nodup, ?_⟩, ?_, by simp [reductionInstance], ⟨k + 1, by
    simp only [reductionInstance]
    omega⟩⟩
  · intro e he'
    have h := reduction_edge_bounds he he'
    exact ⟨h.1.trans h.2, h.2, h.1.ne,
      fun hr => h.1.not_gt (reduction_edge_bounds he hr).1⟩
  · intro v
    have hv := v.isLt
    change v.val < 3 + 2 * n + es.length at hv
    have witness (u : ℕ) (hu : u < (reductionInstance n k es).1)
        (h : (u, v.val) ∈ (reductionInstance n k es).2.1 ∨
          (v.val, u) ∈ (reductionInstance n k es).2.1) :
        ∃ w, (Graph (reductionInstance n k es)).Adj v w :=
      ⟨⟨u, hu⟩, (reduction_adj he v ⟨u, hu⟩).mpr h.symm⟩
    by_cases hz : v.val = 0
    · apply witness 1 (by simp [reductionInstance]; omega)
      rw [reduction_edge, reduction_edge]
      omega
    by_cases ht : v.val = 2
    · apply witness 1 (by simp [reductionInstance]; omega)
      rw [reduction_edge, reduction_edge]
      omega
    by_cases hs : v.val < 3 + 2 * n
    · apply witness 0 (by simp [reductionInstance])
      rw [reduction_edge, reduction_edge]
      omega
    let j : Fin es.length := ⟨v.val - (3 + 2 * n), by omega⟩
    have he' := ends j
    apply witness (3 + es[j].1) (by dsimp only [reductionInstance]; omega)
    exact .inl ((reduction_edge ..).mpr (.inr (.inr (.inr (.inr (.inr
      ⟨j, .inl rfl, by dsimp only [j]; omega⟩))))))

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private theorem reduction_cover_iff {n k : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    PairedDominationFeasible (reductionInstance n k (edgesOfBits n bits)) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover ↑S := by
  classical
  have hb (e) (he : e ∈ edgesOfBits n bits) := edge_increasing he
  constructor
  · intro h
    obtain ⟨C, _, hc, hcover⟩ := feasible_to_cover hb h
    let T : Finset (Fin n) := C.preimage Fin.val Fin.val_injective.injOn
    have ht : T.card ≤ k := by
      rw [Finset.card_preimage]
      exact (Finset.card_filter_le _ _).trans hc
    obtain ⟨S, hTS, _, hS⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ T) ht (by simpa using hk)
    refine ⟨S, hS, ?_⟩
    intro u v huv
    have ordered (a b : Fin n) (hab : a < b) (ha : (toGraph n bits).Adj a b) :
        a ∈ S ∨ b ∈ S := by
      have he := (mem_edges hl hab b.isLt).mpr ha.2
      exact (hcover _ he).imp (fun h => hTS (Finset.mem_preimage.mpr h))
        (fun h => hTS (Finset.mem_preimage.mpr h))
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact ordered u v hlt huv
    · exact (ordered v u hgt huv.symm).symm
  · rintro ⟨S, hS, hcover⟩
    apply cover_to_feasible hb (S.image Fin.val)
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact u.isLt
    · exact Finset.card_image_le.trans hS.le
    · rintro ⟨a, b⟩ he
      have hab := hb (a, b) he
      have ha : (toGraph n bits).Adj ⟨a, hab.1.trans hab.2⟩ ⟨b, hab.2⟩ :=
        ⟨fun h => hab.1.ne (congrArg Fin.val h), (mem_edges hl hab.1 hab.2).mp he⟩
      exact (hcover ha).imp (Finset.mem_image_of_mem Fin.val)
        (Finset.mem_image_of_mem Fin.val)

private abbrev ReductionInput := (ℕ × Pairs × ℕ × ℕ) × List Bool

private def vertexLimit (q : ReductionInput) : ℕ := min q.1.1 q.2.length

private theorem rawLimit : PolyRaw vertexLimit := by
  have hn : PolyRaw fun q : ReductionInput => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have hx : PolyRaw fun q : ReductionInput => q.2.length := PolyRaw.snd.comp PolyRaw.length
  exact (PolyRaw.ite ((hn.pair hx).comp PolyRaw.natLt) hn hx).congr fun q => by
    simp only [vertexLimit, decide_eq_true_eq, Nat.min_def]
    split_ifs <;> omega

private theorem rawReduction : PolyRaw fun q : ReductionInput =>
    reductionInstance (vertexLimit q) q.1.2.2.1 q.1.2.1 := by
  have hn := rawLimit
  have hk : PolyRaw fun q : ReductionInput => q.1.2.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have he : PolyRaw fun q : ReductionInput => q.1.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hr : PolyRaw fun q : ReductionInput => List.range (vertexLimit q) :=
    hn.range Polynomial.X fun q => by
      have hx := PolyRaw.length_le_encode_list q.2
      rw [PolyRaw.encode_prod q, List.length_append, length_delimit]
      simp only [Polynomial.eval_X, vertexLimit]
      exact (Nat.min_le_right _ _).trans (by omega)
  have hthree := PolyRaw.const (α := ReductionInput) 3
  have hbase := hthree.natAdd ((PolyRaw.const 2).natMul hn)
  have hchoice : PolyRaw fun q : ReductionInput => choiceEdges (vertexLimit q) :=
    hr.listMap ((PolyRaw.const 0).pair ((PolyRaw.const 3).natAdd PolyRaw.snd))
  have hmate : PolyRaw fun q : ReductionInput => mateEdges (vertexLimit q) :=
    hr.listMap ((PolyRaw.const 0).pair
      (((PolyRaw.const 3).natAdd (PolyRaw.fst.comp hn)).natAdd PolyRaw.snd))
  have hpair : PolyRaw fun q : ReductionInput => pairEdges (vertexLimit q) :=
    hr.listMap (((PolyRaw.const 3).natAdd PolyRaw.snd).pair
      (((PolyRaw.const 3).natAdd (PolyRaw.fst.comp hn)).natAdd PolyRaw.snd))
  have hclient (side : Bool) : PolyRaw fun q : ReductionInput =>
      clientEdges (vertexLimit q) q.1.2.1 side := by
    apply (he.comp PolyRaw.zipIdx).listMap
    have ha : PolyRaw fun p : ReductionInput × ((ℕ × ℕ) × ℕ) =>
        if side then p.2.1.2 else p.2.1.1 :=
      PolyRaw.ite (PolyRaw.const side)
        (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd))
        (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))
    exact ((PolyRaw.const 3).natAdd ha).pair
      ((PolyRaw.fst.comp hbase).natAdd (PolyRaw.snd.comp PolyRaw.snd))
  have hhead := ((PolyRaw.const [(0, 1), (1, 2)]).append hchoice).append hmate
  have htail := ((hhead.append hpair).append (hclient false)).append (hclient true)
  exact (hbase.natAdd (he.comp PolyRaw.length)).pair
    (htail.pair ((PolyRaw.const 2).natMul (hk.natAdd (PolyRaw.const 1))))

private def reductionOutput (q : ReductionInput) : List Bool :=
  if q.1.1 < q.1.2.2.1 then [] else
    bitEncode (reductionInstance (vertexLimit q) q.1.2.2.1 q.1.2.1)

private theorem rawOutput : PolyRaw reductionOutput := by
  have hn : PolyRaw fun q : ReductionInput => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have hk : PolyRaw fun q : ReductionInput => q.1.2.2.1 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  have hcode : PolyRaw (bitEncode (α := PairedDominationInstance)) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  exact (PolyRaw.ite ((hn.pair hk).comp PolyRaw.natLt) (PolyRaw.const [])
    (rawReduction.comp hcode)).congr fun _ => by simp only [reductionOutput, decide_eq_true_eq]

private def reduce (x : List Bool) : List Bool :=
  (bitDecode (α := ReductionInput) (delimit (cliqueToDensest x) ++ bitEncode x)).elim []
    reductionOutput

private theorem polyReduce : IsPolyTime reduce := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have ci := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod cp (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have dp := FrameLoop.polyDecodable_list
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat)
  have di := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod dp
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat))
  exact (FrameLoop.polyPack
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode).comp
    (rawOutput.decodeElim (polyCanonical_prod ci (polyCanonical_list polyCanonical_bool))
      (FrameLoop.polyDecodable_prod di
        (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)) [])

private theorem reduce_reject {x : List Bool} (h : cliqueToDensest x = []) :
    reduce x = [] := by
  rw [reduce, h, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit]
  rfl

private theorem reduce_valid (k n : ℕ) (bits : List Bool)
    (hl : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) =
      if n < k then [] else bitEncode (reductionInstance n k (edgesOfBits n bits)) := by
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  unfold reduce
  simp only [cliqueToDensest, decodeKG_encodeKG, hl, ↓reduceIte]
  rw [← PolyRaw.encode_pair, bitDecode_bitEncode]
  simp only [Option.elim_some, reductionOutput, vertexLimit, Nat.min_eq_left hn]

private theorem reduction_correct (x : List Bool) :
    vertexCoverDec x = pairedDominationDec (reduce x) := by
  classical
  have empty : pairedDominationDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [reduce_reject (by simp only [cliqueToDensest, hx]), empty]
    exact kgDec_of_decodeKG_eq_none hx
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have heq := decodeKG_eq_some_iff.mp hx
    subst x
    by_cases hl : bits.length = (pairs n).length
    · rw [reduce_valid k n bits hl]
      apply Bool.eq_iff_iff.mpr
      rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
      split_ifs with hk
      · rw [empty, Bool.false_eq_true, iff_false]
        rintro ⟨S, hS, _⟩
        have h := Finset.card_le_univ S
        simp only [Fintype.card_fin, hS] at h
        omega
      · rw [pairedDominationDec, bitDecode_bitEncode, decide_eq_true_eq,
          and_iff_right (reduction_wellFormed (fun _ he => edge_increasing he))]
        exact (reduction_cover_iff hl (by omega)).symm
    · rw [reduce_reject (by simp only [cliqueToDensest, decodeKG_encodeKG, ite_eq_right hl]),
        empty]
      apply Bool.eq_false_iff.mpr
      intro h
      exact hl ((kgDec_encodeKG_eq_true.mp h).1)

/-- **PAIRED DOMINATION is NP-complete.** Source: Haynes and Slater (1998). -/
public theorem pairedDomination_npComplete :
    pairedDominationDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pairedDominationDec := by
  refine ⟨pairedDomination_mem_NP, fun L hL => ?_⟩
  obtain ⟨f, hf, hcorrect⟩ := vertexCoverDec_npHard L hL
  exact ⟨fun x => reduce (f x), hf.comp polyReduce,
    fun x => (hcorrect x).trans (reduction_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.PairedDomination
