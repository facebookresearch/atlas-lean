/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# MINIMUM EDGE-COST FLOW with capacities 2 and prices 0/1 belongs to NP

The certificate lists the endpoints, integral flow and price of each arc, in input order.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow)
open MinimumEdgeCostFlow
  (MinimumEdgeCostFlowInstance arcs capacity price MinimumEdgeCostFlowFeasible)
open DirectedTwoCommodityIntegralFlow (Reads Checks readSelf readConst unpack Entry Cert Field
  total passes checkPasses balanced balanced_all amount amount_mem amount_absent valid totals)

private abbrev Input := MinimumEdgeCostFlowInstance
private abbrev Arc := ℕ × ℕ × ℕ × ℕ

private def arcKey (a : Arc) : ℕ × ℕ := (a.1, a.2.1)

private abbrev source (i : Input) := i.2.2.1
private abbrev sink (i : Input) := i.2.2.2.1
private abbrev requirement (i : Input) := i.2.2.2.2.1
private abbrev budget (i : Input) := i.2.2.2.2.2

private def terminals (i : Input) : ℕ × ℕ × ℕ := (source i, sink i, requirement i)

private def matchesArc (a : Arc) (e : Entry) : Prop :=
  arcKey a = e.1 ∧ e.2.1 ≤ a.2.2.1 ∧ e.2.2 = a.2.2.2

private def supportPrice (C : Cert) : ℕ := total C (fun e => e.2.1 ≠ 0) (fun e => e.2.2)

private def accepts (i : Input) (C : Cert) : Prop :=
  WellFormed i ∧ List.Forall₂ matchesArc i.2.1 C ∧
    passes C (fun e => e.2.1) (terminals i) ∧ supportPrice C ≤ budget i

private instance instDecidableAccepts (i : Input) (C : Cert) : Decidable (accepts i C) := by
  letI : DecidableRel matchesArc := fun a e =>
    inferInstanceAs (Decidable (arcKey a = e.1 ∧ e.2.1 ≤ a.2.2.1 ∧ e.2.2 = a.2.2.2))
  letI : Decidable (List.Forall₂ matchesArc i.2.1 C) := decidable_of_iff
    (i.2.1.length = C.length ∧ ∀ p ∈ i.2.1.zip C, matchesArc p.1 p.2) (by
      rw [List.forall₂_iff_zip]
      simp only [Prod.forall])
  unfold accepts WellFormed MinimumEdgeCostFlow.WellFormed passes balanced
  infer_instance

private def verify (x : Bits × Bits) : Bool :=
  match bitDecode (α := Input) x.1, bitDecode (α := Cert) x.2 with
  | some i, some C => decide (accepts i C)
  | _, _ => false

/-! ### Polynomial-time verification -/

private theorem readsPair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : α → γ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => (f a, g a) := by
  obtain ⟨_, hp, ep⟩ := hf
  obtain ⟨_, hq, eq⟩ := hg
  exact ⟨_, polyPack hp hq, fun hx => unpack (ep hx) (eq hx)⟩

private theorem total_arcKey_eq_count (l : List Arc) (k : ℕ × ℕ) :
    total l (fun a => arcKey a = k) (fun _ => 1) = (l.map arcKey).count k := by
  simpa only [List.map_map, Function.comp_def, total, arcKey, DirectedTwoCommodityIntegralFlow.key]
    using! DirectedTwoCommodityIntegralFlow.countKey k (l.map fun a => (a.1, a.2.1, a.2.2.1))

private theorem wellFormedPoly {α : Type} [BitstringEncoding α] {f : α → Input}
    (hf : Reads f) : Checks fun a => WellFormed (f a) := by
  have hl := hf.snd.fst
  have hr := (readSelf (α := α × Arc)).snd
  have h₂ := (readSelf (α := (α × Arc) × Arc))
  have hkey {β : Type} [BitstringEncoding β] {g : β → Arc} (hg : Reads g) :
      Reads fun z => arcKey (g z) := readsPair hg.fst hg.snd.fst
  have tallies : Reads fun z : α × Arc => (((f z.1).2.1.map arcKey).count (arcKey z.2)) := by
    simp only [← total_arcKey_eq_count]
    exact (hl.inContext Arc).totalOf (P := fun z a => arcKey a = arcKey z.2)
      ((hkey h₂.snd).pairEq (hkey h₂.fst.snd))
      (polyConst (bitEncode (1 : ℕ)))
      (fun b => by change 1 ≤ b.length + 1; omega) (fun _ => bitDecode_bitEncode 1)
  have noDup := hl.all (p := fun a b => ((f a).2.1.map arcKey).count (arcKey b) = 1)
    (tallies.eq (readConst 1))
  have hn := hf.fst.inContext Arc
  have ends := hl.all (p := fun a b => b.1 < (f a).1 ∧ b.2.1 < (f a).1 ∧ b.1 ≠ b.2.1)
    ((hr.fst.lt hn).and ((hr.snd.fst.lt hn).and (hr.fst.eq hr.snd.fst).not))
  have caps := hl.all (p := fun _ b => 0 < b.2.2.1) ((readConst 0).lt hr.snd.snd.fst)
  have rows := hl.all (p := fun _ b => b.2.2.1 = 2 ∧ b.2.2.2 ≤ 1)
    ((hr.snd.snd.fst.eq (readConst 2)).and (hr.snd.snd.snd.le (readConst 1)))
  have hs := hf.snd.snd.fst
  have ht := hf.snd.snd.snd.fst
  have terminalsOk := (hs.lt hf.fst).and ((ht.lt hf.fst).and ((hs.eq ht).not.and
    (((readConst 0).lt hf.snd.snd.snd.snd.fst).and ((readConst 0).lt hf.snd.snd.snd.snd.snd))))
  simpa only [WellFormed, MinimumEdgeCostFlow.WellFormed, arcs, arcKey, List.nodup_iff_count_eq_one,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Nat.le_one_iff_eq_zero_or_eq_one, ne_eq] using!
    ((noDup.and ends).and (caps.and terminalsOk)).and rows

private theorem acceptsPoly : Checks fun z : Input × Cert => accepts z.1 z.2 := by
  have h := readSelf (α := Input × Cert)
  have hrow := readSelf (α := Arc × Entry)
  have hmatch : Checks fun z : Arc × Entry => matchesArc z.1 z.2 :=
    (readsPair hrow.fst.fst hrow.fst.snd.fst).pairEq hrow.snd.fst |>.and
      ((hrow.snd.snd.fst.le hrow.fst.snd.snd.fst).and
        (hrow.snd.snd.snd.eq hrow.fst.snd.snd.snd))
  have hi := h.fst.snd.snd
  have hterm : Reads fun z : Input × Cert => terminals z.1 :=
    readsPair hi.fst (readsPair hi.snd.fst hi.snd.snd.fst)
  have hflow : Field (fun e => e.2.1) :=
    ⟨_, polyAfterFrame.comp polyFirstFrame,
      fun b => by
        have h₁ := length_frames (afterFrame b)
        have h₂ := length_afterFrame_le b
        simp only [Function.comp_apply]
        omega,
      fun hx => (decode_pair_fields (decode_pair_fields hx).2).1⟩
  have hc := readSelf (α := (Input × Cert) × Entry)
  have hused : Checks fun z : (Input × Cert) × Entry => z.2.2.1 ≠ 0 :=
    (hc.snd.snd.fst.eq (readConst 0)).not
  have hprice : Reads fun z : Input × Cert => supportPrice z.2 := by
    unfold supportPrice
    have decodePrice {b : Bits} {e : Entry} (he : bitDecode b = some e) :
        bitDecode (afterFrame (afterFrame b)) = some e.2.2 :=
      (decode_pair_fields (decode_pair_fields he).2).2
    exact h.snd.totalOf (P := fun _ e => e.2.1 ≠ 0) hused
      (polyAfterFrame.comp polyAfterFrame)
      (fun b => ((length_afterFrame_le (afterFrame b)).trans (length_afterFrame_le b)).trans
        (Nat.le_succ _)) decodePrice
  exact (wellFormedPoly h.fst).and ((h.fst.snd.fst.both h.snd hmatch).and
    ((checkPasses h.snd hterm hflow).and (hprice.le hi.snd.snd.snd)))

private theorem verifyPoly : IsPolyTime verify := by
  obtain ⟨r, hr, er⟩ := acceptsPoly
  have hn := polyDecodable_nat
  have h₂ := polyDecodable_prod hn hn
  have h₄ := polyDecodable_prod hn (polyDecodable_prod hn h₂)
  have hi : PolyDecodable Input :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list h₄) h₄)
  have hc : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod h₂ h₂)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  apply polyFromRaw (combine Bool.and (polyDecodable_prod hi hc _ hp) (hp.comp hr))
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rw [decode_pair_isSome]
  simp only [undelimit_delimit, Option.isSome_some, Bool.true_and, firstFrame_delimit,
    afterFrame_delimit]
  cases hx : bitDecode (α := Input) x <;> cases hw : bitDecode (α := Cert) w <;>
    simp only [hx, hw, Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
      verify]
  exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_eq]; exact er (unpack hx hw))

/-! ### Correctness of the sparse certificate -/

private theorem lookupArc {i : Input} (hi : WellFormed i) {a : Arc} (ha : a ∈ i.2.1) :
    i.2.1.find? (fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)) = some a := by
  let p : Arc → Bool := fun b => decide (b.1 = a.1 ∧ b.2.1 = a.2.1)
  have hp : (i.2.1.find? p).isSome := List.find?_isSome.mpr ⟨a, ha, by simp [p]⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hp
  have he : p b = true := List.find?_some hb
  have hk : arcKey b = arcKey a := by
    simpa only [p, decide_eq_true_eq, arcKey, Prod.mk.injEq] using he
  rw [hb, List.inj_on_of_nodup_map hi.1.1.1 (List.mem_of_find?_eq_some hb) ha hk]

private theorem lookupArcAbsent {i : Input} {u v : ℕ} (h : (u, v) ∉ arcs i) :
    i.2.1.find? (fun a => decide (a.1 = u ∧ a.2.1 = v)) = none := by
  apply List.find?_eq_none.mpr
  intro a ha hk
  have he := of_decide_eq_true hk
  exact h (List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩)

private theorem aligned {i : Input} {C : Cert} (h : List.Forall₂ matchesArc i.2.1 C) :
    arcs i = C.map Prod.fst := by
  change i.2.1.map arcKey = C.map Prod.fst
  rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ h => h.1

private theorem pairedEntry {a : Arc} {l : List Arc} {C : Cert}
    (h : List.Forall₂ matchesArc l C) (ha : a ∈ l) : ∃ e ∈ C, matchesArc a e := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  have hj' : j < C.length := h.length_eq ▸ hj
  exact ⟨C[j], List.getElem_mem hj', h.get hj hj'⟩

private theorem certValid {i : Input} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ matchesArc i.2.1 C) : valid i.1 C := by
  intro e he
  have ha := hi.1.1.2 e.1 ((aligned hl).symm ▸ List.mem_map_of_mem he)
  exact ⟨ha.1, ha.2.1⟩

private def arcFee (e : Entry) : ℕ := if e.2.1 = 0 then 0 else e.2.2

private theorem pairSpec {i : Input} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ matchesArc i.2.1 C) (u v : Fin i.1) :
    amount C (fun e => e.2.1) u v ≤ capacity i u v ∧
      amount C arcFee u v = if amount C (fun e => e.2.1) u v = 0 then 0 else price i u v := by
  have hm := aligned hl
  by_cases h : (u.val, v.val) ∈ arcs i
  · obtain ⟨a, ha, hk⟩ := List.mem_map.mp h
    change arcKey a = (u.val, v.val) at hk
    obtain ⟨e, he, hkey, hcap, hprice⟩ := pairedEntry hl ha
    have nd : (C.map Prod.fst).Nodup := hm ▸ hi.1.1.1
    have hfind := lookupArc hi ha
    rw [show a.1 = u.val from congrArg Prod.fst hk,
      show a.2.1 = v.val from congrArg Prod.snd hk] at hfind
    rw [amount_mem nd _ he (hkey.symm.trans hk), amount_mem nd _ he (hkey.symm.trans hk)]
    simp only [capacity, price, hfind, Option.map_some, Option.getD_some, arcFee, hprice, and_true]
    exact hcap
  · rw [hm] at h
    simp [amount_absent _ h]

private theorem sumAmounts {n : ℕ} {C : Cert} (hc : valid n C) (w : Entry → ℕ) :
    (∑ u : Fin n, ∑ v : Fin n, amount C w u v) = (C.map w).sum := by
  induction C with
  | nil => simp [amount, total]
  | cons e C ih =>
    obtain ⟨hu, hv⟩ := hc e List.mem_cons_self
    have hkey (u v : Fin n) : e.1 = (u.val, v.val) ↔
        (⟨_, hu⟩ : Fin n) = u ∧ (⟨_, hv⟩ : Fin n) = v := by
      simp [Prod.ext_iff, Fin.ext_iff]
    simp only [amount, total, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    rw [ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))]
    simp [hkey, ite_and, Finset.sum_ite_eq]

private theorem supportPrice_eq {i : Input} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ matchesArc i.2.1 C) :
    (∑ u : Fin i.1, ∑ v : Fin i.1, if amount C (fun e => e.2.1) u v = 0
      then 0 else price i u v) = supportPrice C := by
  calc
    _ = ∑ u : Fin i.1, ∑ v : Fin i.1, amount C arcFee u v :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => (pairSpec hi hl u v).2.symm
    _ = _ := by
      rw [sumAmounts (certValid hi hl)]
      simp only [supportPrice, total, ne_eq, ite_not]
      rfl

private theorem flowSpec {i : Input} {C : Cert} (hi : WellFormed i)
    (hl : List.Forall₂ matchesArc i.2.1 C) (hs : source i < i.1) (ht : sink i < i.1) :
    let f : Fin i.1 → Fin i.1 → ℕ := amount C (fun e => e.2.1)
    (passes C (fun e => e.2.1) (terminals i) ∧ supportPrice C ≤ budget i) ↔
      IsFeasibleFlow (fun u v : Fin i.1 => (capacity i u v : ℝ)) ⟨source i, hs⟩ ⟨sink i, ht⟩
        (fun u v => (f u v : ℝ)) ∧
      (requirement i : ℝ) ≤ (∑ u, (f u ⟨sink i, ht⟩ : ℝ)) - ∑ v, (f ⟨sink i, ht⟩ v : ℝ) ∧
      (∑ u, ∑ v, if f u v = 0 then 0 else price i u v) ≤ budget i := by
  dsimp only
  have hc := certValid hi hl
  rw [passes, balanced_all hc, ← supportPrice_eq hi hl]
  simp only [IsFeasibleFlow, Nat.cast_nonneg, Nat.cast_le, Nat.cast_inj,
    le_sub_iff_add_le, ← Nat.cast_sum, ← Nat.cast_add, true_and, implies_true,
    fun u v => (pairSpec hi hl u v).1, ne_eq, Fin.ext_iff, balanced, terminals,
    (totals hc _ _).1, (totals hc _ _).2, and_assoc]

private theorem sound {i : Input} {C : Cert} (h : accepts i C) :
    WellFormed i ∧ MinimumEdgeCostFlowFeasible i := by
  obtain ⟨hi, hl, hf⟩ := h
  have hs := hi.1.2.2.1
  have ht := hi.1.2.2.2.1
  exact ⟨hi, hs, ht, amount C (fun e => e.2.1), (flowSpec hi hl hs ht).mp hf⟩

private def certificateEntry {i : Input} (f : Fin i.1 → Fin i.1 → ℕ) (a : Arc) : Entry :=
  (arcKey a, if h : a.1 < i.1 ∧ a.2.1 < i.1 then min (f ⟨a.1, h.1⟩ ⟨a.2.1, h.2⟩) 2 else 0,
    min a.2.2.2 1)

private theorem complete {i : Input} (hi : WellFormed i) (hf : MinimumEdgeCostFlowFeasible i) :
    ∃ f : Fin i.1 → Fin i.1 → ℕ, accepts i (i.2.1.map (certificateEntry f)) := by
  obtain ⟨hs, ht, f, hflow, hvalue, hcost⟩ := hf
  have hcap (u v : Fin i.1) : f u v ≤ capacity i u v := Nat.cast_le.mp (hflow.2.1 u v)
  let C := i.2.1.map (certificateEntry f)
  have row {a : Arc} (ha : a ∈ i.2.1) :
      ∃ (hu : a.1 < i.1) (hv : a.2.1 < i.1),
        certificateEntry f a = (arcKey a, f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩, a.2.2.2) ∧
        f ⟨a.1, hu⟩ ⟨a.2.1, hv⟩ ≤ a.2.2.1 := by
    have hends : a.1 < i.1 ∧ a.2.1 < i.1 := by
      obtain ⟨hu, hv, _⟩ := hi.1.1.2 (arcKey a) (List.mem_map_of_mem ha)
      exact ⟨hu, hv⟩
    have hb := hcap ⟨a.1, hends.1⟩ ⟨a.2.1, hends.2⟩
    have hc : f ⟨a.1, hends.1⟩ ⟨a.2.1, hends.2⟩ ≤ a.2.2.1 := by
      simpa only [capacity, lookupArc hi ha, Option.map_some, Option.getD_some] using hb
    have htwo := (hi.2 a ha).1
    have hone : a.2.2.2 ≤ 1 := Nat.le_one_iff_eq_zero_or_eq_one.mpr (hi.2 a ha).2
    refine ⟨hends.1, hends.2, ?_, hc⟩
    simp only [certificateEntry, dite_eq_left hends, min_eq_left (htwo ▸ hc), min_eq_left hone]
  have hl : List.Forall₂ matchesArc i.2.1 C := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro a ha
    obtain ⟨_, _, he, hb⟩ := row ha
    simp [he, matchesArc, hb]
  have readBack (u v : Fin i.1) : amount C (fun e => e.2.1) u v = f u v := by
    have hm := aligned hl
    by_cases ha : (u.val, v.val) ∈ arcs i
    · obtain ⟨a, h, hk⟩ := List.mem_map.mp ha
      change arcKey a = (u.val, v.val) at hk
      obtain ⟨hu, hv, he, _⟩ := row h
      have hm' : certificateEntry f a ∈ C := List.mem_map_of_mem h
      rw [amount_mem (hm ▸ hi.1.1.1) _ hm' (by rw [he]; exact hk), he]
      have eu : (⟨a.1, hu⟩ : Fin i.1) = u := Fin.ext (congrArg Prod.fst hk)
      have ev : (⟨a.2.1, hv⟩ : Fin i.1) = v := Fin.ext (congrArg Prod.snd hk)
      simp only [eu, ev]
    · have hb := hcap u v
      simp only [capacity, lookupArcAbsent ha, Option.map_none, Option.getD_none] at hb
      rw [amount_absent _ (hm ▸ ha), Nat.eq_zero_of_le_zero hb]
  refine ⟨f, hi, hl, (flowSpec hi hl hs ht).mpr ?_⟩
  simpa only [readBack] using And.intro hflow (And.intro hvalue hcost)

/-! ### Certificate length and membership -/

private def frameWeight (a : Arc) : ℕ := a.1.size + a.2.1.size + 2

private theorem frameWeight_le {b : Bits} {a : Arc} (hb : bitDecode b = some a) :
    frameWeight a ≤ b.length := by
  have sizeBound {s : Bits} {n : ℕ} (hs : bitDecode s = some n) : n.size ≤ 2 * s.length := by
    cases s with
    | nil =>
      have hn : n = 0 := (Option.some.inj hs).symm
      simp [hn]
    | cons hd tl =>
      have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (hd :: tl)
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, Option.some.inj hs] at h
      simp only [List.length_cons] at h ⊢
      omega
  obtain ⟨x, r, rfl, hx, hr⟩ := decoded_pair_parts hb
  obtain ⟨y, z, rfl, hy, _⟩ := decoded_pair_parts hr
  calc
    frameWeight a ≤ 2 * x.length + 2 * y.length + 2 :=
      Nat.add_le_add_right (Nat.add_le_add (sizeBound hx) (sizeBound hy)) 2
    _ ≤ _ := by simp only [List.length_append, length_delimit]; omega

private theorem frameLength {i : Input} (f : Fin i.1 → Fin i.1 → ℕ) (a : Arc) :
    (delimit (bitEncode (certificateEntry f a))).length ≤ 16 * frameWeight a := by
  have hflow : (certificateEntry f a).2.1 ≤ 2 := by
    change (if h : a.1 < i.1 ∧ a.2.1 < i.1 then min (f ⟨a.1, h.1⟩ ⟨a.2.1, h.2⟩) 2 else 0) ≤ 2
    split
    · exact Nat.min_le_right _ _
    · decide
  have h₁ : (certificateEntry f a).2.1.size ≤ 2 := (Nat.size_le_size hflow).trans (by decide)
  have h₂ : (certificateEntry f a).2.2.size ≤ 1 :=
    (Nat.size_le_size (Nat.min_le_right a.2.2.2 1)).trans (by decide)
  change (delimit (delimit (bitEncode (arcKey a)) ++
    bitEncode (certificateEntry f a).2)).length ≤ _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length,
    arcKey, frameWeight]
  omega

private theorem certificateLength {i : Input} (f : Fin i.1 → Fin i.1 → ℕ) {x : Bits}
    (hx : bitDecode x = some i) :
    (bitEncode (i.2.1.map (certificateEntry f))).length ≤ 16 * x.length := by
  obtain ⟨b, r, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨s, t, rfl, hs, _⟩ := decoded_pair_parts hr
  have hsum := sum_le_of_decode frameWeight (fun _ _ h => frameWeight_le h) hs
  have hcert (l : List Arc) :
      (l.map fun a => (delimit (bitEncode (certificateEntry f a))).length).sum ≤
        16 * (l.map frameWeight).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have h := frameLength f a
      simp only [List.map_cons, List.sum_cons]
      omega
  calc
    _ ≤ 16 * (i.2.1.map frameWeight).sum := by
      change (((i.2.1.map (certificateEntry f)).map bitEncode).map delimit).flatten.length ≤ _
      simpa only [List.length_flatten, List.map_map, Function.comp_def] using hcert i.2.1
    _ ≤ 16 * s.length := Nat.mul_le_mul_left _ hsum
    _ ≤ _ := by simp only [List.length_append, length_delimit]; omega

/-- **MINIMUM EDGE-COST FLOW belongs to NP with capacities `2` and prices `0`/`1`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumEdgeCostFlowTwoZeroOne_mem_NP :
    minimumEdgeCostFlowTwoZeroOneDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * Polynomial.X, verify, verifyPoly, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [minimumEdgeCostFlowTwoZeroOneDec, verify, hx]
  | some i =>
    simp only [minimumEdgeCostFlowTwoZeroOneDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hf⟩
      obtain ⟨f, hc⟩ := complete hi hf
      refine ⟨bitEncode (i.2.1.map (certificateEntry f)), by simpa using certificateLength f hx, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, hc]
    · rintro ⟨w, _, hw⟩
      cases hd : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hd] at hw
      | some C => exact sound (by simpa [verify, hx, hd] using hw)

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeCostFlowTwoZeroOne
