/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ShiftBriberyBordaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Algorithms.Lean.Online.ListUpdate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# SHIFT BRIBERY for Borda belongs to NP

Besides the shifts, the certificate supplies the prices paid and a table of points by candidate
and voter. Each entry can be checked locally against the original ranking. A candidate passed
by the preferred candidate loses one point; the preferred candidate gains the shift distance.

The verifier loops over certified lists of indices, not up to an arbitrary binary input.
With no voters it needs no table at all. For a nonempty electorate even one valid vote bounds
its width. To sum binary entries, read the target produced by the PARTITION reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open BordaManipulationTwoManipulators (IsVote bordaVector bordaScore)
open CoalitionalManipulationBorda (points score)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading an election and checking its tables on arbitrary decodable inputs -/

private abbrev Bits := List Bool

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- No canonicality assumption on the input or on an intermediate representation.
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ {s x}, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {s x}, bitDecode s = some x → (g s = true ↔ P x)

private theorem Reads.input : Reads (fun x : α => x) :=
  ⟨id, isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst, fun h => h⟩

private theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun hx => (decode_pair_fields (e hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun hx => (decode_pair_fields (e hx)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads (fun x : α × ℕ => f x.1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun hx => e (decode_pair_fields hx).1⟩

private theorem Reads.getD {f : α → List β} {i : α → ℕ} (h : Reads f) (hi : Reads i) (d : β) :
    Reads (fun x => (f x).getD (i x) d) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨j, hj, ej⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hj hg) (polyFrameAt hj hg) (polyConst (bitEncode d)), ?_⟩
  intro s x hx
  have e : decodeNat (j s) = i x := Option.some.inj (ej hx)
  dsimp only
  rw [frameLt_decode (eg hx), ← e]
  by_cases hl : decodeNat (j s) < (f x).length
  · rw [ite_eq_left (decide_eq_true hl), List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (eg hx) hl
  · simp [hl]

private theorem Reads.cons {a : α → ℕ} {f : α → List ℕ} (ha : Reads a) (hf : Reads f) :
    Reads (fun x => a x :: f x) := by
  obtain ⟨g, hg, eg⟩ := ha
  obtain ⟨j, hj, ej⟩ := hf
  refine ⟨_, polyPack hg hj, ?_⟩
  intro s x hx
  simp [decode_list_delimit, eg hx, ej hx]

private theorem Reads.sum {f : α → List ℕ} (h : Reads f) : Reads (fun x => (f x).sum) := by
  obtain ⟨g, hg, eg⟩ := h
  refine ⟨_, (hg.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    (polyField true false), ?_⟩
  intro s x hx
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, eg hx,
    Cslib.Complexity.Karp.encodeSS, field_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil]
  exact bitDecode_bitEncode _

private theorem Reads.add {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads (fun x => a x + b x) := by
  simpa using (ha.cons (hb.cons (Reads.const []))).sum

private theorem Reads.len {f : α → List β} (h : Reads f) : Reads (fun x => (f x).length) := by
  have ones : Reads (fun x => List.replicate (f x).length 1) := by
    obtain ⟨g, hg, e⟩ := h
    refine ⟨fun s => marks (delimit (bitEncode (1 : ℕ))) (g s), hg.comp (polyBlocks ..), ?_⟩
    intro s x hx
    have hd := e hx
    change (undelimitBlocks (g s)).bind (List.mapM bitDecode) = some (f x) at hd
    obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hd
    dsimp only
    rw [blocks_decode_sound hb, marks_frames, length_eq_of_mapM_eq_some bitDecode hm]
    convert bitDecode_bitEncode (List.replicate bs.length (1 : ℕ)) using 2
    change _ = (((List.replicate _ _).map bitEncode).map delimit).flatten
    rw [List.map_replicate, List.map_replicate]
  simpa using ones.sum

private theorem Reads.eq {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x = b x) := by
  obtain ⟨g, hg, eg⟩ := ha
  obtain ⟨j, hj, ej⟩ := hb
  refine ⟨_, polyNatEq hg hj, ?_⟩
  intro s x hx
  rw [decide_eq_true_iff, Option.some.inj (eg hx : some (decodeNat (g s)) = _),
    Option.some.inj (ej hx : some (decodeNat (j s)) = _)]

private theorem Reads.lt {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x < b x) := by
  obtain ⟨g, hg, eg⟩ := ha
  obtain ⟨j, hj, ej⟩ := hb
  refine ⟨_, polyNatLt hg hj, ?_⟩
  intro s x hx
  rw [decide_eq_true_iff, Option.some.inj (eg hx : some (decodeNat (g s)) = _),
    Option.some.inj (ej hx : some (decodeNat (j s)) = _)]

private theorem Tests.not {P : α → Prop} (h : Tests P) : Tests (fun x => ¬P x) := by
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, polyNotB hg, ?_⟩
  intro s x hx
  simp [← e hx]

private theorem Reads.le {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => a x ≤ b x) := by simpa using (hb.lt ha).not

private theorem Tests.and {P Q : α → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun x => P x ∧ Q x) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨j, hj, ej⟩ := k
  exact ⟨_, combine Bool.and hg hj,
    fun hx => Bool.and_eq_true_iff.trans (and_congr (eg hx) (ej hx))⟩

private theorem Tests.or {P Q : α → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun x => P x ∨ Q x) := by
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨j, hj, ej⟩ := k
  exact ⟨_, combine Bool.or hg hj, fun hx => Bool.or_eq_true_iff.trans (or_congr (eg hx) (ej hx))⟩

private theorem Tests.imp {P Q : α → Prop} (h : Tests P) (k : Tests Q) :
    Tests (fun x => P x → Q x) := by simpa only [imp_iff_not_or] using h.not.or k

private theorem Reads.all {f : α → List ℕ} {P : α × ℕ → Prop} (h : Reads f) (k : Tests P) :
    Tests (fun x => ∀ i ∈ f x, P (x, i)) := by
  classical
  obtain ⟨g, hg, eg⟩ := h
  obtain ⟨j, hj, ej⟩ := k
  refine ⟨_, polyAllF (P := fun c b => j (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hj)
    (isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst) hg, ?_⟩
  intro s x hx
  rw [allF_decode (Q := fun i => decide (P (x, i))) (eg hx)]
  · simp
  intro b i hi
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  apply ej
  change bitDecode (α := α × ℕ) (delimit s ++ b) = some (x, i)
  conv_lhs => whnf
  simp [hx, hi]

private theorem Reads.mem {i : α → ℕ} {f : α → List ℕ} (hi : Reads i) (hf : Reads f) :
    Tests (fun x => i x ∈ f x) := by
  have e := (hf.all (hi.up.eq (Reads.input (α := α × ℕ)).snd).not).not
  simpa [eq_comm] using e

private theorem Tests.branch {P Q R : α → Prop} [∀ x, Decidable (P x)] (h : Tests P)
    (k : Tests Q) (l : Tests R) : Tests (fun x => if P x then Q x else R x) := by
  simpa only [ite_prop_iff_and] using (h.imp k).and (h.not.imp l)

end

/-! ### Local tests on the proposed prices and scores -/

private abbrev Row := List ℕ × List ℕ
private abbrev Certificate := List ℕ × List ℕ × List ℕ × List ℕ × List (List ℕ)

-- Repetitions and order do not matter: the verifier only quantifies over this list.
private def covers (l : List ℕ) (n : ℕ) : Prop :=
  (n = 0 ∨ 0 ∈ l) ∧ ∀ i ∈ l, i < n ∧ (i + 1 = n ∨ i + 1 ∈ l)

private def rowOK (m p : ℕ) (cs : List ℕ) (w : Row) (k cost : ℕ) : Prop :=
  w.1.length = m ∧ (∀ d ∈ cs, d ∈ w.1) ∧ w.2.length < m ∧ w.1.getD w.2.length 0 = p ∧
    (∀ i ∈ cs, ∀ j ∈ cs, i < j → j < w.2.length → w.2.getD i 0 ≤ w.2.getD j 0) ∧
    k ≤ w.2.length ∧ cost = price w.2 k

private def pointsOK (m p : ℕ) (cs : List ℕ) (w : Row) (k d a : ℕ) : Prop :=
  ∀ r ∈ cs, w.1.getD r 0 = d →
    if d = p then a + r + 1 = m + k
    else if r < w.2.length ∧ w.2.length ≤ r + k then a + r + 2 = m
    else a + r + 1 = m

private def check (x : ShiftBriberyBordaInstance) (c : Certificate) : Prop :=
  let v := x.2.2.1
  let ks := c.2.2.1
  let costs := c.2.2.2.1
  let table := c.2.2.2.2
  x.2.1 < x.1 ∧ (v.length = 0 ∨
    covers c.1 v.length ∧ covers c.2.1 x.1 ∧ costs.length = v.length ∧
    (∀ i ∈ c.1, rowOK x.1 x.2.1 c.2.1 (v.getD i ([], [])) (ks.getD i 0) (costs.getD i 0)) ∧
    costs.sum ≤ x.2.2.2 ∧
    ∀ d ∈ c.2.1, (table.getD d []).length = v.length ∧
      (table.getD d []).sum ≤ (table.getD x.2.1 []).sum ∧
      ∀ i ∈ c.1, pointsOK x.1 x.2.1 c.2.1 (v.getD i ([], [])) (ks.getD i 0) d
        ((table.getD d []).getD i 0))

section

variable {α : Type} [BitstringEncoding α] {m p k d a : α → ℕ} {cs : α → List ℕ} {w : α → Row}

private theorem testsCovers (hc : Reads cs) (hm : Reads m) :
    Tests (fun x => covers (cs x) (m x)) := by
  have i := (Reads.input (α := α × ℕ)).snd
  have nxt := i.add (Reads.const 1)
  exact ((hm.eq (Reads.const 0)).or ((Reads.const 0).mem hc)).and
    (hc.all ((i.lt hm.up).and ((nxt.eq hm.up).or (nxt.mem hc.up))))

private theorem testsRow (hm : Reads m) (hp : Reads p) (hc : Reads cs) (hw : Reads w)
    (hk : Reads k) (ha : Reads a) :
    Tests (fun x => rowOK (m x) (p x) (cs x) (w x) (k x) (a x)) := by
  have i := (Reads.input (α := α × ℕ)).snd
  have j := (Reads.input (α := (α × ℕ) × ℕ)).snd
  have prices := hw.snd.up.up
  have sorted := hc.all (hc.up.all ((i.up.lt j).imp ((j.lt prices.len).imp
    ((prices.getD i.up 0).le (prices.getD j 0)))))
  have paid := ha.eq (((Reads.const 0).cons hw.snd).getD hk 0)
  exact (hw.fst.len.eq hm).and ((hc.all (i.mem hw.fst.up)).and ((hw.snd.len.lt hm).and
    (((hw.fst.getD hw.snd.len 0).eq hp).and (sorted.and ((hk.le hw.snd.len).and paid)))))

private theorem testsPoints (hm : Reads m) (hp : Reads p) (hc : Reads cs) (hw : Reads w)
    (hk : Reads k) (hd : Reads d) (ha : Reads a) :
    Tests (fun x => pointsOK (m x) (p x) (cs x) (w x) (k x) (d x) (a x)) := by
  have r := (Reads.input (α := α × ℕ)).snd
  have t := ha.up.add r
  have j := hw.snd.len.up
  have passed := (r.lt j).and (j.le (r.add hk.up))
  exact hc.all (((hw.fst.up.getD r 0).eq hd.up).imp ((hd.up.eq hp.up).branch
    ((t.add (Reads.const 1)).eq (hm.up.add hk.up)) (passed.branch
      ((t.add (Reads.const 2)).eq hm.up) ((t.add (Reads.const 1)).eq hm.up))))

end

private theorem testsCheck : Tests (fun q : ShiftBriberyBordaInstance × Certificate =>
    check q.1 q.2) := by
  have q := Reads.input (α := ShiftBriberyBordaInstance × Certificate)
  have m := q.fst.fst
  have p := q.fst.snd.fst
  have v := q.fst.snd.snd.fst
  have is := q.snd.fst
  have cs := q.snd.snd.fst
  have ks := q.snd.snd.snd.fst
  have costs := q.snd.snd.snd.snd.fst
  have table := q.snd.snd.snd.snd.snd
  have i := (Reads.input (α := (ShiftBriberyBordaInstance × Certificate) × ℕ)).snd
  have j := (Reads.input (α := ((ShiftBriberyBordaInstance × Certificate) × ℕ) × ℕ)).snd
  have rows := is.all (testsRow m.up p.up cs.up (v.up.getD i ([], [])) (ks.up.getD i 0)
    (costs.up.getD i 0))
  have col := table.up.getD i []
  have pts := is.up.all (testsPoints m.up.up p.up.up cs.up.up (v.up.up.getD j ([], []))
    (ks.up.up.getD j 0) i.up (col.up.getD j 0))
  have win := cs.all ((col.len.eq v.len.up).and ((col.sum.le (table.getD p []).sum.up).and pts))
  exact (p.lt m).and ((v.len.eq (Reads.const 0)).or ((testsCovers is v.len).and
    ((testsCovers cs m).and ((costs.len.eq v.len).and (rows.and
      ((costs.sum.le q.fst.snd.snd.snd).and win))))))

/-! ### Correctness of the local checks -/

private theorem covers_iff {l : List ℕ} {n : ℕ} : covers l n ↔ ∀ i, i ∈ l ↔ i < n := by
  constructor
  · intro h i
    refine ⟨fun hi => (h.2 i hi).1, ?_⟩
    induction i with
    | zero => exact fun h0 => h.1.resolve_left (by omega)
    | succ i ih =>
      intro hi
      exact (h.2 i (ih (by omega))).2.resolve_left (by omega)
  · intro h
    exact ⟨or_iff_not_imp_left.mpr fun hn => (h 0).2 (by omega), fun i hi =>
      ⟨(h i).1 hi, or_iff_not_imp_left.mpr fun he => (h _).2 (by have := (h i).1 hi; omega)⟩⟩

private theorem rowOK_iff {m p k cost : ℕ} {w : Row} {cs : List ℕ}
    (hc : ∀ i, i ∈ cs ↔ i < m) (hp : p < m) :
    rowOK m p cs w k cost ↔
      (IsVote m w.1 ∧ w.2.length = w.1.idxOf p ∧ w.2.Pairwise (· ≤ ·)) ∧
      k ≤ w.1.idxOf p ∧ cost = price w.2 k := by
  constructor
  · rintro ⟨hl, hin, hj, he, hmono, hk, ha⟩
    have hv : w.1.Perm (List.range m) :=
      ((List.subperm_of_subset List.nodup_range (show List.range m ⊆ w.1 from
        fun d hd => hin d ((hc d).2 (List.mem_range.mp hd)))).perm_of_length_le (by simp [hl])).symm
    have hn := hv.nodup_iff.mpr List.nodup_range
    rw [List.getD_eq_getElem _ _ (hj.trans_eq hl.symm)] at he
    have e : w.1.idxOf p = w.2.length := by rw [← he, hn.idxOf_getElem]
    refine ⟨⟨hv, e.symm, List.pairwise_iff_getElem.mpr ?_⟩, e.symm ▸ hk, ha⟩
    intro i j hi hj' hij
    simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj'] using
      hmono i ((hc i).2 (hi.trans hj)) j ((hc j).2 (hj'.trans hj)) hij hj'
  · rintro ⟨⟨hv, he, hs⟩, hk, ha⟩
    unfold IsVote at hv
    have hl : w.1.length = m := hv.length_eq.trans List.length_range
    have hj := List.idxOf_lt_length_iff.mpr (hv.mem_iff.mpr (List.mem_range.mpr hp))
    refine ⟨hl, fun d hd => hv.mem_iff.mpr (List.mem_range.mpr ((hc d).1 hd)), by omega,
      ?_, ?_, by omega, ha⟩
    · rw [he, List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
    · intro i _ j _ hij hj'
      rw [List.getD_eq_getElem _ _ (hij.trans hj'), List.getD_eq_getElem _ _ hj']
      exact List.pairwise_iff_getElem.mp hs i j _ _ hij

-- Inserting p leaves the prefix alone and increases all suffix indices by one.
private theorem insert_idx {u : List ℕ} {d p q : ℕ} (hd : d ∈ u) (hne : d ≠ p) :
    (u.take q ++ p :: u.drop q).idxOf d =
      if u.idxOf d < q then u.idxOf d else u.idxOf d + 1 := by
  have e := congrArg (List.idxOf d) (List.take_append_drop q u)
  by_cases h : d ∈ u.take q
  · rw [List.idxOf_append_of_mem h] at e ⊢
    simp [e, (List.mem_take_iff_idxOf_lt hd).mp h]
  · rw [List.idxOf_append_of_notMem h] at e ⊢
    rw [List.idxOf_cons_ne _ hne.symm]
    have := mt (List.mem_take_iff_idxOf_lt hd).mpr h
    simp only [this, ↓reduceIte, Nat.add_succ, e]

private theorem shifted_idx {v : List ℕ} {p d k : ℕ} (hn : v.Nodup) (hp : p ∈ v)
    (hd : d ∈ v) :
    (shift v p k).idxOf d = if d = p then v.idxOf p - k
      else if v.idxOf d < v.idxOf p ∧ v.idxOf p ≤ v.idxOf d + k then v.idxOf d + 1
      else v.idxOf d := by
  unfold shift
  by_cases h : d = p
  · subst d
    have hnot : p ∉ (v.erase p).take (v.idxOf p - k) :=
      fun he => hn.not_mem_erase (List.mem_of_mem_take he)
    have := List.idxOf_lt_length_iff.mpr hp
    rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, List.length_take,
      List.length_erase_of_mem hp]
    simp only [↓reduceIte]
    omega
  · rw [insert_idx ((List.mem_erase_of_ne h).mpr hd) h,
      Cslib.Algorithms.Lean.Online.ListUpdate.idxOf_erase hn h hd hp]
    have : v.idxOf d ≠ v.idxOf p := mt (List.idxOf_inj hd).mp h
    simp only [h, ↓reduceIte]
    split_ifs <;> omega

private theorem borda_points (m v d) :
    points (bordaVector m) v d = m - 1 - v.idxOf d := by
  unfold points bordaVector
  by_cases h : v.idxOf d < (List.range m).reverse.length
  · rw [List.getD_eq_getElem _ _ h, List.getElem_reverse, List.getElem_range, List.length_range]
  · rw [List.getD_eq_default _ _ (not_lt.mp h)]
    simp only [List.length_reverse, List.length_range] at h
    omega

private theorem pointsOK_iff {m p k d a : ℕ} {cs : List ℕ} {w : Row}
    (hc : ∀ i, i ∈ cs ↔ i < m) (hp : p < m) (hd : d < m) (hv : IsVote m w.1)
    (he : w.2.length = w.1.idxOf p) (hk : k ≤ w.1.idxOf p) :
    pointsOK m p cs w k d a ↔ a = points (bordaVector m) (shift w.1 p k) d := by
  unfold IsVote at hv
  have hn := hv.nodup_iff.mpr List.nodup_range
  have hp' := hv.mem_iff.mpr (List.mem_range.mpr hp)
  have hd' := hv.mem_iff.mpr (List.mem_range.mpr hd)
  have hl := hv.length_eq.trans List.length_range
  have hj := List.idxOf_lt_length_iff.mpr hp'
  have hr := List.idxOf_lt_length_iff.mpr hd'
  rw [borda_points, shifted_idx hn hp' hd']
  unfold pointsOK
  rw [he]
  constructor
  · intro h
    specialize h (w.1.idxOf d) ((hc _).2 (by omega)) (by
      rw [List.getD_eq_getElem _ _ hr, List.getElem_idxOf])
    split_ifs at h ⊢ <;> subst_vars <;> omega
  · intro h r hrc e
    have hr' := (hc r).1 hrc
    rw [List.getD_eq_getElem _ _ (hr'.trans_eq hl.symm)] at e
    have er : w.1.idxOf d = r := by rw [← e, hn.idxOf_getElem]
    subst r
    split_ifs at h ⊢ <;> subst_vars <;> omega

/-! ### Equivalence with the election problem -/

private def charges (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) : List ℕ :=
  List.ofFn fun i => price (x.2.2.1.get i).2 (k i)

private def column (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) (d : ℕ) : List ℕ :=
  List.ofFn fun i => points (bordaVector x.1) (shift (x.2.2.1.get i).1 x.2.1 (k i)) d

private theorem score_eq (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) (d : ℕ) :
    bordaScore x.1 (List.ofFn fun i => shift (x.2.2.1.get i).1 x.2.1 (k i)) d =
      (column x k d).sum := by
  simp [bordaScore, score, List.map_ofFn, Function.comp_def, column]

private theorem eq_ofFn {l : List ℕ} {n : ℕ} {f : Fin n → ℕ} (hl : l.length = n)
    (h : ∀ i : Fin n, l.getD i.val 0 = f i) : l = List.ofFn f := by
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  simpa only [List.getD_eq_getElem _ _ hi, List.getElem_ofFn] using h ⟨i, hl ▸ hi⟩

private theorem sound {x : ShiftBriberyBordaInstance} {c : Certificate} (h : check x c) :
    WellFormed x ∧ ShiftBriberyBordaFeasible x := by
  rcases h with ⟨hp, h0 | ⟨hi, hc, hl, rows, budget, win⟩⟩
  · have he : x.2.2.1 = [] := List.length_eq_zero_iff.mp h0
    refine ⟨⟨hp, by simp [he]⟩, fun _ => 0, fun _ => Nat.zero_le _, ?_, ?_⟩
    · have : IsEmpty (Voter x) := ⟨fun i => by have := i.isLt; omega⟩
      simp
    · intro d _
      rw [List.ofFn_eq_nil_iff.mpr h0]
      simp [bordaScore, score]
  have indices := covers_iff.mp hi
  have candidates := covers_iff.mp hc
  let k : Voter x → ℕ := fun i => c.2.2.1.getD i.val 0
  have valid (i : Voter x) := (rowOK_iff candidates hp).mp
    (rows i.val ((indices _).2 i.isLt))
  have hv (i : Voter x) := List.getD_eq_getElem x.2.2.1 ([], []) i.isLt
  simp only [hv] at valid
  have prices : c.2.2.2.1 = charges x k := eq_ofFn hl fun i => (valid i).2.2
  have scores (d : ℕ) (hd : d < x.1) : c.2.2.2.2.getD d [] = column x k d := by
    obtain ⟨len, _, pts⟩ := win d ((candidates d).2 hd)
    apply eq_ofFn len
    intro i
    have hh := pts i.val ((indices _).2 i.isLt)
    rw [List.getD_eq_getElem _ _ i.isLt] at hh
    exact (pointsOK_iff candidates hp hd (valid i).1.1 (valid i).1.2.1 (valid i).2.1).mp hh
  refine ⟨⟨hp, ?_⟩, k, fun i => (valid i).2.1, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hw
    exact (valid i).1
  · rw [prices, charges, List.sum_ofFn] at budget
    exact budget
  · intro d hd
    rw [score_eq, score_eq, ← scores d hd, ← scores _ hp]
    exact (win d ((candidates d).2 hd)).2.1

private def certificate (x : ShiftBriberyBordaInstance) (k : Voter x → ℕ) : Certificate :=
  (List.range x.2.2.1.length, List.range x.1, List.ofFn k, charges x k,
    List.ofFn fun d : Fin x.1 => column x k d.val)

private theorem complete {x : ShiftBriberyBordaInstance} (hw : WellFormed x)
    {k : Voter x → ℕ} (hk : ∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1)
    (hb : (charges x k).sum ≤ x.2.2.2)
    (hwin : ∀ d < x.1, (column x k d).sum ≤ (column x k x.2.1).sum) :
    check x (certificate x k) := by
  have cov (n : ℕ) := covers_iff.mpr (fun i => List.mem_range (m := i) (n := n))
  have valid (i : Voter x) := hw.2 _ (List.get_mem x.2.2.1 i)
  have tab (d : ℕ) (hd : d < x.1) :
      (List.ofFn fun d : Fin x.1 => column x k d.val).getD d [] = column x k d := by
    simp [List.getD_eq_getElem?_getD, hd]
  refine ⟨hw.1, Or.inr ⟨cov _, cov _, List.length_ofFn, ?_, hb, ?_⟩⟩
  · intro i hi
    let j : Voter x := ⟨i, List.mem_range.mp hi⟩
    have h := (rowOK_iff (covers_iff.mp (cov _)) hw.1).mpr
      ⟨valid j, hk j, (rfl : price (x.2.2.1.get j).2 (k j) = _)⟩
    simpa [certificate, charges, List.getD_eq_getElem?_getD, j, j.isLt] using h
  · intro d hd
    have hd' : d < x.1 := List.mem_range.mp hd
    dsimp only [certificate]
    rw [tab d hd', tab _ hw.1]
    refine ⟨List.length_ofFn, hwin d hd', ?_⟩
    intro i hi
    let j : Voter x := ⟨i, List.mem_range.mp hi⟩
    have h := (pointsOK_iff (covers_iff.mp (cov _)) hw.1 hd' (valid j).1 (valid j).2.1
      (hk j) (a := points (bordaVector x.1) (shift (x.2.2.1.get j).1 x.2.1 (k j)) d)).mpr rfl
    simpa [column, List.getD_eq_getElem?_getD, j, j.isLt] using h

/-! ### Size of a certificate for a nonempty electorate -/

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X + 1
  let u := n * (Polynomial.C 2 * n + 1)
  Polynomial.C 8 * u + Polynomial.C 4 + n * (Polynomial.C 2 * u + 1)

private theorem certificate_bound {s : Bits} {x : ShiftBriberyBordaInstance}
    (hx : bitDecode s = some x) (hw : WellFormed x) (hne : x.2.2.1.length ≠ 0)
    {k : Voter x → ℕ} (hk : ∀ i, k i ≤ (x.2.2.1.get i).1.idxOf x.2.1)
    (hb : (charges x k).sum ≤ x.2.2.2) :
    (bitEncode (certificate x k)).length ≤ bound.eval s.length := by
  let n := s.length + 1
  let u := n * (2 * n + 1)
  have rest := (decode_pair_fields (decode_pair_fields hx).2).2
  have hraw := (decode_pair_fields rest).1
  have hlen := length_frames (afterFrame (afterFrame s))
  have h1 := length_afterFrame_le s
  have h2 := length_afterFrame_le (afterFrame s)
  have hn : x.2.2.1.length < n := by
    have : x.2.2.1.length ≤ (firstFrame (afterFrame (afterFrame s))).length :=
      decoded_list_length_le hraw
    omega
  have hv (i : Voter x) := (hw.2 _ (List.get_mem x.2.2.1 i)).1
  have hm : x.1 < n := by
    let i : Voter x := ⟨0, by omega⟩
    have htotal := sum_le_of_decode (fun w : Row => w.1.length)
      (fun _ _ h => decoded_fst_list_length_le h) hraw
    have hi : (x.2.2.1.get i).1.length ≤ (firstFrame (afterFrame (afterFrame s))).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun w : Row => w.1.length)
        (List.get_mem x.2.2.1 i))).trans htotal
    have he := (show (x.2.2.1.get i).1.Perm (List.range x.1) from hv i).length_eq
    rw [List.length_range] at he
    rw [he] at hi
    omega
  have hbudget : x.2.2.2.size ≤ n := by
    have e : decodeNat (afterFrame (afterFrame (afterFrame s))) = x.2.2.2 :=
      Option.some.inj (decode_pair_fields rest).2
    have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le
      (afterFrame (afterFrame (afterFrame s)))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, e] at h
    omega
  have hr (j : ℕ) (hj : j < n) : (bitEncode (List.range j)).length ≤ u :=
    bounded_nat_list_encode_length_le _ n (by simpa using hj.le)
      (fun _ h => (List.mem_range.mp h).trans hj)
  have hks : (bitEncode (List.ofFn k)).length ≤ u := by
    apply bounded_nat_list_encode_length_le _ n (by simpa using hn.le)
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hl := (show (x.2.2.1.get i).1.Perm (List.range x.1) from hv i).length_eq
    rw [List.length_range] at hl
    exact (hk i).trans_lt (List.idxOf_le_length.trans_lt (hl.trans_lt hm))
  have hcost : (bitEncode (charges x k)).length ≤ u := by
    refine (list_nat_encode_length_le _ n (fun _ ha =>
      (Nat.size_le_size ((List.le_sum_of_mem ha).trans hb)).trans hbudget)).trans ?_
    exact Nat.mul_le_mul_right _ (by simpa [charges] using hn.le)
  let cols := List.ofFn fun d : Fin x.1 => column x k d.val
  have hcols : (bitEncode cols).length ≤ n * (2 * u + 1) := by
    change ((cols.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten]
    refine (List.sum_le_length_nsmul _ (2 * u + 1) ?_).trans ?_
    · intro z hz
      simp only [List.mem_map, cols, List.mem_ofFn] at hz
      obtain ⟨_, ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hz
      rw [length_delimit]
      have he : (bitEncode (column x k d.val)).length ≤ u := by
        apply bounded_nat_list_encode_length_le _ n (by simpa [column] using hn.le)
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        rw [borda_points]
        omega
      omega
    · simpa [cols] using Nat.mul_le_mul_right (2 * u + 1) hm.le
  change (delimit (bitEncode (List.range x.2.2.1.length)) ++
    (delimit (bitEncode (List.range x.1)) ++ (delimit (bitEncode (List.ofFn k)) ++
    (delimit (bitEncode (charges x k)) ++ bitEncode cols)))).length ≤ _
  simp only [List.length_append, length_delimit, bound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  change _ ≤ 8 * u + 4 + n * (2 * u + 1)
  have hrn := hr _ hn
  have hrm := hr _ hm
  omega

/-! ### The bitstring verifier -/

private theorem verifier : ∃ r : Bits × Bits → Bool, IsPolyTime r ∧ ∀ s w,
    r (s, w) = true ↔ ∃ x c, bitDecode s = some x ∧ bitDecode w = some c ∧ check x c := by
  obtain ⟨test, ht, he⟩ := testsCheck
  let input := ShiftBriberyBordaInstance × Certificate
  have ns := polyDecodable_list polyDecodable_nat
  have inst : PolyDecodable ShiftBriberyBordaInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod ns ns)) polyDecodable_nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod ns (polyDecodable_prod ns
    (polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_list ns))))
  let r := fun b : Bits => (bitDecode (α := input) b).isSome && test b
  have h : IsPolyTime unframeBits := polyBlocks ..
  have pack := polyPack ((polyField true false).comp h) ((polyField false true).comp h)
  refine ⟨fun q => r (delimit q.1 ++ q.2), polyFromRaw
    (combine Bool.and (polyDecodable_prod inst cert _ pack) (pack.comp ht)) ?_, ?_⟩
  · intro q
    have eq : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
    simp [eq, field_delimit, unframeBits_encode, r, input]
  · intro s w
    constructor
    · intro hyes
      obtain ⟨ok, yes⟩ := Bool.and_eq_true_iff.mp hyes
      obtain ⟨⟨x, c⟩, hd⟩ := Option.isSome_iff_exists.mp ok
      obtain ⟨p, q, hpq, hx, hc⟩ := decoded_pair_parts hd
      have e := congrArg undelimit hpq
      simp only [undelimit_delimit, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨x, c, hx, hc, (he hd).mp yes⟩
    · rintro ⟨x, c, hx, hc, hcheck⟩
      have hd : bitDecode (delimit s ++ w) = some (x, c) := by
        conv_lhs => whnf
        simp [hx, hc]
      exact Bool.and_eq_true_iff.mpr ⟨Option.isSome_iff_exists.mpr ⟨_, hd⟩, (he hd).mpr hcheck⟩

/-- **SHIFT BRIBERY for Borda belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem shiftBriberyBorda_mem_NP :
    shiftBriberyBordaDec ∈ Cslib.Complexity.NP := by
  obtain ⟨r, hr, spec⟩ := verifier
  refine ⟨bound, r, hr, fun s => ?_⟩
  constructor
  · intro h
    unfold shiftBriberyBordaDec at h
    cases hx : bitDecode (α := ShiftBriberyBordaInstance) s with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, decide_eq_true_iff] at h
      obtain ⟨hw, k, hk, hb, hwin⟩ := h
      by_cases h0 : x.2.2.1.length = 0
      · let c : Certificate := ([], [], [], [], [])
        refine ⟨bitEncode c, ?_, (spec _ _).mpr ⟨x, c, hx, bitDecode_bitEncode _, hw.1, .inl h0⟩⟩
        change 4 ≤ _
        simp only [bound, Polynomial.eval_add, Polynomial.eval_C]
        omega
      have budget : (charges x k).sum ≤ x.2.2.2 := by rwa [charges, List.sum_ofFn]
      simp only [score_eq] at hwin
      exact ⟨_, certificate_bound hx hw h0 hk budget, (spec _ _).mpr
        ⟨x, _, hx, bitDecode_bitEncode _, complete hw hk budget hwin⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨x, c, hx, _, hc⟩ := (spec _ _).mp hw
    simp [shiftBriberyBordaDec, hx, (sound hc).1, (sound hc).2]

end MetaMathlibExt.Complexity.NPComplete.ShiftBriberyBorda
