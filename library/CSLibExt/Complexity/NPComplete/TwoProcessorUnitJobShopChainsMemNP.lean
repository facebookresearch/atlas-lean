/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Chain

/-!
# Two-processor unit job shop with chains belongs to NP

Each certificate row names a job by an increasing label and lists its (processor, start time)
slots in task order. The labels distinguish rows even when the jobs are identical. Within a row,
times increase strictly; between differently labelled rows, no slot may be shared. For each arc
we compare every slot of its source with every slot of its target. This also rules out cycles,
since every job has a first task. Neither the certificate nor the verifier enumerates the time
horizon: times are binary numbers compared directly on the decoded payloads.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open JobShopScheduling (Task taskProcessor taskLength)

private abbrev Row := ℕ × List (ℕ × ℕ)
private abbrev Instance := TwoProcessorUnitJobShopChainsInstance

private def Fits (D : ℕ) (t s : ℕ × ℕ) : Prop :=
  t.1 = 1 ∧ 0 < t.2 ∧ t.2 < 3 ∧ t.2 = s.1 ∧ s.2 < D

private def RowOk (D : ℕ) (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  job ≠ [] ∧ (job.IsChain fun a b => a.2 ≠ b.2) ∧
    (r.2.IsChain fun a b => a.2 < b.2) ∧ List.Forall₂ (Fits D) job r.2

private def ArcOk (C : List Row) (a : ℕ × ℕ) : Prop :=
  ∃ (h : a.1 < C.length) (k : a.2 < C.length),
    ∀ s ∈ C[a.1].2, ∀ t ∈ C[a.2].2, s.2 < t.2

private def Check (i : Instance) (C : List Row) : Prop :=
  i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ List.Forall₂ (RowOk i.1.2.2) i.1.2.1 C ∧
    (C.IsChain fun a b => a.1 < b.1) ∧
    (∀ r ∈ C, ∀ q ∈ C, r.1 = q.1 ∨ ∀ s ∈ r.2, ∀ t ∈ q.2, s ≠ t) ∧
    (∀ a ∈ i.2, ArcOk C a) ∧
    ∀ a ∈ i.2, ∀ b ∈ i.2, a.1 = b.1 ↔ a.2 = b.2

private theorem increasing {α : Type} {l : List α} (f : α → ℕ)
    (h : l.IsChain fun a b => f a < f b) : StrictMono (fun k => f (l.get k)) := by
  have : Trans (fun a b => f a < f b) (fun a b => f a < f b) (fun a b => f a < f b) :=
    ⟨fun hab hbc => lt_trans hab hbc⟩
  exact fun _ _ hlt => List.pairwise_iff_get.mp h.pairwise _ _ hlt

private theorem sound {i : Instance} {C : List Row} (h : Check i C) :
    WellFormed i ∧ TwoProcessorUnitJobShopChainsFeasible i := by
  obtain ⟨hm, hD, hr, hlabels, hsep, ha, hu⟩ := h
  let idx (j : Fin i.1.2.1.length) := j.cast hr.length_eq
  let row (j : Fin i.1.2.1.length) := C.get (idx j)
  have ok (j) : RowOk i.1.2.2 (i.1.2.1.get j) (row j) := hr.get j.isLt (idx j).isLt
  let pos (t : Task i.1) := t.2.cast (ok t.1).2.2.2.length_eq
  let slot (t : Task i.1) := (row t.1).2.get (pos t)
  let σ (t : Task i.1) := (slot t).2
  have mem (t) : slot t ∈ (row t.1).2 := List.get_mem _ _
  have fits (t : Task i.1) : Fits i.1.2.2 ((i.1.2.1.get t.1).get t.2) (slot t) :=
    (ok t.1).2.2.2.get t.2.isLt (pos t).isLt
  have unit (t) : taskLength i.1 t = 1 := (fits t).1
  have inc (j) : StrictMono (fun k => σ ⟨j, k⟩) :=
    fun k k' hlt => increasing Prod.snd (ok j).2.2.1 (show pos ⟨j, k⟩ < pos ⟨j, k'⟩ from hlt)
  have prior (j j') (e : Arc i j j') (k k') : σ ⟨j, k⟩ < σ ⟨j', k'⟩ := by
    obtain ⟨_, _, hb⟩ := ha (j.val, j'.val) e
    exact hb _ (mem ⟨j, k⟩) _ (mem ⟨j', k'⟩)
  have each (job) (hj : job ∈ i.1.2.1) : job ≠ [] ∧
      (job.IsChain fun a b => a.2 ≠ b.2) ∧ ∀ t ∈ job, t.1 = 1 ∧ 1 ≤ t.2 ∧ t.2 ≤ i.1.1 := by
    obtain ⟨j, rfl⟩ := List.get_of_mem hj
    refine ⟨(ok j).1, (ok j).2.1, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    obtain ⟨hl, hlo, hhi, -⟩ := fits ⟨j, k⟩
    exact ⟨hl, hlo, by rw [hm]; exact Nat.le_of_lt_succ hhi⟩
  constructor
  · refine ⟨⟨by omega, fun j hj => (each j hj).1, fun j hj t ht => (each j hj).2.2 t ht |>.2,
        fun j hj => (each j hj).2.1, hD⟩, hm, fun j hj t ht => ((each j hj).2.2 t ht).1,
      fun a h => ?_, fun a h b h' he => Prod.ext he ((hu a h b h').mp he),
      fun a h b h' he => Prod.ext ((hu a h b h').mpr he) he, ?_⟩
    · obtain ⟨hl, hr', -⟩ := ha a h
      rw [hr.length_eq]
      exact ⟨hl, hr'⟩
    · let first (j) := σ ⟨j, ⟨0, List.length_pos_of_ne_nil (ok j).1⟩⟩
      have path (j j') (e : Relation.TransGen (Arc i) j j') : first j < first j' := by
        induction e with
        | single he => exact prior _ _ he _ _
        | tail _ he ih => exact lt_trans ih (prior _ _ he _ _)
      exact fun j e => (lt_irrefl _ (path j j e))
  · refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨j, k⟩ ⟨j', k'⟩ hp ht
      have same : slot ⟨j, k⟩ = slot ⟨j', k'⟩ :=
        Prod.ext (((fits ⟨j, k⟩).2.2.2.1.symm.trans hp).trans (fits ⟨j', k'⟩).2.2.2.1) ht
      have eq := (hsep (row j) (List.get_mem _ _) (row j') (List.get_mem _ _)).resolve_right
        fun h => h _ (mem ⟨j, k⟩) _ (mem ⟨j', k'⟩) same
      have heq : idx j = idx j' := (increasing Prod.fst hlabels).injective eq
      have hj : j = j' := Fin.ext (congrArg (@Fin.val C.length) heq)
      subst j'
      exact congrArg (fun u => Sigma.mk j u) ((inc j).injective ht)
    · intro t t' _ ht
      rw [unit]
      exact ht
    · intro j k k' hk
      rw [unit]
      exact inc j (show k < k' by omega)
    · intro j k _
      rw [unit]
      exact (fits ⟨j, k⟩).2.2.2.2
    · intro j j' he k k' _ _
      rw [unit]
      exact prior j j' he k k'

private def schedule (i : Instance) (σ : Task i.1 → ℕ) : List Row :=
  List.ofFn fun j : Fin i.1.2.1.length =>
    (j.val, List.ofFn fun k => (taskProcessor i.1 ⟨j, k⟩, σ ⟨j, k⟩))

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : TwoProcessorUnitJobShopChainsFeasible i) :
    ∃ σ, Check i (schedule i σ) := by
  obtain ⟨⟨-, hne, hp, hch, hD⟩, hm, hl, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hinj, -, hstep, hend, ha⟩ := hf
  have unit (t : Task i.1) : taskLength i.1 t = 1 :=
    hl _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)
  have inc (j : Fin i.1.2.1.length) : StrictMono (fun k => σ ⟨j, k⟩) := by
    let times := List.ofFn fun k => σ ⟨j, k⟩
    have hc : times.IsChain (· < ·) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      simp only [times, List.length_ofFn] at hk
      simp only [times, List.getElem_ofFn]
      have hs := hstep j ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl
      rwa [unit] at hs
    exact fun _ _ h => List.pairwise_ofFn.mp hc.pairwise h
  let lastIdx (j : Fin i.1.2.1.length) : Fin (i.1.2.1.get j).length :=
    ⟨(i.1.2.1.get j).length - 1, by
      have := List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
      omega⟩
  have lastEq (j) : (lastIdx j).val + 1 = (i.1.2.1.get j).length := by
    have := List.length_pos_of_ne_nil (hne _ (List.get_mem _ j))
    simp only [lastIdx]; omega
  have leLast (j k) : σ ⟨j, k⟩ ≤ σ ⟨j, lastIdx j⟩ :=
    (inc j).monotone (by have := lastEq j; omega)
  refine ⟨σ, hm, hD, ?_, ?_, ?_, ?_, fun a h b h' =>
    ⟨fun he => congrArg Prod.snd (ht a h b h' he), fun he => congrArg Prod.fst (hh a h b h' he)⟩⟩
  · refine List.forall₂_of_length_eq_of_get (by simp [schedule]) fun j hj hj' => ?_
    simp only [schedule, List.get_ofFn]
    let u : Fin i.1.2.1.length := ⟨j, hj⟩
    refine ⟨hne _ (List.get_mem _ u), hch _ (List.get_mem _ u), ?_,
      List.forall₂_of_length_eq_of_get List.length_ofFn.symm fun k hk hk' => ?_⟩
    · apply List.Pairwise.isChain
      exact List.pairwise_ofFn.mpr fun _ _ h => inc u h
    rw [List.get_ofFn]
    have hproc := hp _ (List.get_mem _ u) _ (List.get_mem _ ⟨k, hk⟩)
    rw [hm] at hproc
    have hd := hend u _ (lastEq u)
    rw [unit] at hd
    exact ⟨unit ⟨u, ⟨k, hk⟩⟩, hproc.1, Nat.lt_succ_of_le hproc.2, rfl,
      lt_of_le_of_lt (leLast u ⟨k, hk⟩) hd⟩
  · apply List.Pairwise.isChain
    exact List.pairwise_ofFn.mpr fun _ _ h => h
  · intro r hr q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hq
    refine or_iff_not_imp_left.mpr fun h s hs t ht' he => h ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp ht'
    exact congrArg (fun t : Task i.1 => t.1.val)
      (hinj ⟨j, k⟩ ⟨j', k'⟩ (congrArg Prod.fst he) (congrArg Prod.snd he))
  · rintro ⟨a, b⟩ h
    obtain ⟨hu, hv⟩ := hb _ h
    let u : Fin i.1.2.1.length := ⟨a, hu⟩
    let v : Fin i.1.2.1.length := ⟨b, hv⟩
    refine ⟨by simpa [schedule] using hu, by simpa [schedule] using hv, ?_⟩
    simp only [schedule, List.getElem_ofFn]
    intro s hs t ht'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨k', rfl⟩ := List.mem_ofFn.mp ht'
    let z : Fin (i.1.2.1.get v).length := ⟨0, List.length_pos_of_ne_nil (hne _ (List.get_mem _ v))⟩
    have he := ha u v h _ z (lastEq u) rfl
    rw [unit] at he
    exact lt_of_le_of_lt (leLast u k) (lt_of_lt_of_le he ((inc v).monotone (show z ≤ k' from
      Nat.zero_le _)))

/-! ### Loops on the raw encodings -/

private abbrev Bits := List Bool

private theorem every {α : Type} [BitstringEncoding α] {x c : Bits} {l : List α}
    {P : Bits → Bits → Bool} (hx : bitDecode x = some l) (Q : α → Prop)
    (step : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a h =>
    Bool.eq_iff_iff.mpr (by simpa using step b a h))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem zipped {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y c : Bits} {l : List α} {m : List β} {P : Bits → Bits → Bits → Bool}
    (hx : bitDecode x = some l) (hy : bitDecode y = some m) (Q : α → β → Prop)
    (step : ∀ p q a b, bitDecode p = some a → bitDecode q = some b →
      (P c p q = true ↔ Q a b)) : all2 P c x y = true ↔ List.Forall₂ Q l m := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy (fun p q a b h k =>
    Bool.eq_iff_iff.mpr (by simpa using step p q a b h k)), List.forall₂_iff_zip]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall]

/-- Compare neighbouring frames by padding opposite ends with the empty payload. A pair
always has a nonempty payload, so the padding cannot be mistaken for a list entry. -/
private def adjacent (P : Bits → Bits → Bool) (x : Bits) : Bool :=
  all2 (fun _ p q => p.isEmpty || q.isEmpty || P p q) [] (delimit [] ++ x) (x ++ delimit [])

private theorem adjacent_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x : Bits} {l : List (α × β)} {P : Bits → Bits → Bool} (hx : bitDecode x = some l)
    (Q : α × β → α × β → Prop) (step : ∀ p q a b, bitDecode p = some a → bitDecode q = some b →
      (P p q = true ↔ Q a b)) : adjacent P x = true ↔ l.IsChain Q := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some l at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  let R (p q : Bits) := (p.isEmpty || q.isEmpty || P p q) = true
  have hpad : adjacent P x = true ↔ ([] :: bs ++ [[]]).IsChain R := by
    have he := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
    have h₁ : delimit [] ++ x = (([] :: bs).map delimit).flatten := by simp [he]
    have h₂ : x ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by simp [he]
    rw [adjacent, h₁, h₂, all2_frames, List.isChain_cons_append_singleton_iff_forall₂,
      List.forall₂_iff_zip]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall, R]
  have hcore : adjacent P x = true ↔ bs.IsChain R := by
    rw [hpad, List.isChain_append, List.isChain_cons]
    simp [R]
  rw [hcore, List.isChain_iff_getElem, List.isChain_iff_getElem]
  have hne {p : Bits} {a : α × β} (h : bitDecode p = some a) : p.isEmpty = false := by
    cases p with
    | nil => exact absurd h (by change (none : Option (α × β)) ≠ some a; simp)
    | cons => rfl
  have rel (j) (hj : j + 1 < bs.length) (hk : j + 1 < l.length) :
      R bs[j] bs[j+1] ↔ Q l[j] l[j+1] := by
    have h := hf.get (i := j) (by omega) (by omega)
    have k := hf.get hj hk
    simp only [List.get_eq_getElem] at h k
    simp only [R, hne h, hne k, Bool.false_or, step _ _ _ _ h k]
  have := hf.length_eq
  exact ⟨fun h j hk => (rel j (by omega) hk).mp (h j (by omega)),
    fun h j hj => (rel j hj (by omega)).mpr (h j (by omega))⟩

private def left (p : Bits) := decodeNat (firstFrame p)
private def right (p : Bits) := decodeNat (afterFrame p)

private theorem values {p : Bits} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    left p = a.1 ∧ right p = a.2 :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private def cellRaw (d p q : Bits) : Bool :=
  decide (left p = 1) && decide (0 < right p) && decide (right p < 3) &&
    decide (right p = left q) && decide (right q < decodeNat d)

private def rowRaw (d p q : Bits) : Bool :=
  frameLt [] p && adjacent (fun a b => !decide (right a = right b)) p &&
    adjacent (fun a b => decide (right a < right b)) (afterFrame q) &&
    all2 cellRaw d p (afterFrame q)

private def separate (p q : Bits) : Bool :=
  decide (left p = left q) || allF (fun ys s => allF
    (fun u v => !(decide (left u = left v) && decide (right u = right v))) s ys)
      (afterFrame q) (afterFrame p)

private def arcRaw (w e : Bits) : Bool :=
  frameLt (firstFrame e) w && frameLt (afterFrame e) w &&
    allF (fun ys s => allF (fun u v => decide (right u < right v)) s ys)
      (afterFrame (frameAt (afterFrame e) w)) (afterFrame (frameAt (firstFrame e) w))

private def uniqueRaw (a b : Bits) : Bool :=
  decide (left a = left b) == decide (right a = right b)

private def checkRaw (x w : Bits) : Bool :=
  let jobs := afterFrame (firstFrame x)
  let arcs := afterFrame x
  decide (left (firstFrame x) = 2) && decide (0 < right jobs) &&
    all2 rowRaw (afterFrame jobs) (firstFrame jobs) w &&
    adjacent (fun a b => decide (left a < left b)) w &&
    allF (fun rows r => allF separate r rows) w w && allF arcRaw w arcs &&
    allF (fun es a => allF uniqueRaw a es) arcs arcs

private theorem row_iff {d p q : Bits} {D : ℕ} {job : List (ℕ × ℕ)} {r : Row}
    (hd : bitDecode d = some D) (hp : bitDecode p = some job) (hq : bitDecode q = some r) :
    rowRaw d p q = true ↔ RowOk D job r := by
  have hslots := (decode_pair_fields hq).2
  have he : decodeNat d = D := Option.some.inj hd
  have hz : decodeNat [] = 0 := rfl
  rw [rowRaw, frameLt_decode hp, hz, RowOk]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, List.length_pos_iff]
  refine and_congr_right fun _ => and_congr (adjacent_iff hp _ ?_)
    (and_congr (adjacent_iff hslots _ ?_) (zipped hp hslots _ ?_))
  · intro a b u v hu hv
    simp [(values hu).2, (values hv).2]
  · intro a b u v hu hv
    simp [(values hu).2, (values hv).2]
  · intro a b u v hu hv
    simp [cellRaw, Fits, (values hu).1, (values hu).2, (values hv).1, (values hv).2, he, and_assoc]

private theorem separate_iff {p q : Bits} {r t : Row}
    (hp : bitDecode p = some r) (hq : bitDecode q = some t) :
    separate p q = true ↔ r.1 = t.1 ∨ ∀ u ∈ r.2, ∀ v ∈ t.2, u ≠ v := by
  obtain ⟨ha, hs⟩ := decode_pair_fields hp
  obtain ⟨hb, ht⟩ := decode_pair_fields hq
  rw [separate, Bool.or_eq_true, decide_eq_true_eq, show left p = r.1 from Option.some.inj ha,
    show left q = t.1 from Option.some.inj hb]
  refine or_congr_right (every hs _ fun a u hu => every ht _ fun b v hv => ?_)
  simp [(values hu).1, (values hu).2, (values hv).1, (values hv).2, Prod.ext_iff, imp_iff_not_or]

private theorem arc_iff {w p : Bits} {C : List Row} {a : ℕ × ℕ}
    (hw : bitDecode w = some C) (hp : bitDecode p = some a) :
    arcRaw w p = true ↔ ArcOk C a := by
  have hl : decodeNat (firstFrame p) = a.1 := (values hp).1
  have hr : decodeNat (afterFrame p) = a.2 := (values hp).2
  rw [arcRaw, frameLt_decode hw, frameLt_decode hw, hl, hr, ArcOk]
  by_cases h : a.1 < C.length
  · by_cases k : a.2 < C.length
    · have hs := frameAt_decode hw (j := firstFrame p) (by rwa [hl])
      have ht := frameAt_decode hw (j := afterFrame p) (by rwa [hr])
      simp only [hl, hr] at hs ht
      simp only [h, k, decide_true, Bool.true_and, exists_true_left]
      refine every (decode_pair_fields hs).2 _ fun x s hx =>
        every (decode_pair_fields ht).2 _ fun y t hy => ?_
      simp [(values hx).2, (values hy).2]
    · simp [k]
  · simp [h]

private theorem raw_iff {x w : Bits} {i : Instance} {C : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = true ↔ Check i C := by
  obtain ⟨hi, ha⟩ := decode_pair_fields hx
  obtain ⟨hm, hj⟩ := decode_pair_fields hi
  obtain ⟨hr, hd⟩ := decode_pair_fields hj
  have he : left (firstFrame x) = i.1.1 := Option.some.inj hm
  have he' : right (afterFrame (firstFrame x)) = i.1.2.2 := Option.some.inj hd
  simp only [checkRaw, Check, Bool.and_eq_true, decide_eq_true_eq, he, he', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr
    (zipped hr hw _ (fun _ _ _ _ h k => row_iff hd h k)) (and_congr (adjacent_iff hw _ ?_)
      (and_congr (every hw _ (fun _ _ h => every hw _ (fun _ _ k => separate_iff h k)))
        (and_congr (every ha _ (fun _ _ h => arc_iff hw h))
          (every ha _ (fun _ _ h => every ha _ (fun _ _ k => ?_))))))
  · intro p q a b h k
    rw [decide_eq_true_eq, show left p = a.1 from Option.some.inj (decode_pair_fields h).1,
      show left q = b.1 from Option.some.inj (decode_pair_fields k).1]
  · rw [uniqueRaw, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
      (values h).1, (values k).1, (values h).2, (values k).2]

/-! ### Polynomial running time -/

private theorem polyAdjacent {P : Bits → Bits → Bool} {X : Bits → Bits}
    (hp : IsPolyTime fun s => P (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    (hx : IsPolyTime X) : IsPolyTime fun s => adjacent P (X s) := by
  have a := polyAfterFrame.comp polyFirstFrame
  have b := polyAfterFrame.comp polyAfterFrame
  exact polyAll2 (P := fun _ p q => p.isEmpty || q.isEmpty || P p q)
    (combine Bool.or (combine Bool.or (a.comp polyIsEmpty) (b.comp polyIsEmpty)) hp)
    (polyConst []) (polyPack (polyConst []) hx)
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend hx (polyConst (delimit [])))

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := a.comp f
  have v := a.comp a
  have hc : IsPolyTime fun s => cellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq (u.comp f) (polyConst [true])) (polyNatLt (polyConst []) (u.comp a)))
      (polyNatLt (u.comp a) (polyConst [true, true]))) (polyNatEq (u.comp a) (v.comp f)))
      (polyNatLt (v.comp a) f)
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt (polyConst []) u)
    (polyAdjacent (P := fun p q => !decide (right p = right q))
      (polyNotB (polyNatEq (u.comp a) (v.comp a))) u))
    (polyAdjacent (P := fun p q => decide (right p < right q))
      (polyNatLt (u.comp a) (v.comp a)) (v.comp a))) (polyAll2 hc f u (v.comp a))

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hl := polyNatEq (f.comp f) (a.comp f)
  have hr := polyNatEq (f.comp a) (a.comp a)
  have hsep : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) :=
    combine Bool.or hl (polyAllF (P := fun ys s => allF
      (fun u v => !(decide (left u = left v) && decide (right u = right v))) s ys)
      (polyAllF (P := fun u v => !(decide (left u = left v) && decide (right u = right v)))
        (polyNotB (combine Bool.and hl hr)) a f) (a.comp a) (f.comp a))
  have harc : IsPolyTime fun s => arcRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (a.comp f) f) (polyFrameLt (a.comp a) f))
      (polyAllF (P := fun ys s => allF (fun u v => decide (right u < right v)) s ys)
        (polyAllF (P := fun u v => decide (right u < right v))
          (polyNatLt (f.comp a) (a.comp a)) a f)
        ((polyFrameAt (a.comp a) f).comp a) ((polyFrameAt (a.comp f) f).comp a))
  have huniq : IsPolyTime fun s => uniqueRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·) hl hr
  have hj := (hx.comp f).comp a
  have edges := hx.comp a
  have hbase := combine Bool.and (polyNatEq ((hx.comp f).comp f) (polyConst [false, true]))
    (polyNatLt (polyConst []) (hj.comp a))
  have hidx := polyAdjacent (P := fun p q => decide (left p < left q))
    (polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)) hw
  have hrows := polyAll2 polyRow (hj.comp a) (hj.comp f) hw
  have hpairs := polyAllF (P := fun rows r => allF separate r rows) (polyAllF hsep a f) hw hw
  have he := polyAllF (P := fun es e => allF uniqueRaw e es) (polyAllF huniq a f) edges edges
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hbase hrows) hidx) hpairs) (polyAllF harc hw edges)) he

/-- Reject malformed inputs and certificates before interpreting the frame checks. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := List Row) q.2).isSome &&
    checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  open Cslib.Complexity.PolynomialEncoding.StreamScan in
    have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have hx := polyFirstFrame.comp unframe
    have hw := polyAfterFrame.comp unframe
    have pairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have inst : PolyDecodable Instance := polyDecodable_prod (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list pairs) polyDecodable_nat)) pairs
    have cert : PolyDecodable (List Row) :=
      polyDecodable_list (polyDecodable_prod polyDecodable_nat pairs)
    have h := combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw)) (polyRaw hx hw)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, verify]

/-! ### Bounding the canonical witness on arbitrary input encodings -/

private theorem framedBound {α : Type} [BitstringEncoding α] (l : List α) (n m : ℕ)
    (hlen : l.length ≤ n) (h : ∀ a ∈ l, (bitEncode a).length ≤ m) :
    (bitEncode l).length ≤ n * (2 * m + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * m + 1) hlen)
  clear hlen
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ht := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ha := h a List.mem_cons_self
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : Instance} {σ : Task i.1 → ℕ}
    (hx : bitDecode x = some i) (hc : Check i (schedule i σ)) :
    (bitEncode (schedule i σ)).length ≤ 33 * (x.length + 1) ^ 3 := by
  let n := x.length + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  obtain ⟨p, e, he, hp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨m, q, hq, -, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hp
  obtain ⟨jobs, d, hd, hj, hD⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts ht
  have hs : jobs.length + d.length + 1 ≤ n := by
    simp only [n, he, hq, hd, List.length_append, length_delimit]
    omega
  have hdsize : i.1.2.2.size ≤ n := by
    have hv : decodeNat d = i.1.2.2 := Option.some.inj hD
    have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hv,
      BinaryNatEncoding.length_encodeNat] at hb
    omega
  have hcount : i.1.2.1.length ≤ n :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hj).trans (by omega)
  have hsum := sum_le_of_decode List.length (fun _ _ h =>
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le h) hj
  have hr := hc.2.2.1
  have hsched : (schedule i σ).length ≤ n := hr.length_eq ▸ hcount
  apply le_trans (b := n * (2 * (2 * n + 1 + n * (2 * (n + 5) + 1)) + 1))
  · refine framedBound _ _ _ hsched fun r hrmem => ?_
    have hlabel : r.1.size ≤ n := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrmem
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (j.isLt.le.trans hcount)
    obtain ⟨j, rfl⟩ := List.get_of_mem hrmem
    have hj' : j.val < i.1.2.1.length := hr.length_eq.symm ▸ j.isLt
    have hc' := (hr.get hj' j.isLt).2.2.2
    have hlen : ((schedule i σ).get j).2.length ≤ n := by
      rw [← hc'.length_eq]
      exact (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length)
        (List.get_mem _ ⟨j.val, hj'⟩))).trans (hsum.trans (by omega))
    change (delimit (bitEncode ((schedule i σ).get j).1) ++
      bitEncode ((schedule i σ).get j).2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    refine Nat.add_le_add (by omega) (framedBound _ _ _ hlen fun s hs' => ?_)
    obtain ⟨k, rfl⟩ := List.get_of_mem hs'
    have hk : k.val < (i.1.2.1.get ⟨j.val, hj'⟩).length := hc'.length_eq.symm ▸ k.isLt
    obtain ⟨-, -, hproc, heq, htime⟩ := hc'.get hk k.isLt
    rw [BinaryNatEncoding.bitEncode_pair_nat_length, ← heq]
    have hps := Nat.size_le_size (Nat.le_of_lt_succ hproc)
    have hts : (((schedule i σ).get j).2.get k).2.size ≤ n :=
      (Nat.size_le_size htime.le).trans hdsize
    have : Nat.size 2 = 2 := by decide
    omega
  · change _ ≤ 33 * n ^ 3
    have h₁ : n ≤ n * n := Nat.le_mul_of_pos_right _ hn
    have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
    nlinarith

/-- **JOB SHOP J2|chains;p_ij=1|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoProcessorUnitJobShopChains_mem_NP :
    twoProcessorUnitJobShopChainsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 33 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorUnitJobShopChainsDec, hx, verify]
  | some i =>
    simp only [twoProcessorUnitJobShopChainsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨σ, hc⟩ := complete hw hf
      refine ⟨bitEncode (schedule i σ), by simpa using short hx hc, ?_⟩
      simp [verify, hx, (raw_iff hx (bitDecode_bitEncode (schedule i σ))).mpr hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some C =>
        simp only [verify, Bool.and_eq_true] at hv
        exact sound ((raw_iff hx hw).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains
