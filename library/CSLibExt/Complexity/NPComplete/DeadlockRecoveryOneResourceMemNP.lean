/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeadlockRecoveryOneResourceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.SSVerifierSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max

/-!
# DEADLOCK RECOVERY with a single resource type belongs to NP

For a process with request `a`, write `d = B - a`. It can finish when the allocation
still held is at most `d`. For each surviving process the verifier checks that the survivors
with threshold at most its own hold at most that threshold in total. This is necessary by
considering the first of them to finish, and sufficient by always taking a largest threshold.

The certificate records the abort flags and the summands of these tests in process order.
The verifier checks each row against the flags and the binary input, and uses the SUBSET SUM
verifier with every summand selected. No loop runs up to the numerical value of a resource or
cost bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open DeadlockRecovery (DeadlockRecoveryInstance numResources bound alloc cost request state free
  DeadlockRecoveryFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Idx (i : DeadlockRecoveryInstance) := Fin i.2.1.length

private def held (i : DeadlockRecoveryInstance) (p : Idx i) := alloc i p 0

private def limitOf (i : DeadlockRecoveryInstance) (p : Idx i) := bound i 0 - request i p 0

private def initial (i : DeadlockRecoveryInstance) := ∑ p, held i p

private def groupAt (i : DeadlockRecoveryInstance) (A : Finset (Idx i)) (d : ℕ) :=
  Finset.univ.filter fun q : Idx i => q ∉ A ∧ limitOf i q ≤ d

private theorem onlyIndex {i : DeadlockRecoveryInstance} (hm : numResources i = 1)
    (j : Fin (numResources i)) : j.val = 0 := by omega

private theorem fits {i : DeadlockRecoveryInstance} (hw : WellFormed i) (p : Idx i) :
    held i p ≤ limitOf i p ∧ limitOf i p + request i p 0 = bound i 0 ∧
      limitOf i p < initial i := by
  have ha := hw.1.2.2.1 p 0 (by rw [hw.2]; decide)
  obtain ⟨j, hj, hb⟩ := hw.1.2.2.2 p
  rw [hw.2] at hj
  have : j = 0 := by omega
  subst j
  change bound i 0 < request i p 0 + initial i at hb
  unfold held limitOf
  omega

-- Follow the sequence up to the first member of a specified nonempty group.
private theorem first_in_group {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {G : Finset (Idx i)} (hg : G.Nonempty) {d : ℕ} (hd : ∀ p ∈ G, limitOf i p ≤ d)
    {L : List (Idx i)} {w : Fin (numResources i) → ℕ} (hn : L.Nodup)
    (hsub : G ⊆ L.toFinset) (hr : (state i).Reduces w L)
    (he : w ⟨0, by rw [hw.2]; decide⟩ + ∑ p ∈ L.toFinset, held i p = bound i 0) :
    ∑ p ∈ G, held i p ≤ d := by
  induction L generalizing w with
  | nil =>
    obtain ⟨p, hp⟩ := hg
    simpa using hsub hp
  | cons p L ih =>
    by_cases hp : p ∈ G
    · have hle := Finset.sum_le_sum_of_subset (f := held i) hsub
      have hreq : request i p 0 ≤ w ⟨0, by rw [hw.2]; decide⟩ :=
        hr.1 ⟨0, by rw [hw.2]; decide⟩
      have := hd p hp
      have := (fits hw p).2.1
      omega
    obtain ⟨hnp, hL⟩ := List.nodup_cons.mp hn
    refine ih hL (fun q hq => ?_) hr.2 ?_
    · have h := List.mem_cons.mp (List.mem_toFinset.mp (hsub hq))
      exact List.mem_toFinset.mpr (h.resolve_left fun hqp => hp (hqp ▸ hq))
    · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnp), ← add_assoc] at he
      exact he

private theorem order_of_groups {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    {A : Finset (Idx i)} (h : ∀ p ∉ A, ∑ q ∈ groupAt i A (limitOf i p), held i q ≤ limitOf i p)
    (S : Finset (Idx i)) (hs : S ⊆ Aᶜ) (w : Fin (numResources i) → ℕ)
    (he : w ⟨0, by rw [hw.2]; decide⟩ + ∑ q ∈ S, held i q = bound i 0) :
    ∃ L : List (Idx i), L.Nodup ∧ L.toFinset = S ∧ (state i).Reduces w L := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hmax⟩ := S.exists_max_image (limitOf i) hS
      have hsub : S ⊆ groupAt i A (limitOf i p) := fun q hq =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp (hs hq), hmax q hq⟩
      have hsum := (Finset.sum_le_sum_of_subset (f := held i) hsub).trans
        (h p (Finset.mem_compl.mp (hs hp)))
      have hreq : (state i).request p ≤ w := by
        intro j
        have hj : j = ⟨0, by rw [hw.2]; decide⟩ := Fin.ext (onlyIndex hw.2 j)
        rw [hj]
        change request i p 0 ≤ _
        have := (fits hw p).2.1
        omega
      obtain ⟨L, hn, hL, hr⟩ := ih _ (Finset.erase_ssubset hp) ((Finset.erase_subset p S).trans hs)
        (w + (state i).alloc p) (by rw [← S.add_sum_erase (held i) hp, ← add_assoc] at he; exact he)
      exact ⟨p :: L, List.nodup_cons.mpr ⟨by simp [← List.mem_toFinset, hL], hn⟩,
        by rw [List.toFinset_cons, hL, Finset.insert_erase hp], hreq, hr⟩
    · exact ⟨[], by simp, by simp [Finset.not_nonempty_iff_eq_empty.mp hS], trivial⟩

private theorem feasible_iff_groups {i : DeadlockRecoveryInstance} (hw : WellFormed i) :
    DeadlockRecoveryFeasible i ↔ ∃ A : Finset (Idx i), ∑ p ∈ A, cost i p ≤ i.2.2 ∧
      ∀ p ∉ A, ∑ q ∈ groupAt i A (limitOf i p), held i q ≤ limitOf i p := by
  have balance (A : Finset (Idx i)) :
      free i A ⟨0, by rw [hw.2]; decide⟩ + ∑ q ∈ Aᶜ, held i q = bound i 0 :=
    Nat.sub_add_cancel ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
      (hw.1.2.1 0 (by rw [hw.2]; decide)))
  constructor
  · rintro ⟨A, hc, L, hn, hm, hr⟩
    have hl : L.toFinset = Aᶜ := by ext q; simp [hm]
    refine ⟨A, hc, fun p hp => first_in_group hw ⟨p, ?_⟩ (fun q hq => ?_) hn ?_ hr ?_⟩
    · simp [groupAt, hp]
    · exact (Finset.mem_filter.mp hq).2.2
    · rw [hl]
      exact fun q hq => Finset.mem_compl.mpr (Finset.mem_filter.mp hq).2.1
    · rw [hl]; exact balance A
  · rintro ⟨A, hc, hg⟩
    obtain ⟨L, hn, hl, hr⟩ := order_of_groups hw hg Aᶜ (by rfl) (free i A) (balance A)
    exact ⟨A, hc, L, hn, fun q => by rw [← List.mem_toFinset, hl, Finset.mem_compl], hr⟩

/-! ### Decoded certificates -/

private abbrev Proc := ℕ × List ℕ × List ℕ

-- Threshold, allocation, cost paid, abort flag, group total, group summands.
private abbrev Entry := ℕ × ℕ × ℕ × Bool × ℕ × List ℕ

-- Total allocation and cost, their summands, and one entry per process.
private abbrev Cert := ℕ × ℕ × List ℕ × List ℕ × List Entry

private def aborted (e : Entry) := e.2.2.2.1

private def contribution (d : ℕ) (e : Entry) : ℕ :=
  if aborted e = false ∧ e.1 ≤ d then e.2.1 else 0

private def rowOK (B T : ℕ) (E : List Entry) (p : Proc) (e : Entry) : Prop :=
  p.2.1.length = 1 ∧ p.2.2.length = 1 ∧
  e.1 + p.2.2.getD 0 0 = B ∧ e.2.1 = p.2.1.getD 0 0 ∧ e.2.1 ≤ e.1 ∧ e.1 < T ∧
  e.2.2.1 = (if aborted e then p.1 else 0) ∧
  e.2.2.2.2.2 = E.map (contribution e.1) ∧ e.2.2.2.2.2.sum = e.2.2.2.2.1 ∧
  (aborted e = true ∨ e.2.2.2.2.1 ≤ e.1)

private def valid (i : DeadlockRecoveryInstance) (c : Cert) : Prop :=
  numResources i = 1 ∧ c.1 ≤ bound i 0 ∧ c.2.1 ≤ i.2.2 ∧
  c.2.2.1.sum = c.1 ∧ c.2.2.2.1.sum = c.2.1 ∧
  c.2.2.1 = c.2.2.2.2.map (fun e => e.2.1) ∧
  c.2.2.2.1 = c.2.2.2.2.map (fun e => e.2.2.1) ∧
  ∃ f : Idx i → Entry, c.2.2.2.2 = List.ofFn f ∧
    ∀ p, rowOK (bound i 0) c.1 c.2.2.2.2 i.2.1[p] (f p)

private theorem group_sum {i : DeadlockRecoveryInstance} (A : Finset (Idx i)) (d : ℕ)
    (f : Idx i → Entry) (hab : ∀ p, aborted (f p) = true ↔ p ∈ A)
    (hd : ∀ p, (f p).1 = limitOf i p) (hr : ∀ p, (f p).2.1 = held i p) :
    ((List.ofFn f).map (contribution d)).sum = ∑ q ∈ groupAt i A d, held i q := by
  rw [List.map_ofFn, List.sum_ofFn, groupAt, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Function.comp_apply, contribution, hd, hr, ← hab, Bool.not_eq_true]

private theorem valid_sound {i : DeadlockRecoveryInstance} {c : Cert} (h : valid i c) :
    WellFormed i ∧ DeadlockRecoveryFeasible i := by
  obtain ⟨T, P, R, C, E⟩ := c
  unfold valid at h
  dsimp only at h
  obtain ⟨hm, ht, hp, rfl, rfl, rfl, rfl, f, rfl, hf⟩ := h
  let A := Finset.univ.filter fun p => aborted (f p) = true
  have hab (p) : aborted (f p) = true ↔ p ∈ A := by simp [A]
  have hr (p) : (f p).2.1 = held i p := (hf p).2.2.2.1
  have hd (p) : (f p).1 = limitOf i p := by
    have ha : (f p).1 + request i p 0 = bound i 0 := (hf p).2.2.1
    unfold limitOf
    omega
  have hT : ((List.ofFn f).map fun e => e.2.1).sum = initial i := by
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, hr, initial]
  rw [hT] at ht hf
  have hw : WellFormed i := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hm⟩
    · intro a ha
      obtain ⟨p, rfl⟩ := List.mem_iff_get.mp ha
      rw [hm]
      exact ⟨(hf p).1, (hf p).2.1⟩
    · intro j hj
      rw [hm] at hj
      obtain rfl : j = 0 := by omega
      exact ht
    · intro p j hj
      rw [hm] at hj
      obtain rfl : j = 0 := by omega
      exact (Nat.add_le_add_right ((hr p).symm.le.trans (hf p).2.2.2.2.1) _).trans
        (hf p).2.2.1.le
    · intro p
      refine ⟨0, by rw [hm]; decide, ?_⟩
      change bound i 0 < request i p 0 + initial i
      have ha : (f p).1 + request i p 0 = bound i 0 := (hf p).2.2.1
      have := (hf p).2.2.2.2.2.1
      omega
  refine ⟨hw, (feasible_iff_groups hw).mpr ⟨A, ?_, ?_⟩⟩
  · rw [List.map_ofFn, List.sum_ofFn] at hp
    refine le_trans (le_of_eq ?_) hp
    rw [show A = Finset.univ.filter (fun p => aborted (f p) = true) from rfl, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => (hf p).2.2.2.2.2.2.1.symm
  · intro p hpa
    obtain ⟨he, hs, hor⟩ := (hf p).2.2.2.2.2.2.2
    rw [← hd, ← group_sum A _ f hab hd hr, ← he, hs]
    exact hor.resolve_left (mt (hab p).mp hpa)

private theorem valid_exists {i : DeadlockRecoveryInstance} (hw : WellFormed i)
    (hf : DeadlockRecoveryFeasible i) : ∃ c, valid i c := by
  obtain ⟨A, hc, hg⟩ := (feasible_iff_groups hw).mp hf
  let pay (p : Idx i) := if p ∈ A then cost i p else 0
  let row (p : Idx i) := List.ofFn fun q : Idx i =>
    if q ∉ A ∧ limitOf i q ≤ limitOf i p then held i q else 0
  let f (p : Idx i) : Entry :=
    (limitOf i p, held i p, pay p, decide (p ∈ A), (row p).sum, row p)
  refine ⟨(initial i, ∑ p ∈ A, cost i p, List.ofFn (held i), List.ofFn pay, List.ofFn f),
    hw.2, hw.1.2.1 0 (by rw [hw.2]; decide), hc, List.sum_ofFn, ?_, ?_, ?_, f, rfl, ?_⟩
  · simp only [List.sum_ofFn, pay, Finset.sum_ite_mem, Finset.univ_inter]
  · rw [List.map_ofFn]; rfl
  · rw [List.map_ofFn]; rfl
  · intro p
    obtain ⟨hl, ha, hb⟩ := fits hw p
    have hp := hw.1.1 i.2.1[p] (List.getElem_mem p.isLt)
    rw [hw.2] at hp
    refine ⟨hp.1, hp.2, ha, rfl, hl, hb, ?_, ?_, rfl, ?_⟩
    · simp [f, pay, aborted, cost]
    · simp [row, f, contribution, aborted, Function.comp_def]
    · by_cases h : p ∈ A
      · exact Or.inl (decide_eq_true h)
      · right
        change (row p).sum ≤ limitOf i p
        unfold row
        rw [List.sum_ofFn, ← Finset.sum_filter]
        exact hg p h

/-! ### Binary sums and parallel lists -/

private abbrev Bits := List Bool

-- The most recent bit determines whether the total decoder supplies a final one.
private def canon : Bits → Bits :=
  frameMap (fun (_ : Bool) b => (!b, [b])) (fun b => if b then [true] else []) false

private def sumIs (t ns : Bits) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck (canon (delimit t ++ ns)) (marks [true] ns)

private theorem sumIs_iff {ns : Bits} {xs : List ℕ} (h : bitDecode ns = some xs) (t : Bits) :
    sumIs t ns = true ↔ xs.sum = decodeNat t := by
  have hscan (p : Bits) : scan (fun (_ : Bool) b => (!b, [b]))
      (fun b => if b then [true] else []) false p = encodeNat (decodeNat p) := by
    rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    suffices ∀ (bs : Bits) (b z : Bool), scan (fun (_ : Bool) c => (!c, [c]))
        (fun c => if c then [true] else []) z (b :: bs) =
        Cslib.Complexity.FramedCNF.normalizeNat (b :: bs) by
      cases p with
      | nil => rfl
      | cons b bs => exact this bs b false
    intro bs
    induction bs with
    | nil => intro b z; cases b <;> rfl
    | cons a bs ih =>
      intro b z
      rw [scan, ih]
      simp only [Cslib.Complexity.FramedCNF.normalizeNat, List.getLast?_cons_cons]
      split <;> rfl
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, sumIs, marks_frames, List.flatten_replicate_singleton]
  have hc : canon (delimit t ++ (bs.map delimit).flatten) =
      Cslib.Complexity.Karp.encodeSS (bs.map decodeNat) (decodeNat t) := by
    change canon ((t :: bs).map delimit).flatten = _
    rw [canon, frameMap_frames]
    simp only [hscan, List.map_cons, List.flatten_cons,
      Cslib.Complexity.Karp.encodeSS, List.flatMap_def, List.map_map, Function.comp_def]
  rw [hc, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)]

private theorem polySumIs {t ns : Bits → Bits} (ht : IsPolyTime t) (hn : IsPolyTime ns) :
    IsPolyTime fun s => sumIs (t s) (ns s) :=
  (polyPair ((polyPack ht hn).comp (polyFrameMap _ _ _ : IsPolyTime canon))
    (hn.comp (polyBlocks _ _ _ : IsPolyTime (marks [true])))).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem aligned_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {x y c : Bits} {xs : List α} {ys : List β} (hx : bitDecode x = some xs)
    (hy : bitDecode y = some ys) {P : Bits → Bits → Bits → Bool} (Q : α → β → Prop)
    (h : ∀ a b u v, bitDecode a = some u → bitDecode b = some v → (P c a b = true ↔ Q u v)) :
    all2 P c x y = true ↔ ∃ f : Fin xs.length → β, ys = List.ofFn f ∧ ∀ j, Q xs[j] (f j) := by
  classical
  rw [all2_decode (Q := fun u v => decide (Q u v)) hx hy (fun a b u v ha hb =>
    Bool.eq_iff_iff.mpr ((h a b u v ha hb).trans decide_eq_true_iff.symm))]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, hall⟩
    refine ⟨fun j => ys[j.val]'(hl ▸ j.isLt), ?_, fun j => ?_⟩
    · apply List.ext_getElem (by simp [hl])
      intro k _ _
      rw [List.getElem_ofFn]
    · have hj : j.val < (xs.zip ys).length := by simp [← hl]
      have hj' := hall _ (List.getElem_mem hj)
      rw [List.getElem_zip] at hj'
      exact hj'
  · rintro ⟨f, rfl, hf⟩
    refine ⟨by simp, fun a ha => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [List.getElem_zip, List.getElem_ofFn]
    exact hf ⟨k, by simpa using hk⟩

private theorem column_iff {x y c : Bits} {E : List Entry} {ys : List ℕ}
    (hx : bitDecode x = some E) (hy : bitDecode y = some ys)
    {P : Bits → Bits → Bits → Bool} (g : Entry → ℕ)
    (h : ∀ a b e, bitDecode a = some e → (P c a b = true ↔ decodeNat b = g e)) :
    all2 P c x y = true ↔ ys = E.map g := by
  rw [aligned_iff hx hy (fun e v => v = g e) (fun a b e v ha hb => by
    rw [h a b e ha, (Option.some.inj hb : decodeNat b = v)])]
  constructor
  · rintro ⟨f, rfl, hf⟩
    rw [← List.ofFn_getElem_eq_map]
    exact congrArg List.ofFn (funext hf)
  · intro he
    exact ⟨fun j => g E[j], by rw [he]; exact (List.ofFn_getElem_eq_map E g).symm, fun _ => rfl⟩

/-! ### Checking the raw payloads -/

-- Projections of right-associated tuples, numbered from zero.
private def field₁ (x : Bits) := firstFrame (afterFrame x)
private def field₂ (x : Bits) := firstFrame (afterFrame (afterFrame x))
private def field₃ (x : Bits) := firstFrame (afterFrame (afterFrame (afterFrame x)))
private def rest₄ (x : Bits) := afterFrame (afterFrame (afterFrame (afterFrame x)))

private def flag (e : Bits) := (field₃ e).headD false

private def leB (a b : Bits) := !decide (decodeNat b < decodeNat a)

private def summandB (d e v : Bits) : Bool :=
  decide (decodeNat v = decodeNat (if !flag e && leB (firstFrame e) d then field₁ e else []))

private def rowB (ctx p e : Bits) : Bool :=
  frameCountEq [true] (field₁ p) && frameCountEq [true] (afterFrame (afterFrame p)) &&
  sumIs (firstFrame ctx) (delimit (firstFrame e) ++ afterFrame (afterFrame p)) &&
  decide (decodeNat (field₁ e) = decodeNat (frameAt [] (field₁ p))) &&
  leB (field₁ e) (firstFrame e) && decide (decodeNat (firstFrame e) < decodeNat (field₁ ctx)) &&
  decide (decodeNat (field₂ e) = decodeNat (if flag e then firstFrame p else [])) &&
  all2 summandB (firstFrame e) (afterFrame (afterFrame ctx)) (afterFrame (rest₄ e)) &&
  sumIs (firstFrame (rest₄ e)) (afterFrame (rest₄ e)) &&
  (flag e || leB (firstFrame (rest₄ e)) (firstFrame e))

private def checkB (x w : Bits) : Bool :=
  frameCountEq [true] (firstFrame x) && leB (firstFrame w) (frameAt [] (firstFrame x)) &&
  leB (field₁ w) (afterFrame (afterFrame x)) && sumIs (firstFrame w) (field₂ w) &&
  sumIs (field₁ w) (field₃ w) &&
  all2 (fun _ e v => decide (decodeNat v = decodeNat (field₁ e))) [] (rest₄ w) (field₂ w) &&
  all2 (fun _ e v => decide (decodeNat v = decodeNat (field₂ e))) [] (rest₄ w) (field₃ w) &&
  all2 rowB (delimit (frameAt [] (firstFrame x)) ++ (delimit (firstFrame w) ++ rest₄ w))
    (field₁ x) (rest₄ w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DeadlockRecoveryInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && checkB q.1 q.2

private theorem fields {a : Bits} {e : Entry} (h : bitDecode a = some e) :
    decodeNat (firstFrame a) = e.1 ∧ decodeNat (field₁ a) = e.2.1 ∧
    decodeNat (field₂ a) = e.2.2.1 ∧ flag a = aborted e ∧
    decodeNat (firstFrame (rest₄ a)) = e.2.2.2.2.1 ∧
    bitDecode (afterFrame (rest₄ a)) = some e.2.2.2.2.2 := by
  obtain ⟨ha, h₁⟩ := decode_pair_fields h
  obtain ⟨hb, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hc, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hd, h₄⟩ := decode_pair_fields h₃
  obtain ⟨he, hf⟩ := decode_pair_fields h₄
  exact ⟨Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    by rw [flag, field₃, bool_eq_of_decode hd]; rfl, Option.some.inj he, hf⟩

private theorem scalar_eq {a : Bits} {xs : List ℕ} (h : bitDecode a = some xs)
    (hl : xs.length = 1) : decodeNat (frameAt [] a) = xs.getD 0 0 := by
  have h0 : decodeNat [] = 0 := rfl
  have hlt : decodeNat [] < xs.length := by rw [h0, hl]; decide
  rw [Option.some.inj (frameAt_decode h hlt), List.getD_eq_getElem _ _ (by omega)]
  rfl

private theorem rowB_iff {b t es a z : Bits} {E : List Entry} {p : Proc} {e : Entry}
    (hE : bitDecode es = some E) (hp : bitDecode a = some p) (he : bitDecode z = some e) :
    rowB (delimit b ++ (delimit t ++ es)) a z = true ↔ rowOK (decodeNat b) (decodeNat t) E p e := by
  obtain ⟨hc, h₁⟩ := decode_pair_fields hp
  obtain ⟨hr, hq⟩ := decode_pair_fields h₁
  obtain ⟨hd, hR, hC, hf, hu, hrow⟩ := fields he
  have hcol : all2 summandB (firstFrame z) es (afterFrame (rest₄ z)) = true ↔
      e.2.2.2.2.2 = E.map (contribution e.1) := by
    refine column_iff hE hrow _ fun x y v hv => ?_
    obtain ⟨hx, hy, -, hz, -⟩ := fields hv
    simp only [summandB, leB, contribution, hz, hx, hd, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, decide_eq_true_eq, apply_ite decodeNat, hy,
      show decodeNat [] = 0 from rfl]
  have hsum : bitDecode (delimit (firstFrame z) ++ afterFrame (afterFrame a)) =
      some (e.1 :: p.2.2) := by
    rw [decode_list_delimit, hq]
    change (some (decodeNat (firstFrame z))).bind _ = _
    rw [hd]; rfl
  have hrc : bitDecode (field₁ a) = some p.2.1 := hr
  have hc' : decodeNat (firstFrame a) = p.1 := Option.some.inj hc
  have ht : field₁ (delimit b ++ (delimit t ++ es)) = t := by simp [field₁]
  simp only [rowB, Bool.and_eq_true, Bool.or_eq_true, firstFrame_delimit, afterFrame_delimit,
    frameCountEq_decode hrc, frameCountEq_decode hq, show decodeNat [true] = 1 from rfl,
    ht, sumIs_iff hsum, sumIs_iff hrow, hcol, rowOK, leB, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, decide_eq_true_eq, List.sum_cons, hR, hC, hd, hu, hf,
    apply_ite decodeNat, hc', show decodeNat [] = 0 from rfl, and_assoc]
  by_cases hl : p.2.1.length = 1
  · by_cases hlen : p.2.2.length = 1
    · have hqs : p.2.2.sum = p.2.2.getD 0 0 := by
        obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen
        simp [hv]
      rw [scalar_eq hrc hl, hqs]
    · simp [hlen]
  · simp [hl]

private theorem checkB_iff {x w : Bits} {i : DeadlockRecoveryInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkB x w = true ↔ valid i c := by
  obtain ⟨hb, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hps, hk⟩ := decode_pair_fields hx₁
  obtain ⟨ht, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hp, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hr, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hc, hes⟩ := decode_pair_fields hw₃
  have hP : bitDecode (field₁ x) = some i.2.1 := hps
  have hE : bitDecode (rest₄ w) = some c.2.2.2.2 := hes
  have hR : bitDecode (field₂ w) = some c.2.2.1 := hr
  have hC : bitDecode (field₃ w) = some c.2.2.2.1 := hc
  have hpaid : decodeNat (field₁ w) = c.2.1 := Option.some.inj hp
  have htotal : decodeNat (firstFrame w) = c.1 := Option.some.inj ht
  have hcost : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  simp only [checkB, Bool.and_eq_true, frameCountEq_decode hb, show decodeNat [true] = 1 from rfl,
    decide_eq_true_eq, valid, numResources, and_assoc]
  by_cases hl : i.1.length = 1
  · rw [column_iff hE hR (fun e => e.2.1) (fun a b e ha => by
          rw [decide_eq_true_eq, (fields ha).2.1]),
        column_iff hE hC (fun e => e.2.2.1) (fun a b e ha => by
          rw [decide_eq_true_eq, (fields ha).2.2.1]),
        aligned_iff hP hE (rowOK (decodeNat (frameAt [] (firstFrame x)))
          (decodeNat (firstFrame w)) c.2.2.2.2) (fun _ _ _ _ h₁ h₂ => rowB_iff hE h₁ h₂),
        sumIs_iff hR, sumIs_iff hC]
    simp only [leB, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, htotal, hpaid, hcost,
      scalar_eq hb hl, bound]
  · simp [hl]

/-! ### Polynomial time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyField₁ : IsPolyTime field₁ := polyAfterFrame.comp polyFirstFrame
private theorem polyField₂ : IsPolyTime field₂ := polyAfterFrame.comp polyField₁
private theorem polyField₃ : IsPolyTime field₃ := polyAfterFrame.comp polyField₂
private theorem polyRest₄ : IsPolyTime rest₄ :=
  (polyAfterFrame.comp polyAfterFrame).comp (polyAfterFrame.comp polyAfterFrame)

private theorem polyLeB {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => leB (a s) (b s) := polyNotB (polyNatLt hb ha)

private theorem polyRow : IsPolyTime fun s => rowB (firstFrame s) (field₁ s)
    (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hP := polyField₁
  have hE := hA.comp hA
  have hBit : IsPolyTime flag := polyHead polyField₃
  have hSummand : IsPolyTime fun s => summandB (firstFrame s) (field₁ s)
      (afterFrame (afterFrame s)) :=
    polyNatEq hE (polyIte (combine Bool.and (polyNotB (hP.comp hBit))
      (polyLeB (hP.comp hF) hF)) (hP.comp polyField₁) (polyConst []))
  have hR := hP.comp polyField₁
  have hQ := (hP.comp hA).comp hA
  have hd := hE.comp hF
  have hr := hE.comp polyField₁
  have hu := (hE.comp polyRest₄).comp hF
  have hrow := (hE.comp polyRest₄).comp hA
  have hz := hE.comp hBit
  have hShape := combine Bool.and (polyFrameCountEq (polyConst [true]) hR)
    (polyFrameCountEq (polyConst [true]) hQ)
  have hData := combine Bool.and (combine Bool.and hShape (polySumIs (hF.comp hF) (polyPack hd hQ)))
    (polyNatEq hr (polyFrameAt (polyConst []) hR))
  have hBounds := combine Bool.and (combine Bool.and hData (polyLeB hr hd))
    (polyNatLt hd (hF.comp polyField₁))
  have hPay := combine Bool.and hBounds
    (polyNatEq (hE.comp polyField₂) (polyIte hz (hP.comp hF) (polyConst [])))
  exact combine Bool.and (combine Bool.and (combine Bool.and hPay
    (polyAll2 hSummand hd ((hF.comp hA).comp hA) hrow)) (polySumIs hu hrow))
      (combine Bool.or hz (polyLeB hu hd))

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => checkB (X s) (W s) := by
  have hB := polyFrameAt (polyConst []) (hx.comp polyFirstFrame)
  have hT := hw.comp polyFirstFrame
  have hP := hw.comp polyField₁
  have hR := hw.comp polyField₂
  have hC := hw.comp polyField₃
  have hE := hw.comp polyRest₄
  have hK := (hx.comp polyAfterFrame).comp polyAfterFrame
  have hBounds := combine Bool.and (combine Bool.and
    (polyFrameCountEq (polyConst [true]) (hx.comp polyFirstFrame)) (polyLeB hT hB)) (polyLeB hP hK)
  have hSums := combine Bool.and (combine Bool.and hBounds (polySumIs hT hR)) (polySumIs hP hC)
  have hVal := polyAfterFrame.comp polyAfterFrame
  have hAlloc := polyAll2 (P := fun _ e v => decide (decodeNat v = decodeNat (field₁ e)))
    (polyNatEq hVal (polyField₁.comp polyField₁)) (polyConst []) hE hR
  have hCost := polyAll2 (P := fun _ e v => decide (decodeNat v = decodeNat (field₂ e)))
    (polyNatEq hVal (polyField₁.comp polyField₂)) (polyConst []) hE hC
  exact combine Bool.and (combine Bool.and (combine Bool.and hSums hAlloc) hCost)
    (polyAll2 (P := rowB) polyRow (polyPack hB (polyPack hT hE)) (hx.comp polyField₁) hE)

private theorem polyVerify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hi : PolyDecodable DeadlockRecoveryInstance := polyDecodable_prod hl
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hl hl))) hn)
  have he : PolyDecodable Entry := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod polyDecodable_bool (polyDecodable_prod hn hl))))
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_list he))))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    (polyCheck hx hw)) fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### A polynomial bound on certificate length -/

private theorem input_sizes {x : Bits} {i : DeadlockRecoveryInstance} (hx : bitDecode x = some i)
    (hm : numResources i = 1) :
    (bound i 0).size ≤ 3 * x.length + 1 ∧ i.2.2.size ≤ 3 * x.length + 1 := by
  obtain ⟨hb, hx₁⟩ := decode_pair_fields hx
  obtain ⟨-, hk⟩ := decode_pair_fields hx₁
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  constructor
  · obtain ⟨B, hB⟩ := List.length_eq_one_iff.mp hm
    rw [hB] at hb
    have h := decoded_list_nat_encode_length_le hb
    change (delimit (bitEncode B) ++ []).length ≤ _ at h
    simp only [List.append_nil, length_delimit, BinaryNatEncoding.length_bitEncode] at h
    rw [bound, hB]
    change B.size ≤ _
    omega
  · have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = i.2.2),
      BinaryNatEncoding.length_encodeNat] at h
    omega

private theorem length_valid {x : Bits} {i : DeadlockRecoveryInstance} {c : Cert}
    (hx : bitDecode x = some i) (h : valid i c) :
    (bitEncode c).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨T, P, R, C, E⟩ := c
  unfold valid at h
  dsimp only at h
  obtain ⟨hm, ht, hp, hR, hC, hr, hc, f, he, hf⟩ := h
  obtain ⟨hb, hk⟩ := input_sizes hx hm
  have hT := (Nat.size_le_size ht).trans hb
  have hP := (Nat.size_le_size hp).trans hk
  have hn : E.length ≤ x.length := by
    rw [he, List.length_ofFn]
    exact decoded_middle_list_length_le hx
  have hlist (ys : List ℕ) (hl : ys.length ≤ x.length) (hs : ys.sum.size ≤ 3 * x.length + 1) :
      (bitEncode ys).length ≤ x.length * (6 * x.length + 3) := by
    have hlen := list_nat_encode_length_le ys (3 * x.length + 1) fun y hy =>
      (Nat.size_le_size (List.le_sum_of_mem hy)).trans hs
    exact hlen.trans (Nat.mul_le_mul hl (by omega))
  have hlR := hlist R (by simpa [hr] using hn) (by rwa [hR])
  have hlC := hlist C (by simpa [hc] using hn) (by rwa [hC])
  have hentry (e : Entry) (hem : e ∈ E) :
      (bitEncode e).length ≤ x.length * (6 * x.length + 3) + 24 * x.length + 15 := by
    have hq : ∃ q : Idx i, rowOK (bound i 0) T E i.2.1[q] e := by
      rw [he, List.mem_ofFn] at hem
      obtain ⟨q, rfl⟩ := hem
      exact ⟨q, hf q⟩
    obtain ⟨q, -, -, -, -, hrd, hdt, -, hrow, hu, -⟩ := hq
    have hD := (Nat.size_le_size hdt.le).trans hT
    have hA := (Nat.size_le_size hrd).trans hD
    have hpay : e.2.2.1 ∈ C := hc.symm ▸ List.mem_map_of_mem (f := fun a : Entry => a.2.2.1) hem
    have hcost : e.2.2.1.size ≤ 3 * x.length + 1 :=
      (Nat.size_le_size (List.le_sum_of_mem hpay)).trans (by rwa [hC])
    have hsub : e.2.2.2.2.2.sum ≤ R.sum := by
      rw [hrow, hr, he, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
      apply Finset.sum_le_sum
      intro j _
      simp only [Function.comp_apply, contribution]
      split <;> simp
    have hU : e.2.2.2.2.2.sum.size ≤ 3 * x.length + 1 :=
      (Nat.size_le_size hsub).trans (by rwa [hR])
    have hL := hlist e.2.2.2.2.2 (by rw [hrow, List.length_map]; exact hn) hU
    rw [hu] at hU
    obtain ⟨d, r, k, z, u, L⟩ := e
    dsimp only at hD hA hcost hU hL
    change (delimit (bitEncode d) ++ (delimit (bitEncode r) ++ (delimit (bitEncode k) ++
      (delimit [z] ++ (delimit (bitEncode u) ++ bitEncode L))))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, List.length_nil]
    omega
  have hE : (bitEncode E).length ≤
      x.length * (2 * (x.length * (6 * x.length + 3) + 24 * x.length + 15) + 1) := by
    change ((E.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * (x.length * (6 * x.length + 3) +
      24 * x.length + 15) + 1) ?_).trans ?_
    · intro a ha
      obtain ⟨e, hem, rfl⟩ := List.mem_map.mp ha
      simp only [Function.comp_apply, length_delimit]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hentry e hem)) _
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn
  change (delimit (bitEncode T) ++ (delimit (bitEncode P) ++ (delimit (bitEncode R) ++
    (delimit (bitEncode C) ++ bitEncode E)))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.zero_le (x.length ^ 3)]

/-- **DEADLOCK RECOVERY with a single resource type belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem deadlockRecoveryOneResource_mem_NP :
    deadlockRecoveryOneResourceDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DeadlockRecoveryInstance) x with
  | none => simp [deadlockRecoveryOneResourceDec, hx, verify]
  | some i =>
    simp only [deadlockRecoveryOneResourceDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc⟩ := valid_exists hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using length_valid hx hc
      · simp [verify, hx, (checkB_iff hx (bitDecode_bitEncode c)).mpr hc]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hv.1.2
      exact valid_sound ((checkB_iff hx hc).mp hv.2)

end MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource
