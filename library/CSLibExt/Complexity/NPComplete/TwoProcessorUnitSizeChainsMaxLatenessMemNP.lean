/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Data.List.Nodup

/-!
# Two-processor unit tasks with sizes, chains and maximum lateness belong to NP

The certificate lists indices, start times and the two sides of the strict inequality
`start + due⁻ + K⁻ < due⁺ + K⁺`. The verifier checks both sums with SUBSET-SUM. It checks
capacity by comparing pairs and triples of tasks and rules out cycles by strict increase of
the start times. The index list contains both input list lengths and is closed under taking
predecessors. Thus the verifier can inspect all positions, including distinct occurrences of
identical arcs, by looping only over explicit frames. Missing certificate entries read as zero;
this still gives a total schedule on the tasks. For completeness we supply all entries: each
start and each sum is at most `due⁺ + K⁺`, so the certificate fits in `24 (|x| + 2)²` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)

/-! ### Reading the schedule on arbitrary decodable payloads -/

private abbrev Bits := List Bool

section

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

-- Inputs to a loop body are the previous environment paired with the current index.
private def Reads (f : E → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x e, bitDecode x = some e → bitDecode (r x) = some (f e)

private def Checks (P : E → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x e, bitDecode x = some e → (r x = true ↔ P e)

private theorem env (E : Type) [BitstringEncoding E] : Reads (fun e : E => e) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem num (n : ℕ) : Reads (fun _ : E => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.fst {f : E → A × B} (hf : Reads f) : Reads (fun e => (f e).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x e he => (decode_pair_fields (h x e he)).1⟩

private theorem Reads.snd {f : E → A × B} (hf : Reads f) : Reads (fun e => (f e).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x e he => (decode_pair_fields (h x e he)).2⟩

private theorem Reads.nat {f : E → ℕ} (hf : Reads f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x e, bitDecode x = some e → decodeNat (r x) = f e := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨r, hr, fun x e he => Option.some.inj (h x e he)⟩

private theorem Reads.get {l : E → List A} {j : E → ℕ} (hl : Reads l) (hj : Reads j) (d : A) :
    Reads (fun e => (l e).getD (j e) d) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj.nat
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)), ?_⟩
  intro x e he
  dsimp only
  rw [← k x e he, frameLt_decode (h x e he)]
  by_cases hj : decodeNat (s x) < (l e).length
  · simpa only [decide_eq_true hj, ite_true, List.getD_eq_getElem _ _ hj] using
      frameAt_decode (h x e he) hj
  · simp [hj]

private theorem Reads.below {l : E → List A} {j : E → ℕ} (hj : Reads j) (hl : Reads l) :
    Checks (fun e => j e < (l e).length) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj.nat
  refine ⟨_, polyFrameLt hs hr, fun x e he => ?_⟩
  rw [frameLt_decode (h x e he), k x e he, decide_eq_true_eq]

private theorem Reads.count {l : E → List A} {j : E → ℕ} (hl : Reads l) (hj : Reads j) :
    Checks (fun e => (l e).length = j e) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨s, hs, k⟩ := hj.nat
  refine ⟨_, polyFrameCountEq hs hr, fun x e he => ?_⟩
  rw [frameCountEq_decode (h x e he), k x e he, decide_eq_true_eq]

variable {a b c d : E → ℕ}

private theorem Reads.eq (ha : Reads a) (hb : Reads b) : Checks (fun e => a e = b e) := by
  obtain ⟨r, hr, h⟩ := ha.nat
  obtain ⟨s, hs, k⟩ := hb.nat
  refine ⟨_, polyNatEq hr hs, fun x e he => ?_⟩
  rw [decide_eq_true_eq, h x e he, k x e he]

private theorem Reads.lt (ha : Reads a) (hb : Reads b) : Checks (fun e => a e < b e) := by
  obtain ⟨r, hr, h⟩ := ha.nat
  obtain ⟨s, hs, k⟩ := hb.nat
  refine ⟨_, polyNatLt hr hs, fun x e he => ?_⟩
  rw [decide_eq_true_eq, h x e he, k x e he]

open Cslib.Complexity.FramedCNF Cslib.Complexity.Karp in
-- Normalize even noncanonical fields before passing them to the all-selected mask.
private theorem Reads.sum (ha : Reads a) (hb : Reads b) (hc : Reads c) (hd : Reads d) :
    Checks (fun e => a e + b e + c e = d e) := by
  obtain ⟨u, hu, hu'⟩ := ha.nat
  obtain ⟨v, hv, hv'⟩ := hb.nat
  obtain ⟨w, hw, hw'⟩ := hc.nat
  obtain ⟨t, ht, ht'⟩ := hd.nat
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hp : IsPolyTime (fun x => encodeSS [decodeNat (u x), decodeNat (v x), decodeNat (w x)]
      (decodeNat (t x))) := by
    simpa [encodeSS, Function.comp_def, normalizeNat_eq_encode_decode] using
      polyPack (ht.comp hn) (polyPack (hu.comp hn) (polyPack (hv.comp hn)
        ((hw.comp hn).comp StreamScan.polyDelimit)))
  refine ⟨_, (StreamScan.polyPair hp (polyConst [true, true, true])).comp isPolyTime_ssCheck,
    fun x e he => ?_⟩
  simp [SSVerify.ssCheck_encode, SSVerify.pick, hu' x e he, hv' x e he,
    hw' x e he, ht' x e he, Nat.add_assoc]

variable {P Q : E → Prop}

private theorem Checks.both (hp : Checks P) (hq : Checks Q) : Checks (fun e => P e ∧ Q e) := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  refine ⟨_, combine Bool.and hr hs, fun x e he => ?_⟩
  rw [Bool.and_eq_true, h x e he, k x e he]

private theorem Checks.either (hp : Checks P) (hq : Checks Q) : Checks (fun e => P e ∨ Q e) := by
  obtain ⟨r, hr, h⟩ := hp
  obtain ⟨s, hs, k⟩ := hq
  refine ⟨_, combine Bool.or hr hs, fun x e he => ?_⟩
  rw [Bool.or_eq_true, h x e he, k x e he]

private theorem Checks.neg (hp : Checks P) : Checks (fun e => ¬ P e) := by
  obtain ⟨r, hr, h⟩ := hp
  refine ⟨_, polyNotB hr, fun x e he => ?_⟩
  simp [← h x e he]

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks (fun e => P e → Q e) := by
  simpa only [Classical.or_iff_not_imp_left, not_not] using hp.neg.either hq

private theorem pack_decode {x y : Bits} {e : E} {a : A} (hx : bitDecode x = some e)
    (hy : bitDecode y = some a) : bitDecode (delimit x ++ y) = some (e, a) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := E) p, bitDecode (α := A) r with
      | some i, some j => some (i, j)
      | _, _ => none) = _
  simp [hx, hy]

private theorem Reads.every {l : E → List ℕ} {R : E × ℕ → Prop} (hl : Reads l) (hR : Checks R) :
    Checks (fun e => ∀ j ∈ l e, R (e, j)) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨f, hf, k⟩ := hR
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun x y => f (delimit x ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hf) hid hr, fun x e he => ?_⟩
  rw [allF_decode (Q := fun j => decide (R (e, j))) (h x e he)]
  · simp only [List.all_eq_true, decide_eq_true_eq]
  · intro y j hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact k _ _ (pack_decode he hy)

private theorem Reads.existsIn {l : E → List ℕ} {R : E × ℕ → Prop} (hl : Reads l) (hR : Checks R) :
    Checks (fun e => ∃ j ∈ l e, R (e, j)) := by
  simpa only [not_forall, exists_prop, not_not] using (hl.every hR.neg).neg

end

/-! ### Certificate conditions -/

private abbrev Input := TwoProcessorUnitSizeChainsMaxLatenessInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Data := Input × Cert

private def indices (i : Input) (w : Cert) : Prop :=
  (∃ j ∈ w.1, i.1.length = j) ∧ (∃ j ∈ w.1, i.2.1.length = j) ∧
    ∀ j ∈ w.1, j = 0 ∨ ∃ k ∈ w.1, k + 1 = j

private def start (w : Cert) (j : ℕ) := w.2.1.getD j 0

private def dates (i : Input) (w : Cert) : Prop :=
  0 < i.1.length ∧ ∀ j ∈ w.1, j < i.1.length →
    let t := i.1.getD j (0, 0, 0)
    let p := w.2.2.1.getD j 0
    let q := w.2.2.2.getD j 0
    (t.1 = 1 ∨ t.1 = 2) ∧ start w j + t.2.2 + i.2.2.2 = p ∧ t.2.1 + i.2.2.1 = q ∧ p < q

private def slots (i : Input) (w : Cert) : Prop :=
  ∀ j ∈ w.1, j < i.1.length → ∀ k ∈ w.1, k < i.1.length → start w j = start w k →
    j = k ∨ ((i.1.getD j (0, 0, 0)).1 = 1 ∧
      ∀ l ∈ w.1, l < i.1.length → start w j = start w l → j = l ∨ k = l)

private def arcs (i : Input) (w : Cert) : Prop :=
  ∀ j ∈ w.1, j < i.2.1.length →
    let a := i.2.1.getD j (0, 0)
    a.1 < i.1.length ∧ a.2 < i.1.length ∧ start w a.1 < start w a.2 ∧
      ∀ k ∈ w.1, k < i.2.1.length →
        let b := i.2.1.getD k (0, 0)
        (a.1 = b.1 ∨ a.2 = b.2) → j = k

private def accepts (p : Data) : Prop :=
  indices p.1 p.2 ∧ dates p.1 p.2 ∧ slots p.1 p.2 ∧ arcs p.1 p.2

private theorem checksIndices : Checks (fun p : Data => indices p.1 p.2) := by
  have d := env Data
  have j := env (Data × ℕ)
  have k := env ((Data × ℕ) × ℕ)
  have l := d.snd.fst
  exact (l.existsIn (j.fst.fst.fst.count j.snd)).both
    ((l.existsIn (j.fst.fst.snd.fst.count j.snd)).both
      (l.every ((j.snd.eq (num 0)).either (j.fst.snd.fst.existsIn
        (k.snd.sum (num 1) (num 0) k.fst.snd)))))

private theorem checksDates : Checks (fun p : Data => dates p.1 p.2) := by
  have d := env Data
  have j := env (Data × ℕ)
  have t := j.fst.fst.fst.get j.snd (0, 0, 0)
  have b := j.fst.fst.snd.snd
  have s := j.fst.snd.snd.fst.get j.snd 0
  have p := j.fst.snd.snd.snd.fst.get j.snd 0
  have q := j.fst.snd.snd.snd.snd.get j.snd 0
  exact ((num 0).below d.fst.fst).both (d.snd.fst.every ((j.snd.below j.fst.fst.fst).imp
    (((t.fst.eq (num 1)).either (t.fst.eq (num 2))).both
      ((s.sum t.snd.snd b.snd p).both ((t.snd.fst.sum b.fst (num 0) q).both (p.lt q))))))

private theorem checksSlots : Checks (fun p : Data => slots p.1 p.2) := by
  have d := env Data
  have j := env (Data × ℕ)
  have k := env ((Data × ℕ) × ℕ)
  have l := env (((Data × ℕ) × ℕ) × ℕ)
  have s := k.fst.fst.snd.snd.fst
  have r := l.fst.fst.fst.snd.snd.fst
  have third := (l.snd.below l.fst.fst.fst.fst.fst).imp
    (((r.get l.fst.fst.snd 0).eq (r.get l.snd 0)).imp
      ((l.fst.fst.snd.eq l.snd).either (l.fst.snd.eq l.snd)))
  have second := (k.snd.below k.fst.fst.fst.fst).imp
    (((s.get k.fst.snd 0).eq (s.get k.snd 0)).imp ((k.fst.snd.eq k.snd).either
      (((k.fst.fst.fst.fst.get k.fst.snd (0, 0, 0)).fst.eq (num 1)).both
        (k.fst.fst.snd.fst.every third))))
  exact d.snd.fst.every ((j.snd.below j.fst.fst.fst).imp (j.fst.snd.fst.every second))

private theorem checksArcs : Checks (fun p : Data => arcs p.1 p.2) := by
  have d := env Data
  have j := env (Data × ℕ)
  have k := env ((Data × ℕ) × ℕ)
  have l := k.fst.fst.fst.snd.fst
  have a := l.get k.fst.snd (0, 0)
  have b := l.get k.snd (0, 0)
  have unique := (k.snd.below l).imp
    (((a.fst.eq b.fst).either (a.snd.eq b.snd)).imp (k.fst.snd.eq k.snd))
  have t := j.fst.fst.fst
  have s := j.fst.snd.snd.fst
  have e := j.fst.fst.snd.fst.get j.snd (0, 0)
  exact d.snd.fst.every ((j.snd.below j.fst.fst.snd.fst).imp
    ((e.fst.below t).both ((e.snd.below t).both
      (((s.get e.fst 0).lt (s.get e.snd 0)).both (j.fst.snd.fst.every unique)))))

private theorem checksAccepts : Checks accepts :=
  checksIndices.both (checksDates.both (checksSlots.both checksArcs))

/-! ### Recovering the scheduling constraints -/

private theorem covers {l : List ℕ} (h : ∀ j ∈ l, j = 0 ∨ ∃ k ∈ l, k + 1 = j)
    {n : ℕ} (hn : ∃ j ∈ l, n = j) : ∀ j : Fin n, j.val ∈ l := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    obtain ⟨j, hj, heq⟩ := hn
    rw [← heq] at hj
    obtain ⟨k, hk, he⟩ := (h _ hj).resolve_left (Nat.succ_ne_zero _)
    have : k = n := by omega
    subst k
    intro a
    by_cases ha : a.val = n
    · rwa [ha]
    · exact ih ⟨n, hk, rfl⟩ ⟨a.val, by omega⟩

private theorem over {l : List ℕ} {n : ℕ} (h : ∀ j : Fin n, j.val ∈ l) (P : ℕ → Prop) :
    (∀ j ∈ l, j < n → P j) ↔ ∀ j : Fin n, P j.val :=
  ⟨fun f j => f _ (h j) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

-- A slot either holds at most one task, or exactly two tasks of size one.
private theorem capacity {n : ℕ} (s z : Fin n → ℕ) (hz : ∀ j, z j = 1 ∨ z j = 2) :
    (∀ j k, s j = s k → j = k ∨ (z j = 1 ∧ ∀ l, s j = s l → j = l ∨ k = l)) ↔
    ∀ u, (∑ j ∈ Finset.univ.filter fun j => s j = u, z j) ≤ 2 := by
  constructor
  · intro h u
    let t := Finset.univ.filter fun j => s j = u
    have same {a b} (ha : a ∈ t) (hb : b ∈ t) : s a = s b :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    have ht : t.card ≤ 2 := by
      by_contra! hc
      obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.mp hc
      exact (((h a b (same ha hb)).resolve_left ab).2 c (same ha hc)).elim ac bc
    by_cases he : t.card = 2
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp he
      have hs := same (a := a) (b := b) (by simp [he]) (by simp [he])
      change t.sum z ≤ 2
      rw [he, Finset.sum_pair hab, ((h a b hs).resolve_left hab).1,
        ((h b a hs.symm).resolve_left hab.symm).1]
    · refine (t.sum_le_card_nsmul z 2 (fun j _ => by have := hz j; omega)).trans ?_
      simp only [smul_eq_mul]
      omega
  · intro h a b hs
    by_cases hab : a = b
    · exact Or.inl hab
    let t := Finset.univ.filter fun j => s j = s a
    have sub : ({a, b} : Finset (Fin n)) ⊆ t := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h'
      · simp [t]
      · simp [t, Finset.mem_singleton.mp h', hs]
    have hp := (Finset.sum_le_sum_of_subset (f := z) sub).trans (h (s a))
    rw [Finset.sum_pair hab] at hp
    refine Or.inr ⟨by have := hz a; have := hz b; omega, fun c hc => ?_⟩
    have ht : t.card ≤ 2 := calc
      _ = ∑ _j ∈ t, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ t, z j := Finset.sum_le_sum fun j _ => by have := hz j; omega
      _ ≤ 2 := h (s a)
    by_contra! hne
    exact (not_lt.mpr ht) (Finset.two_lt_card_iff.mpr
      ⟨a, b, c, sub (by simp), sub (by simp), by simp [t, hc], hab, hne.1, hne.2⟩)

private theorem arcs_iff {i : Input} {w : Cert} (hi : indices i w) :
    arcs i w ↔ ChainsWellFormed i.1.length i.2.1 ∧
      ∀ a b : Fin i.1.length, (a.val, b.val) ∈ i.2.1 → start w a.val + 1 ≤ start w b.val := by
  have ha := covers hi.2.2 hi.2.1
  simp only [arcs, over ha, List.getD_eq_get, Fin.val_inj]
  constructor
  · intro h
    have step : ∀ a ∈ i.2.1, a.1 < i.1.length ∧ a.2 < i.1.length ∧ start w a.1 < start w a.2 := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      exact ⟨(h j).1, (h j).2.1, (h j).2.2.1⟩
    have uniq : ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.1 = b.1 ∨ a.2 = b.2 → a = b := by
      intro a ha b hb he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
      exact congrArg _ ((h j).2.2.2 k he)
    refine ⟨⟨List.nodup_iff_injective_get.mpr (fun j k he =>
      (h j).2.2.2 k (Or.inl (congrArg Prod.fst he))), fun a ha =>
      ⟨(step a ha).1, (step a ha).2.1⟩, fun a ha b hb he => uniq a ha b hb (.inl he),
      fun a ha b hb he => uniq a ha b hb (.inr he), ?_⟩, fun _ _ he => (step _ he).2.2⟩
    have inc : ∀ {a b}, Relation.TransGen (fun u v => (u, v) ∈ i.2.1) a b →
        start w a < start w b := by
      intro a b hab
      induction hab with
      | single he => exact (step _ he).2.2
      | tail _ he ih => exact ih.trans (step _ he).2.2
    exact fun _ hc => lt_irrefl _ (inc hc)
  · rintro ⟨⟨hnd, hb, hf, hg, -⟩, hs⟩ j
    have hj := i.2.1.get_mem j
    obtain ⟨h₁, h₂⟩ := hb _ hj
    refine ⟨h₁, h₂, hs ⟨_, h₁⟩ ⟨_, h₂⟩ hj, fun k he => List.nodup_iff_injective_get.mp hnd ?_⟩
    exact he.elim (hf _ hj _ (i.2.1.get_mem k)) (hg _ hj _ (i.2.1.get_mem k))

private theorem slots_iff {i : Input} {w : Cert} (hi : indices i w)
    (hz : ∀ j, (i.1.get j).1 = 1 ∨ (i.1.get j).1 = 2) :
    slots i w ↔ ∀ u, (∑ j ∈ Finset.univ.filter fun j : Fin i.1.length => start w j.val = u,
      (i.1.get j).1) ≤ 2 := by
  simp only [slots, over (covers hi.2.2 hi.1), List.getD_eq_get, Fin.val_inj]
  exact capacity (fun j => start w j.val) _ hz

private theorem sound {i : Input} {w : Cert} (h : accepts (i, w)) :
    WellFormed i ∧ TwoProcessorUnitSizeChainsMaxLatenessFeasible i := by
  change indices i w ∧ dates i w ∧ slots i w ∧ arcs i w at h
  obtain ⟨hi, hd, hs, ha⟩ := h
  simp only [dates, over (covers hi.2.2 hi.1), List.getD_eq_get] at hd
  obtain ⟨hw, hp⟩ := (arcs_iff hi).mp ha
  refine ⟨⟨List.length_pos_iff.mp hd.1, ?_, hw⟩, fun j => start w j.val,
    (slots_iff hi (fun j => (hd.2 j).1)).mp hs, hp, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (hd.2 j).1
  · intro j
    obtain ⟨-, he, hf, hl⟩ := hd.2 j
    dsimp only [intOf]
    omega

/-! ### Short witnesses -/

private def lhs (i : Input) (s : Fin i.1.length → ℕ) (j : Fin i.1.length) :=
  s j + (i.1.get j).2.2 + i.2.2.2

private def rhs (i : Input) (j : Fin i.1.length) := (i.1.get j).2.1 + i.2.2.1

private def witness (i : Input) (s : Fin i.1.length → ℕ) : Cert :=
  (List.range (max i.1.length i.2.1.length + 1), List.ofFn s, List.ofFn (lhs i s),
    List.ofFn (rhs i))

private theorem getFn {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem complete {i : Input} (hw : WellFormed i) {s : Fin i.1.length → ℕ}
    (hs : ∀ u, (∑ j ∈ Finset.univ.filter fun j => s j = u, (i.1.get j).1) ≤ 2)
    (hp : ∀ a b : Fin i.1.length, (a.val, b.val) ∈ i.2.1 → s a + 1 ≤ s b)
    (hl : ∀ j, lhs i s j < rhs i j) : accepts (i, witness i s) := by
  have hi : indices i (witness i s) := by
    simp only [indices, witness, List.mem_range]
    refine ⟨⟨_, by omega, rfl⟩, ⟨_, by omega, rfl⟩, ?_⟩
    rintro (_ | j) hj
    · exact .inl rfl
    · exact .inr ⟨j, by omega, rfl⟩
  have hz := fun j => hw.2.1 _ (i.1.get_mem j)
  refine ⟨hi, ?_, (slots_iff hi hz).mpr ?_, (arcs_iff hi).mpr ⟨hw.2.2, ?_⟩⟩
  · change dates i (witness i s)
    rw [dates, over (covers hi.2.2 hi.1)]
    refine ⟨List.length_pos_iff.mpr hw.1, fun j => ?_⟩
    simp only [List.getD_eq_get, start, witness, getFn]
    exact ⟨hz j, rfl, rfl, hl j⟩
  · simpa only [start, witness, getFn] using hs
  · simpa only [start, witness, getFn] using hp

-- The positive parts of the due date and bound each need at most |x| + 1 bits.
private theorem rhs_size {x : Bits} {i : Input} (hx : bitDecode x = some i) (j : Fin i.1.length) :
    (rhs i j).size ≤ x.length + 2 := by
  obtain ⟨t, r, rfl, ht, hr⟩ := decoded_pair_parts hx
  obtain ⟨a, b, rfl, _, hb⟩ := decoded_pair_parts hr
  have hk := NatPair.decoded_payload_length_le hb
  let f := fun p : ℕ × ℕ × ℕ => p.2.1.size
  have hf : ∀ y p, bitDecode y = some p → f p ≤ y.length := by
    rintro y ⟨z, d, e⟩ hy
    obtain ⟨u, v, rfl, _, hv⟩ := decoded_pair_parts hy
    have := NatPair.decoded_payload_length_le hv
    simp only [BinaryNatEncoding.length_encodeNat, List.length_append, length_delimit, f] at *
    omega
  have hd := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) (i.1.get_mem j))).trans
    (sum_le_of_decode f hf ht)
  simp only [BinaryNatEncoding.length_encodeNat] at hk
  let m := (delimit t ++ (delimit a ++ b)).length + 1
  have h₁ : (i.1.get j).2.1.size ≤ m := by
    simp only [m, List.length_append, length_delimit, f] at hd ⊢
    omega
  have h₂ : i.2.2.1.size ≤ m := by
    refine (Nat.le_add_right _ _ |>.trans hk).trans ?_
    simp only [m, List.length_append, length_delimit]
    omega
  change (rhs i j).size ≤ m + 1
  rw [Nat.size_le, pow_succ]
  have := Nat.size_le.mp h₁
  have := Nat.size_le.mp h₂
  unfold rhs
  omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {s : Fin i.1.length → ℕ} (hl : ∀ j, lhs i s j < rhs i j) :
    (bitEncode (witness i s)).length ≤ 24 * (x.length + 2) ^ 2 := by
  let m := x.length + 2
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have ha : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have bound (f : Fin i.1.length → ℕ) (h : ∀ j, f j ≤ rhs i j) :
      (bitEncode (List.ofFn f)).length ≤ m * (2 * m + 1) := by
    refine (list_nat_encode_length_le _ m ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro v hv
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact (Nat.size_le_size (h j)).trans (rhs_size hx j)
    · rw [List.length_ofFn]; omega
  have h₁ := bound s fun j => by have := hl j; unfold lhs at this; omega
  have h₂ := bound (lhs i s) fun j => (hl j).le
  have h₃ := bound (rhs i) fun _ => le_rfl
  have h₀ := bounded_nat_list_encode_length_le (List.range (max i.1.length i.2.1.length + 1)) m
    (by rw [List.length_range]; omega) (fun _ hj => by have := List.mem_range.mp hj; omega)
  change (delimit (bitEncode (List.range (max i.1.length i.2.1.length + 1))) ++
    (delimit (bitEncode (List.ofFn s)) ++ (delimit (bitEncode (List.ofFn (lhs i s))) ++
      bitEncode (List.ofFn (rhs i))))).length ≤ 24 * m ^ 2
  simp only [List.length_append, length_delimit]
  have hm : 1 ≤ m := by omega
  nlinarith

/-! ### Verifying the original bit strings -/

private def verify (f : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    f (delimit q.1 ++ q.2)

private theorem polyVerify {f : Bits → Bool} (hf : IsPolyTime f) : IsPolyTime (verify f) := by
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
    (polyDecodable_prod (polyDecodable_list pair) pair)
  have ns := polyDecodable_list polyDecodable_nat
  have cert : PolyDecodable Cert :=
    polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_prod ns ns))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w))
    ((polyPack x w).comp hf)) ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **MULTIPROCESSOR-TASK SCHEDULING `P2|chains;p_i=1;size_i|L_max` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitSizeChainsMaxLateness_mem_NP :
    twoProcessorUnitSizeChainsMaxLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, h⟩ := checksAccepts
  refine ⟨Polynomial.C 24 * (Polynomial.X + Polynomial.C 2) ^ 2, verify f, polyVerify hf,
    fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [twoProcessorUnitSizeChainsMaxLatenessDec, hx, verify]
  | some i =>
    simp only [twoProcessorUnitSizeChainsMaxLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, s, hs, hp, hd⟩
      have hl : ∀ j, lhs i s j < rhs i j := by
        intro j
        have := hd j
        unfold intOf at this
        unfold lhs rhs
        omega
      refine ⟨bitEncode (witness i s), by simpa using short hx hl, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (h _ _ (pack_decode hx (bitDecode_bitEncode _))).mpr (complete hw hs hp hl)
    · rintro ⟨y, -, hy⟩
      cases hw : bitDecode (α := Cert) y with
      | none => simp [verify, hw] at hy
      | some w =>
        simp only [verify, Bool.and_eq_true] at hy
        exact sound ((h _ _ (pack_decode hx hw)).mp hy.2)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitSizeChainsMaxLateness
