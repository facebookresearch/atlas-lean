/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.SSVerifierSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Linarith

/-!
# The two-machine multipurpose open shop with a lateness bound is in NP

`multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP` proves membership in NP. The certificate
is a table recording, for every operation, its machine, start time and finish time, together with
the sums `C + y⁻` and `d + y⁺` that the lateness check compares. A list of indices lets the
verifier traverse the table and compare operations without enumerating the values of binary time
bounds.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

section Helpers

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Computability (decodeNat)

private abbrev Bits := List Bool

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

-- Work with arbitrary successful decodings so that redundant binary digits are allowed.
private def Value (f : E → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x e, bitDecode x = some e → bitDecode (g x) = some (f e)

private def Test (P : E → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x e, bitDecode x = some e → (g x = true ↔ P e)

private theorem polyIdentity : IsPolyTime (fun x : Bits => x) :=
  isPolyTime_dup.comp isPolyTime_fst

private theorem input : Value (fun e : E => e) := ⟨_, polyIdentity, fun _ _ h => h⟩

private theorem constVal (a : A) : Value (fun _ : E => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Value.fst {f : E → A × B} (hf : Value f) : Value (fun e => (f e).1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyFirstFrame, fun x e he => (decode_pair_fields (h x e he)).1⟩

private theorem Value.snd {f : E → A × B} (hf : Value f) : Value (fun e => (f e).2) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, hg.comp polyAfterFrame, fun x e he => (decode_pair_fields (h x e he)).2⟩

private theorem Value.lift {f : E → A} (hf : Value f) : Value (fun e : E × B => f e.1) := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ he => h _ _ (decode_pair_fields he).1⟩

variable {P Q : E → Prop} {a b d : E → ℕ} {l : E → List A}

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun e => P e ∧ Q e) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun x e he => by simp [h x e he, k x e he]⟩

private theorem Test.neg (hp : Test P) : Test (fun e => ¬P e) := by
  obtain ⟨_, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun x e he => by simp [← h x e he]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun e => P e → Q e) := by
  simpa only [not_and, not_not] using (hp.and hq.neg).neg

private theorem natDecoded {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    decodeNat x = n := Option.some.inj h

private theorem Value.eq (ha : Value a) (hb : Value b) : Test (fun e => a e = b e) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  exact ⟨_, polyNatEq hf hg, fun x e he => by
    simp only [decide_eq_true_eq, natDecoded (h x e he), natDecoded (k x e he)]⟩

private theorem Value.lt (ha : Value a) (hb : Value b) : Test (fun e => a e < b e) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hb
  exact ⟨_, polyNatLt hf hg, fun x e he => by
    simp only [decide_eq_true_eq, natDecoded (h x e he), natDecoded (k x e he)]⟩

private theorem Value.le (ha : Value a) (hb : Value b) : Test (fun e => a e ≤ b e) := by
  simpa only [not_lt] using (hb.lt ha).neg

private theorem Value.bound (ha : Value a) (hl : Value l) :
    Test (fun e => a e < (l e).length) := by
  obtain ⟨_, hf, h⟩ := ha
  obtain ⟨_, hg, k⟩ := hl
  exact ⟨_, polyFrameLt hf hg, fun x e he => by
    rw [frameLt_decode (k x e he), natDecoded (h x e he), decide_eq_true_eq]⟩

private theorem Value.get (hl : Value l) (ha : Value a) (v : A) :
    Value (fun e => (l e).getD (a e) v) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hl
  refine ⟨_, polyIte (polyFrameLt hf hg) (polyFrameAt hf hg) (polyConst (bitEncode v)), ?_⟩
  intro x e he
  have hn : decodeNat (f x) = a e := natDecoded (h x e he)
  dsimp only
  rw [frameLt_decode (k x e he), ← hn]
  simp only [decide_eq_true_eq]
  split
  · next hi => simpa [List.getD, hi] using frameAt_decode (k x e he) hi
  · next hi => simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem pairDecode {x y : Bits} {e : E} {v : A}
    (he : bitDecode x = some e) (hv : bitDecode y = some v) :
    bitDecode (delimit x ++ y) = some (e, v) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode p, bitDecode r with
      | some i, some j => some (i, j)
      | _, _ => none) = some (e, v)
  rw [undelimit_delimit]
  simp [he, hv]

private theorem Value.all (hl : Value l) {R : E × A → Prop} (hr : Test R) :
    Test (fun e => ∀ v ∈ l e, R (e, v)) := by
  classical
  obtain ⟨f, hf, h⟩ := hl
  obtain ⟨g, hg, k⟩ := hr
  refine ⟨_, polyAllF (P := fun c y => g (delimit c ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) polyIdentity hf, ?_⟩
  intro x e he
  rw [allF_decode (Q := fun v => decide (R (e, v))) (h x e he) (fun y v hv =>
    Bool.eq_iff_iff.mpr ((k _ _ (pairDecode he hv)).trans decide_eq_true_iff.symm))]
  simp

private theorem Value.any (hl : Value l) {R : E × A → Prop} (hr : Test R) :
    Test (fun e => ∃ v ∈ l e, R (e, v)) := by
  simpa only [not_forall, not_not, exists_prop] using (hl.all hr.neg).neg

private theorem Value.sameLength {r : E → List B} (hl : Value l) (hr : Value r) :
    Test (fun e => (l e).length = (r e).length) := by
  obtain ⟨_, hf, h⟩ := hl
  obtain ⟨_, hg, k⟩ := hr
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true]))
    (polyConst []) hf hg, ?_⟩
  intro x e he
  rw [all2_decode (Q := fun _ _ => true) (h x e he) (k x e he) (by intros; rfl)]
  simp

-- The all-selected mask checks an addition on two normalized binary operands.
private theorem Value.sum (ha : Value a) (hb : Value b) (hd : Value d) :
    Test (fun e => a e + b e = d e) := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  obtain ⟨t, ht, u⟩ := hd
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (ht.comp hn) (polyPack (hf.comp hn) ((hg.comp hn).comp polyDelimit))
  refine ⟨_, (polyPair hs (polyConst [true, true])).comp Karp.isPolyTime_ssCheck, ?_⟩
  intro x e he
  have H : delimit (normalizeNat (t x)) ++ (delimit (normalizeNat (f x)) ++
      delimit (normalizeNat (g x))) = Karp.encodeSS [a e, b e] (d e) := by
    rw [normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode,
      normalizeNat_eq_encode_decode, natDecoded (h x e he), natDecoded (k x e he),
      natDecoded (u x e he)]
    simp [Karp.encodeSS]
  change Karp.SSVerify.ssCheck (delimit (normalizeNat (t x)) ++
    (delimit (normalizeNat (f x)) ++ delimit (normalizeNat (g x)))) [true, true] = true ↔ _
  rw [H, Karp.SSVerify.ssCheck_encode]
  simp [Karp.SSVerify.pick]

private abbrev NatRows := List (List ℕ)
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev EntryRows := List (List Entry)
private abbrev Cert := List ℕ × EntryRows
private abbrev Inst := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance

private def cell (t : EntryRows) (j s : ℕ) : Entry :=
  ((t.getD j []).getD s (0, 0, 0, 0, 0))

private def duration (p : NatRows) (j s : ℕ) := (p.getD j []).getD s 0

private def Covers (u : List ℕ) (n : ℕ) : Prop :=
  0 ∈ u ∧ ∀ j ∈ u, j < n → ∃ k ∈ u, j + 1 = k

private def Each (u : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ u, j < n → P j

private def Different (μ : NatRows) (s r : ℕ) : Prop :=
  (∀ k ∈ μ.getD s [], k ∈ μ.getD r []) →
    (∀ k ∈ μ.getD r [], k ∈ μ.getD s []) → s = r

private def Shape (μ p : NatRows) (dues u : List ℕ) : Prop :=
  0 < μ.length ∧
  (∀ row ∈ μ, 0 < row.length ∧ ∀ k ∈ row, k < 2) ∧
  0 < p.length ∧
  (∀ row ∈ p, row.length = μ.length) ∧
  dues.length = p.length ∧
  Each u μ.length fun s => Each u μ.length fun r => Different μ s r

private def Fits (μ p : NatRows) (dues : List ℕ) (yp yn : ℕ) (t : EntryRows) (j s : ℕ) : Prop :=
  let z := cell t j s
  z.1 ∈ μ.getD s [] ∧ z.2.1 + duration p j s = z.2.2.1 ∧ z.2.2.1 + yn = z.2.2.2.1 ∧
    dues.getD j 0 + yp = z.2.2.2.2 ∧ z.2.2.2.1 ≤ z.2.2.2.2

private def Compatible (t : EntryRows) (j s k r : ℕ) : Prop :=
  let z := cell t j s
  let w := cell t k r
  z.2.1 < z.2.2.1 → w.2.1 < w.2.2.1 → z.2.1 < w.2.2.1 → w.2.1 < z.2.2.1 →
    (j = k → s = r) ∧ (z.1 = w.1 → j = k ∧ s = r)

private def Accept (i : Inst) (c : Cert) : Prop :=
  Covers c.1 i.1.length ∧ Covers c.1 i.2.1.length ∧
  Shape i.1 i.2.1 i.2.2.1 c.1 ∧
  Each c.1 i.2.1.length fun j => Each c.1 i.1.length fun s =>
    Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 c.2 j s ∧
    Each c.1 i.2.1.length fun k => Each c.1 i.1.length fun r =>
      Compatible c.2 j s k r

variable {u : E → List ℕ} {μ p : E → List (List ℕ)} {t : E → List (List (ℕ × ℕ × ℕ × ℕ × ℕ))}

private theorem Value.up {f : E → A} (hf : Value f) : Value (fun e : E × ℕ => f e.1) :=
  hf.lift

private theorem last : Value (fun e : E × ℕ => e.2) := input.snd

private theorem Value.mem (ha : Value a) (hu : Value u) : Test (fun e => a e ∈ u e) := by
  simpa using hu.any (last.eq ha.up)

private theorem Value.subset {v : E → List ℕ} (hu : Value u) (hv : Value v) :
    Test (fun e => ∀ k ∈ u e, k ∈ v e) :=
  hu.all (last.mem hv.up)

private theorem Value.covers (hu : Value u) (hl : Value l) :
    Test (fun e => Covers (u e) (l e).length) :=
  ((constVal 0).mem hu).and (hu.all ((last.bound hl.up).imp
    (hu.up.any (last.up.sum (constVal 1) last))))

private theorem Value.each (hu : Value u) (hl : Value l) {R : E × ℕ → Prop} (hr : Test R) :
    Test (fun e => Each (u e) (l e).length fun j => R (e, j)) :=
  hu.all ((last.bound hl.up).imp hr)

private theorem Value.shape {dl : E → List ℕ} (hm : Value μ) (hp : Value p) (hd : Value dl)
    (hu : Value u) : Test (fun e => Shape (μ e) (p e) (dl e) (u e)) := by
  have row : Value (fun e : E × List ℕ => e.2) := input.snd
  have left := hm.up.up.get last.up []
  have right := hm.up.up.get last []
  exact ((constVal 0).bound hm).and
    ((hm.all (((constVal 0).bound row).and (row.all (last.lt (constVal 2))))).and
      (((constVal 0).bound hp).and ((hp.all (row.sameLength hm.lift)).and
        ((hd.sameLength hp).and (hu.each hm (hu.up.each hm.up
          ((left.subset right).imp ((right.subset left).imp (last.up.eq last)))))))))

private theorem Value.entry (ht : Value t) (ha : Value a) (hb : Value b) :
    Value (fun e => cell (t e) (a e) (b e)) :=
  (ht.get ha []).get hb (0, 0, 0, 0, 0)

private theorem Value.fits {dl : E → List ℕ} {yp yn : E → ℕ} (hm : Value μ) (hp : Value p)
    (hd : Value dl) (hyp : Value yp) (hyn : Value yn) (ht : Value t) (ha : Value a)
    (hb : Value b) :
    Test (fun e => Fits (μ e) (p e) (dl e) (yp e) (yn e) (t e) (a e) (b e)) := by
  have z := ht.entry ha hb
  exact (z.fst.mem (hm.get hb [])).and
    ((z.snd.fst.sum ((hp.get ha []).get hb 0) z.snd.snd.fst).and
      ((z.snd.snd.fst.sum hyn z.snd.snd.snd.fst).and
        (((hd.get ha 0).sum hyp z.snd.snd.snd.snd).and
          (z.snd.snd.snd.fst.le z.snd.snd.snd.snd))))

private theorem Value.compatible {k r : E → ℕ} (ht : Value t) (ha : Value a) (hb : Value b)
    (hk : Value k) (hr : Value r) :
    Test (fun e => Compatible (t e) (a e) (b e) (k e) (r e)) := by
  have z := ht.entry ha hb
  have w := ht.entry hk hr
  exact (z.snd.fst.lt z.snd.snd.fst).imp ((w.snd.fst.lt w.snd.snd.fst).imp
    ((z.snd.fst.lt w.snd.snd.fst).imp ((w.snd.fst.lt z.snd.snd.fst).imp
      (((ha.eq hk).imp (hb.eq hr)).and ((z.fst.eq w.fst).imp ((ha.eq hk).and (hb.eq hr)))))))

private theorem testAccept : Test (fun q : Inst × Cert => Accept q.1 q.2) := by
  have q : Value (fun q : Inst × Cert => q) := input
  have m := q.fst.fst
  have jobs := q.fst.snd.fst
  have dues := q.fst.snd.snd.fst
  have yp := q.fst.snd.snd.snd.fst
  have yn := q.fst.snd.snd.snd.snd
  have idx := q.snd.fst
  have tab := q.snd.snd
  exact (idx.covers m).and ((idx.covers jobs).and ((m.shape jobs dues idx).and
    (idx.each jobs (idx.up.each m.up
      ((m.up.up.fits jobs.up.up dues.up.up yp.up.up yn.up.up tab.up.up last.up last).and
        (idx.up.up.each jobs.up.up (idx.up.up.up.each m.up.up.up
          (tab.up.up.up.up.compatible last.up.up.up last.up.up last.up last))))))))

private theorem covers_range (n m : ℕ) (h : n ≤ m) : Covers (List.range (m + 1)) n := by
  refine ⟨List.mem_range.mpr (by omega), fun j _ hj => ⟨j + 1, List.mem_range.mpr ?_, rfl⟩⟩
  omega

private theorem each_iff {u : List ℕ} {n : ℕ} (h : Covers u n) {R : ℕ → Prop} :
    Each u n R ↔ ∀ j : Fin n, R j := by
  have mem (j : ℕ) (hj : j ≤ n) : j ∈ u := by
    induction j with
    | zero => exact h.1
    | succ j ih =>
      obtain ⟨k, hk, he⟩ := h.2 j (ih (by omega)) (by omega)
      exact he.symm ▸ hk
  exact ⟨fun f j => f j (mem j j.isLt.le) j.isLt, fun f j _ hj => f ⟨j, hj⟩⟩

private theorem get_fin {X : Type} (xs : List X) (j : Fin xs.length) (v : X) :
    xs.getD j.val v = xs.get j := by
  simp [List.getD, j.isLt]

private theorem different_iff (μ : NatRows) (s r : Fin μ.length) :
    Different μ s r ↔ ((μ.get s).toFinset = (μ.get r).toFinset → s = r) := by
  rw [Different, get_fin, get_fin]
  constructor
  · intro h he
    apply Fin.ext
    exact h (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk))
  · intro h hsr hrs
    apply congrArg Fin.val
    apply h
    ext k
    simp only [List.mem_toFinset]
    exact ⟨hsr k, hrs k⟩

private theorem shape_iff (i : Inst) {u : List ℕ} (hu : Covers u i.1.length) :
    Shape i.1 i.2.1 i.2.2.1 u ↔ WellFormed i := by
  have nd (μ : NatRows) : (μ.map List.toFinset).Nodup ↔
      ∀ s r : Fin μ.length, (μ.get s).toFinset = (μ.get r).toFinset → s = r := by
    rw [List.nodup_iff_injective_get]
    simp [Function.Injective, Fin.forall_iff]
  simp only [Shape, each_iff hu, different_iff, WellFormed, StagesWellFormed, nd,
    List.length_pos_iff, forall_and]
  tauto

private theorem overlap {a b c d : ℕ} :
    ¬Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ a < b ∧ c < d ∧ a < d ∧ c < b := by
  rw [Finset.not_disjoint_iff]
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨_, _⟩, _, _⟩
    omega
  · intro h
    exact ⟨max a c, by omega⟩

private def Checks (i : Inst) (t : EntryRows) : Prop :=
  ∀ (j : Job i) (s : Stage i), Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 t j s ∧
    ∀ (k : Job i) (r : Stage i), Compatible t j s k r

private theorem accept_iff (i : Inst) (c : Cert) (hs : Covers c.1 i.1.length)
    (hj : Covers c.1 i.2.1.length) :
    Accept i c ↔ WellFormed i ∧ Checks i c.2 := by
  simp only [Accept, hs, hj, true_and, shape_iff i hs, each_iff hs, each_iff hj, Checks]

private theorem fits_iff (i : Inst) (t : EntryRows) (j : Job i) (s : Stage i) :
    Fits i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 t j s ↔
      (cell t j s).1 ∈ i.1.get s ∧
      (cell t j s).2.1 + processingTime i j s = (cell t j s).2.2.1 ∧
      (cell t j s).2.2.1 + i.2.2.2.2 = (cell t j s).2.2.2.1 ∧
      i.2.2.1.getD j 0 + i.2.2.2.1 = (cell t j s).2.2.2.2 ∧
      (cell t j s).2.2.2.1 ≤ (cell t j s).2.2.2.2 := by
  simp only [Fits, duration, processingTime, get_fin]

private theorem sound (i : Inst) (c : Cert) (h : Accept i c) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i := by
  obtain ⟨hw, hc⟩ := (accept_iff i c h.1 h.2.1).mp h
  have fit (j : Job i) (s : Stage i) := (fits_iff i c.2 j s).mp (hc j s).1
  let σ (j : Job i) (s : Stage i) := (cell c.2 j s).2.1
  let a (j : Job i) (s : Stage i) : Fin 2 :=
    ⟨(cell c.2 j s).1, hw.1.2.1 _ (List.get_mem _ _) _ (fit j s).1⟩
  have clash (j k : Job i) (s r : Stage i)
      (hov : ¬Disjoint (Finset.Ico (σ j s) (σ j s + processingTime i j s))
        (Finset.Ico (σ k r) (σ k r + processingTime i k r))) :
      (j = k → s = r) ∧ (a j s = a k r → (j, s) = (k, r)) := by
    unfold σ at hov
    rw [(fit j s).2.1, (fit k r).2.1, overlap] at hov
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hov
    obtain ⟨hj, hm⟩ := (hc j s).2 k r h₁ h₂ h₃ h₄
    exact ⟨fun he => Fin.ext (hj (congrArg Fin.val he)), fun he =>
      Prod.ext (Fin.ext (hm (congrArg Fin.val he)).1) (Fin.ext (hm (congrArg Fin.val he)).2)⟩
  refine ⟨hw, σ, a, ⟨fun j s => (fit j s).1, ?_, ?_⟩, ?_⟩
  · intro j s r hsr
    by_contra hov
    exact hsr ((clash j j s r hov).1 rfl)
  · intro j s k r hne he
    by_contra hov
    exact hne ((clash j k s r hov).2 he)
  · intro j
    have hne : (Finset.univ : Finset (Stage i)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hw.1.1⟩⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup _ hne (fun s => σ j s + processingTime i j s)
    have hC : completionTime (processingTime i) σ j = σ j s + processingTime i j s := hs
    have key : σ j s + processingTime i j s + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1 := by
      obtain ⟨-, h₁, h₂, h₃, h₄⟩ := fit j s
      change (cell c.2 j s).2.1 + processingTime i j s + i.2.2.2.2 ≤ _
      omega
    rw [hC]
    exact key

private def scheduleTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) : EntryRows :=
  List.ofFn fun j => List.ofFn fun s =>
    ((a j s).val, σ j s, σ j s + processingTime i j s,
      σ j s + processingTime i j s + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1)

private theorem readTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) (j : Job i) (s : Stage i) :
    cell (scheduleTable i σ a) j s = ((a j s).val, σ j s, σ j s + processingTime i j s,
      σ j s + processingTime i j s + i.2.2.2.2, i.2.2.1.getD j 0 + i.2.2.2.1) := by
  simp [cell, scheduleTable, List.getD, j.isLt, s.isLt]

private theorem checksTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) (h : IsMPMOpenShopSchedule 2 i.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    Checks i (scheduleTable i σ a) := by
  intro j s
  constructor
  · rw [fits_iff, readTable]
    exact ⟨h.1 j s, rfl, rfl, rfl, (Nat.add_le_add_right (Finset.le_sup
      (f := fun r => σ j r + processingTime i j r) (Finset.mem_univ s)) _).trans (hk j)⟩
  · intro k r
    simp only [Compatible, readTable]
    intro h₁ h₂ h₃ h₄
    have hov := overlap.mpr ⟨h₁, h₂, h₃, h₄⟩
    constructor
    · intro he
      obtain rfl := Fin.ext he
      by_contra hn
      exact hov (h.2.1 j s r (fun he => hn (congrArg Fin.val he)))
    · intro he
      have heq : (j, s) = (k, r) := by
        by_contra hn
        exact hov (h.2.2 j s k r hn (Fin.ext he))
      exact ⟨congrArg Fin.val (Prod.mk.inj heq).1, congrArg Fin.val (Prod.mk.inj heq).2⟩

private theorem length_list_le {xs : List A} {L : ℕ}
    (h : ∀ v ∈ xs, (bitEncode v).length ≤ L) :
    (bitEncode xs).length ≤ xs.length * (2 * L + 1) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons v xs ih =>
    have hv := h v (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change (delimit (bitEncode v) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem length_ofFn_le {n L : ℕ} (f : Fin n → A)
    (h : ∀ j, (bitEncode (f j)).length ≤ L) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * L + 1) := by
  have hb := length_list_le (xs := List.ofFn f) (L := L) (fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact h j)
  simpa only [List.length_ofFn] using hb

private theorem size_le_of_decode {x : Bits} {n : ℕ} (h : bitDecode x = some n) :
    n.size ≤ x.length + 1 := by
  rw [← natDecoded h, ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le x

private theorem length_entry (v : Entry) :
    (bitEncode v).length = 2 * v.1.size + 2 * v.2.1.size + 2 * v.2.2.1.size +
      2 * v.2.2.2.1.size + v.2.2.2.2.size + 4 := by
  change (delimit (bitEncode v.1) ++ (delimit (bitEncode v.2.1) ++ (delimit (bitEncode v.2.2.1) ++
    (delimit (bitEncode v.2.2.2.1) ++ bitEncode v.2.2.2.2)))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem member_length_le (l : List A) (v : A) (h : v ∈ l) :
    (bitEncode v).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    change (bitEncode v).length ≤ (delimit (bitEncode b) ++ bitEncode l).length
    simp only [List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

private theorem getD_size_le (l : List ℕ) (j : ℕ) :
    (l.getD j 0).size ≤ (bitEncode l).length := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, ← BinaryNatEncoding.length_bitEncode]
    exact member_length_le l _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]
    simp

private theorem length_cert_le {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin 2)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    (bitEncode ((List.range (i.1.length + i.2.1.length + 1), scheduleTable i σ a) :
      Cert)).length ≤ 200 * (x.length + 1) ^ 3 := by
  obtain ⟨μ, jobs, dues, yp, yn⟩ := i
  obtain ⟨Up, r₁, rfl, hU, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Jp, r₂, rfl, hJ, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Dp, Yp, rfl, hD, hY⟩ := decoded_pair_parts hr₂
  obtain ⟨Pp, Np, rfl, hP, hNn⟩ := decoded_pair_parts hY
  have hμ := decoded_list_length_le hU
  have hjobs := decoded_list_length_le hJ
  have hds := decoded_list_nat_encode_length_le hD
  have hyp := size_le_of_decode hP
  dsimp only at σ a hk hμ hjobs ⊢
  set N := (delimit Up ++ (delimit Jp ++ (delimit Dp ++ (delimit Pp ++ Np)))).length with hN
  have hlen : N = 2 * Up.length + 1 + (2 * Jp.length + 1 +
      (2 * Dp.length + 1 + (2 * Pp.length + 1 + Np.length))) := by
    simp only [hN, List.length_append, length_delimit]
  have hr : μ.length ≤ N := by omega
  have hn : jobs.length ≤ N := by omega
  have hdN : (bitEncode dues).length ≤ 3 * N := by omega
  have hypN : yp.size ≤ 3 * N := by omega
  have hidx := length_list_le (xs := List.range (μ.length + jobs.length + 1))
    (L := μ.length + jobs.length + 1) (fun v hv => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr ((List.mem_range.mp hv).trans Nat.lt_two_pow_self))
  have htab := length_ofFn_le (L := μ.length * (2 * (25 * N + 25) + 1))
    (fun j : Fin jobs.length => List.ofFn fun s : Fin μ.length =>
        ((a j s).val, σ j s, σ j s + processingTime (μ, jobs, dues, yp, yn) j s,
          σ j s + processingTime (μ, jobs, dues, yp, yn) j s + yn, dues.getD j 0 + yp))
    (fun j => by
    refine length_ofFn_le (L := 25 * N + 25) _ (fun s => ?_)
    have hc : σ j s + processingTime (μ, jobs, dues, yp, yn) j s + yn ≤ dues.getD j 0 + yp :=
      (Nat.add_le_add_right (Finset.le_sup
        (f := fun r => σ j r + processingTime (μ, jobs, dues, yp, yn) j r)
        (Finset.mem_univ s)) _).trans (hk j)
    have hd1 : dues.getD j 0 < 2 ^ (3 * N) := Nat.size_le.mp ((getD_size_le dues j).trans hdN)
    have hy1 : yp < 2 ^ (3 * N) := Nat.size_le.mp hypN
    have hD : (dues.getD j 0 + yp).size ≤ 3 * N + 1 :=
      Nat.size_le.mpr (by rw [pow_succ]; omega)
    have h₁ : (a j s).val.size ≤ 1 := Nat.size_le.mpr (a j s).isLt
    have h₂ : (σ j s).size ≤ 3 * N + 1 := (Nat.size_le_size (by omega)).trans hD
    have h₃ : (σ j s + processingTime (μ, jobs, dues, yp, yn) j s).size ≤ 3 * N + 1 :=
      (Nat.size_le_size (by omega)).trans hD
    have h₄ := (Nat.size_le_size hc).trans hD
    rw [length_entry]
    dsimp only
    omega)
  rw [List.length_range] at hidx
  change (delimit (bitEncode (List.range (μ.length + jobs.length + 1))) ++
    bitEncode (scheduleTable (μ, jobs, dues, yp, yn) σ a)).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : (μ.length + jobs.length + 1) * (2 * (μ.length + jobs.length + 1) + 1) ≤
      (2 * N + 1) * (4 * N + 3) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : μ.length * (2 * (25 * N + 25) + 1) ≤ N * (50 * N + 51) :=
    Nat.mul_le_mul hr (by omega)
  have h₃ : jobs.length * (2 * (μ.length * (2 * (25 * N + 25) + 1)) + 1) ≤
      N * (2 * (N * (50 * N + 51)) + 1) :=
    Nat.mul_le_mul hn (by omega)
  have htab' : (bitEncode (scheduleTable (μ, jobs, dues, yp, yn) σ a)).length ≤
      N * (2 * (N * (50 * N + 51)) + 1) := htab.trans h₃
  nlinarith

private theorem polyAcceptInputs {g : Bits → Bool} (hg : IsPolyTime g) :
    IsPolyTime fun q : Bits × Bits => (bitDecode (α := Inst) q.1).isSome &&
      (bitDecode (α := Cert) q.2).isSome && g (delimit q.1 ++ q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hrows : PolyDecodable (List (List ℕ)) := polyDecodable_list (polyDecodable_list
    polyDecodable_nat)
  have hinst : PolyDecodable Inst :=
    polyDecodable_prod hrows (polyDecodable_prod hrows (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat)))
  have hcert : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    ((polyPack hX hW).comp hg)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

end Helpers

/-- **`OMPM2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨g, hg, hgc⟩ := testAccept
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 3, _, polyAcceptInputs hg, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := Inst) x with
  | none => simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, hx]
  | some i =>
    simp only [multipurposeOpenShopTwoMachinesMaximumLatenessDec, hx, decide_eq_true_eq,
      Option.isSome_some, Bool.true_and]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      let c : Cert := (List.range (i.1.length + i.2.1.length + 1), scheduleTable i σ a)
      refine ⟨BitstringEncoding.bitEncode c, ?_, ?_⟩
      · simpa using length_cert_le hx σ a hk
      · rw [BitstringEncoding.bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        refine (hgc _ _ (pairDecode hx (BitstringEncoding.bitDecode_bitEncode c))).mpr ?_
        change Accept i c
        rw [accept_iff i c (covers_range _ _ (by omega)) (covers_range _ _ (by omega))]
        exact ⟨hw, checksTable i σ a hs hk⟩
    · rintro ⟨w, -, hv⟩
      cases hw : BitstringEncoding.bitDecode (α := Cert) w with
      | none => simp [hw] at hv
      | some c =>
        simp only [hw, Option.isSome_some, Bool.true_and] at hv
        exact sound i c ((hgc _ _ (pairDecode hx hw)).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
