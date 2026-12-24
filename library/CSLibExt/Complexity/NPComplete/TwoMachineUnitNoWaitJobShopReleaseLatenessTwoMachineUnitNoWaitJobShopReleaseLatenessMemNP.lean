/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import MathlibExt.Computability.TuringMachine.Composition

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, MAXIMUM LATENESS, belongs to NP

This module proves `twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP`.

Under the no-wait condition a schedule is fixed by the start time `S_j` of the first operation of
each job: operation `k` of job `j` starts at `S_j + k`. Two operations of distinct jobs meet on
a machine exactly when the intervals `[S_j, S_j + n_j)` overlap and `μ_j + S_j`, `μ_j' + S_j'`
have the same parity. The lateness bound `S_j + n_j - d_j ≤ K` gives `S_j ≤ K⁺ + d⁺_j`, so the
start times have polynomially many bits even though the operation counts are binary.

The certificate lists, for each job, its start time `S_j` together with the half `h_j` and the
parity bit `b_j` of `μ_j + S_j`. It also lists positions to iterate over: the list must contain
zero and, with each position below the number of jobs, its successor. The verifier is assembled
from polynomial-time readers and tests of the framed binary encoding.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool

/-! ### Readers and tests on encoded values -/

/-- `f` can be read off any payload decoding to `a`: the output need only decode to `f a`. -/
private def Rd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

/-- `P` is decided in polynomial time on every payload that decodes. -/
private def Ck {α : Type} [BitstringEncoding α] (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem polyId : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩

private theorem Rd.comp {f : α → β} {g : β → γ} (hf : Rd f) (hg : Rd g) :
    Rd (fun a => g (f a)) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨fun x => v (u x), hu.comp hv, fun x a h => ev _ _ (eu x a h)⟩

private theorem Rd.fst : Rd (fun p : α × β => p.1) :=
  ⟨firstFrame, polyFirstFrame, fun _ ⟨_, _⟩ h => (decode_pair_fields h).1⟩

private theorem Rd.snd : Rd (fun p : α × β => p.2) :=
  ⟨afterFrame, polyAfterFrame, fun _ ⟨_, _⟩ h => (decode_pair_fields h).2⟩

private theorem Rd.const (b : β) : Rd (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Rd.nat {f : α → ℕ} (hf : Rd f) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → decodeNat (g x) = f a := by
  obtain ⟨g, hg, e⟩ := hf
  exact ⟨g, hg, fun x a h => Option.some.inj (e x a h)⟩

private theorem Rd.add {f g : α → ℕ} (hf : Rd f) (hg : Rd g) : Rd (fun a => f a + g a) := by
  obtain ⟨u, hu, eu⟩ := hf.nat
  obtain ⟨v, hv, ev⟩ := hg.nat
  refine ⟨_, polyEncodeAdd hu hv, fun x a h => ?_⟩
  dsimp only
  rw [eu x a h, ev x a h]
  exact bitDecode_bitEncode (f a + g a)

private theorem Rd.getD {l : α → List β} {n : α → ℕ} (hl : Rd l) (hn : Rd n) (d : β) :
    Rd (fun a => (l a).getD (n a) d) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨u, hu, eu⟩ := hn.nat
  refine ⟨_, polyIte (polyFrameLt hu hg) (polyFrameAt hu hg) (polyConst (bitEncode d)),
    fun x a h => ?_⟩
  dsimp only
  rw [frameLt_decode (e x a h), ← eu x a h]
  by_cases hk : decodeNat (u x) < (l a).length
  · simp only [hk, decide_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hk]
    exact frameAt_decode (e x a h) hk
  · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by omega)]
    exact bitDecode_bitEncode d

private theorem Rd.below {l : α → List β} {n : α → ℕ} (hl : Rd l) (hn : Rd n) :
    Ck (fun a => n a < (l a).length) := by
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨u, hu, eu⟩ := hn.nat
  exact ⟨_, polyFrameLt hu hg, fun x a h => by simp [frameLt_decode (e x a h), eu x a h]⟩

private theorem Rd.lt {f g : α → ℕ} (hf : Rd f) (hg : Rd g) : Ck (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf.nat
  obtain ⟨v, hv, ev⟩ := hg.nat
  exact ⟨_, polyNatLt hu hv, fun x a h => by simp [eu x a h, ev x a h]⟩

private theorem Rd.eq {f g : α → ℕ} (hf : Rd f) (hg : Rd g) : Ck (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf.nat
  obtain ⟨v, hv, ev⟩ := hg.nat
  exact ⟨_, polyNatEq hu hv, fun x a h => by simp [eu x a h, ev x a h]⟩

private theorem Ck.and {P Q : α → Prop} (hp : Ck P) (hq : Ck Q) : Ck (fun a => P a ∧ Q a) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun x a h => by
    rw [Bool.and_eq_true, ef x a h, eg x a h]⟩

private theorem Ck.or {P Q : α → Prop} (hp : Ck P) (hq : Ck Q) : Ck (fun a => P a ∨ Q a) := by
  obtain ⟨f, hf, ef⟩ := hp
  obtain ⟨g, hg, eg⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun x a h => by
    rw [Bool.or_eq_true, ef x a h, eg x a h]⟩

private theorem Ck.not {P : α → Prop} (hp : Ck P) : Ck (fun a => ¬ P a) := by
  obtain ⟨f, hf, ef⟩ := hp
  exact ⟨_, polyNotB hf, fun x a h => by simp [← ef x a h]⟩

private theorem Ck.imp {P Q : α → Prop} (hp : Ck P) (hq : Ck Q) : Ck (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.not.or hq

private theorem Rd.le {f g : α → ℕ} (hf : Rd f) (hg : Rd g) : Ck (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (hg.lt hf).not

private theorem decode_pack {x y : Bits} {a : α} {b : β} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some u, some v => some (u, v)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hx, hy]

private theorem Ck.all {l : α → List β} (hl : Rd l) {P : α → β → Prop}
    (hp : Ck (fun q : α × β => P q.1 q.2)) : Ck (fun a => ∀ b ∈ l a, P a b) := by
  classical
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨f, hf, ef⟩ := hp
  refine ⟨fun x => allF (fun c y => f (delimit c ++ y)) x (g x),
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp hf) polyId hg, fun x a h => ?_⟩
  dsimp only
  rw [allF_decode (Q := fun b => decide (P a b)) (e x a h)
    (fun y b hy => Bool.eq_iff_iff.mpr (by simpa using ef _ (a, b) (decode_pack h hy)))]
  simp

private theorem Ck.any {l : α → List β} (hl : Rd l) {P : α → β → Prop}
    (hp : Ck (fun q : α × β => P q.1 q.2)) : Ck (fun a => ∃ b ∈ l a, P a b) := by
  classical
  obtain ⟨g, hg, e⟩ := hl
  obtain ⟨f, hf, ef⟩ := hp
  refine ⟨fun x => anyF (fun c y => f (delimit c ++ y)) x (g x),
    polyAnyF ((polyPack polyFirstFrame polyAfterFrame).comp hf) polyId hg, fun x a h => ?_⟩
  dsimp only
  rw [anyF_decode (Q := fun b => decide (P a b)) (e x a h)
    (fun y b hy => Bool.eq_iff_iff.mpr (by simpa using ef _ (a, b) (decode_pack h hy)))]
  simp

/-! ### The certificate check -/

private abbrev Inst := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance

/-- Start time `S_j`, half `h_j` and parity bit `b_j` of `μ_j + S_j`. -/
private abbrev Entry := ℕ × ℕ × ℕ

private abbrev Cert := List ℕ × List Entry

private def job (i : Inst) (j : ℕ) : ℕ × ℕ × ℕ × (ℕ × ℕ) := i.1.getD j (0, 0, 0, 0, 0)

private def ent (w : Cert) (j : ℕ) : Entry := w.2.getD j (0, 0, 0)

/-- The checks on one job: well-formedness, release date, lateness and the parity witness. -/
private def JobOK (i : Inst) (w : Cert) (j : ℕ) : Prop :=
  ((job i j).1 = 1 ∨ (job i j).1 = 2) ∧ 0 < (job i j).2.1 ∧ (job i j).2.2.1 ≤ (ent w j).1 ∧
    (ent w j).1 + (job i j).2.1 + (job i j).2.2.2.2 + i.2.2 ≤ i.2.1 + (job i j).2.2.2.1 ∧
    (job i j).1 + (ent w j).1 = (ent w j).2.1 + (ent w j).2.1 + (ent w j).2.2 ∧
    (ent w j).2.2 ≤ 1

/-- Two distinct jobs never meet: their intervals are disjoint or their parities differ. -/
private def Apart (i : Inst) (w : Cert) (j j' : ℕ) : Prop :=
  j = j' ∨ ¬ ((ent w j).1 < (ent w j').1 + (job i j').2.1 ∧
    (ent w j').1 < (ent w j).1 + (job i j).2.1 ∧ (ent w j).2.2 = (ent w j').2.2)

private def check (i : Inst) (w : Cert) : Prop :=
  (∃ z ∈ w.1, z = 0) ∧ ∀ j ∈ w.1, j < i.1.length →
    (∃ m ∈ w.1, m = j + 1) ∧ JobOK i w j ∧ ∀ j' ∈ w.1, j' < i.1.length → Apart i w j j'

private theorem rdJob {σ : Type} [BitstringEncoding σ] {I : σ → Inst} {J : σ → ℕ} (hI : Rd I)
    (hJ : Rd J) : Rd (fun s => job (I s) (J s)) :=
  (hI.comp Rd.fst).getD hJ _

private theorem rdEnt {σ : Type} [BitstringEncoding σ] {W : σ → Cert} {J : σ → ℕ} (hW : Rd W)
    (hJ : Rd J) : Rd (fun s => ent (W s) (J s)) :=
  (hW.comp Rd.snd).getD hJ _

private theorem ckJobOK {σ : Type} [BitstringEncoding σ] {I : σ → Inst} {W : σ → Cert}
    {J : σ → ℕ} (hI : Rd I) (hW : Rd W) (hJ : Rd J) :
    Ck (fun s => JobOK (I s) (W s) (J s)) := by
  have hj := rdJob hI hJ
  have he := rdEnt hW hJ
  have hμ := hj.comp Rd.fst
  have hn := hj.comp (Rd.snd.comp Rd.fst)
  have hr := hj.comp (Rd.snd.comp (Rd.snd.comp Rd.fst))
  have hdp := hj.comp (Rd.snd.comp (Rd.snd.comp (Rd.snd.comp Rd.fst)))
  have hdn := hj.comp (Rd.snd.comp (Rd.snd.comp (Rd.snd.comp Rd.snd)))
  have hS := he.comp Rd.fst
  have hh := he.comp (Rd.snd.comp Rd.fst)
  have hb := he.comp (Rd.snd.comp Rd.snd)
  have hKp := hI.comp (Rd.snd.comp Rd.fst)
  have hKn := hI.comp (Rd.snd.comp Rd.snd)
  exact ((hμ.eq (Rd.const 1)).or (hμ.eq (Rd.const 2))).and (((Rd.const 0).lt hn).and
    ((hr.le hS).and (((((hS.add hn).add hdn).add hKn).le (hKp.add hdp)).and
    (((hμ.add hS).eq ((hh.add hh).add hb)).and (hb.le (Rd.const 1))))))

private theorem ckApart {σ : Type} [BitstringEncoding σ] {I : σ → Inst} {W : σ → Cert}
    {J J' : σ → ℕ} (hI : Rd I) (hW : Rd W) (hJ : Rd J) (hJ' : Rd J') :
    Ck (fun s => Apart (I s) (W s) (J s) (J' s)) := by
  have hS := (rdEnt hW hJ).comp Rd.fst
  have hS' := (rdEnt hW hJ').comp Rd.fst
  have hb := (rdEnt hW hJ).comp (Rd.snd.comp Rd.snd)
  have hb' := (rdEnt hW hJ').comp (Rd.snd.comp Rd.snd)
  have hn := (rdJob hI hJ).comp (Rd.snd.comp Rd.fst)
  have hn' := (rdJob hI hJ').comp (Rd.snd.comp Rd.fst)
  exact (hJ.eq hJ').or (((hS.lt (hS'.add hn')).and ((hS'.lt (hS.add hn)).and (hb.eq hb'))).not)

private theorem ckCheck : Ck (fun p : Inst × Cert => check p.1 p.2) := by
  have hI : Rd (fun p : Inst × Cert => p.1) := Rd.fst
  have hW : Rd (fun p : Inst × Cert => p.2) := Rd.snd
  have hL := hW.comp Rd.fst
  unfold check
  refine (Ck.any hL ?_).and (Ck.all hL ?_)
  · exact Rd.snd.eq (Rd.const 0)
  have hI1 : Rd (fun q : (Inst × Cert) × ℕ => q.1.1) := Rd.fst.comp hI
  have hW1 : Rd (fun q : (Inst × Cert) × ℕ => q.1.2) := Rd.fst.comp hW
  have hj : Rd (fun q : (Inst × Cert) × ℕ => q.2) := Rd.snd
  have hlen := hI1.comp Rd.fst
  refine (hlen.below hj).imp ((Ck.any (hW1.comp Rd.fst) ?_).and ((ckJobOK hI1 hW1 hj).and
    (Ck.all (hW1.comp Rd.fst) ?_)))
  · exact Rd.snd.eq ((Rd.fst.comp hj).add (Rd.const 1))
  · have hj' : Rd (fun q : ((Inst × Cert) × ℕ) × ℕ => q.2) := Rd.snd
    have hI2 : Rd (fun q : ((Inst × Cert) × ℕ) × ℕ => q.1.1.1) := Rd.fst.comp hI1
    have hW2 : Rd (fun q : ((Inst × Cert) × ℕ) × ℕ => q.1.1.2) := Rd.fst.comp hW1
    have hj1 : Rd (fun q : ((Inst × Cert) × ℕ) × ℕ => q.1.2) := Rd.fst.comp hj
    have hlen' : Rd (fun q : ((Inst × Cert) × ℕ) × ℕ => q.1.1.1.1) := hI2.comp Rd.fst
    exact (hlen'.below hj').imp (ckApart hI2 hW2 hj1 hj')

/-- Malformed inputs and certificates are rejected before the raw test runs. -/
private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode (α := Inst) x = some i ∧
      bitDecode (α := Cert) w = some c ∧ check i c := by
  obtain ⟨g, hg, h⟩ := ckCheck
  let v : Bits × Bits → Bool := fun q =>
    (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      g (delimit q.1 ++ q.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hn := polyDecodable_nat
    have hi : PolyDecodable Inst := polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn
        (polyDecodable_prod hn (polyDecodable_prod hn hn))))) (polyDecodable_prod hn hn)
    have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list hn)
      (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
    refine polyFromRaw (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx)
      (hc _ hw)) ((polyPack hx hw).comp hg)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, v]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simpa [v, hx, hw] using h _ (i, c) (decode_pack hx hw)

/-! ### Soundness -/

private theorem job_get (i : Inst) (j : Fin i.1.length) : job i j = i.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem mem_of_check {i : Inst} {w : Cert} (h : check i w) :
    ∀ j ≤ i.1.length, j ∈ w.1 := by
  intro j hj
  induction j with
  | zero =>
    obtain ⟨z, hz, rfl⟩ := h.1
    exact hz
  | succ j ih =>
    obtain ⟨m, hm, rfl⟩ := (h.2 j (ih (by omega)) (by omega)).1
    exact hm

private theorem sound {i : Inst} {w : Cert} (h : check i w) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i := by
  have hmem := mem_of_check h
  have ok (j : Fin i.1.length) : JobOK i w j := (h.2 j (hmem j j.isLt.le) j.isLt).2.1
  have apart (j j' : Fin i.1.length) : Apart i w j j' :=
    (h.2 j (hmem j j.isLt.le) j.isLt).2.2 j' (hmem j' j'.isLt.le) j'.isLt
  have okj (j : Fin i.1.length) := ok j
  simp only [JobOK, job_get] at okj
  refine ⟨?_, fun o => (ent w o.1).1 + o.2.1, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨(okj j).1, (okj j).2.1⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne hm
    have hk := k.isLt
    have hk' := k'.isLt
    by_cases hjj : j = j'
    · subst hjj
      have hv : k.val ≠ k'.val := fun e => hne (congrArg (Sigma.mk j) (Fin.ext e))
      dsimp only
      omega
    · have ha := apart j j'
      unfold Apart at ha
      rw [job_get, job_get] at ha
      have hv : j.val ≠ j'.val := fun e => hjj (Fin.ext e)
      simp only [hv, false_or] at ha
      have oj := okj j
      have oj' := okj j'
      unfold machine at hm
      dsimp only at hm ⊢
      by_contra hc
      have he : (ent w j).1 + k.val = (ent w j').1 + k'.val := by omega
      apply ha
      refine ⟨by omega, by omega, ?_⟩
      split_ifs at hm <;> omega
  · intro j k k' hk
    dsimp only
    omega
  · intro j k hk
    dsimp only
    have := (okj j).2.2.1
    omega
  · intro j k hk
    dsimp only
    have := (okj j).2.2.2.1
    push_cast
    omega

/-! ### Completeness with a short certificate -/

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  have h := Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  rwa [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat] at h

private theorem decoded_nat_lt {p : Bits} {a : ℕ} (h : bitDecode p = some a) :
    a < 2 ^ (p.length + 1) := by
  rw [← Option.some.inj h]
  exact Nat.size_le.mp (size_decodeNat_le p)

private theorem input_bounds {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1 < 2 ^ (x.length + 1) ∧
      ∀ J ∈ i.1, J.2.2.2.1 < 2 ^ (x.length + 1) := by
  obtain ⟨jobs, Kp, Kn⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨r₁, r₂, rfl, h₁, -⟩ := decoded_pair_parts hr
  have hlen := decoded_list_length_le hp
  have hK := decoded_nat_lt h₁
  have hsum := sum_le_of_decode (fun J : ℕ × ℕ × ℕ × (ℕ × ℕ) => J.2.2.2.1.size - 1)
    (fun b J hb => by
      obtain ⟨μ, n, rel, dp, dn⟩ := J
      obtain ⟨b₁, b₂, rfl, -, hb₂⟩ := decoded_pair_parts hb
      obtain ⟨b₃, b₄, rfl, -, hb₄⟩ := decoded_pair_parts hb₂
      obtain ⟨b₅, b₆, rfl, -, hb₆⟩ := decoded_pair_parts hb₄
      obtain ⟨b₇, b₈, rfl, hb₇, -⟩ := decoded_pair_parts hb₆
      have hs : dp.size ≤ b₇.length + 1 := by
        rw [← Option.some.inj hb₇]
        exact size_decodeNat_le b₇
      simp only [List.length_append, length_delimit]
      omega) hp
  simp only [List.length_append, length_delimit] at hK ⊢
  refine ⟨by omega, lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega)),
    fun J hJ => ?_⟩
  have hle : J.2.2.2.1.size - 1 ≤ (jobs.map fun J => J.2.2.2.1.size - 1).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨J, hJ, rfl⟩)
  exact Nat.size_le.mp (by omega)

private theorem entries_length (E : List Entry) (s : ℕ)
    (h : ∀ e ∈ E, e.1 < 2 ^ s ∧ e.2.1 < 2 ^ s ∧ e.2.2 < 2 ^ s) :
    (bitEncode E).length ≤ E.length * (10 * s + 5) := by
  induction E with
  | nil => exact Nat.zero_le _
  | cons e E ih =>
    obtain ⟨h₁, h₂, h₃⟩ := h e (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    have s₁ := Nat.size_le.mpr h₁
    have s₂ := Nat.size_le.mpr h₂
    have s₃ := Nat.size_le.mpr h₃
    change (delimit (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++
      bitEncode e.2.2)) ++ bitEncode E).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons]
    have hm : (E.length + 1) * (10 * s + 5) = E.length * (10 * s + 5) + (10 * s + 5) :=
      Nat.add_one_mul _ _
    omega

private theorem cert_length (n s : ℕ) (L : List ℕ) (E : List Entry) (hL : L.length ≤ n + 1)
    (hL' : ∀ a ∈ L, a < n + 1) (hE : E.length ≤ n)
    (hs : ∀ e ∈ E, e.1 < 2 ^ s ∧ e.2.1 < 2 ^ s ∧ e.2.2 < 2 ^ s) :
    (bitEncode (L, E)).length ≤ 2 * ((n + 1) * (2 * (n + 1) + 1)) + 1 + n * (10 * s + 5) := by
  have h₁ := bounded_nat_list_encode_length_le L (n + 1) hL hL'
  have h₂ := (entries_length E s hs).trans (Nat.mul_le_mul_right _ hE)
  change (delimit (bitEncode L) ++ bitEncode E).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : TwoMachineUnitNoWaitJobShopReleaseLatenessFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 35 * (x.length + 1) ^ 2 ∧ check i w := by
  obtain ⟨σ, hdis, hnw, hrel, hlate⟩ := hf
  obtain ⟨hn, hK, hd⟩ := input_bounds hx
  have pos (j : Fin i.1.length) : 0 < (i.1.get j).2.1 := (hw _ (List.get_mem _ j)).2
  have mach (j : Fin i.1.length) : (i.1.get j).1 = 1 ∨ (i.1.get j).1 = 2 :=
    (hw _ (List.get_mem _ j)).1
  let st (j : Fin i.1.length) : ℕ := σ ⟨j, ⟨0, pos j⟩⟩
  let entry (j : Fin i.1.length) : Entry :=
    (st j, ((i.1.get j).1 + st j) / 2, ((i.1.get j).1 + st j) % 2)
  have hσ (j : Fin i.1.length) (k : Fin (i.1.get j).2.1) : σ ⟨j, k⟩ = st j + k := by
    obtain ⟨k, hk⟩ := k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hnw j ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl, ih (by omega)]
      rfl
  have hent (j : Fin i.1.length) : ent ([], List.ofFn entry) j = entry j := by
    unfold ent
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have hent' (L : List ℕ) (j : Fin i.1.length) : ent (L, List.ofFn entry) j = entry j :=
    hent j
  have late (j : Fin i.1.length) :
      st j + (i.1.get j).2.1 + (i.1.get j).2.2.2.2 + i.2.2 ≤ i.2.1 + (i.1.get j).2.2.2.1 := by
    have h := hlate j ⟨(i.1.get j).2.1 - 1, by have := pos j; omega⟩
      (by have := pos j; dsimp only; omega)
    rw [hσ] at h
    have := pos j
    dsimp only at h
    push_cast at h
    omega
  have small (j : Fin i.1.length) : st j < 2 ^ (x.length + 2) := by
    have h₁ := hd _ (List.get_mem _ j)
    have := late j
    rw [pow_succ]
    omega
  refine ⟨(List.range (i.1.length + 1), List.ofFn entry), ?_, ?_⟩
  · have hb := cert_length x.length (x.length + 2) (List.range (i.1.length + 1))
      (List.ofFn entry) (by simp; omega) (fun a ha => by simp at ha; omega) (by simp; omega)
      (by
        intro e he
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
        have h₁ := small j
        have h₂ := mach j
        have hp : 2 ≤ 2 ^ (x.length + 2) := by
          rw [pow_succ]
          have := Nat.one_le_two_pow (n := x.length + 1)
          omega
        dsimp only [entry]
        omega)
    refine hb.trans ?_
    nlinarith
  · refine ⟨⟨0, by simp, rfl⟩, fun j _ hj => ?_⟩
    let J : Fin i.1.length := ⟨j, hj⟩
    have eJ : job i j = i.1.get J := job_get i J
    have nJ : ent (List.range (i.1.length + 1), List.ofFn entry) j = entry J := hent' _ J
    refine ⟨⟨j + 1, by simp; omega, rfl⟩, ?_, fun j' _ hj' => ?_⟩
    · unfold JobOK
      rw [eJ, nJ]
      have := late J
      have := (hrel J ⟨0, pos J⟩ rfl)
      refine ⟨mach J, pos J, this, by dsimp only [entry]; omega, ?_, ?_⟩ <;>
        dsimp only [entry] <;> omega
    · let J' : Fin i.1.length := ⟨j', hj'⟩
      have eJ' : job i j' = i.1.get J' := job_get i J'
      have nJ' : ent (List.range (i.1.length + 1), List.ofFn entry) j' = entry J' := hent' _ J'
      unfold Apart
      rw [eJ, eJ', nJ, nJ']
      by_cases hjj : j = j'
      · exact Or.inl hjj
      refine Or.inr fun ⟨h₁, h₂, h₃⟩ => ?_
      dsimp only [entry] at h₁ h₂ h₃
      have p₁ := pos J
      have p₂ := pos J'
      have m₁ := mach J
      have m₂ := mach J'
      let t := max (st J) (st J')
      let k : Fin (i.1.get J).2.1 := ⟨t - st J, by omega⟩
      let k' : Fin (i.1.get J').2.1 := ⟨t - st J', by omega⟩
      have hne : (⟨J, k⟩ : Operation i) ≠ ⟨J', k'⟩ := fun e =>
        hjj (congrArg (fun o : Operation i => o.1.val) e)
      have hm : machine i ⟨J, k⟩ = machine i ⟨J', k'⟩ := by
        unfold machine
        dsimp only [k, k', t]
        split_ifs <;> omega
      have hs := hdis _ _ hne hm
      rw [hσ, hσ] at hs
      dsimp only [k, k', t] at hs
      omega

end Helpers

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP WITH RELEASE DATES, MAXIMUM LATENESS, belongs to
NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopReleaseLateness_mem_NP :
    twoMachineUnitNoWaitJobShopReleaseLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 35 * (Polynomial.X + 1) ^ 2, v, hv, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := TwoMachineUnitNoWaitJobShopReleaseLatenessInstance) x with
  | none => simp [twoMachineUnitNoWaitJobShopReleaseLatenessDec, hx, spec]
  | some i =>
    simp only [twoMachineUnitNoWaitJobShopReleaseLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h⟩ := complete hx hw hf
      exact ⟨MetaMathlibExt.BitstringEncoding.bitEncode c, by simpa using hc,
        (spec _ _).mpr ⟨i, c, hx, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _, h⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, hi, -, hc⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseLateness
