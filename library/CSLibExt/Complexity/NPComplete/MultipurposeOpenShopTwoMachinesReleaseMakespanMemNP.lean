/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Two-machine multipurpose open shop with release dates belongs to NP

The certificate gives the machine, start and finish of each operation. The finish is redundant:
checking it by a two-item SUBSET-SUM test lets all the remaining time checks use comparisons.
A list of indices, checked to contain zero and every required successor, drives the loops over
jobs and stages. In particular, the verifier never loops up to a binary time bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

/-! ### Reading fields and testing conditions on arbitrary successful decodings -/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Intermediate strings may still have noncanonical natural-number payloads.
private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → bitDecode (r s) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ s a, bitDecode s = some a → (t s = true ↔ P a)

private theorem Reads.input : Reads (fun a : A => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem Reads.const (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Reads.left {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s a ha => (decode_pair_fields (h s a ha)).1⟩

private theorem Reads.right {f : A → B × C} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s a ha => (decode_pair_fields (h s a ha)).2⟩

private theorem Reads.lookup {l : A → List B} {j : A → ℕ} (d : B) (hl : Reads l) (hj : Reads j) :
    Reads (fun a => (l a).getD (j a) d) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨k, hk, g⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hr) (polyFrameAt hk hr) (polyConst (bitEncode d)), ?_⟩
  intro s a ha
  have he : decodeNat (k s) = j a := Option.some.inj (g s a ha)
  dsimp only
  simp only [frameLt_decode (h s a ha), ← he, decide_eq_true_eq]
  split
  · rename_i ht
    rw [List.getD_eq_getElem _ _ ht]
    exact frameAt_decode (h s a ha) ht
  · rename_i ht
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ht), bitDecode_bitEncode]

private theorem Checks.both {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∧ Q a) := by
  obtain ⟨p, h, u⟩ := hp
  obtain ⟨q, k, v⟩ := hq
  exact ⟨_, combine Bool.and h k, fun s a ha => by simp [u s a ha, v s a ha]⟩

private theorem Checks.either {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a ∨ Q a) := by
  obtain ⟨p, h, u⟩ := hp
  obtain ⟨q, k, v⟩ := hq
  exact ⟨_, combine Bool.or h k, fun s a ha => by simp [u s a ha, v s a ha]⟩

private theorem Checks.neg {P : A → Prop} (hp : Checks P) : Checks (fun a => ¬P a) := by
  obtain ⟨p, h, u⟩ := hp
  exact ⟨_, polyNotB h, fun s a ha => by simp [← u s a ha]⟩

private theorem Checks.imp {P Q : A → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem decodePack (s y : Bits) :
    bitDecode (α := A × B) (delimit s ++ y) =
      match bitDecode (α := A) s, bitDecode (α := B) y with
      | some a, some b => some (a, b)
      | _, _ => none := by
  change (match undelimit (delimit s ++ y) with
    | none => none
    | some (p, q) => match bitDecode (α := A) p, bitDecode (α := B) q with
      | some x, some z => some (x, z)
      | _, _ => none) = _
  rw [undelimit_delimit]

private theorem Checks.each {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Checks (fun v : A × B => P v.1 v.2)) : Checks (fun a => ∀ b ∈ l a, P a b) := by
  classical
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨t, ht, u⟩ := hp
  let test := fun x y => t (delimit x ++ y)
  have ht' : IsPolyTime fun s => test (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  have hid : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAllF (P := test) ht' hid hr, fun s a ha => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (h s a ha) ?_]
  · simp
  intro y b hb
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  apply u _ (a, b)
  simp only [id_eq, decodePack, ha, hb]

private theorem Checks.existsIn {l : A → List B} {P : A → B → Prop} (hl : Reads l)
    (hp : Checks (fun v : A × B => P v.1 v.2)) : Checks (fun a => ∃ b ∈ l a, P a b) := by
  simpa using (Checks.each (P := fun a b => ¬P a b) hl hp.neg).neg

private theorem Checks.inRange {j : A → ℕ} {l : A → List B} (hj : Reads j) (hl : Reads l) :
    Checks (fun a => j a < (l a).length) := by
  obtain ⟨k, hk, g⟩ := hj
  obtain ⟨r, hr, h⟩ := hl
  refine ⟨_, polyFrameLt hk hr, fun s a ha => ?_⟩
  rw [frameLt_decode (h s a ha), decide_eq_true_iff, show decodeNat (k s) = j a from
    Option.some.inj (g s a ha)]

private theorem Checks.lengths {l : A → List B} {m : A → List C} (hl : Reads l) (hm : Reads m) :
    Checks (fun a => (l a).length = (m a).length) := by
  obtain ⟨r, hr, h⟩ := hl
  obtain ⟨k, hk, g⟩ := hm
  have ht : IsPolyTime (fun _ : Bits => true) := polyDecodable_nat _ (polyConst [])
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) ht (polyConst []) hr hk, fun s a ha => ?_⟩
  rw [all2_decode (Q := fun _ _ => true) (h s a ha) (g s a ha) (by intros; rfl)]
  simp

variable {f g z : A → ℕ}

private theorem Reads.number (hf : Reads f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s a, bitDecode s = some a → decodeNat (r s) = f a := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨r, hr, fun s a ha => Option.some.inj (h s a ha)⟩

private theorem Checks.eq (hf : Reads f) (hg : Reads g) : Checks (fun a => f a = g a) := by
  obtain ⟨r, hr, h⟩ := hf.number
  obtain ⟨k, hk, u⟩ := hg.number
  exact ⟨_, polyNatEq hr hk, fun s a ha => by simp [h s a ha, u s a ha]⟩

private theorem Checks.lt (hf : Reads f) (hg : Reads g) : Checks (fun a => f a < g a) := by
  obtain ⟨r, hr, h⟩ := hf.number
  obtain ⟨k, hk, u⟩ := hg.number
  exact ⟨_, polyNatLt hr hk, fun s a ha => by simp [h s a ha, u s a ha]⟩

private theorem Checks.le (hf : Reads f) (hg : Reads g) : Checks (fun a => f a ≤ g a) := by
  simpa using (Checks.lt hg hf).neg

open Cslib.Complexity FramedCNF Karp in
private theorem Checks.sum (hf : Reads f) (hg : Reads g) (hz : Reads z) :
    Checks (fun a => f a + g a = z a) := by
  obtain ⟨r, hr, h⟩ := hf.number
  obtain ⟨k, hk, u⟩ := hg.number
  obtain ⟨d, hd, v⟩ := hz.number
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hi := polyPack (hd.comp hn)
    (polyPack (hr.comp hn) ((hk.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hi (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro s a ha
  have enc : encodeSS [f a, g a] (z a) = delimit (normalizeNat (d s)) ++
      (delimit (normalizeNat (r s)) ++ delimit (normalizeNat (k s))) := by
    simp [encodeSS, normalizeNat_eq_encode_decode, h s a ha, u s a ha, v s a ha]
  simp only [Function.comp_apply, ← enc, SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private theorem Checks.mem {l : A → List ℕ} (hf : Reads f) (hl : Reads l) :
    Checks (fun a => f a ∈ l a) := by
  have hf' : Reads (fun v : A × ℕ => f v.1) := by
    obtain ⟨r, hr, h⟩ := hf
    exact ⟨_, polyFirstFrame.comp hr, fun s a ha => h _ _ (decode_pair_fields ha).1⟩
  simpa using Checks.existsIn (P := fun a n => n = f a) hl (Checks.eq Reads.input.right hf')

end

/-! ### Certificate and tests -/

private abbrev Instance := MultipurposeOpenShopTwoMachinesReleaseMakespanInstance
private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Table := List (List Entry)
private abbrev Certificate := List ℕ × Table

private def slot (w : Table) (j s : ℕ) : Entry := (w.getD j []).getD s (0, 0, 0)

private def Covers (ids : List ℕ) (n : ℕ) : Prop :=
  0 ∈ ids ∧ ∀ k ∈ ids, k < n → ∃ t ∈ ids, 1 + k = t

private def Every (ids : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ k ∈ ids, k < n → P k

private def Environment (i : Instance) (ids : List ℕ) : Prop :=
  i.1.1 = 2 ∧ i.2.length = i.1.2.2.1.length ∧ 0 < i.1.2.1.length ∧
    (∀ M ∈ i.1.2.1, 0 < M.length ∧ ∀ k ∈ M, k < i.1.1) ∧
    (∀ row ∈ i.1.2.2.1, row.length = i.1.2.1.length) ∧
    Every ids i.1.2.1.length fun s => Every ids i.1.2.1.length fun t =>
      (∀ k ∈ i.1.2.1.getD s [], k ∈ i.1.2.1.getD t []) →
      (∀ k ∈ i.1.2.1.getD t [], k ∈ i.1.2.1.getD s []) → s = t

private def EachOp (i : Instance) (ids : List ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  Every ids i.1.2.2.1.length fun j => Every ids i.1.2.1.length (P j)

private def Legal (i : Instance) (j s : ℕ) (e : Entry) : Prop :=
  e.1 ∈ i.1.2.1.getD s [] ∧ i.2.getD j 0 ≤ e.2.1 ∧
    e.2.1 + (i.1.2.2.1.getD j []).getD s 0 = e.2.2 ∧ e.2.2 ≤ i.1.2.2.2

-- The cross comparisons allow touching endpoints. The other two alternatives account for
-- empty intervals, even ones strictly inside the other operation.
private def Compatible (j s k t : ℕ) (e f : Entry) : Prop :=
  j = k ∨ e.1 = f.1 → (j = k ∧ s = t) ∨
    (e.2.2 ≤ e.2.1 ∨ e.2.2 ≤ f.2.1) ∨ (f.2.2 ≤ e.2.1 ∨ f.2.2 ≤ f.2.1)

private def Accept (i : Instance) (c : Certificate) : Prop :=
  Covers c.1 i.1.2.2.1.length ∧ Covers c.1 i.1.2.1.length ∧ Environment i c.1 ∧
    (EachOp i c.1 fun j s => Legal i j s (slot c.2 j s)) ∧
    EachOp i c.1 fun j s => EachOp i c.1 fun k t =>
      Compatible j s k t (slot c.2 j s) (slot c.2 k t)

-- Apply the decoding rules from the outside in. Test length comparisons before numeric ones:
-- the latter read two binary numbers, whereas the former count frames.
local macro "check_fields" : tactic => `(tactic|
  repeat' first
    | apply Checks.both
    | apply Checks.either
    | apply Checks.each
    | apply Checks.existsIn
    | apply Checks.imp
    | apply Checks.mem
    | apply Checks.lengths
    | apply Checks.inRange
    | apply Checks.sum
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.le
    | exact Reads.input
    | apply Reads.left
    | apply Reads.right
    | apply Reads.lookup
    | exact Reads.const _)

private theorem checksAccept : Checks (fun v : Instance × Certificate => Accept v.1 v.2) := by
  unfold Accept Covers Environment EachOp Every Legal Compatible slot
  check_fields

/-! ### Correctness of the decoded tests -/

private theorem every_iff {ids : List ℕ} {n : ℕ} (h : Covers ids n) (P : ℕ → Prop) :
    Every ids n P ↔ ∀ k : Fin n, P k := by
  have mem (k : ℕ) (hk : k ≤ n) : k ∈ ids := by
    induction k with
    | zero => exact h.1
    | succ k ih =>
      obtain ⟨t, ht, he⟩ := h.2 k (ih (by omega)) hk
      rwa [show k + 1 = t by omega]
  exact ⟨fun u k => u k (mem k k.isLt.le) k.isLt, fun u k _ hk => u ⟨k, hk⟩⟩

private theorem getD_fin {B : Type} (l : List B) (k : Fin l.length) (d : B) :
    l.getD k d = l.get k := List.getD_eq_getElem _ _ k.isLt

private theorem different_sets (μ : List (List ℕ)) :
    (∀ s t : Fin μ.length, (∀ k ∈ μ.get s, k ∈ μ.get t) → (∀ k ∈ μ.get t, k ∈ μ.get s) →
      s.val = t.val) ↔ (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h s t he
    let s' : Fin μ.length := ⟨s, by simpa using s.isLt⟩
    let t' : Fin μ.length := ⟨t, by simpa using t.isLt⟩
    have eq : (μ.get s').toFinset = (μ.get t').toFinset := by
      simpa [s', t'] using he
    have same (k : ℕ) : k ∈ μ.get s' ↔ k ∈ μ.get t' := by
      simpa using Finset.ext_iff.mp eq k
    exact Fin.ext (h s' t' (fun k => (same k).mp) (fun k => (same k).mpr))
  · intro h s t hst hts
    let s' : Fin (μ.map List.toFinset).length := ⟨s, by simp⟩
    let t' : Fin (μ.map List.toFinset).length := ⟨t, by simp⟩
    have he : (μ.get s).toFinset = (μ.get t).toFinset := by
      ext k
      simpa using (show k ∈ μ.get s ↔ k ∈ μ.get t from ⟨hst k, hts k⟩)
    have he' : s' = t' := h (by simpa [s', t'] using he)
    exact (congrArg Fin.val he' : s'.val = t'.val)

private theorem environment_iff {i : Instance} {ids : List ℕ} (h : Covers ids i.1.2.1.length) :
    Environment i ids ↔ WellFormed i := by
  simp only [Environment, every_iff h, getD_fin, different_sets, List.length_pos_iff,
    WellFormed, MultipurposeOpenShopMakespan.WellFormed, StagesWellFormed]
  constructor
  · rintro ⟨hm, hr, hμ, hs, hj, hd⟩
    exact ⟨⟨⟨hμ, fun M hM => (hs M hM).2, hd⟩, fun M hM => (hs M hM).1, hj⟩, hm, hr⟩
  · rintro ⟨⟨⟨hμ, hb, hd⟩, hn, hj⟩, hm, hr⟩
    exact ⟨hm, hr, hμ, fun M hM => ⟨hn M hM, hb M hM⟩, hj, hd⟩

private theorem eachOp_iff {i : Instance} {ids : List ℕ} (hj : Covers ids i.1.2.2.1.length)
    (hs : Covers ids i.1.2.1.length) (P : ℕ → ℕ → Prop) :
    EachOp i ids P ↔ ∀ (j : Job i.1) (s : Stage i.1), P j s := by
  simp only [EachOp, every_iff hj, every_iff hs]

private theorem compatible_iff (j s k t : ℕ) (e f : Entry) :
    Compatible j s k t e f ↔ (j = k ∨ e.1 = f.1 → (j = k ∧ s = t) ∨
      Disjoint (Finset.Ico e.2.1 e.2.2) (Finset.Ico f.2.1 f.2.2)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]
  rfl

private theorem sound {i : Instance} {c : Certificate} (h : Accept i c) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i := by
  obtain ⟨hj, hs, he, hl, hc⟩ := h
  have hw := (environment_iff hs).mp he
  simp only [eachOp_iff hj hs, Legal, getD_fin, compatible_iff] at hl hc
  let e := fun (j : Job i.1) (s : Stage i.1) => slot c.2 j s
  let a : Job i.1 → Stage i.1 → Fin i.1.1 := fun j s =>
    ⟨(e j s).1, hw.1.1.2.1 _ (List.get_mem _ s) _ (hl j s).1⟩
  let σ := fun (j : Job i.1) (s : Stage i.1) => (e j s).2.1
  have finish (j : Job i.1) (s : Stage i.1) :
      σ j s + processingTime i.1 j s = (e j s).2.2 := (hl j s).2.2.1
  have sep (j : Job i.1) (s : Stage i.1) (k : Job i.1) (t : Stage i.1)
      (hne : (j, s) ≠ (k, t)) (hshare : j = k ∨ a j s = a k t) :
      Disjoint (Finset.Ico (σ j s) (σ j s + processingTime i.1 j s))
        (Finset.Ico (σ k t) (σ k t + processingTime i.1 k t)) := by
    rw [finish, finish]
    exact (hc j s k t (hshare.imp (congrArg Fin.val) (congrArg Fin.val))).resolve_left
      fun hst => hne (Prod.ext (Fin.ext hst.1) (Fin.ext hst.2))
  refine ⟨hw, σ, a, ⟨fun j s => (hl j s).1, ?_, ?_⟩, fun j s => (hl j s).2.1, ?_⟩
  · exact fun j s t hst => sep j s j t (by simp [hst]) (.inl rfl)
  · exact fun j s k t hne ha => sep j s k t hne (.inr ha)
  · intro j
    exact Finset.sup_le fun s _ => (finish j s).le.trans (hl j s).2.2.2

/-! ### Choosing a bounded schedule -/

-- After the last release, run all operations one at a time in any fixed enumeration.
private theorem serial {B : Type} [Fintype B] (r : ℕ) (p : B → ℕ) :
    ∃ u : B → ℕ, (∀ b, r ≤ u b) ∧ (∀ b, u b + p b ≤ r + ∑ x, p x) ∧
      ∀ b c, b ≠ c → Disjoint (Finset.Ico (u b) (u b + p b)) (Finset.Ico (u c) (u c + p c)) := by
  classical
  let idx := Fintype.equivFin B
  let before := fun b => Finset.univ.filter fun x => idx x < idx b
  let u := fun b => r + ∑ x ∈ before b, p x
  have finish (b : B) : u b + p b = r + ∑ x ∈ insert b (before b), p x := by
    rw [Finset.sum_insert (by simp [before])]
    unfold u
    ac_rfl
  have sep (b c : B) (h : idx b < idx c) : u b + p b ≤ u c := by
    rw [finish]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum_of_subset
    intro x hx
    simp only [before, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hx
    · exact h
    · exact hx.trans h
  refine ⟨u, fun _ => Nat.le_add_right _ _, fun b => ?_, fun b c hne => ?_⟩
  · rw [finish]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _
  · rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
    rcases lt_or_gt_of_ne (idx.injective.ne hne) with h | h
    · exact (min_le_left _ _).trans ((sep b c h).trans (le_max_right _ _))
    · exact (min_le_right _ _).trans ((sep c b h).trans (le_max_left _ _))

private def horizon (i : Instance) : ℕ :=
  (Finset.univ.sup fun j : Job i.1 => i.2.getD j 0) +
    ∑ b : Job i.1 × Stage i.1, processingTime i.1 b.1 b.2

-- If the deadline is tighter than the serial bound, the given witness already suffices.
private theorem bounded {i : Instance}
    (h : MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i) :
    ∃ σ : Job i.1 → Stage i.1 → ℕ, ∃ a : Job i.1 → Stage i.1 → Fin i.1.1,
      IsMPMOpenShopSchedule i.1.1 i.1.2.1 (processingTime i.1) σ a ∧
      (∀ (j : Job i.1) (s : Stage i.1), i.2.getD j 0 ≤ σ j s) ∧
      ∀ j s, σ j s + processingTime i.1 j s ≤ min i.1.2.2.2 (horizon i) := by
  obtain ⟨σ, a, ha, hr, hd⟩ := h
  rcases le_total i.1.2.2.2 (horizon i) with hK | hK
  · refine ⟨σ, a, ha, hr, fun j s => ?_⟩
    rw [min_eq_left hK]
    exact (Finset.le_sup (f := fun t => σ j t + processingTime i.1 j t)
      (Finset.mem_univ s)).trans (hd j)
  · obtain ⟨u, hu, hf, hs⟩ := serial (Finset.univ.sup fun j : Job i.1 => i.2.getD j 0)
      (fun b : Job i.1 × Stage i.1 => processingTime i.1 b.1 b.2)
    refine ⟨fun j s => u (j, s), a, ⟨ha.1, ?_, ?_⟩, ?_, ?_⟩
    · exact fun j s t hst => hs (j, s) (j, t) (by simp [hst])
    · exact fun j s k t hne _ => hs (j, s) (k, t) hne
    · exact fun j s => (Finset.le_sup (f := fun k : Job i.1 => i.2.getD k 0)
        (Finset.mem_univ j)).trans (hu (j, s))
    · rw [min_eq_right hK]
      exact fun j s => hf (j, s)

private def table (i : Instance) (σ : Job i.1 → Stage i.1 → ℕ)
    (a : Job i.1 → Stage i.1 → Fin i.1.1) : Table :=
  List.ofFn fun j => List.ofFn fun s =>
    ((a j s).val, σ j s, σ j s + processingTime i.1 j s)

private theorem slot_table (i : Instance) (σ : Job i.1 → Stage i.1 → ℕ)
    (a : Job i.1 → Stage i.1 → Fin i.1.1) (j : Job i.1) (s : Stage i.1) :
    slot (table i σ a) j s = ((a j s).val, σ j s, σ j s + processingTime i.1 j s) := by
  simp [slot, table, List.getD, j.isLt, s.isLt]

private theorem complete {i : Instance} (hw : WellFormed i) {n : ℕ}
    (hn : i.1.2.2.1.length ≤ n) (hm : i.1.2.1.length ≤ n)
    {σ : Job i.1 → Stage i.1 → ℕ} {a : Job i.1 → Stage i.1 → Fin i.1.1}
    (ha : IsMPMOpenShopSchedule i.1.1 i.1.2.1 (processingTime i.1) σ a)
    (hr : ∀ (j : Job i.1) (s : Stage i.1), i.2.getD j 0 ≤ σ j s)
    (hd : ∀ j s, σ j s + processingTime i.1 j s ≤ min i.1.2.2.2 (horizon i)) :
    Accept i (List.range (n + 1), table i σ a) := by
  have cover (m : ℕ) (h : m ≤ n) : Covers (List.range (n + 1)) m := by
    refine ⟨by simp, fun k _ hk => ⟨1 + k, List.mem_range.mpr (by omega), rfl⟩⟩
  have hj := cover _ hn
  have hs := cover _ hm
  refine ⟨hj, hs, (environment_iff hs).mpr hw, ?_, ?_⟩
  · simp only [eachOp_iff hj hs, slot_table, Legal, getD_fin]
    exact fun j s => ⟨ha.1 j s, hr j s, rfl, (le_min_iff.mp (hd j s)).1⟩
  · simp only [eachOp_iff hj hs, slot_table, compatible_iff]
    intro j s k t h
    by_cases he : (j, s) = (k, t)
    · left
      simp only [Prod.mk.injEq] at he
      exact ⟨congrArg Fin.val he.1, congrArg Fin.val he.2⟩
    right
    rcases h with h | h
    · obtain rfl := Fin.ext h
      exact ha.2.1 _ _ _ (by simpa using he)
    · exact ha.2.2 _ _ _ _ he (Fin.ext h)

/-! ### Certificate size in terms of the original input, including noncanonical encodings -/

private theorem input_bounds {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.1.2.2.1.length ≤ x.length ∧ i.1.2.1.length ≤ x.length ∧ i.1.2.2.2.size ≤ x.length + 1 := by
  obtain ⟨⟨m, μ, jobs, K⟩, rs⟩ := i
  obtain ⟨u, w, rfl, hu, -⟩ := decoded_pair_parts hx
  obtain ⟨v, y, rfl, -, hy⟩ := decoded_pair_parts hu
  obtain ⟨b, z, rfl, hb, hz⟩ := decoded_pair_parts hy
  obtain ⟨c, d, rfl, hc, hd⟩ := decoded_pair_parts hz
  have hμ := decoded_list_length_le hb
  have hj := decoded_list_length_le hc
  have hk : K.size ≤ d.length + 1 := by
    rw [← show decodeNat d = K from Option.some.inj hd, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le d
  simp only [List.length_append, length_delimit]
  omega

private theorem list_bound {B : Type} [BitstringEncoding B] (l : List B) {n b : ℕ}
    (hl : l.length ≤ n) (h : ∀ x ∈ l, (bitEncode x).length ≤ b) :
    (bitEncode l).length ≤ n * (2 * b + 1) := by
  refine le_trans ?_ (Nat.mul_le_mul_right (2 * b + 1) hl)
  clear hl
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul xs.length 1, one_mul]
    omega

private theorem short_witness {x : Bits} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i) :
    ∃ c : Certificate, (bitEncode c).length ≤ 40 * (x.length + 1) ^ 3 ∧ Accept i c := by
  obtain ⟨hn, hm, hk⟩ := input_bounds hx
  obtain ⟨σ, a, ha, hr, hd⟩ := bounded hf
  refine ⟨(List.range (x.length + 1), table i σ a), ?_, complete hw hn hm ha hr hd⟩
  let y := x.length + 1
  have he (j : Job i.1) (s : Stage i.1) :
      (bitEncode ((a j s).val, σ j s, σ j s + processingTime i.1 j s)).length ≤ 5 * y + 2 := by
    have hf := (le_min_iff.mp (hd j s)).1
    have ht := (Nat.size_le_size hf).trans hk
    have hs := (Nat.size_le_size ((Nat.le_add_right _ _).trans hf)).trans hk
    have hm' : (a j s).val.size ≤ 1 := by
      apply Nat.size_le.mpr
      simpa only [hw.2.1, pow_one] using (a j s).isLt
    change (delimit (bitEncode (a j s).val) ++ (delimit (bitEncode (σ j s)) ++
      bitEncode (σ j s + processingTime i.1 j s))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have htab : (bitEncode (table i σ a)).length ≤ y * (2 * (y * (2 * (5 * y + 2) + 1)) + 1) := by
    apply list_bound _ (by simp [table, y]; omega)
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    apply list_bound _ (by simp [y]; omega)
    intro e hmem
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hmem
    exact he j s
  have hi := bounded_nat_list_encode_length_le (List.range y) y (by simp)
    (fun _ h => List.mem_range.mp h)
  change (delimit (bitEncode (List.range y)) ++ bitEncode (table i σ a)).length ≤ 40 * y ^ 3
  rw [List.length_append, length_delimit]
  have hy : 1 ≤ y := Nat.succ_pos _
  have h₂ : y ≤ y * y := Nat.le_mul_of_pos_right _ hy
  have h₃ : y * y ≤ y * y * y := Nat.le_mul_of_pos_right _ hy
  nlinarith

/-! ### The verifier rejects failed decodings before using the field tests -/

private theorem verifier :
    ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨t, ht, spec⟩ := checksAccept
  have dec : PolyDecodable (Instance × Certificate) := by
    unfold Instance MultipurposeOpenShopTwoMachinesReleaseMakespanInstance
      MultipurposeOpenShopMakespan.MultipurposeOpenShopMakespanInstance
      MultipurposeFlowShopThreeJobs.MultipurposeFlowShopThreeJobsInstance Certificate Table Entry
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  let V := fun q : Bits × Bits =>
    let s := delimit q.1 ++ q.2
    (bitDecode (α := Instance × Certificate) s).isSome && t s
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (combine Bool.and (dec _ hp) (hp.comp ht)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · intro x w
    cases hx : bitDecode (α := Instance) x with
    | none => simp [V, decodePack, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [V, decodePack, hx, hw]
      | some c =>
        have pair : bitDecode (delimit x ++ w) = some (i, c) := by simp [decodePack, hx, hw]
        simpa [V, pair] using spec _ _ pair

/-- **`OMPM2|r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesReleaseMakespan_mem_NP :
    multipurposeOpenShopTwoMachinesReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, hx, spec]
  | some i =>
    simp only [multipurposeOpenShopTwoMachinesReleaseMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hsize, hc⟩ := short_witness hx hw hf
      exact ⟨bitEncode c, by simpa using hsize,
        (spec _ _).mpr ⟨i, c, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi, -, hc⟩ := (spec _ _).mp hv
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
