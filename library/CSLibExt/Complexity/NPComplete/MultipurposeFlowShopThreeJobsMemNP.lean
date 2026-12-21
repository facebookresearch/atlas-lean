/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-job multipurpose flow shop belongs to NP

The certificate lists the stage indices and supplies three tables indexed by job and stage:
start times, finish times and machine indices. Including the finish times lets the verifier
check binary sums by a two-item SUBSET-SUM check. It need never iterate up to the deadline or
the machine count. The list must contain zero, stay below the stage count, and be closed under
successor below that count. Its order and any repetitions do not matter. Missing table entries
read as zero, so even a ragged table determines a total function on the operations. Conversely,
a feasible schedule gives rectangular tables and a certificate of at most `120 (|x| + 1)²` bits
for an input string `x`.

`Reads` and `Checks` track how to implement each part of the check on arbitrary decodable
payloads, including noncanonical binary naturals. The verifier separately checks decodability.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed IsMPMFlowShopSchedule completionTime)

private abbrev Bits := List Bool
private abbrev Instance := MultipurposeFlowShopThreeJobsInstance
private abbrev Table := List (List ℕ)

section Payloads

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private def Reads (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Checks (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem input (A : Type) [BitstringEncoding A] : Reads (fun a : A => a) :=
  ⟨fun x => x, polyDecode polyEncode, fun _ _ h => h⟩

private theorem fixed (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : A → B × D} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Reads.snd {f : A → B × D} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

private theorem Reads.lift {f : A → B} (h : Reads f) (D : Type) [BitstringEncoding D] :
    Reads fun p : A × D => f p.1 := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hx => he _ _ (decode_pair_fields hx).1⟩

private theorem Reads.lookup {l : A → List B} {j : A → ℕ} (hl : Reads l) (hj : Reads j)
    (d : B) : Reads fun a => (l a).getD (j a) d := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨k, hk, ek⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hr) (polyFrameAt hk hr) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have e := er x a hx
  have h : decodeNat (k x) = j a := Option.some.inj (ek x a hx)
  dsimp only
  rw [← h, frameLt_decode e]
  by_cases hlt : decodeNat (k x) < (l a).length
  · simp only [hlt, decide_true, ite_true, List.getD_eq_getElem _ _ hlt]
    exact frameAt_decode e hlt
  · simp [hlt]

variable {P Q : A → Prop} {u v w : A → ℕ}

private theorem Checks.congr (hp : Checks P) (e : ∀ a, P a ↔ Q a) : Checks Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ hp

private theorem Checks.and (hp : Checks P) (hq : Checks Q) : Checks fun a => P a ∧ Q a := by
  obtain ⟨p, h, e⟩ := hp
  obtain ⟨q, k, d⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.and h k, fun x a hx => ?_⟩
  rw [Bool.and_eq_true, e x a hx, d x a hx]

private theorem Checks.not (hp : Checks P) : Checks fun a => ¬ P a := by
  obtain ⟨p, h, e⟩ := hp
  refine ⟨_, polyNotB h, fun x a hx => ?_⟩
  simp [← e x a hx]

private theorem Checks.imp (hp : Checks P) (hq : Checks Q) : Checks fun a => P a → Q a :=
  (hp.and hq.not).not.congr fun _ => by tauto

private theorem Checks.or (hp : Checks P) (hq : Checks Q) : Checks fun a => P a ∨ Q a :=
  (hp.not.imp hq).congr fun _ => by tauto

private theorem packed {x y : Bits} {a : A} {b : B} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, ha, hb]

private theorem Reads.every {l : A → List B} (hl : Reads l) {R : A × B → Prop}
    (hr : Checks R) : Checks fun a => ∀ b ∈ l a, R (a, b) := by
  classical
  obtain ⟨r, h, e⟩ := hl
  obtain ⟨q, k, d⟩ := hr
  refine ⟨_, polyAllF (P := fun c y => q (delimit c ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp k) (polyDecode polyEncode) h, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (R (a, b))) (e x a hx) (fun y b hy => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact d _ _ (packed hx hy))]
  simp

private theorem Reads.someOf {l : A → List B} (hl : Reads l) {R : A × B → Prop}
    (hr : Checks R) : Checks fun a => ∃ b ∈ l a, R (a, b) :=
  (hl.every hr.not).not.congr fun _ => by simp

private theorem Reads.count {l : A → List B} (hl : Reads l) (hu : Reads u) :
    Checks fun a => (l a).length = u a := by
  obtain ⟨r, h, e⟩ := hl
  obtain ⟨p, k, d⟩ := hu
  refine ⟨_, polyFrameCountEq k h, fun x a hx => ?_⟩
  rw [frameCountEq_decode (e x a hx), decide_eq_true_eq,
    show decodeNat (p x) = u a from Option.some.inj (d x a hx)]

private theorem Reads.eq (hu : Reads u) (hv : Reads v) : Checks fun a => u a = v a := by
  obtain ⟨p, h, e⟩ := hu
  obtain ⟨q, k, d⟩ := hv
  refine ⟨_, polyNatEq h k, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (p x) = u a from Option.some.inj (e x a hx),
    show decodeNat (q x) = v a from Option.some.inj (d x a hx)]

private theorem Reads.lt (hu : Reads u) (hv : Reads v) : Checks fun a => u a < v a := by
  obtain ⟨p, h, e⟩ := hu
  obtain ⟨q, k, d⟩ := hv
  refine ⟨_, polyNatLt h k, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (p x) = u a from Option.some.inj (e x a hx),
    show decodeNat (q x) = v a from Option.some.inj (d x a hx)]

private theorem Reads.le (hu : Reads u) (hv : Reads v) : Checks fun a => u a ≤ v a :=
  (hv.lt hu).not.congr fun _ => not_lt

-- Check the sum using the public SUBSET-SUM verifier with both entries selected.
open Cslib.Complexity.Karp Cslib.Complexity.FramedCNF in
private theorem Reads.addEq (hu : Reads u) (hv : Reads v) (hw : Reads w) :
    Checks fun a => u a + v a = w a := by
  obtain ⟨p, hp, ep⟩ := hu
  obtain ⟨q, hq, eq⟩ := hv
  obtain ⟨r, hr, er⟩ := hw
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (hr.comp hn) (polyPack (hp.comp hn)
    ((hq.comp hn).comp StreamScan.polyDelimit))
  refine ⟨_, (StreamScan.polyPair hs (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro x a hx
  have he : delimit (normalizeNat (r x)) ++ (delimit (normalizeNat (p x)) ++
      delimit (normalizeNat (q x))) = encodeSS [u a, v a] (w a) := by
    simp [encodeSS, normalizeNat_eq_encode_decode,
      show decodeNat (p x) = u a from Option.some.inj (ep x a hx),
      show decodeNat (q x) = v a from Option.some.inj (eq x a hx),
      show decodeNat (r x) = w a from Option.some.inj (er x a hx)]
  change SSVerify.ssCheck _ [true, true] = true ↔ _
  simp only [Function.comp_apply, he, SSVerify.ssCheck_encode]
  simp [SSVerify.pick]

private theorem Reads.member {l : A → List ℕ} (hu : Reads u) (hl : Reads l) :
    Checks fun a => u a ∈ l a :=
  (hl.someOf ((input (A × ℕ)).snd.eq (hu.lift ℕ))).congr fun _ => by simp

private theorem Reads.setEq {l r : A → List ℕ} (hl : Reads l) (hr : Reads r) :
    Checks fun a => (l a).toFinset = (r a).toFinset := by
  have k := (input (A × ℕ)).snd
  refine ((hl.every (k.member (hr.lift ℕ))).and (hr.every (k.member (hl.lift ℕ)))).congr ?_
  intro a
  simp only [Finset.ext_iff, List.mem_toFinset]
  exact ⟨fun h m => ⟨h.1 m, h.2 m⟩, fun h => ⟨fun m => (h m).mp, fun m => (h m).mpr⟩⟩

private theorem intervals {a b c d : A → ℕ} (ha : Reads a) (hb : Reads b) (hc : Reads c)
    (hd : Reads d) : Checks fun x =>
      Disjoint (Finset.Ico (a x) (b x)) (Finset.Ico (c x) (d x)) := by
  refine (((hb.le ha).or (hb.le hc)).or ((hd.le ha).or (hd.le hc))).congr fun x => ?_
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]

end Payloads

/-! ### The certificate check -/

-- Stage count, stage indices, starts, finishes and machines, respectively.
private abbrev Cert := ℕ × List ℕ × Table × Table × Table
private abbrev Data := Instance × Cert

private def cell (m : Table) (j s : ℕ) : ℕ := (m.getD j []).getD s 0

private def indices (n : ℕ) (l : List ℕ) : Prop :=
  0 ∈ l ∧ ∀ s ∈ l, s < n ∧ (s + 1 = n ∨ ∃ t ∈ l, s + 1 = t)

private def shape (i : Instance) (n : ℕ) (l : List ℕ) : Prop :=
  i.2.1.length = n ∧ i.2.2.1.length = 3 ∧ (∀ row ∈ i.2.2.1, row.length = n) ∧
  (∀ row ∈ i.2.1, ∀ k ∈ row, k < i.1) ∧ indices n l ∧
  ∀ s ∈ l, ∀ t ∈ l, (i.2.1.getD s []).toFinset = (i.2.1.getD t []).toFinset → s = t

private def operations (i : Instance) (l : List ℕ) (b e m : Table) : Prop :=
  ∀ j ∈ List.range 3, ∀ s ∈ l,
    cell m j s ∈ i.2.1.getD s [] ∧
    cell b j s + cell i.2.2.1 j s = cell e j s ∧ cell e j s ≤ i.2.2.2 ∧
    (∀ t ∈ l, s + 1 = t → cell e j s ≤ cell b j t) ∧
    ∀ k ∈ List.range 3, ∀ t ∈ l, cell m j s = cell m k t →
      (j = k ∧ s = t) ∨ Disjoint (Finset.Ico (cell b j s) (cell e j s))
        (Finset.Ico (cell b k t) (cell e k t))

private def accepts (z : Data) : Prop :=
  shape z.1 z.2.1 z.2.2.1 ∧ operations z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

private theorem checkShape : Checks fun z : Data => shape z.1 z.2.1 z.2.2.1 := by
  have x := input Data
  have stages := x.fst.snd.fst
  have jobs := x.fst.snd.snd.fst
  have n := x.snd.fst
  have l := x.snd.snd.fst
  have row := (input (Data × List ℕ)).snd
  have k := (input ((Data × List ℕ) × ℕ)).snd
  have s := (input (Data × ℕ)).snd
  have t := (input ((Data × ℕ) × ℕ)).snd
  have next := (s.addEq (fixed 1) (n.lift ℕ)).or
    ((l.lift ℕ).someOf ((s.lift ℕ).addEq (fixed 1) t))
  have hi := ((fixed 0).member l).and (l.every ((s.lt (n.lift ℕ)).and next))
  have sets := (stages.lift ℕ).lift ℕ
  have same := (sets.lookup (s.lift ℕ) []).setEq (sets.lookup t [])
  exact (stages.count n).and ((jobs.count (fixed 3)).and
    ((jobs.every (row.count (n.lift _))).and
      ((stages.every (row.every (k.lt ((x.fst.fst.lift _).lift ℕ)))).and
        (hi.and (l.every ((l.lift ℕ).every (same.imp ((s.lift ℕ).eq t))))))))

private theorem Reads.cellAt {A : Type} [BitstringEncoding A] {m : A → Table} {j s : A → ℕ}
    (hm : Reads m) (hj : Reads j) (hs : Reads s) : Reads fun a => cell (m a) (j a) (s a) :=
  (hm.lookup hj []).lookup hs 0

private theorem checkOperations : Checks fun z : Data =>
    operations z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  have x := input Data
  have js : Reads (fun _ : Data => List.range 3) := fixed _
  have l := x.snd.snd.fst
  have z := input ((Data × ℕ) × ℕ)
  have i := z.fst.fst.fst
  have m := z.fst.fst.snd.snd.snd.snd.snd
  have b := z.fst.fst.snd.snd.snd.fst
  have e := z.fst.fst.snd.snd.snd.snd.fst
  have j := z.fst.snd
  have s := z.snd
  have start := b.cellAt j s
  have finish := e.cellAt j s
  have machine := m.cellAt j s
  have localOk := machine.member (i.snd.fst.lookup s [])
  have duration := start.addEq (i.snd.snd.fst.cellAt j s) finish
  have t := (input (((Data × ℕ) × ℕ) × ℕ)).snd
  have rest := (l.lift ℕ).lift ℕ
  have order := rest.every (((s.lift ℕ).addEq (fixed 1) t).imp
    ((finish.lift ℕ).le ((b.lift ℕ).cellAt (j.lift ℕ) t)))
  have u := (input ((((Data × ℕ) × ℕ) × ℕ) × ℕ)).snd
  have k := t.lift ℕ
  have same := ((machine.lift ℕ).lift ℕ).eq (((m.lift ℕ).lift ℕ).cellAt k u)
  have self := (((j.lift ℕ).lift ℕ).eq k).and (((s.lift ℕ).lift ℕ).eq u)
  have sep := intervals ((start.lift ℕ).lift ℕ) ((finish.lift ℕ).lift ℕ)
    (((b.lift ℕ).lift ℕ).cellAt k u) (((e.lift ℕ).lift ℕ).cellAt k u)
  have pairs := ((js.lift ℕ).lift ℕ).every ((rest.lift ℕ).every (same.imp (self.or sep)))
  exact js.every ((l.lift ℕ).every (localOk.and
    (duration.and ((finish.le i.snd.snd.snd).and (order.and pairs)))))

/-! ### Reading a schedule from the tables and conversely -/

private theorem indices.mem_iff {n : ℕ} {l : List ℕ} (h : indices n l) (s : ℕ) : s ∈ l ↔ s < n := by
  refine ⟨fun hs => (h.2 s hs).1, fun hs => ?_⟩
  induction s with
  | zero => exact h.1
  | succ s ih =>
    rcases (h.2 s (ih (by omega))).2 with he | ⟨t, ht, rfl⟩
    · omega
    · exact ht

private theorem shape_iff (i : Instance) (n : ℕ) (l : List ℕ) :
    shape i n l ↔ i.2.1.length = n ∧ indices n l ∧ WellFormed i := by
  unfold shape WellFormed StagesWellFormed
  constructor
  · rintro ⟨h, hj, hr, hk, hi, hs⟩
    have hp := (hi.mem_iff 0).1 hi.1
    refine ⟨h, hi, ⟨List.ne_nil_of_length_pos (by omega), hk, ?_⟩, hj,
      fun row hm => (hr row hm).trans h.symm⟩
    apply List.nodup_iff_injective_getElem.mpr
    intro s t he
    have h₁ : s.val < i.2.1.length := by simpa using s.isLt
    have h₂ : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    apply hs _ ((hi.mem_iff _).2 (h ▸ h₁)) _ ((hi.mem_iff _).2 (h ▸ h₂))
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using he
  · rintro ⟨h, hi, ⟨-, hk, hd⟩, hj, hr⟩
    refine ⟨h, hj, fun row hm => (hr row hm).trans h, hk, hi, ?_⟩
    intro s hs t ht he
    have h₁ : s < i.2.1.length := h.symm ▸ (hi.mem_iff _).1 hs
    have h₂ : t < i.2.1.length := h.symm ▸ (hi.mem_iff _).1 ht
    apply (hd.getElem_inj_iff (hi := by simpa using h₁) (hj := by simpa using h₂)).mp
    simpa only [List.getElem_map, List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] using he

private theorem operations_iff {i : Instance} {l : List ℕ} (hw : WellFormed i)
    (hi : indices i.2.1.length l) (b e m : Table) :
    operations i l b e m ↔ ∀ (j : Job i) (s : Stage i),
      cell m j s ∈ i.2.1.get s ∧ cell b j s + processingTime i j s = cell e j s ∧
      cell e j s ≤ i.2.2.2 ∧
      (∀ t : Stage i, s.val + 1 = t.val → cell e j s ≤ cell b j t) ∧
      ∀ (k : Job i) (t : Stage i), cell m j s = cell m k t →
        (j.val = k.val ∧ s.val = t.val) ∨ Disjoint (Finset.Ico (cell b j s) (cell e j s))
          (Finset.Ico (cell b k t) (cell e k t)) := by
  have jobs (P : ℕ → Prop) : (∀ j ∈ List.range 3, P j) ↔ ∀ j : Job i, P j.val := by
    simp only [List.mem_range, Job, Fin.forall_iff, hw.2.1]
  have stages (P : ℕ → Prop) : (∀ s ∈ l, P s) ↔ ∀ s : Stage i, P s.val := by
    simp only [hi.mem_iff, Stage, Fin.forall_iff]
  have μ (s : Stage i) : i.2.1.getD s.val [] = i.2.1.get s :=
    List.getD_eq_getElem _ _ s.isLt
  have p (j : Job i) (s : Stage i) : cell i.2.2.1 j s = processingTime i j s := by
    rw [cell, List.getD_eq_getElem _ _ j.isLt]; rfl
  simp only [operations, jobs, stages, μ, p]

private theorem sound {i : Instance} {c : Cert} (h : accepts (i, c)) :
    WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i := by
  obtain ⟨n, l, b, e, m⟩ := c
  obtain ⟨hs, ho⟩ := h
  obtain ⟨rfl, hi, hw⟩ := (shape_iff i n l).mp hs
  have ok := (operations_iff hw hi b e m).mp ho
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨cell m j s, hw.1.2.1 _ (List.get_mem _ s) _ (ok j s).1⟩
  refine ⟨hw, fun j s => cell b j s, a, ⟨fun j s => (ok j s).1, ?_, ?_⟩, ?_⟩
  · intro j s ht
    rw [(ok j s).2.1]
    exact (ok j s).2.2.2.1 ⟨_, ht⟩ rfl
  · intro j s k t hne he
    rw [(ok j s).2.1, (ok k t).2.1]
    exact ((ok j s).2.2.2.2 k t (congrArg Fin.val he)).resolve_left fun h =>
      hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · intro j
    apply Finset.sup_le
    intro s _
    exact (ok j s).2.1.trans_le (ok j s).2.2.1

private def table {n r : ℕ} (f : Fin n → Fin r → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (f j)

private theorem cell_table {n r : ℕ} (f : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (table f) j s = f j s := by
  simp [cell, table, List.getD]

private def certificate (i : Instance) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin i.1) : Cert :=
  (i.2.1.length, List.range i.2.1.length, table σ,
    table fun j s => σ j s + processingTime i j s, table fun j s => (a j s).val)

private theorem complete {i : Instance} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (hs : IsMPMFlowShopSchedule i.1 i.2.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    accepts (i, certificate i σ a) := by
  have hi : indices i.2.1.length (List.range i.2.1.length) := by
    refine ⟨List.mem_range.mpr (List.length_pos_iff.mpr hw.1.1), fun s hs => ?_⟩
    have h := List.mem_range.mp hs
    refine ⟨h, ?_⟩
    rcases Nat.eq_or_lt_of_le h with he | hl
    · exact Or.inl he
    · exact Or.inr ⟨_, List.mem_range.mpr hl, rfl⟩
  refine ⟨(shape_iff _ _ _).mpr ⟨rfl, hi, hw⟩, (operations_iff hw hi _ _ _).mpr ?_⟩
  simp only [certificate, cell_table]
  intro j s
  refine ⟨hs.1 j s, trivial, le_trans (Finset.le_sup (f := fun t => σ j t + processingTime i j t)
    (Finset.mem_univ s)) (hk j), ?_, ?_⟩
  · intro t ht
    have hlt : s.val + 1 < i.2.1.length := ht.symm ▸ t.isLt
    have he : (⟨s.val + 1, hlt⟩ : Stage i) = t := Fin.ext ht
    exact he ▸ hs.2.1 j s hlt
  · intro k t ha
    by_cases he : (j, s) = (k, t)
    · cases Prod.mk.inj he with
      | intro hj ht => exact .inl ⟨congrArg Fin.val hj, congrArg Fin.val ht⟩
    · exact .inr (hs.2.2 j s k t he (Fin.ext ha))

/-! ### A quadratic bound for the canonical witness -/

private theorem table_bound {n r y : ℕ} (f : Fin n → Fin r → ℕ) (hr : r ≤ y)
    (h : ∀ j s, (f j s).size ≤ y) :
    (bitEncode (table f)).length ≤ n * (2 * (y * (2 * y + 1)) + 1) := by
  induction n with
  | zero =>
    rw [table, List.ofFn_zero, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ n ih =>
    have ht := ih (fun j => f j.succ) fun j => h j.succ
    have hh := list_nat_encode_length_le (List.ofFn (f 0)) y fun a ha => by
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
      exact h 0 s
    rw [List.length_ofFn] at hh
    have hrow := hh.trans (Nat.mul_le_mul_right _ hr)
    rw [table, List.ofFn_succ, Nat.succ_mul]
    change (delimit (bitEncode (List.ofFn (f 0))) ++
      bitEncode (table fun j : Fin n => f j.succ)).length ≤ _
    rw [List.length_append, length_delimit]
    omega

private theorem input_sizes {i : Instance} {x : Bits} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  have bound (b : Bits) (k : ℕ) (h : bitDecode b = some k) : k.size ≤ b.length + 1 := by
    have e : decodeNat b = k := Option.some.inj h
    rw [← e, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le b
  obtain ⟨m, μ, p, d⟩ := i
  obtain ⟨u, v, rfl, hm, hv⟩ := decoded_pair_parts hx
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hv
  obtain ⟨c, w, rfl, -, hd⟩ := decoded_pair_parts hb
  have := bound u m hm
  have := bound w d hd
  simp only [List.length_append, length_delimit]
  omega

private theorem certificate_bound {i : Instance} {x : Bits} (hx : bitDecode x = some i)
    (hw : WellFormed i) {σ : Job i → Stage i → ℕ} (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (certificate i σ a)).length ≤ 120 * (x.length + 1) ^ 2 := by
  let y := x.length + 1
  have hr : i.2.1.length ≤ y := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  have hsize : i.2.1.length.size ≤ y :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr
  have hl := bounded_nat_list_encode_length_le (List.range i.2.1.length) y
    (by simpa using hr) fun _ hs => (List.mem_range.mp hs).trans_le hr
  obtain ⟨hm, hd⟩ := input_sizes hx
  have h (j : Job i) (s : Stage i) : σ j s + processingTime i j s ≤ i.2.2.2 :=
    (Finset.le_sup (f := fun t => σ j t + processingTime i j t) (Finset.mem_univ s)).trans (hk j)
  have hb := table_bound σ hr fun j s =>
    (Nat.size_le_size ((Nat.le_add_right _ _).trans (h j s))).trans hd
  have he := table_bound (fun j s => σ j s + processingTime i j s) hr fun j s =>
    (Nat.size_le_size (h j s)).trans hd
  have ha := table_bound (fun j s => (a j s).val) hr fun j s =>
    (Nat.size_le_size (a j s).isLt.le).trans hm
  simp only [hw.2.1] at hb he ha
  change (delimit (bitEncode i.2.1.length) ++ (delimit (bitEncode (List.range i.2.1.length)) ++
      (delimit (bitEncode (table σ)) ++ (delimit (bitEncode (table fun j s =>
        σ j s + processingTime i j s)) ++ bitEncode (table fun j s => (a j s).val))))).length ≤
      120 * y ^ 2
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have hy : 1 ≤ y := Nat.succ_pos _
  have hpoly : 2 * y + 32 * (y * (2 * y + 1)) + 19 ≤ 120 * y ^ 2 := by nlinarith
  omega

/-! ### The verifier on bit strings -/

private def verify (g : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem polyVerify {g : Bits → Bool} (hg : IsPolyTime g) : IsPolyTime (verify g) := by
  have nat := polyDecodable_nat
  have ns := polyDecodable_list nat
  have rows := polyDecodable_list ns
  have hi : PolyDecodable Instance := polyDecodable_prod nat
    (polyDecodable_prod rows (polyDecodable_prod rows nat))
  have hc : PolyDecodable Cert := polyDecodable_prod nat (polyDecodable_prod ns
    (polyDecodable_prod rows (polyDecodable_prod rows rows)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp hu
  have w := polyAfterFrame.comp hu
  refine polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (hi _ x) (hc _ w)) ((polyPack x w).comp hg)) ?_
  rintro ⟨a, b⟩
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **`FMPM|n = 3|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeFlowShopThreeJobs_mem_NP :
    multipurposeFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have h : Checks accepts := checkShape.and checkOperations
  obtain ⟨g, hg, spec⟩ := h
  refine ⟨Polynomial.C 120 * (Polynomial.X + 1) ^ 2, verify g, polyVerify hg, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipurposeFlowShopThreeJobsDec, hx, verify]
  | some i =>
    simp only [multipurposeFlowShopThreeJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      refine ⟨bitEncode (certificate i σ a), ?_, ?_⟩
      · simpa using certificate_bound hx hw a hk
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
        exact (spec _ _ (packed hx (bitDecode_bitEncode _))).mpr (complete hw hs hk)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((spec _ _ (packed hx hw)).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
