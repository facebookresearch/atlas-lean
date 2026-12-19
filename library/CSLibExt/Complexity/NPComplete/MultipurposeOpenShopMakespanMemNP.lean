/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Membership of multipurpose open shop makespan in NP

The certificate gives a table of (machine, start, finish) triples. An auxiliary list of
indices, checked to contain zero and to be closed under successor up to both dimensions,
lets the verifier run nested loops over the table using only framed list scans. Neither the
number of machines nor the makespan bound is used as a loop bound. The verifier checks the
finish times by binary addition and compares intervals by endpoints, including empty intervals.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity FramedCNF Karp
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)

/-! ### Tests on decoded data

A reader may return any representation that decodes to the desired value. In particular,
indexing a list need not canonicalize the number stored there. A test must run in polynomial
time even on malformed words, but its specification only concerns successful decodes.
-/

section

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Reads (f : A → B) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x a, bitDecode x = some a → bitDecode (r x) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ t : Bits → Bool, IsPolyTime t ∧ ∀ x a, bitDecode x = some a → (t x = true ↔ P a)

private theorem readSelf : Reads (fun a : A => a) :=
  ⟨_, polyDecode polyEncode, fun _ _ h => h⟩

private theorem readConst (b : B) : Reads (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : A → B × C} (hf : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyFirstFrame, fun x a ha => (decode_pair_fields (h x a ha)).1⟩

private theorem Reads.right {f : A → B × C} (hf : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, hr.comp polyAfterFrame, fun x a ha => (decode_pair_fields (h x a ha)).2⟩

private theorem decodePack {x y : Bits} {a : A} {b : B} (hx : bitDecode x = some a)
    (hy : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some c, some d => some (c, d)
      | _, _ => none) = some (a, b)
  simp [hx, hy]

private theorem Reads.atIndex {f : A → List B} {i : A → ℕ} (hf : Reads f) (hi : Reads i)
    (d : B) : Reads (fun a => (f a).getD (i a) d) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hi
  refine ⟨_, polyIte (polyFrameLt hs hr) (polyFrameAt hs hr) (polyConst (bitEncode d)), ?_⟩
  intro x a ha
  have e : decodeNat (s x) = i a := Option.some.inj (k x a ha)
  simp only [frameLt_decode (h x a ha), e, decide_eq_true_eq]
  by_cases hi : i a < (f a).length
  · simp only [ite_eq_left hi, List.getD_eq_getElem _ _ hi]
    simpa only [e] using frameAt_decode (j := s x) (h x a ha) (by rwa [e])
  · rw [ite_eq_right hi, List.getD_eq_default _ _ (le_of_not_gt hi), bitDecode_bitEncode]

private theorem Tests.and {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a ∧ Q a) := by
  obtain ⟨_, ht, h⟩ := hp
  obtain ⟨_, hu, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and ht hu, fun x a ha => by simp [h x a ha, k x a ha]⟩

private theorem Tests.imp {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests (fun a => P a → Q a) := by
  obtain ⟨_, ht, h⟩ := hp
  obtain ⟨_, hu, k⟩ := hq
  refine ⟨_, IsPolyTime.combine Bool.or (polyNotB ht) hu, fun x a ha => ?_⟩
  rw [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h x a ha, k x a ha]
  exact imp_iff_not_or.symm

private theorem Tests.neg {P : A → Prop} (hp : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨_, ht, h⟩ := hp
  exact ⟨_, polyNotB ht, fun x a ha => by rw [Bool.not_eq_true', ← Bool.not_eq_true, h x a ha]⟩

private theorem testAll {f : A → List B} {P : A → B → Prop} (hf : Reads f)
    (hp : Tests (fun z : A × B => P z.1 z.2)) : Tests (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨t, ht, k⟩ := hp
  refine ⟨_, polyAllF (P := fun c u => t (delimit c ++ u))
    ((polyPack polyFirstFrame polyAfterFrame).comp ht) (polyDecode polyEncode) hr, ?_⟩
  intro x a ha
  rw [allF_decode (Q := fun b => decide (P a b)) (h x a ha) (by
    intro u b hb
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using k _ (a, b) (decodePack ha hb))]
  simp

private theorem testSome {f : A → List B} {P : A → B → Prop} (hf : Reads f)
    (hp : Tests (fun z : A × B => P z.1 z.2)) : Tests (fun a => ∃ b ∈ f a, P a b) := by
  classical
  simpa using (testAll (P := fun a b => ¬P a b) hf hp.neg).neg

private theorem testLT {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨_, polyNatLt hr hs, fun x a ha => ?_⟩
  rw [decide_eq_true_eq, show decodeNat (r x) = f a from Option.some.inj (h x a ha),
    show decodeNat (s x) = g a from Option.some.inj (k x a ha)]

private theorem testLE {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ≤ g a) := by simpa using (testLT hg hf).neg

private theorem testEq {f g : A → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  simpa only [le_antisymm_iff] using (testLE hf hg).and (testLE hg hf)

-- Ask SUBSET SUM to take both summands. Only here do we need canonical binary words.
private theorem testSum {f g t : A → ℕ} (hf : Reads f) (hg : Reads g) (ht : Reads t) :
    Tests (fun a => f a + g a = t a) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  obtain ⟨w, hw, l⟩ := ht
  have norm := NormalizeMachine.isPolyTime_normalizeNat
  have inst := polyPack (hw.comp norm) (polyPack (hu.comp norm) ((hv.comp norm).comp polyDelimit))
  refine ⟨_, (polyPair inst (polyConst [true, true])).comp isPolyTime_ssCheck, ?_⟩
  intro x a ha
  have eq (s : Bits) (n : ℕ) (hs : bitDecode s = some n) : normalizeNat s = encodeNat n := by
    rw [normalizeNat_eq_encode_decode, show decodeNat s = n from Option.some.inj hs]
  simpa [Function.comp_def, eq _ _ (h x a ha), eq _ _ (k x a ha), eq _ _ (l x a ha),
    encodeSS, SSVerify.pick] using SSVerify.ssCheck_encode [f a, g a] (t a) [true, true]

private theorem testIndex {i : A → ℕ} {f : A → List B} (hi : Reads i) (hf : Reads f) :
    Tests (fun a => i a < (f a).length) := by
  obtain ⟨r, hr, h⟩ := hi
  obtain ⟨s, hs, k⟩ := hf
  refine ⟨_, polyFrameLt hr hs, fun x a ha => ?_⟩
  rw [frameLt_decode (k x a ha), decide_eq_true_eq,
    show decodeNat (r x) = i a from Option.some.inj (h x a ha)]

private theorem testLengths {f : A → List B} {g : A → List C} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).length = (g a).length) := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, k⟩ := hg
  refine ⟨_, polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hr hs,
    fun x a ha => ?_⟩
  rw [all2_decode (Q := fun _ _ => true) (h x a ha) (k x a ha) (by intros; rfl)]
  simp

private theorem Reads.lift {f : A → B} (hf : Reads f) : Reads (fun z : A × C => f z.1) := by
  obtain ⟨r, hr, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hr, fun x a ha => h _ _ (decode_pair_fields ha).1⟩

private theorem testMem {i : A → ℕ} {f : A → List ℕ} (hi : Reads i) (hf : Reads f) :
    Tests (fun a => i a ∈ f a) := by
  simpa using testSome (P := fun a b => b = i a) hf (testEq readSelf.right hi.lift)

private theorem testSet {f g : A → List ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => (f a).toFinset = (g a).toFinset) := by
  have sub {u v : A → List ℕ} (hu : Reads u) (hv : Reads v) :
      Tests (fun a => (u a).toFinset ⊆ (v a).toFinset) := by
    simpa only [Finset.subset_iff, List.mem_toFinset] using
      testAll (P := fun a b => b ∈ v a) hu (testMem readSelf.right hv.lift)
  simpa only [le_antisymm_iff] using (sub hf hg).and (sub hg hf)

private theorem testDisjoint {a b c d : A → ℕ} (ha : Reads a) (hb : Reads b)
    (hc : Reads c) (hd : Reads d) :
    Tests (fun x => Disjoint (Finset.Ico (a x) (b x)) (Finset.Ico (c x) (d x))) := by
  simp only [← Finset.disjoint_coe, Finset.coe_Ico, Set.Ico_disjoint_Ico, ← not_lt,
    max_lt_iff, lt_min_iff]
  exact (((testLT ha hb).and (testLT hc hb)).and ((testLT ha hd).and (testLT hc hd))).neg

end

/-! ### The schedule checks -/

private abbrev Shop := MultipurposeOpenShopMakespanInstance
private abbrev Table := List (List (ℕ × ℕ × ℕ))
private abbrev Certificate := List ℕ × Table

-- A total interpretation of the table. Even a short row gives a candidate schedule,
-- with missing triples interpreted as zero; all its operations still have to pass the tests.
private def cell (t : Table) (j s : ℕ) := (t.getD j []).getD s (0, 0, 0)

private def Covers (l : List ℕ) (n : ℕ) : Prop :=
  0 ∈ l ∧ ∀ k ∈ l, k < n → ∃ b ∈ l, k + 1 = b

private def On (l : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ k ∈ l, k < n → P k

private def Each (i : Shop) (l : List ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  On l i.2.2.1.length fun j => On l i.2.1.length (P j)

private def Shape (i : Shop) (l : List ℕ) : Prop :=
  (0 < i.2.1.length ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧
    On l i.2.1.length fun s => On l i.2.1.length fun u =>
      (i.2.1.getD s []).toFinset = (i.2.1.getD u []).toFinset → s = u) ∧
  (∀ M ∈ i.2.1, 0 < M.length) ∧ ∀ job ∈ i.2.2.1, job.length = i.2.1.length

private def Fits (i : Shop) (t : Table) (j s : ℕ) : Prop :=
  (cell t j s).1 ∈ i.2.1.getD s [] ∧
  (cell t j s).2.1 + (i.2.2.1.getD j []).getD s 0 = (cell t j s).2.2 ∧
  (cell t j s).2.2 ≤ i.2.2.2

private def Compatible (t : Table) (j s k u : ℕ) : Prop :=
  (j = k → ¬s = u → Disjoint (Finset.Ico (cell t j s).2.1 (cell t j s).2.2)
    (Finset.Ico (cell t k u).2.1 (cell t k u).2.2)) ∧
  (¬(j = k ∧ s = u) → (cell t j s).1 = (cell t k u).1 →
    Disjoint (Finset.Ico (cell t j s).2.1 (cell t j s).2.2)
      (Finset.Ico (cell t k u).2.1 (cell t k u).2.2))

private def Accept (i : Shop) (c : Certificate) : Prop :=
  Covers c.1 i.2.2.1.length ∧ Covers c.1 i.2.1.length ∧ Shape i c.1 ∧
  Each i c.1 (Fits i c.2) ∧ Each i c.1 fun j s => Each i c.1 (Compatible c.2 j s)

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {l : A → List ℕ} {f : A → List B} {i : A → Shop} {t : A → Table} {j s k u : A → ℕ}

private theorem testCovers (hl : Reads l) (hf : Reads f) :
    Tests (fun a => Covers (l a) (f a).length) := by
  unfold Covers
  apply Tests.and (testMem (readConst 0) hl)
  apply testAll hl
  apply Tests.imp (testIndex readSelf.right hf.lift)
  apply testSome hl.lift
  exact testSum readSelf.left.right (readConst 1) readSelf.right

private theorem testOn {P : A → ℕ → Prop} (hl : Reads l) (hf : Reads f)
    (hp : Tests (fun z : A × ℕ => P z.1 z.2)) :
    Tests (fun a => On (l a) (f a).length (P a)) := by
  unfold On
  apply testAll hl
  exact (testIndex readSelf.right hf.lift).imp hp

private theorem testEach {P : A → ℕ → ℕ → Prop} (hi : Reads i) (hl : Reads l)
    (hp : Tests (fun z : (A × ℕ) × ℕ => P z.1.1 z.1.2 z.2)) :
    Tests (fun a => Each (i a) (l a) (P a)) := by
  unfold Each
  apply testOn hl hi.right.right.left
  apply testOn hl.lift hi.right.left.lift
  exact hp

private theorem testShape (hi : Reads i) (hl : Reads l) : Tests (fun a => Shape (i a) (l a)) := by
  have stages := hi.right.left
  unfold Shape
  refine Tests.and (.and (testIndex (readConst 0) stages) (.and ?_ ?_)) (.and ?_ ?_)
  · apply testAll stages
    apply testAll readSelf.right
    exact testLT readSelf.right hi.left.lift.lift
  · apply testOn hl stages
    apply testOn hl.lift stages.lift
    exact (testSet (stages.lift.lift.atIndex readSelf.left.right [])
      (stages.lift.lift.atIndex readSelf.right [])).imp (testEq readSelf.left.right readSelf.right)
  · apply testAll stages
    exact testIndex (readConst 0) readSelf.right
  · apply testAll hi.right.right.left
    exact testLengths readSelf.right stages.lift

private theorem readCell (ht : Reads t) (hj : Reads j) (hs : Reads s) :
    Reads (fun a => cell (t a) (j a) (s a)) :=
  (ht.atIndex hj []).atIndex hs (0, 0, 0)

private theorem testFits (hi : Reads i) (ht : Reads t) (hj : Reads j) (hs : Reads s) :
    Tests (fun a => Fits (i a) (t a) (j a) (s a)) := by
  have v := readCell ht hj hs
  exact (testMem v.left (hi.right.left.atIndex hs [])).and
    ((testSum v.right.left ((hi.right.right.left.atIndex hj []).atIndex hs 0) v.right.right).and
      (testLE v.right.right hi.right.right.right))

private theorem testCompatible (ht : Reads t) (hj : Reads j) (hs : Reads s) (hk : Reads k)
    (hu : Reads u) : Tests (fun a => Compatible (t a) (j a) (s a) (k a) (u a)) := by
  have v := readCell ht hj hs
  have w := readCell ht hk hu
  have sep := testDisjoint v.right.left v.right.right w.right.left w.right.right
  have jobs := testEq hj hk
  have stages := testEq hs hu
  exact (jobs.imp (stages.neg.imp sep)).and
    ((jobs.and stages).neg.imp ((testEq v.left w.left).imp sep))

end

private theorem testAccept : Tests (fun z : Shop × Certificate => Accept z.1 z.2) := by
  have r : Reads (fun z : Shop × Certificate => z) := readSelf
  have l := r.right.left
  unfold Accept
  refine Tests.and (testCovers l r.left.right.right.left)
    (.and (testCovers l r.left.right.left) (.and (testShape r.left l) (.and ?_ ?_)))
  · apply testEach r.left l
    exact testFits r.left.lift.lift r.right.right.lift.lift readSelf.left.right readSelf.right
  · apply testEach r.left l
    apply testEach r.left.lift.lift l.lift.lift
    exact testCompatible r.right.right.lift.lift.lift.lift readSelf.left.left.left.right
      readSelf.left.left.right readSelf.left.right readSelf.right

/-! ### Correctness -/

private theorem on_iff {l : List ℕ} {n : ℕ} (h : Covers l n) {P : ℕ → Prop} :
    On l n P ↔ ∀ k : Fin n, P k := by
  have mem : ∀ k : ℕ, k < n → k ∈ l := by
    intro k
    induction k with
    | zero => exact fun _ => h.1
    | succ k ih =>
      intro hk
      have lt : k < n := Nat.lt_of_succ_lt hk
      obtain ⟨b, hb, e⟩ := h.2 k (ih lt) lt
      exact e.symm ▸ hb
  exact ⟨fun p k => p k (mem k k.isLt) k.isLt, fun p k _ hk => p ⟨k, hk⟩⟩

private theorem each_iff {i : Shop} {l : List ℕ} (hj : Covers l i.2.2.1.length)
    (hs : Covers l i.2.1.length) {P : ℕ → ℕ → Prop} :
    Each i l P ↔ ∀ (j : Job i) (s : Stage i), P j s := by
  simp only [Each, on_iff hj, on_iff hs]

private theorem shape_iff {i : Shop} {l : List ℕ} (hs : Covers l i.2.1.length) :
    Shape i l ↔ WellFormed i := by
  have nodup (ms : List (List ℕ)) :
      (∀ s u : Fin ms.length, (ms.getD s []).toFinset = (ms.getD u []).toFinset → s.val = u.val) ↔
        (ms.map List.toFinset).Nodup := by
    simp only [List.nodup_iff_injective_getElem, Function.Injective, List.getElem_map,
      List.getD_eq_getElem _ _ (Fin.isLt _), Fin.ext_iff]
    constructor
    · intro h s u
      exact h ⟨s, by simpa using s.isLt⟩ ⟨u, by simpa using u.isLt⟩
    · intro h s u
      exact @h ⟨s, by simp⟩ ⟨u, by simp⟩
  simp only [Shape, on_iff hs, nodup, List.length_pos_iff, WellFormed, StagesWellFormed]

private theorem sound {i : Shop} {c : Certificate} (h : Accept i c) :
    WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i := by
  obtain ⟨hj, hs, shape, fit, pairs⟩ := h
  have hw := (shape_iff hs).mp shape
  simp only [each_iff hj hs] at fit pairs
  let σ (j : Job i) (s : Stage i) := (cell c.2 j s).2.1
  have mem (j : Job i) (s : Stage i) : (cell c.2 j s).1 ∈ i.2.1.get s := by
    simpa only [List.getD_eq_getElem _ _ s.isLt, List.get_eq_getElem] using (fit j s).1
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨_, hw.1.2.1 _ (List.get_mem _ s) _ (mem j s)⟩
  have finish (j : Job i) (s : Stage i) : σ j s + processingTime i j s = (cell c.2 j s).2.2 := by
    simpa only [σ, processingTime, List.getD_eq_getElem _ _ j.isLt, List.get_eq_getElem] using
      (fit j s).2.1
  refine ⟨hw, σ, a, ⟨mem, ?_, ?_⟩, ?_⟩
  · intro j s u hsu
    rw [finish, finish]
    exact (pairs j s j u).1 rfl (fun e => hsu (Fin.ext e))
  · intro j s k u hne he
    rw [finish, finish]
    exact (pairs j s k u).2 (fun e => hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2)))
      (congrArg Fin.val he)
  · intro j
    apply Finset.sup_le
    intro s _
    rw [finish]
    exact (fit j s).2.2

private def schedule (i : Shop) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    Table := List.ofFn fun j => List.ofFn fun s => (a j s, σ j s, σ j s + processingTime i j s)

private theorem cell_schedule (i : Shop) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (j : Job i) (s : Stage i) : cell (schedule i σ a) j s =
      ((a j s).val, σ j s, σ j s + processingTime i j s) := by
  simp [cell, schedule, List.getD_eq_getElem?_getD, j.isLt, s.isLt]

private theorem complete {i : Shop} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (ha : MultipurposeOpenShopPrecedenceMakespan.IsMPMOpenShopSchedule i.1 i.2.1
      (processingTime i) σ a) (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2)
    {n : ℕ} (hn : i.2.2.1.length ≤ n) (hr : i.2.1.length ≤ n) :
    Accept i (List.range (n + 1), schedule i σ a) := by
  have cover (m : ℕ) (hm : m ≤ n) : Covers (List.range (n + 1)) m := by
    refine ⟨List.mem_range.mpr (by omega), fun k _ h => ⟨k + 1, List.mem_range.mpr ?_, rfl⟩⟩
    omega
  have hj := cover _ hn
  have hs := cover _ hr
  simp only [Accept, each_iff hj hs, shape_iff hs]
  refine ⟨hj, hs, hw, ?_, ?_⟩
  · intro j s
    simp only [Fits, cell_schedule, List.getD_eq_getElem _ _ s.isLt,
      List.getD_eq_getElem _ _ j.isLt]
    exact ⟨ha.1 j s, rfl, (Finset.sup_le_iff.mp (hk j)) s (Finset.mem_univ s)⟩
  · intro j s k u
    simp only [Compatible, cell_schedule]
    constructor
    · intro e hsu
      obtain rfl := Fin.ext e
      exact ha.2.1 _ _ _ (fun h => hsu (congrArg Fin.val h))
    · intro hne he
      exact ha.2.2 j s k u (by simpa only [Ne, Prod.mk.injEq, Fin.ext_iff] using hne) (Fin.ext he)

/-! ### Certificate length and the bitstring verifier -/

private theorem ofFn_bound {A : Type} [BitstringEncoding A] {m n b : ℕ} {f : Fin m → A}
    (hm : m ≤ n) (hf : ∀ j, (bitEncode (f j)).length ≤ b) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * b + 1) := by
  have aux (xs : List A) (h : ∀ a ∈ xs, (bitEncode a).length ≤ b) :
      (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
      rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length,
        Nat.add_comm _ (bitEncode xs).length]
      exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem x hy))
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h x List.mem_cons_self)) _)
  refine (aux _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm))
  intro a ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
  exact hf j

-- The two list dimensions count frames, but the bounds on machines and times count bits.
private theorem input_bounds {x : Bits} {i : Shop} (hx : bitDecode x = some i) :
    i.2.2.1.length ≤ x.length ∧ i.2.1.length ≤ x.length ∧
    i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
  have size (p : Bits) (n : ℕ) (h : bitDecode p = some n) : n.size ≤ p.length + 1 := by
    rw [← show decodeNat p = n from Option.some.inj h, ← BinaryNatEncoding.length_encodeNat,
      ← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le p
  obtain ⟨m, ms, jobs, K⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts hx
  obtain ⟨q, s, rfl, hq, hs⟩ := decoded_pair_parts hr
  obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hs
  have := decoded_list_length_le hq
  have := decoded_list_length_le hu
  have := size _ _ hp
  have := size _ _ hv
  simp only [List.length_append, length_delimit]
  omega

open Polynomial in
private noncomputable def budget : Polynomial ℕ :=
  let indices := (X + 1) * (2 * (X + 1) + 1)
  let triple := 5 * (X + 1) + 2
  let row := X * (2 * triple + 1)
  2 * indices + 1 + X * (2 * row + 1)

private theorem short {x : Bits} {i : Shop} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (List.range (x.length + 1), schedule i σ a)).length ≤ budget.eval x.length := by
  obtain ⟨hj, hs, hm, ht⟩ := input_bounds hx
  have hl := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  change (delimit (bitEncode (List.range (x.length + 1))) ++ bitEncode (schedule i σ a)).length ≤ _
  simp only [List.length_append, length_delimit, budget, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
    (ofFn_bound hj fun j => ofFn_bound hs fun s => ?_)
  have he : σ j s + processingTime i j s ≤ i.2.2.2 :=
    Finset.sup_le_iff.mp (hk j) s (Finset.mem_univ s)
  have := (Nat.size_le_size (a j s).isLt.le).trans hm
  have := (Nat.size_le_size he).trans ht
  have := (Nat.size_le_size (Nat.le_add_right (σ j s) (processingTime i j s))).trans this
  change (delimit (bitEncode (a j s).val) ++
    bitEncode (σ j s, σ j s + processingTime i j s)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
    BinaryNatEncoding.bitEncode_pair_nat_length]
  dsimp only
  omega

private theorem verifier : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧ ∀ x w, R (x, w) = true ↔
    ∃ (i : Shop) (c : Certificate), bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨t, ht, h⟩ := testAccept
  let R (z : Bits × Bits) := (bitDecode (α := Shop) z.1).isSome &&
    (bitDecode (α := Certificate) z.2).isSome && t (delimit z.1 ++ z.2)
  refine ⟨R, ?_, ?_⟩
  · have nums := polyDecodable_list (polyDecodable_list polyDecodable_nat)
    have inst : PolyDecodable Shop := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod nums (polyDecodable_prod nums polyDecodable_nat))
    have cert : PolyDecodable Certificate := polyDecodable_prod
      (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
    have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp unframe
    have w := polyAfterFrame.comp unframe
    have hp := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (inst _ x) (cert _ w))
      ((polyPack x w).comp ht)
    refine polyFromRaw hp ?_
    rintro ⟨u, v⟩
    simp only [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, R]
  · intro x w
    cases hx : bitDecode (α := Shop) x with
    | none => simp [R, hx]
    | some i =>
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [R, hw]
      | some c => simp [R, hx, hw, h _ (i, c) (decodePack hx hw)]

/-- **`OMPM||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopMakespan_mem_NP :
    multipurposeOpenShopMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨R, hr, hv⟩ := verifier
  refine ⟨budget, R, hr, fun x => ?_⟩
  cases hx : bitDecode (α := Shop) x with
  | none => simp [multipurposeOpenShopMakespanDec, hx, hv]
  | some i =>
    simp only [multipurposeOpenShopMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, ha, hk⟩
      obtain ⟨hj, hs, -⟩ := input_bounds hx
      exact ⟨_, short hx σ a hk, (hv _ _).mpr
        ⟨i, _, hx, bitDecode_bitEncode _, complete hw ha hk hj hs⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨i', c, hi, -, hc⟩ := (hv x w).mp h
      obtain rfl := Option.some.inj (hi.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
