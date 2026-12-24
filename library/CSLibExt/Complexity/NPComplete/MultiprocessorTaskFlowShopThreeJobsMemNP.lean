/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Order.Interval.Set.Disjoint

/-!
# MPT flow shop with three jobs belongs to NP

A certificate gives the table of start times `σ j s`, the number `r` of stages and a list of
stage indices. The verifier checks that the list holds exactly the indices `0, …, r - 1` (it
contains `0`, lies below `r`, and holds `s + 1` with every `s < r - 1`), so that it can range over
the stages without counting up to `r`. For every operation it computes the finishing time
`σ j s + p_js` by binary addition and checks that it is at most `K`, that the next operation of
the job starts no earlier, and that two different operations whose machine sets share a machine
occupy disjoint intervals. A missing table entry reads as zero. Every start time of a schedule
meeting `K` is at most `K`, so a yes-instance has a certificate of quadratic length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTFlowShopSchedule)

/-! ### Programs and tests on encodings -/

section Programs

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- A polynomial-time program that maps an encoding of `a` to an encoding of `f a`.
private structure Prog (f : A → B) where
  run : List Bool → List Bool
  poly : IsPolyTime run
  spec : ∀ {x : List Bool} {a : A}, bitDecode x = some a → bitDecode (α := B) (run x) = some (f a)

-- A polynomial-time test that decides `P a` from an encoding of `a`.
private structure Test (P : A → Prop) where
  run : List Bool → Bool
  poly : IsPolyTime run
  spec : ∀ {x : List Bool} {a : A}, bitDecode x = some a → (run x = true ↔ P a)

-- A delimited encoding of `a` followed by an encoding of `b` encodes the pair `(a, b)`.
private theorem decode_packed {x y : List Bool} {a : A} {b : B} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (α := A × B) (delimit x ++ y) = some (a, b) := by
  have hs : (bitDecode (α := A × B) (delimit x ++ y)).isSome := by
    rw [decode_pair_isSome, undelimit_delimit, firstFrame_delimit, afterFrame_delimit, ha, hb]
    rfl
  obtain ⟨⟨a', b'⟩, hp⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  rw [firstFrame_delimit, ha] at h₁
  rw [afterFrame_delimit, hb] at h₂
  rw [hp, Option.some.inj h₁, Option.some.inj h₂]

namespace Prog

private def self : Prog fun a : A => a where
  run x := x
  poly := Cslib.Complexity.isPolyTime_id
  spec h := h

private def const (b : B) : Prog fun _ : A => b where
  run _ := bitEncode b
  poly := polyConst _
  spec _ := bitDecode_bitEncode b

private def first {f : A → B × C} (h : Prog f) : Prog fun a => (f a).1 where
  run x := firstFrame (h.run x)
  poly := h.poly.comp polyFirstFrame
  spec hx := (decode_pair_fields (h.spec hx)).1

private def second {f : A → B × C} (h : Prog f) : Prog fun a => (f a).2 where
  run x := afterFrame (h.run x)
  poly := h.poly.comp polyAfterFrame
  spec hx := (decode_pair_fields (h.spec hx)).2

-- The same program, run on the first component of a pair.
private def outer {f : A → B} (h : Prog f) (C : Type) [BitstringEncoding C] :
    Prog fun q : A × C => f q.1 where
  run x := h.run (firstFrame x)
  poly := polyFirstFrame.comp h.poly
  spec hx := h.spec (decode_pair_fields hx).1

private theorem decodeNat_run {f : A → ℕ} (h : Prog f) {x : List Bool} {a : A}
    (hx : bitDecode x = some a) : decodeNat (h.run x) = f a :=
  Option.some.inj (h.spec hx)

private def getD {l : A → List B} {j : A → ℕ} (hl : Prog l) (hj : Prog j) (d : B) :
    Prog fun a => (l a).getD (j a) d where
  run x := if frameLt (hj.run x) (hl.run x) then frameAt (hj.run x) (hl.run x) else bitEncode d
  poly := polyIte (polyFrameLt hj.poly hl.poly) (polyFrameAt hj.poly hl.poly) (polyConst _)
  spec := by
    intro x a hx
    have e := hl.spec hx
    have k := hj.decodeNat_run hx
    by_cases hlt : j a < (l a).length
    · have h' : decodeNat (hj.run x) < (l a).length := k ▸ hlt
      rw [ite_eq_left (by rw [frameLt_decode e, decide_eq_true_eq]; exact h'), frameAt_decode e h',
        List.getD_eq_getElem _ _ hlt]
      simp only [k]
    · have h' : ¬ decodeNat (hj.run x) < (l a).length := k ▸ hlt
      rw [ite_eq_right (by rw [frameLt_decode e, decide_eq_true_eq]; exact h'),
        List.getD_eq_default _ _ (not_lt.mp hlt)]
      exact bitDecode_bitEncode d

private def add {u v : A → ℕ} (hu : Prog u) (hv : Prog v) : Prog fun a => u a + v a where
  run x := encodeNat (decodeNat (hu.run x) + decodeNat (hv.run x))
  poly := polyEncodeAdd hu.poly hv.poly
  spec hx := by
    rw [hu.decodeNat_run hx, hv.decodeNat_run hx]
    exact bitDecode_bitEncode (α := ℕ) _

end Prog

-- Two half-open intervals of naturals are disjoint when one of them is empty or one ends before
-- the other starts.
private theorem disjoint_Ico_iff (a b c d : ℕ) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ (b ≤ a ∨ d ≤ c) ∨ (b ≤ c ∨ d ≤ a) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  omega

namespace Test

variable {P Q : A → Prop}

private def ofIff (t : Test P) (h : ∀ a, P a ↔ Q a) : Test Q where
  run := t.run
  poly := t.poly
  spec hx := (t.spec hx).trans (h _)

private def both (s : Test P) (t : Test Q) : Test fun a => P a ∧ Q a where
  run x := s.run x && t.run x
  poly := IsPolyTime.combine Bool.and s.poly t.poly
  spec hx := by rw [Bool.and_eq_true, s.spec hx, t.spec hx]

private def either (s : Test P) (t : Test Q) : Test fun a => P a ∨ Q a where
  run x := s.run x || t.run x
  poly := IsPolyTime.combine Bool.or s.poly t.poly
  spec hx := by rw [Bool.or_eq_true, s.spec hx, t.spec hx]

private def neg (t : Test P) : Test fun a => ¬ P a where
  run x := !t.run x
  poly := polyNotB t.poly
  spec hx := by rw [← t.spec hx, Bool.not_eq_true', Bool.not_eq_true]

private def implies (s : Test P) (t : Test Q) : Test fun a => P a → Q a :=
  (either (neg s) t).ofIff fun _ => imp_iff_not_or.symm

-- `∀ b ∈ l a, R (a, b)`, by a frame loop over the encoded list `l a`.
private def forallMem {l : A → List B} (hl : Prog l) {R : A × B → Prop} (t : Test R) :
    Test fun a => ∀ b ∈ l a, R (a, b) where
  run x := allF (fun c y => t.run (delimit c ++ y)) x (hl.run x)
  poly := polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp t.poly)
    Cslib.Complexity.isPolyTime_id hl.poly
  spec := by
    classical
    intro x a hx
    rw [allF_decode (Q := fun b => decide (R (a, b))) (hl.spec hx) fun y b hy => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact t.spec (decode_packed hx hy)]
    simp only [List.all_eq_true, decide_eq_true_eq]

private def existsMem {l : A → List B} (hl : Prog l) {R : A × B → Prop} (t : Test R) :
    Test fun a => ∃ b ∈ l a, R (a, b) :=
  (neg (forallMem hl (neg t))).ofIff fun a => by
    simp only [not_forall, not_not, exists_prop]

private def lengthEq {l : A → List B} {u : A → ℕ} (hl : Prog l) (hu : Prog u) :
    Test fun a => (l a).length = u a where
  run x := frameCountEq (hu.run x) (hl.run x)
  poly := polyFrameCountEq hu.poly hl.poly
  spec hx := by rw [frameCountEq_decode (hl.spec hx), decide_eq_true_eq, hu.decodeNat_run hx]

private def natEq {u v : A → ℕ} (hu : Prog u) (hv : Prog v) : Test fun a => u a = v a where
  run x := decide (decodeNat (hu.run x) = decodeNat (hv.run x))
  poly := polyNatEq hu.poly hv.poly
  spec hx := by rw [decide_eq_true_eq, hu.decodeNat_run hx, hv.decodeNat_run hx]

private def natLt {u v : A → ℕ} (hu : Prog u) (hv : Prog v) : Test fun a => u a < v a where
  run x := decide (decodeNat (hu.run x) < decodeNat (hv.run x))
  poly := polyNatLt hu.poly hv.poly
  spec hx := by rw [decide_eq_true_eq, hu.decodeNat_run hx, hv.decodeNat_run hx]

private def natLe {u v : A → ℕ} (hu : Prog u) (hv : Prog v) : Test fun a => u a ≤ v a :=
  (neg (natLt hv hu)).ofIff fun _ => not_lt

private def natMem {u : A → ℕ} {l : A → List ℕ} (hu : Prog u) (hl : Prog l) :
    Test fun a => u a ∈ l a :=
  (existsMem hl (natEq (Prog.self.second) (hu.outer ℕ))).ofIff fun a => by simp

private def disjointIco {a b c d : A → ℕ} (ha : Prog a) (hb : Prog b) (hc : Prog c)
    (hd : Prog d) : Test fun z => Disjoint (Finset.Ico (a z) (b z)) (Finset.Ico (c z) (d z)) :=
  (either (either (natLe hb ha) (natLe hd hc)) (either (natLe hb hc) (natLe hd ha))).ofIff
    fun _ => (disjoint_Ico_iff _ _ _ _).symm

end Test

end Programs

/-! ### The certificate check -/

-- The table of start times, the number of stages and a list of stage indices.
private abbrev Certificate := List (List ℕ) × ℕ × List ℕ

private abbrev Input := MultipurposeFlowShopThreeJobsInstance × Certificate

-- An entry of a table, zero when missing.
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ := (T.getD j []).getD s 0

-- Three jobs, `n` stages, and one processing time per job and stage.
private def Sizes (i : MultipurposeFlowShopThreeJobsInstance) (n : ℕ) : Prop :=
  i.2.2.1.length = 3 ∧ i.2.1.length = n ∧ ∀ row ∈ i.2.2.1, row.length = n

-- Every machine set is nonempty and names machines below `m`.
private def MachineSets (i : MultipurposeFlowShopThreeJobsInstance) : Prop :=
  ∀ M ∈ i.2.1, (∃ k ∈ M, k = k) ∧ ∀ k ∈ M, k < i.1

-- `l` holds exactly the indices below `n`, for `n ≥ 1`.
private def Covers (n : ℕ) (l : List ℕ) : Prop :=
  0 ∈ l ∧ ∀ s ∈ l, s < n ∧ (s + 1 < n → s + 1 ∈ l)

private theorem Covers.mem_of_lt {n : ℕ} {l : List ℕ} (h : Covers n l) : ∀ s, s < n → s ∈ l
  | 0, _ => h.1
  | s + 1, hs => (h.2 s (h.mem_of_lt s (Nat.lt_of_succ_lt hs))).2 hs

-- Two listed stages with the same machines are the same stage.
private def Distinct (i : MultipurposeFlowShopThreeJobsInstance) (l : List ℕ) : Prop :=
  ∀ s ∈ l, ∀ t ∈ l, (∀ k ∈ i.2.1.getD s [], k ∈ i.2.1.getD t []) →
    (∀ k ∈ i.2.1.getD t [], k ∈ i.2.1.getD s []) → s = t

-- The start times meet the bound, the stage order and the machine conflicts.
private def Timetable (i : MultipurposeFlowShopThreeJobsInstance) (l : List ℕ)
    (T : List (List ℕ)) : Prop :=
  ∀ j ∈ List.range 3, ∀ s ∈ l,
    entry T j s + entry i.2.2.1 j s ≤ i.2.2.2 ∧
      (∀ t ∈ l, s + 1 = t → entry T j s + entry i.2.2.1 j s ≤ entry T j t) ∧
      ∀ k ∈ List.range 3, ∀ t ∈ l, (∃ q ∈ i.2.1.getD s [], q ∈ i.2.1.getD t []) →
        (j = k ∧ s = t) ∨
          Disjoint (Finset.Ico (entry T j s) (entry T j s + entry i.2.2.1 j s))
            (Finset.Ico (entry T k t) (entry T k t + entry i.2.2.1 k t))

private def Accepts (z : Input) : Prop :=
  Sizes z.1 z.2.2.1 ∧ MachineSets z.1 ∧ Covers z.2.2.1 z.2.2.2 ∧ Distinct z.1 z.2.2.2 ∧
    Timetable z.1 z.2.2.2 z.2.1

private def testSizes : Test fun z : Input => Sizes z.1 z.2.2.1 := by
  have z := Prog.self (A := Input)
  have v := Prog.self (A := Input × List ℕ)
  exact Test.both (Test.lengthEq z.first.second.second.first (Prog.const 3))
    (Test.both (Test.lengthEq z.first.second.first z.second.second.first)
      (Test.forallMem z.first.second.second.first
        (Test.lengthEq v.second (z.second.second.first.outer _))))

private def testMachineSets : Test fun z : Input => MachineSets z.1 := by
  have z := Prog.self (A := Input)
  have v := Prog.self (A := Input × List ℕ)
  have w := Prog.self (A := (Input × List ℕ) × ℕ)
  exact Test.forallMem z.first.second.first
    (Test.both (Test.existsMem v.second (Test.natEq w.second w.second))
      (Test.forallMem v.second (Test.natLt w.second ((z.first.first.outer _).outer _))))

private def testCovers : Test fun z : Input => Covers z.2.2.1 z.2.2.2 := by
  have z := Prog.self (A := Input)
  have n := z.second.second.first
  have l := z.second.second.second
  have s := Prog.self (A := Input × ℕ)
  have succ := s.second.add (Prog.const 1)
  exact Test.both (Test.natMem (Prog.const (A := Input) 0) l)
    (Test.forallMem l (Test.both (Test.natLt s.second (n.outer _))
      (Test.implies (Test.natLt succ (n.outer _)) (Test.natMem succ (l.outer _)))))

private def testDistinct : Test fun z : Input => Distinct z.1 z.2.2.2 := by
  have z := Prog.self (A := Input)
  have sets := z.first.second.first
  have l := z.second.second.second
  have s := Prog.self (A := Input × ℕ)
  have t := Prog.self (A := (Input × ℕ) × ℕ)
  have u := Prog.self (A := ((Input × ℕ) × ℕ) × ℕ)
  have setS := ((sets.outer ℕ).outer ℕ).getD (s.second.outer ℕ) []
  have setT := ((sets.outer ℕ).outer ℕ).getD t.second []
  exact Test.forallMem l (Test.forallMem (l.outer _)
    (Test.implies (Test.forallMem setS (Test.natMem u.second (setT.outer _)))
      (Test.implies (Test.forallMem setT (Test.natMem u.second (setS.outer _)))
        (Test.natEq (s.second.outer _) t.second))))

private def testTimetable : Test fun z : Input => Timetable z.1 z.2.2.2 z.2.1 := by
  have z := Prog.self (A := Input)
  have l := z.second.second.second
  have jobs : Prog fun _ : Input => List.range 3 := Prog.const _
  -- `x = ((z, j), s)` names an operation.
  have x := Prog.self (A := (Input × ℕ) × ℕ)
  have i := x.first.first.first
  have T := x.first.first.second.first
  have j := x.first.second
  have s := x.second
  have start := (T.getD j []).getD s 0
  have finish := start.add ((i.second.second.first.getD j []).getD s 0)
  -- `y = (x, t)` and `y' = ((x, k), t)` name later stages and other operations.
  have y := Prog.self (A := ((Input × ℕ) × ℕ) × ℕ)
  have t := y.second
  have order := Test.forallMem ((l.outer _).outer _)
    (Test.implies (Test.natEq ((s.add (Prog.const 1)).outer _) t)
      (Test.natLe (finish.outer _) (((T.outer _).getD (j.outer _) []).getD t 0)))
  have y' := Prog.self (A := (((Input × ℕ) × ℕ) × ℕ) × ℕ)
  have k := y'.first.second
  have t' := y'.second
  have lift {f : (Input × ℕ) × ℕ → ℕ} (h : Prog f) := (h.outer ℕ).outer ℕ
  have setS := ((i.second.first.getD s []).outer ℕ).outer ℕ
  have setT := (((i.outer ℕ).outer ℕ).second.first).getD t' []
  have q := Prog.self (A := ((((Input × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have shared := Test.existsMem setS (Test.natMem q.second (setT.outer _))
  have same := Test.both (Test.natEq (lift j) k) (Test.natEq (lift s) t')
  have startK := (((T.outer ℕ).outer ℕ).getD k []).getD t' 0
  have finishK := startK.add (((((i.outer ℕ).outer ℕ).second.second.first).getD k []).getD t' 0)
  have apart := Test.disjointIco (lift start) (lift finish) startK finishK
  have conflicts := Test.forallMem ((jobs.outer _).outer _)
    (Test.forallMem (((l.outer _).outer _).outer _) (Test.implies shared (Test.either same apart)))
  exact Test.forallMem jobs (Test.forallMem (l.outer _)
    (Test.both (Test.natLe finish i.second.second.second) (Test.both order conflicts)))

private def testAccepts : Test Accepts :=
  testSizes.both (testMachineSets.both (testCovers.both (testDistinct.both testTimetable)))

/-! ### Soundness and completeness of the check -/

private theorem shape_iff_wellFormed (i : MultipurposeFlowShopThreeJobsInstance) (n : ℕ)
    (l : List ℕ) : Sizes i n ∧ MachineSets i ∧ Covers n l ∧ Distinct i l ↔
      i.2.1.length = n ∧ Covers n l ∧ WellFormed i := by
  unfold Sizes MachineSets Distinct WellFormed MultipurposeFlowShopThreeJobs.WellFormed
    StagesWellFormed
  have hmem {l : List ℕ} (hc : Covers n l) (s : ℕ) : s ∈ l ↔ s < n :=
    ⟨fun hs => (hc.2 s hs).1, hc.mem_of_lt s⟩
  constructor
  · rintro ⟨⟨h3, hn, hrows⟩, hsets, hc, hd⟩
    refine ⟨hn, hc, ⟨⟨List.ne_nil_of_length_pos (hn ▸ (hc.2 0 hc.1).1), fun M hM =>
      (hsets M hM).2, ?_⟩, h3, fun row hrow => (hrows row hrow).trans hn.symm⟩, fun M hM => ?_⟩
    · rw [List.nodup_iff_injective_get]
      intro s t hst
      have hs : s.val ∈ l := (hmem hc _).mpr (hn ▸ by simpa using s.isLt)
      have ht : t.val ∈ l := (hmem hc _).mpr (hn ▸ by simpa using t.isLt)
      simp only [List.get_eq_getElem, List.getElem_map] at hst
      have es : i.2.1.getD s.val [] = i.2.1[s.val]'(by simpa using s.isLt) :=
        List.getD_eq_getElem _ _ _
      have et : i.2.1.getD t.val [] = i.2.1[t.val]'(by simpa using t.isLt) :=
        List.getD_eq_getElem _ _ _
      apply Fin.ext
      apply hd _ hs _ ht
      · intro k hk
        rw [es] at hk
        rw [et, ← List.mem_toFinset, ← hst, List.mem_toFinset]
        exact hk
      · intro k hk
        rw [et] at hk
        rw [es, ← List.mem_toFinset, hst, List.mem_toFinset]
        exact hk
    · obtain ⟨k, hk, -⟩ := (hsets M hM).1
      exact List.ne_nil_of_mem hk
  · rintro ⟨hn, hc, ⟨⟨-, hk, hd⟩, h3, hrows⟩, hne⟩
    refine ⟨⟨h3, hn, fun row hrow => (hrows row hrow).trans hn⟩,
      fun M hM => ⟨?_, hk M hM⟩, hc, ?_⟩
    · obtain ⟨k, hk'⟩ := List.exists_mem_of_ne_nil M (hne M hM)
      exact ⟨k, hk', rfl⟩
    · intro s hs t ht hsub hsup
      have hs' : s < i.2.1.length := hn ▸ (hmem hc s).mp hs
      have ht' : t < i.2.1.length := hn ▸ (hmem hc t).mp ht
      rw [List.getD_eq_getElem _ _ hs', List.getD_eq_getElem _ _ ht'] at hsub hsup
      have he : (i.2.1.map List.toFinset)[s]'(by simpa using hs') =
          (i.2.1.map List.toFinset)[t]'(by simpa using ht') := by
        simp only [List.getElem_map]
        ext k
        simp only [List.mem_toFinset]
        exact ⟨hsub k, hsup k⟩
      exact (hd.getElem_inj_iff).mp he

-- The conditions on the operation of job `j` in stage `s`, with start times read from `T`.
private def OpOk (i : MultipurposeFlowShopThreeJobsInstance) (T : List (List ℕ)) (j : Job i)
    (s : Stage i) : Prop :=
  entry T j s + processingTime i j s ≤ i.2.2.2 ∧
    (∀ t : Stage i, s.val + 1 = t.val → entry T j s + processingTime i j s ≤ entry T j t) ∧
    ∀ (k : Job i) (t : Stage i), (∃ q ∈ i.2.1.get s, q ∈ i.2.1.get t) →
      (j.val = k.val ∧ s.val = t.val) ∨
        Disjoint (Finset.Ico (entry T j s) (entry T j s + processingTime i j s))
          (Finset.Ico (entry T k t) (entry T k t + processingTime i k t))

private theorem timetable_iff {i : MultipurposeFlowShopThreeJobsInstance} {l : List ℕ}
    (hw : WellFormed i) (hc : Covers i.2.1.length l) (T : List (List ℕ)) :
    Timetable i l T ↔ ∀ j s, OpOk i T j s := by
  have hj (P : ℕ → Prop) : (∀ j ∈ List.range 3, P j) ↔ ∀ j : Job i, P j := by
    rw [← hw.1.2.1]
    exact ⟨fun h j => h j (List.mem_range.mpr j.isLt), fun h j hj => h ⟨j, List.mem_range.mp hj⟩⟩
  have hs (P : ℕ → Prop) : (∀ s ∈ l, P s) ↔ ∀ s : Stage i, P s := by
    refine ⟨fun h s => h s (hc.mem_of_lt s s.isLt), fun h s hs => ?_⟩
    exact h ⟨s, (hc.2 s hs).1⟩
  have hμ (s : Stage i) : i.2.1.getD s.val [] = i.2.1.get s := List.getD_eq_getElem _ _ _
  have hp (j : Job i) (s : Stage i) : entry i.2.2.1 j s = processingTime i j s := by
    rw [entry, List.getD_eq_getElem _ _ j.isLt]
    rfl
  simp only [Timetable, OpOk, hj, hs, hμ, hp]

private theorem sound {i : MultipurposeFlowShopThreeJobsInstance} {c : Certificate}
    (h : Accepts (i, c)) : WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i := by
  obtain ⟨T, n, l⟩ := c
  obtain ⟨hz, hm, hc, hd, ht⟩ := h
  obtain ⟨rfl, -, hw⟩ := (shape_iff_wellFormed i n l).mp ⟨hz, hm, hc, hd⟩
  have ok := (timetable_iff hw hc T).mp ht
  refine ⟨hw, fun j s => entry T j s, ⟨fun j s hs => ?_, fun j s k t hne hq => ?_⟩, fun j => ?_⟩
  · exact (ok j s).2.1 ⟨s.val + 1, hs⟩ rfl
  · obtain ⟨q, hq₁, hq₂⟩ := hq
    exact ((ok j s).2.2 k t ⟨q, hq₁, hq₂⟩).resolve_left fun he =>
      hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  · exact Finset.sup_le fun s _ => (ok j s).1

-- The table of a function of the jobs and stages.
private def tableOf {J S : ℕ} (f : Fin J → Fin S → ℕ) : List (List ℕ) :=
  (List.finRange J).map fun j => (List.finRange S).map (f j)

private theorem entry_tableOf {J S : ℕ} (f : Fin J → Fin S → ℕ) (j : Fin J) (s : Fin S) :
    f j s = entry (tableOf f) j s := by
  have hj : j.val < (tableOf f).length := by simp [tableOf]
  have hs : s.val < ((tableOf f)[j.val]'hj).length := by simp [tableOf]
  rw [entry, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hs]
  simp [tableOf]

private def certificateOf (i : MultipurposeFlowShopThreeJobsInstance)
    (σ : Job i → Stage i → ℕ) : Certificate :=
  (tableOf σ, i.2.1.length, List.range i.2.1.length)

private theorem complete {i : MultipurposeFlowShopThreeJobsInstance} (hw : WellFormed i)
    {σ : Job i → Stage i → ℕ} (hs : IsMPTFlowShopSchedule i.2.1 (processingTime i) σ)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    Accepts (i, certificateOf i σ) := by
  have hc : Covers i.2.1.length (List.range i.2.1.length) := by
    refine ⟨List.mem_range.mpr (List.length_pos_iff.mpr hw.1.1.1), fun s hs => ?_⟩
    exact ⟨List.mem_range.mp hs, fun h => List.mem_range.mpr h⟩
  obtain ⟨hz, hm, -, hd⟩ := (shape_iff_wellFormed _ _ _).mpr ⟨rfl, hc, hw⟩
  refine ⟨hz, hm, hc, hd, (timetable_iff hw hc _).mpr fun j s => ?_⟩
  simp only [OpOk, certificateOf, ← entry_tableOf]
  refine ⟨le_trans (Finset.le_sup (f := fun t => σ j t + processingTime i j t)
    (Finset.mem_univ s)) (hk j), fun t ht => ?_, fun k t hq => ?_⟩
  · have hlt : s.val + 1 < i.2.1.length := ht ▸ t.isLt
    have he : (⟨s.val + 1, hlt⟩ : Stage i) = t := Fin.ext ht
    exact he ▸ hs.1 j s hlt
  · by_cases he : (j, s) = (k, t)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨q, hq₁, hq₂⟩ := hq
      exact Or.inr (hs.2 j s k t he ⟨q, hq₁, hq₂⟩)

/-! ### The length of the certificate -/

-- A list of rows, each encoded in at most `b` bits, is encoded in at most `(2 b + 1)` bits per
-- row.
private theorem length_encode_rows_le (rows : List (List ℕ)) (b : ℕ)
    (h : ∀ row ∈ rows, (bitEncode row).length ≤ b) :
    (bitEncode rows).length ≤ rows.length * (2 * b + 1) := by
  induction rows with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * b + 1)
    simp
  | cons row rows ih =>
    have h₁ := h row List.mem_cons_self
    have h₂ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    change (delimit (bitEncode row) ++ bitEncode rows).length ≤ (rows.length + 1) * (2 * b + 1)
    rw [List.length_append, length_delimit]
    nlinarith

private theorem certificate_length_le {i : MultipurposeFlowShopThreeJobsInstance}
    {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 60 * (x.length + 1) ^ 2 := by
  set y := x.length + 1 with hy
  have hr : i.2.1.length ≤ y := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  obtain ⟨m, μ, P, K⟩ := i
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
  obtain ⟨c, d, rfl, -, hd⟩ := decoded_pair_parts hb
  obtain ⟨e, f, rfl, -, hf⟩ := decoded_pair_parts hd
  have hK : K.size ≤ y := by
    refine le_trans ?_ (show f.length + 1 ≤ y by simp [hy]; omega)
    rw [← Option.some.inj hf, ← BinaryNatEncoding.length_encodeNat]
    exact Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode f ▸
      Cslib.Complexity.FramedCNF.length_normalizeNat_le f
  have hrow : ∀ row ∈ tableOf σ, (bitEncode row).length ≤ y * (2 * y + 1) := by
    intro row hrow
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hrow
    refine (list_nat_encode_length_le _ y fun v hv => ?_).trans ?_
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hv
      have hb : σ j s + processingTime (m, μ, P, K) j s ≤ K :=
        le_trans (Finset.le_sup (f := fun t => σ j t + processingTime (m, μ, P, K) j t)
          (Finset.mem_univ s)) (hk j)
      exact (Nat.size_le_size ((Nat.le_add_right _ _).trans hb)).trans hK
    · rw [List.length_map, List.length_finRange]
      exact Nat.mul_le_mul_right _ hr
  have ht := length_encode_rows_le _ _ hrow
  have hrange := bounded_nat_list_encode_length_le (List.range μ.length) y
    (by simpa using hr) fun v hv => (List.mem_range.mp hv).trans_le hr
  have hn : (bitEncode μ.length).length ≤ y := by
    rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hr
  have h3 : (tableOf σ).length = 3 := by simpa [tableOf] using hw.1.2.1
  rw [h3] at ht
  change (delimit (bitEncode (tableOf σ)) ++ (delimit (bitEncode μ.length) ++
    bitEncode (List.range μ.length))).length ≤ 60 * y ^ 2
  simp only [List.length_append, length_delimit]
  have hy1 : 1 ≤ y := Nat.succ_pos _
  nlinarith

/-! ### The verifier -/

-- Accept when the input and the certificate decode and the check passes on their pair.
private def verify (g : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome && g (delimit q.1 ++ q.2)

private theorem isPolyTime_verify {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (verify g) := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hT := polyDecodable_list hl
  have hInput : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod hT (polyDecodable_prod hT hn)))
    (polyDecodable_prod hT (polyDecodable_prod hn hl))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hp := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (IsPolyTime.combine Bool.and (hInput _ hp) (hp.comp hg)) fun q => ?_
  obtain ⟨u, w⟩ := q
  simp only [verify, show bitEncode (u, w) = delimit (bitEncode u) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]

/-- **MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopThreeJobs_mem_NP :
    multiprocessorTaskFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 2, verify testAccepts.run,
    isPolyTime_verify testAccepts.poly, fun x => ?_⟩
  cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x with
  | none => simp [multiprocessorTaskFlowShopThreeJobsDec, hx, verify, decode_pair_isSome]
  | some i =>
    simp only [multiprocessorTaskFlowShopThreeJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hk⟩
      have hd : bitDecode (α := Input) (delimit x ++ bitEncode (certificateOf i σ)) =
          some (i, certificateOf i σ) := decode_packed hx (bitDecode_bitEncode _)
      refine ⟨bitEncode (certificateOf i σ), by simpa using certificate_length_le hx hw hk, ?_⟩
      simp only [verify, hd, Option.isSome_some, Bool.true_and]
      exact (testAccepts.spec hd).mpr (complete hw hs hk)
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, decode_pair_isSome, hc] at hv
      | some c =>
        have hd : bitDecode (α := Input) (delimit x ++ w) = some (i, c) := decode_packed hx hc
        simp only [verify, hd, Option.isSome_some, Bool.true_and] at hv
        exact sound ((testAccepts.spec hd).mp hv)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
