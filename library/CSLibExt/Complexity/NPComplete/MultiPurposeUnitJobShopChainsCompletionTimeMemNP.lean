/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTimeDefs
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import MathlibExt.Combinatorics.GaleRyser

/-!
# Two-machine unit-time multi-purpose job shops with chains belong to NP

Each certificate row gives the completion time of a job, the cumulative completion time through
that job, and the machine and start time of each operation. Strict growth of completion times
along the arcs certifies acyclicity. All loops run over lists, including a supplied list of
indices: checking that it contains the relevant lengths and is closed under predecessors
prevents skipped checks. Neither the verifier nor the certificate enumerates the time horizon.

The verifier uses the raw frame loops of `PolynomialEncoding.FrameLoop`. As in
`ResourceConstrainedSchedulingMemNP`, we check addition on binary payloads with the SUBSET-SUM
verifier. We compose the raw machines and their specifications together, so even noncanonical
payloads are interpreted by the decision problem's decoder.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation IsMPMJobShopSchedule opLength eligible)

/-! ### Compiling checks on decoded data to polynomial-time frame operations -/

section Frames

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A raw polynomial-time map that reads `f` from any successful decode. -/
private def Reads (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → bitDecode (F x) = some (f a)

/-- A raw polynomial-time test that agrees with `P` on all decodable inputs. -/
private def Tests (P : α → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → (F x = true ↔ P a)

private theorem readInput : Reads (fun a : α => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun _ _ h => h⟩

private theorem readConst (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).1 := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun x a hx => (decode_pair_fields (he x a hx)).1⟩

private theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads fun a => (f a).2 := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun x a hx => (decode_pair_fields (he x a hx)).2⟩

variable {f g k : α → ℕ} {l : α → List β} {P Q : α → Prop}

private theorem Reads.getD (hl : Reads l) (hf : Reads f) (d : β) :
    Reads fun a => (l a).getD (f a) d := by
  obtain ⟨L, hL, hle⟩ := hl
  obtain ⟨F, hF, hfe⟩ := hf
  refine ⟨_, polyIte (polyFrameLt hF hL) (polyFrameAt hF hL) (polyConst (bitEncode d)), ?_⟩
  intro x a hx
  have h := hle x a hx
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  simp only [frameLt_decode h, decide_eq_true_eq, ← e]
  split
  · rename_i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact frameAt_decode h hi
  · rename_i hi
    rw [List.getD_eq_default _ _ (not_lt.mp hi)]
    exact bitDecode_bitEncode d

private theorem Reads.ltLength (hf : Reads f) (hl : Reads l) :
    Tests fun a => f a < (l a).length := by
  obtain ⟨F, hF, hfe⟩ := hf
  obtain ⟨L, hL, hle⟩ := hl
  refine ⟨_, polyFrameLt hF hL, fun x a hx => ?_⟩
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  rw [frameLt_decode (hle x a hx), decide_eq_true_eq, e]

private theorem Reads.lengthEq (hl : Reads l) (hf : Reads f) :
    Tests fun a => (l a).length = f a := by
  obtain ⟨F, hF, hfe⟩ := hf
  obtain ⟨L, hL, hle⟩ := hl
  refine ⟨_, polyFrameCountEq hF hL, fun x a hx => ?_⟩
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  rw [frameCountEq_decode (hle x a hx), decide_eq_true_eq, e]

private theorem Reads.eq (hf : Reads f) (hg : Reads g) : Tests fun a => f a = g a := by
  obtain ⟨F, hF, hfe⟩ := hf
  obtain ⟨G, hG, hge⟩ := hg
  refine ⟨_, polyNatEq hF hG, fun x a hx => ?_⟩
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  have d : decodeNat (G x) = g a := Option.some.inj (hge x a hx)
  rw [decide_eq_true_eq, e, d]

private theorem Reads.lt (hf : Reads f) (hg : Reads g) : Tests fun a => f a < g a := by
  obtain ⟨F, hF, hfe⟩ := hf
  obtain ⟨G, hG, hge⟩ := hg
  refine ⟨_, polyNatLt hF hG, fun x a hx => ?_⟩
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  have d : decodeNat (G x) = g a := Option.some.inj (hge x a hx)
  rw [decide_eq_true_eq, e, d]

private theorem Reads.addEq (hf : Reads f) (hg : Reads g) (hk : Reads k) :
    Tests fun a => f a + g a = k a := by
  obtain ⟨F, hF, hfe⟩ := hf
  obtain ⟨G, hG, hge⟩ := hg
  obtain ⟨K, hK, hke⟩ := hk
  refine ⟨_, ResourceConstrainedScheduling.polyAddEq hF hG hK, fun x a hx => ?_⟩
  have e : decodeNat (F x) = f a := Option.some.inj (hfe x a hx)
  have d : decodeNat (G x) = g a := Option.some.inj (hge x a hx)
  have c : decodeNat (K x) = k a := Option.some.inj (hke x a hx)
  rw [decide_eq_true_eq, e, d, c]

private theorem Tests.and (hp : Tests P) (hq : Tests Q) : Tests fun a => P a ∧ Q a := by
  obtain ⟨F, hF, hfe⟩ := hp
  obtain ⟨G, hG, hge⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hF hG, fun x a hx => by
    rw [Bool.and_eq_true, hfe x a hx, hge x a hx]⟩

private theorem Tests.not (hp : Tests P) : Tests fun a => ¬P a := by
  obtain ⟨F, hF, hfe⟩ := hp
  exact ⟨_, polyNotB hF, fun x a hx => by simp [← hfe x a hx]⟩

private theorem Tests.imp (hp : Tests P) (hq : Tests Q) : Tests fun a => P a → Q a := by
  simpa only [not_and, not_not] using (hp.and hq.not).not

private theorem Reads.le (hf : Reads f) (hg : Reads g) : Tests fun a => f a ≤ g a := by
  simpa only [not_lt] using (hg.lt hf).not

private theorem Tests.all {p : α → β → Prop} (hl : Reads l)
    (hp : Tests fun a : α × β => p a.1 a.2) : Tests fun a => ∀ b ∈ l a, p a b := by
  classical
  obtain ⟨L, hL, hle⟩ := hl
  obtain ⟨F, hF, hfe⟩ := hp
  refine ⟨_, polyAllF (P := fun c b => F (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hF) Cslib.Complexity.isPolyTime_id hL, ?_⟩
  intro x a hx
  rw [allF_decode (Q := fun b => decide (p a b)) (hle x a hx) ?_, List.all_eq_true]
  · simp
  intro b y hy
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact hfe _ (a, y) (by simp only [bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
    id_eq, hx, hy, Option.map_some])

private theorem Tests.some {p : α → β → Prop} (hl : Reads l)
    (hp : Tests fun a : α × β => p a.1 a.2) : Tests fun a => ∃ b ∈ l a, p a b := by
  classical
  simpa only [not_forall, exists_prop, not_not] using
    (Tests.all (p := fun a b => ¬p a b) hl hp.not).not

private theorem Reads.mem {r : α → List ℕ} (hf : Reads f) (hr : Reads r) :
    Tests fun a => f a ∈ r a := by
  have h : Reads (fun a : α × ℕ => f a.1) := by
    obtain ⟨F, hF, hfe⟩ := hf
    exact ⟨_, polyFirstFrame.comp hF, fun _ _ hx => hfe _ _ (decode_pair_fields hx).1⟩
  simpa using Tests.some (p := fun a b => f a = b) hr (h.eq readInput.snd)

private theorem Reads.pairEq {u v : α → ℕ × ℕ} (hu : Reads u) (hv : Reads v) :
    Tests fun a => u a = v a := by
  simpa only [Prod.ext_iff] using (hu.fst.eq hv.fst).and (hu.snd.eq hv.snd)

private theorem Reads.nonempty (hl : Reads l) : Tests fun a => l a ≠ [] := by
  simpa only [List.length_pos_iff] using (readConst 0).ltLength hl

end Frames

/-! ### The certificate and its checks -/

private abbrev Instance := MultiPurposeUnitJobShopChainsCompletionTimeInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Rows := List (ℕ × ℕ × List (ℕ × ℕ))
private abbrev Certificate := List ℕ × Rows

-- Total lookups also specify how to interpret a short certificate. A missing operation gets
-- machine zero, which fails the eligibility test in any well-formed instance.
private def job (i : Instance) (j : ℕ) : Job := i.1.2.1.getD j []
private def row (w : Certificate) (j : ℕ) := w.2.getD j (0, 0, [])
private def slot (w : Certificate) (j k : ℕ) := (row w j).2.2.getD k (0, 0)

/-- Structural checks other than acyclicity, together with the precedence checks. -/
private def Valid (i : Instance) (w : Certificate) : Prop :=
  MPMWellFormed 2 i.1 ∧ (∀ l ∈ i.1.2.1, ∀ o ∈ l, o.1 = 1) ∧
    (∀ a ∈ i.2, a.1 < i.1.2.1.length ∧ a.2 < i.1.2.1.length) ∧
    (∀ a ∈ i.2, ∀ b ∈ i.2, a.1 = b.1 → a = b) ∧
    (∀ a ∈ i.2, ∀ b ∈ i.2, a.2 = b.2 → a = b) ∧
    ∀ a ∈ i.2, (row w a.1).1 < (row w a.2).1 ∧ (row w a.1).1 ≤ (slot w a.2 0).2

/-- The index list is closed downwards and contains the lengths of the outer and inner lists. -/
private def Covers (i : Instance) (r : List ℕ) : Prop :=
  (∀ n ∈ r, n ≠ 0 → ∃ k ∈ r, k + 1 = n) ∧ (∃ n ∈ r, i.1.2.1.length = n) ∧
    ∀ l ∈ i.1.2.1, ∃ n ∈ r, l.length = n

/-- Local checks for a job: running total, machine eligibility, order and completion time. -/
private def Local (i : Instance) (w : Certificate) (j : ℕ) : Prop :=
  (row w j).2.1 ≤ i.1.2.2 ∧ (j = 0 → (row w j).1 = (row w j).2.1) ∧
    ∀ k ∈ w.1, k < (job i j).length →
      (slot w j k).1 ∈ ((job i j).getD k (0, [])).2 ∧
      ∀ l ∈ w.1, k + 1 = l →
        (l < (job i j).length → (slot w j k).2 < (slot w j l).2) ∧
        ((job i j).length = l → (slot w j k).2 + 1 = (row w j).1)

/-- The cumulative totals link at successive jobs, and a machine at a given start time
identifies a unique operation. The two job indices need not differ. -/
private def Compatible (i : Instance) (w : Certificate) (j j' : ℕ) : Prop :=
  (j + 1 = j' → (row w j).2.1 + (row w j').1 = (row w j').2.1) ∧
    ∀ k ∈ w.1, k < (job i j).length → ∀ k' ∈ w.1, k' < (job i j').length →
      slot w j k = slot w j' k' → j = j' ∧ k = k'

private def Check (i : Instance) (w : Certificate) : Prop :=
  Valid i w ∧ Covers i w.1 ∧
    ∀ j ∈ w.1, j < i.1.2.1.length → Local i w j ∧
      ∀ j' ∈ w.1, j' < i.1.2.1.length → Compatible i w j j'

section Polynomial

variable {α : Type} [BitstringEncoding α] {i : α → Instance} {w : α → Certificate}
  {j k : α → ℕ}

private theorem readJob (hi : Reads i) (hj : Reads j) : Reads fun a => job (i a) (j a) :=
  hi.fst.snd.fst.getD hj []

private theorem readRow (hw : Reads w) (hj : Reads j) : Reads fun a => row (w a) (j a) :=
  hw.snd.getD hj (0, 0, [])

private theorem readSlot (hw : Reads w) (hj : Reads j) (hk : Reads k) :
    Reads fun a => slot (w a) (j a) (k a) := (readRow hw hj).snd.snd.getD hk (0, 0)

private theorem testValid : Tests fun a : Instance × Certificate => Valid a.1 a.2 := by
  unfold Valid MPMWellFormed
  have h : Reads (fun a : Instance × Certificate => a) := readInput
  have hJ := h.fst.fst.snd.fst
  have hA := h.fst.snd
  refine .and (.and (h.fst.fst.fst.eq (readConst 2)) (.and (.all hJ ?_)
    (.and (.all hJ ?_) (.all hJ ?_)))) (.and (.all hJ ?_) (.and (.all hA ?_)
    (.and (.all hA ?_) (.and (.all hA ?_) (.all hA ?_)))))
  · exact readInput.snd.nonempty
  · exact .all readInput.snd readInput.snd.snd.nonempty
  · refine .all readInput.snd (.all readInput.snd.snd ?_)
    exact .and ((readConst 1).le readInput.snd) (readInput.snd.le readInput.fst.fst.fst.fst.fst.fst)
  · exact .all readInput.snd (readInput.snd.fst.eq (readConst 1))
  · exact .and (readInput.snd.fst.ltLength readInput.fst.fst.fst.snd.fst)
      (readInput.snd.snd.ltLength readInput.fst.fst.fst.snd.fst)
  · exact .all readInput.fst.fst.snd (.imp (readInput.fst.snd.fst.eq readInput.snd.fst)
      (readInput.fst.snd.pairEq readInput.snd))
  · exact .all readInput.fst.fst.snd (.imp (readInput.fst.snd.snd.eq readInput.snd.snd)
      (readInput.fst.snd.pairEq readInput.snd))
  · have t : Reads (fun a : (Instance × Certificate) × ℕ × ℕ => a) := readInput
    have c := (readRow t.fst.snd t.snd.fst).fst
    exact .and (c.lt (readRow t.fst.snd t.snd.snd).fst)
      (c.le (readSlot t.fst.snd t.snd.snd (readConst 0)).snd)

private theorem testCovers : Tests fun a : Instance × Certificate => Covers a.1 a.2.1 := by
  have h : Reads (fun a : Instance × Certificate => a) := readInput
  refine .and (.all h.snd.fst ?_) (.and (.some h.snd.fst ?_) (.all h.fst.fst.snd.fst ?_))
  · exact .imp (readInput.snd.eq (readConst 0)).not (.some readInput.fst.snd.fst
      (readInput.snd.addEq (readConst 1) readInput.fst.snd))
  · exact readInput.fst.fst.fst.snd.fst.lengthEq readInput.snd
  · exact .some readInput.fst.snd.fst (readInput.fst.snd.lengthEq readInput.snd)

private theorem testLocal : Tests fun a : (Instance × Certificate) × ℕ =>
    Local a.1.1 a.1.2 a.2 := by
  have h : Reads (fun a : (Instance × Certificate) × ℕ => a) := readInput
  have r := readRow h.fst.snd h.snd
  refine .and (r.snd.fst.le h.fst.fst.fst.snd.snd) (.and
    (.imp (h.snd.eq (readConst 0)) (r.fst.eq r.snd.fst)) (.all h.fst.snd.fst ?_))
  have t : Reads (fun a : ((Instance × Certificate) × ℕ) × ℕ => a) := readInput
  have l := readJob t.fst.fst.fst t.fst.snd
  have s := readSlot t.fst.fst.snd t.fst.snd t.snd
  refine .imp (t.snd.ltLength l) (.and (s.fst.mem (l.getD t.snd (0, [])).snd)
    (.all t.fst.fst.snd.fst ?_))
  have u : Reads (fun a : (((Instance × Certificate) × ℕ) × ℕ) × ℕ => a) := readInput
  have w := u.fst.fst.fst.snd
  have j := u.fst.fst.snd
  have m := readJob u.fst.fst.fst.fst j
  have start := (readSlot w j u.fst.snd).snd
  exact .imp (u.fst.snd.addEq (readConst 1) u.snd) (.and
    (.imp (u.snd.ltLength m) (start.lt (readSlot w j u.snd).snd))
    (.imp (m.lengthEq u.snd) (start.addEq (readConst 1) (readRow w j).fst)))

private theorem testCompatible : Tests fun a : ((Instance × Certificate) × ℕ) × ℕ =>
    Compatible a.1.1.1 a.1.1.2 a.1.2 a.2 := by
  have h : Reads (fun a : ((Instance × Certificate) × ℕ) × ℕ => a) := readInput
  have r := readRow h.fst.fst.snd h.fst.snd
  have r' := readRow h.fst.fst.snd h.snd
  refine .and (.imp (h.fst.snd.addEq (readConst 1) h.snd) (r.snd.fst.addEq r'.fst r'.snd.fst))
    (.all h.fst.fst.snd.fst ?_)
  have t : Reads (fun a : (((Instance × Certificate) × ℕ) × ℕ) × ℕ => a) := readInput
  refine .imp (t.snd.ltLength (readJob t.fst.fst.fst.fst t.fst.fst.snd))
    (.all t.fst.fst.fst.snd.fst ?_)
  have u : Reads (fun a : ((((Instance × Certificate) × ℕ) × ℕ) × ℕ) × ℕ => a) := readInput
  have w := u.fst.fst.fst.fst.snd
  have j := u.fst.fst.fst.snd
  have j' := u.fst.fst.snd
  exact .imp (u.snd.ltLength (readJob u.fst.fst.fst.fst.fst j'))
    (.imp ((readSlot w j u.fst.snd).pairEq (readSlot w j' u.snd))
      (.and (j.eq j') (u.fst.snd.eq u.snd)))

private theorem testCheck : Tests fun a : Instance × Certificate => Check a.1 a.2 := by
  refine .and testValid (.and testCovers (.all readInput.snd.fst ?_))
  exact .imp (readInput.snd.ltLength readInput.fst.fst.fst.snd.fst)
    (.and testLocal (.all readInput.fst.snd.fst
      (.imp (readInput.snd.ltLength readInput.fst.fst.fst.fst.snd.fst) testCompatible)))

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some w => decide (Check i w)
  | _, _ => false

/-- `verify` runs in polynomial time. The unframing step follows
`ResourceConstrainedSchedulingMemNP.polyVerify`; here the two decodability checks guard a
single compiled predicate on the pair of payloads. -/
private theorem polyVerify : IsPolyTime verify := by
  classical
  obtain ⟨F, hF, he⟩ := testCheck
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hJ := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn (polyDecodable_list hn)))
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod hn (polyDecodable_prod hJ hn)) (polyDecodable_list hp)
  have hw : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_list hp))))
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hX) (hw _ hW))
    ((polyPack hX hW).comp hF)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases hx : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    cases hw' : bitDecode (α := Certificate) w with
    | none => simp
    | some c =>
      simp only [Option.isSome_some, Bool.true_and]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact he _ (i, c) (by
        rw [bitDecode_prod_eq, undelimit_delimit]
        simp only [Option.bind_some, hx, hw', Option.map_some])

end Polynomial

/-! ### Recovering a schedule from any accepting certificate -/

variable {i : Instance} {w : Certificate}

private theorem job_get (i : Instance) (j : Fin i.1.2.1.length) :
    job i j = i.1.2.1.get j := List.getD_eq_getElem _ _ j.isLt

private theorem unitLength (hw : WellFormed i) (t : Operation i.1) : opLength i.1 t = 1 :=
  hw.2.1 _ (List.get_mem _ t.1) _ (List.get_mem _ t.2)

private theorem Covers.down {r : List ℕ} (h : Covers i r) {m n : ℕ}
    (hn : ∃ k ∈ r, n = k) (hm : m ≤ n) : m ∈ r := by
  obtain ⟨_, hk, rfl⟩ := hn
  refine Nat.decreasingInduction' ?_ hm hk
  intro k _ _ hs
  obtain ⟨l, hl, he⟩ := h.1 _ hs (Nat.succ_ne_zero _)
  exact Nat.succ.inj he ▸ hl

private theorem validWellFormed (h : Valid i w) : WellFormed i := by
  obtain ⟨hm, hu, hb, ht, hh, ha⟩ := h
  refine ⟨hm, hu, hb, ht, hh, fun j hj => ?_⟩
  have hlt := Relation.TransGen.lift (p := fun m n : ℕ => m < n)
    (fun k : Fin i.1.2.1.length => (row w k).1) (r := Arc i)
    (fun _ _ e => (ha _ e).1) j j hj
  rw [Relation.transGen_eq_self] at hlt
  exact lt_irrefl _ hlt

private theorem total_le (h : Check i w) :
    ∑ j : Fin i.1.2.1.length, (row w j).1 ≤ i.1.2.2 := by
  have hm := fun j (hj : j < i.1.2.1.length) => h.2.1.down h.2.1.2.1 hj.le
  have hs : ∀ j, j < i.1.2.1.length →
      ∑ k ∈ Finset.range (j + 1), (row w k).1 = (row w j).2.1 := by
    intro j hj
    rw [Finset.sum_range_succ]
    induction j with
    | zero => simpa using (h.2.2 0 (hm 0 hj) hj).1.2.1 rfl
    | succ j ih =>
      have hj' : j < i.1.2.1.length := by omega
      rw [Finset.sum_range_succ, ih hj']
      exact ((h.2.2 j (hm j hj') hj').2 _ (hm _ hj) hj).1 rfl
  rw [Fin.sum_univ_eq_sum_range (fun k => (row w k).1)]
  cases he : i.1.2.1.length with
  | zero => simp
  | succ j =>
    have hj : j < i.1.2.1.length := by omega
    rw [hs j hj]
    exact (h.2.2 j (hm j hj) hj).1.1

private theorem check_sound (h : Check i w) :
    WellFormed i ∧ MultiPurposeUnitJobShopChainsCompletionTimeFeasible i := by
  have hw := validWellFormed h.1
  have hj := fun j : Fin i.1.2.1.length => h.2.1.down h.2.1.2.1 j.isLt.le
  have hk := fun (j : Fin i.1.2.1.length) {k : ℕ} (hk : k ≤ (i.1.2.1.get j).length) =>
    h.2.1.down (h.2.1.2.2 _ (List.get_mem _ j)) hk
  have hop := fun (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) => by
    have hl := (h.2.2 _ (hj j) j.isLt).1.2.2
    rw [job_get i j] at hl
    exact hl k (hk j k.isLt.le) k.isLt
  refine ⟨hw, fun t => (slot w t.1 t.2).1, fun t => (slot w t.1 t.2).2,
    ⟨?_, ?_, ?_⟩, ?_, fun j => (row w j).1, ?_, total_le h⟩
  · rintro ⟨j, k⟩
    have he := (hop j k).1
    rw [List.getD_eq_getElem _ _ k.isLt] at he
    exact he
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne ha _ _
    rw [unitLength hw, unitLength hw]
    have hc := ((h.2.2 _ (hj j) j.isLt).2 _ (hj j') j'.isLt).2
    rw [job_get i j, job_get i j'] at hc
    have hs : (slot w j k).2 ≠ (slot w j' k').2 := by
      intro he
      obtain ⟨ej, ek⟩ := hc _ (hk j k.isLt.le) k.isLt _ (hk j' k'.isLt.le) k'.isLt
        (Prod.ext ha he)
      obtain rfl := Fin.ext ej
      obtain rfl := Fin.ext ek
      exact hne rfl
    exact lt_or_gt_of_ne hs
  · intro j k k' he
    rw [unitLength hw]
    exact ((hop j k).2 _ (hk j k'.isLt.le) he.symm).1 k'.isLt
  · intro j j' ha k k' he he'
    rw [unitLength hw]
    have hc := ((hop j k).2 _ (hk j (le_refl _)) he).2 rfl
    change (slot w j k).2 + 1 ≤ (slot w j' k').2
    rw [hc, he']
    exact (h.1.2.2.2.2.2 _ ha).2
  · intro j k he
    rw [unitLength hw]
    exact ((hop j k).2 _ (hk j (le_refl _)) he).2 rfl |>.symm

/-! ### Tabulating a feasible schedule -/

open MathlibExt.Combinatorics.GaleRyserWanted (prefixSum)

private theorem prefix_le {n B : ℕ} {C : Fin n → ℕ} (hs : ∑ j, C j ≤ B) (j : Fin n) :
    prefixSum C (j.val + 1) ≤ B := by
  rw [Finset.sum_fin_eq_sum_range] at hs
  exact (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)).trans hs

section Table

variable (i : Instance) (a σ : Operation i.1 → ℕ) (C : Fin i.1.2.1.length → ℕ) (n : ℕ)

private def table : Rows :=
  List.ofFn fun j => (C j, prefixSum C (j.val + 1),
    List.ofFn fun k => (a ⟨j, k⟩, σ ⟨j, k⟩))

private def cert : Certificate := (List.range (n + 1), table i a σ C)

private theorem row_cert (j : Fin i.1.2.1.length) :
    row (cert i a σ C n) j = (C j, prefixSum C (j.val + 1),
      List.ofFn fun k => (a ⟨j, k⟩, σ ⟨j, k⟩)) := by
  simp only [row, cert, table]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem slot_cert (j : Fin i.1.2.1.length) (k : Fin (i.1.2.1.get j).length) :
    slot (cert i a σ C n) j k = (a ⟨j, k⟩, σ ⟨j, k⟩) := by
  unfold slot
  rw [row_cert, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

end Table

variable {a σ : Operation i.1 → ℕ} {C : Fin i.1.2.1.length → ℕ}

private theorem start_lt_completion (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (hc : ∀ j (k : Fin (i.1.2.1.get j).length), k.1 + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + opLength i.1 ⟨j, k⟩) (t : Operation i.1) : σ t < C t.1 := by
  obtain ⟨j, k⟩ := t
  refine Nat.decreasingInduction' (motive := fun m => ∀ u : Fin (i.1.2.1.get j).length,
    u.val + 1 = m → σ ⟨j, u⟩ < C j) ?_ (Nat.succ_le_of_lt k.isLt) ?_ k rfl
  · intro m hm _ ih u hu
    have he := hs.2.2 j u ⟨m, hm⟩ hu.symm
    rw [unitLength hw] at he
    exact lt_trans he (ih ⟨m, hm⟩ rfl)
  · intro u hu
    rw [hc j u hu, unitLength hw]
    exact Nat.lt_succ_self _

private theorem cert_local (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (hc : ∀ j (k : Fin (i.1.2.1.get j).length), k.1 + 1 = (i.1.2.1.get j).length →
      C j = σ ⟨j, k⟩ + opLength i.1 ⟨j, k⟩)
    (hK : ∑ j, C j ≤ i.1.2.2) (n : ℕ) (j : Fin i.1.2.1.length) :
    Local i (cert i a σ C n) j := by
  unfold Local
  rw [row_cert, job_get]
  refine ⟨prefix_le hK j, ?_, ?_⟩
  · intro hj
    change C j = prefixSum C (j.val + 1)
    rw [prefixSum, Finset.sum_range_succ, dite_eq_left j.isLt]
    simp only [hj, Finset.sum_range_zero, zero_add]
    exact congrArg C (Fin.ext hj)
  intro k _ hk
  rw [slot_cert i a σ C n j ⟨k, hk⟩, List.getD_eq_getElem _ _ hk]
  refine ⟨hs.1 ⟨j, ⟨k, hk⟩⟩, ?_⟩
  intro l _ hl
  constructor
  · intro hl'
    rw [slot_cert i a σ C n j ⟨l, hl'⟩]
    have he := hs.2.2 j ⟨k, hk⟩ ⟨l, hl'⟩ hl.symm
    rw [unitLength hw] at he
    exact he
  · intro he
    have eq := hc j ⟨k, hk⟩ (hl.trans he.symm)
    rw [unitLength hw] at eq
    exact eq.symm

private theorem cert_compatible (hw : WellFormed i) (hs : IsMPMJobShopSchedule i.1 a σ)
    (C : Fin i.1.2.1.length → ℕ) (n : ℕ) (j j' : Fin i.1.2.1.length) :
    Compatible i (cert i a σ C n) j j' := by
  unfold Compatible
  rw [row_cert, row_cert, job_get i j, job_get i j']
  constructor
  · intro he
    change prefixSum C (j.val + 1) + C j' = prefixSum C (j'.val + 1)
    rw [he, prefixSum, prefixSum, Finset.sum_range_succ, dite_eq_left j'.isLt]
  intro k _ hk k' _ hk' he
  rw [slot_cert i a σ C n j ⟨k, hk⟩, slot_cert i a σ C n j' ⟨k', hk'⟩] at he
  obtain ⟨ha, ht⟩ := Prod.mk.inj he
  have eq : (⟨j, ⟨k, hk⟩⟩ : Operation i.1) = ⟨j', ⟨k', hk'⟩⟩ := by
    by_contra hne
    have hno := hs.2.1 _ _ hne ha (by rw [unitLength hw]; decide) (by rw [unitLength hw]; decide)
    rw [unitLength hw, unitLength hw, ht] at hno
    omega
  exact ⟨congrArg (fun t : Operation i.1 => t.1.val) eq,
    congrArg (fun t : Operation i.1 => t.2.val) eq⟩

/-! ### Bounding and supplying the certificate -/

private theorem input_bounds {x : Bits} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ (∀ l ∈ i.1.2.1, l.length ≤ x.length) ∧
      i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨⟨m, jobs, B⟩, arcs⟩ := i
  obtain ⟨p, q, rfl, hp, -⟩ := decoded_pair_parts hx
  obtain ⟨u, v, rfl, -, hv⟩ := decoded_pair_parts hp
  obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hv
  have hsum := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hs
  have hn := decoded_list_length_le hs
  have hB := ResourceConstrainedScheduling.size_decodeNat_le t
  have he : decodeNat t = B := Option.some.inj ht
  rw [he] at hB
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, fun l hl => ?_, by omega⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hl)
  omega

private theorem cert_length {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (ha : ∀ t, a t ∈ eligible i.1 t) (ht : ∀ t, σ t < C t.1) (hK : ∑ j, C j ≤ i.1.2.2) :
    (bitEncode (cert i a σ C x.length)).length ≤ 48 * (x.length + 2) ^ 3 := by
  obtain ⟨hn, hL, hB⟩ := input_bounds hx
  have hr := bounded_nat_list_encode_length_le (List.range (x.length + 1)) (x.length + 1)
    (by simp) (fun _ h => List.mem_range.mp h)
  have hC (j : Fin i.1.2.1.length) : C j ≤ i.1.2.2 :=
    (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
  have hsize {b : ℕ} (hb : b ≤ i.1.2.2) : b.size ≤ x.length + 2 :=
    (Nat.size_le_size hb).trans (hB.trans (Nat.le_succ _))
  have hrows := ResourceConstrainedScheduling.length_encode_entries_le (table i a σ C)
    (x.length + 2) x.length (by
      intro e he
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      refine ⟨hsize (hC j), hsize (prefix_le hK j), ?_, ?_⟩
      · rw [List.length_ofFn]
        exact hL _ (List.get_mem _ j)
      intro q hq
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
      have hm := (hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k) _ (ha ⟨j, k⟩)).2
      rw [hw.1.1] at hm
      exact ⟨(Nat.size_le_size hm).trans (by change 2 ≤ x.length + 2; omega),
        hsize ((ht ⟨j, k⟩).le.trans (hC j))⟩)
  have hl : (table i a σ C).length ≤ x.length := by simpa [table] using hn
  have hb := hrows.trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode (List.range (x.length + 1))) ++ (bitEncode (table i a σ C))).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith

private theorem check_complete {x : Bits} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : MultiPurposeUnitJobShopChainsCompletionTimeFeasible i) :
    ∃ w : Certificate, (bitEncode w).length ≤ 48 * (x.length + 2) ^ 3 ∧ Check i w := by
  obtain ⟨a, σ, hs, harc, C, hc, hK⟩ := hf
  have ht := start_lt_completion hw hs hc
  refine ⟨cert i a σ C x.length, cert_length hx hw hs.1 ht hK, ?_, ?_, ?_⟩
  · refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, fun e he => ?_⟩
    obtain ⟨hj, hj'⟩ := hw.2.2.1 e he
    let j : Fin i.1.2.1.length := ⟨e.1, hj⟩
    let j' : Fin i.1.2.1.length := ⟨e.2, hj'⟩
    have hpos (b : Fin i.1.2.1.length) : 0 < (i.1.2.1.get b).length :=
      List.length_pos_iff.mpr (hw.1.2.1 _ (List.get_mem _ b))
    let k : Fin (i.1.2.1.get j).length := ⟨(i.1.2.1.get j).length - 1, by have := hpos j; omega⟩
    let k' : Fin (i.1.2.1.get j').length := ⟨0, hpos j'⟩
    have hk : k.val + 1 = (i.1.2.1.get j).length := Nat.sub_add_cancel (hpos j)
    have h := harc j j' he k k' hk rfl
    rw [← hc j k hk] at h
    rw [row_cert i a σ C _ j, row_cert i a σ C _ j', slot_cert i a σ C _ j' k']
    exact ⟨lt_of_le_of_lt h (ht ⟨j', k'⟩), h⟩
  · obtain ⟨hn, hL, -⟩ := input_bounds hx
    refine ⟨fun n hn' hne => ?_, ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩,
      fun l hl => ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (hL l hl)), rfl⟩⟩
    exact ⟨n - 1, List.mem_range.mpr ((Nat.sub_le n 1).trans_lt (List.mem_range.mp hn')),
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)⟩
  · intro j _ hj
    exact ⟨cert_local hw hs hc hK _ ⟨j, hj⟩, fun j' _ hj' =>
      cert_compatible hw hs C _ ⟨j, hj⟩ ⟨j', hj'⟩⟩

/-- **MULTIPURPOSE-MACHINE JOB SHOP `JMPM2|chains;p_ij=1|ΣC_i` belongs to NP.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem multiPurposeUnitJobShopChainsCompletionTime_mem_NP :
    multiPurposeUnitJobShopChainsCompletionTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 48 * (Polynomial.X + Polynomial.C 2) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multiPurposeUnitJobShopChainsCompletionTimeDec, hx, verify]
  | some i =>
    simp only [multiPurposeUnitJobShopChainsCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hb, h⟩ := check_complete hx hw hf
      exact ⟨bitEncode w, by simpa using hb, by simp [verify, hx, bitDecode_bitEncode, h]⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hx, hw] at h
      | some c => exact check_sound (w := c) (by simpa [verify, hx, hw] using h)

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopChainsCompletionTime
