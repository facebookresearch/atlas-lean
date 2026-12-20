/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma

/-!
# Two parallel multipurpose machines with chains: membership in NP

The certificate gives the job indices, one machine, start and finish per job, and a table of
strict reachability. The verifier checks the table by the last-edge recurrence. Positive job
lengths and the time inequalities on arcs make that recurrence well founded, even though the
input need not list the transitive reduction. The verifier only compares and adds binary times;
it never loops over the horizon.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation opLength eligible IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### Polynomial-time checks on decoded values

`Field` and `Test` keep the raw implementation existential. In particular, a field may return
a noncanonical representation; only decoding, not literal equality of bits, matters.
-/

private abbrev Bits := List Bool

section

variable {Γ α β : Type} [BitstringEncoding Γ] [BitstringEncoding α] [BitstringEncoding β]

private def Field (f : Γ → α) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → bitDecode (r s) = some (f x)

private def Test (P : Γ → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → (r s = true ↔ P x)

private theorem fieldId : Field (fun x : Γ => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ _ h => h⟩

private theorem constF (a : α) : Field (fun _ : Γ => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Field.left {f : Γ → α × β} (h : Field f) : Field (fun x => (f x).1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun s x hx => (decode_pair_fields (he s x hx)).1⟩

private theorem Field.right {f : Γ → α × β} (h : Field f) : Field (fun x => (f x).2) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun s x hx => (decode_pair_fields (he s x hx)).2⟩

private theorem Field.lift {f : Γ → α} (h : Field f) : Field (fun x : Γ × β => f x.1) := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun s x hx => he _ _ (decode_pair_fields hx).1⟩

private theorem Field.nat {f : Γ → ℕ} (h : Field f) :
    ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ s x, bitDecode s = some x → decodeNat (r s) = f x := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r, hr, fun s x hx => Option.some.inj (he s x hx)⟩

private theorem Field.get {f : Γ → List α} {j : Γ → ℕ} (h : Field f) (hj : Field j) (a : α) :
    Field (fun x => (f x).getD (j x) a) := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨u, hu, eu⟩ := hj.nat
  refine ⟨_, polyIte (polyFrameLt hu hr) (polyFrameAt hu hr) (polyConst (bitEncode a)), ?_⟩
  intro s x hx
  simp only [frameLt_decode (he s x hx), ← eu s x hx]
  by_cases hlt : decodeNat (u s) < (f x).length
  · simpa [hlt, List.getD, List.getElem?_eq_getElem hlt] using
      frameAt_decode (he s x hx) hlt
  · simp [hlt, List.getD, bitDecode_bitEncode]

variable {P Q : Γ → Prop} {a b c : Γ → ℕ}

private theorem Test.both (hp : Test P) (hq : Test Q) : Test (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.and hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Test.either (hp : Test P) (hq : Test Q) : Test (fun x => P x ∨ Q x) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, combine Bool.or hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Test.neg (hp : Test P) : Test (fun x => ¬P x) := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun s x hx => by simp [← ep s x hx]⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun x => P x → Q x) := by
  simpa only [imp_iff_not_or] using hp.neg.either hq

private theorem Test.iff (hp : Test P) (hq : Test Q) : Test (fun x => P x ↔ Q x) := by
  simpa only [iff_iff_implies_and_implies] using (hp.imp hq).both (hq.imp hp)

private theorem Field.eq (ha : Field a) (hb : Field b) : Test (fun x => a x = b x) := by
  obtain ⟨_, hp, ep⟩ := ha.nat
  obtain ⟨_, hq, eq⟩ := hb.nat
  exact ⟨_, polyNatEq hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Field.lt (ha : Field a) (hb : Field b) : Test (fun x => a x < b x) := by
  obtain ⟨_, hp, ep⟩ := ha.nat
  obtain ⟨_, hq, eq⟩ := hb.nat
  exact ⟨_, polyNatLt hp hq, fun s x hx => by simp [ep s x hx, eq s x hx]⟩

private theorem Field.le (ha : Field a) (hb : Field b) : Test (fun x => a x ≤ b x) := by
  simpa only [not_lt] using (hb.lt ha).neg

private theorem Field.add (ha : Field a) (hb : Field b) (hc : Field c) :
    Test (fun x => a x + b x = c x) := by
  obtain ⟨_, hp, ep⟩ := ha.nat
  obtain ⟨_, hq, eq⟩ := hb.nat
  obtain ⟨_, hr, er⟩ := hc.nat
  exact ⟨_, ResourceConstrainedScheduling.polyAddEq hp hq hr,
    fun s x hx => by simp [ep s x hx, eq s x hx, er s x hx]⟩

private theorem Field.count {l : Γ → List α} (hl : Field l) (ha : Field a) :
    Test (fun x => (l x).length = a x) := by
  obtain ⟨_, hp, ep⟩ := hl
  obtain ⟨_, hq, eq⟩ := ha.nat
  exact ⟨_, polyFrameCountEq hq hp, fun s x hx => by
    rw [frameCountEq_decode (ep s x hx), eq s x hx, decide_eq_true_eq]⟩

private theorem readPair {s t : Bits} {x : Γ} {y : α} (hx : bitDecode s = some x)
    (hy : bitDecode t = some y) : bitDecode (delimit s ++ t) = some (x, y) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, r) => match bitDecode p, bitDecode r with
      | some a, some b => some (a, b)
      | _, _ => none) = some (x, y)
  rw [undelimit_delimit]
  simp [hx, hy]

private theorem existsT {l : Γ → List α} {R : Γ → α → Prop} (hl : Field l)
    (hr : Test (fun p : Γ × α => R p.1 p.2)) : Test (fun x => ∃ y ∈ l x, R x y) := by
  classical
  obtain ⟨r, hp, ep⟩ := hl
  obtain ⟨q, hq, eq⟩ := hr
  let F := fun s t => q (delimit s ++ t)
  have h : IsPolyTime (fun s => F (firstFrame s) (afterFrame s)) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hq
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  refine ⟨_, polyAnyF (P := F) h hi hp, ?_⟩
  intro s x hx
  rw [anyF_decode (Q := fun y => decide (R x y)) (ep s x hx)]
  · simp
  · intro t y hy
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eq _ _ (readPair hx hy)

private theorem allT {l : Γ → List α} {R : Γ → α → Prop} (hl : Field l)
    (hr : Test (fun p : Γ × α => R p.1 p.2)) : Test (fun x => ∀ y ∈ l x, R x y) := by
  simpa using (existsT (R := fun x y => ¬ R x y) hl hr.neg).neg

private theorem Field.mem {l : Γ → List ℕ} (ha : Field a) (hl : Field l) :
    Test (fun x => a x ∈ l x) := by
  simpa using existsT (R := fun x y => a x = y) hl (ha.lift.eq fieldId.right)

private theorem edgeT {l : Γ → List (ℕ × ℕ)} (hl : Field l) (ha : Field a) (hb : Field b) :
    Test (fun x => (a x, b x) ∈ l x) := by
  have h := existsT (R := fun x y => (a x, b x) = y) hl (by
    simp only [Prod.ext_iff]
    exact (ha.lift.eq fieldId.right.left).both (hb.lift.eq fieldId.right.right))
  simpa using h

end

/-! ### The verifier -/

private abbrev Inst := MultipurposeParallelTwoMachinesChainsMakespanInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Job := List (ℕ × List ℕ)
private abbrev Row := ℕ × ℕ × ℕ
private abbrev Cert := ℕ × List ℕ × List Row × Edges

private def indices (n : ℕ) (u : List ℕ) : Prop :=
  (0 < n → 0 ∈ u) ∧ ∀ j ∈ u, j < n ∧ (j + 1 = n ∨ ∃ k ∈ u, j + 1 = k)

private def localOk (K : ℕ) (job : Job) (r : Row) : Prop :=
  job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ (∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 2) ∧
    r.1 ∈ o.2 ∧ r.2.1 + o.1 = r.2.2 ∧ r.2.2 ≤ K

private def pairOk (E : Edges) (j k : ℕ) (r s : Row) : Prop :=
  ((j, k) ∈ E → r.2.2 ≤ s.2.1) ∧
    (j ≠ k → r.1 = s.1 → r.2.2 ≤ s.2.1 ∨ s.2.2 ≤ r.2.1)

private def cover (u : List ℕ) (R : Edges) (j k : ℕ) : Prop :=
  (j, k) ∈ R ∧ ¬∃ z ∈ u, (j, z) ∈ R ∧ (z, k) ∈ R

private def tableOk (u : List ℕ) (E R : Edges) : Prop :=
  (∀ j ∈ u, ∀ k ∈ u, (j, k) ∈ R ↔ (j, k) ∈ E ∨ ∃ z ∈ u, (j, z) ∈ R ∧ (z, k) ∈ E) ∧
  ∀ j ∈ u, ∀ a ∈ u, ∀ b ∈ u,
    (cover u R j a → cover u R j b → a = b) ∧ (cover u R a j → cover u R b j → a = b)

private def row (rs : List Row) (j : ℕ) : Row := rs.getD j (0, 0, 0)

private def check (i : Inst) (c : Cert) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1.length = c.1 ∧ indices c.1 c.2.1 ∧
  (∀ e ∈ i.2, e.1 < c.1 ∧ e.2 < c.1) ∧
  (∀ j ∈ c.2.1, localOk i.1.2.2 (i.1.2.1.getD j []) (row c.2.2.1 j)) ∧
  (∀ j ∈ c.2.1, ∀ k ∈ c.2.1, pairOk i.2 j k (row c.2.2.1 j) (row c.2.2.1 k)) ∧
  tableOk c.2.1 i.2 c.2.2.2

section

variable {Γ : Type} [BitstringEncoding Γ] {u : Γ → List ℕ} {E R : Γ → Edges} {a b : Γ → ℕ}

private theorem indicesT (hn : Field a) (hu : Field u) : Test (fun x => indices (a x) (u x)) := by
  unfold indices
  refine ((constF 0 |>.lt hn).imp ((constF 0).mem hu)).both (allT hu ?_)
  have j := (fieldId (Γ := Γ × ℕ)).right
  exact (j.lt hn.lift).both ((j.add (constF 1) hn.lift).either
    (existsT hu.lift (j.lift.add (constF 1) fieldId.right)))

private theorem localT {job : Γ → Job} {r : Γ → Row} (hK : Field a) (hj : Field job)
    (hr : Field r) : Test (fun x => localOk (a x) (job x) (r x)) := by
  unfold localOk
  refine (hj.count (constF 1)).both (allT hj ?_)
  have o := (fieldId (Γ := Γ × (ℕ × List ℕ))).right
  refine ((constF 0).lt o.left).both ((allT o.right ?_).both
    ((hr.left.lift.mem o.right).both ((hr.right.left.lift.add o.left hr.right.right.lift).both
      (hr.right.right.lift.le hK.lift))))
  exact ((constF 1).le fieldId.right).both (fieldId.right.le (constF 2))

private theorem pairT {r s : Γ → Row} (he : Field E) (ha : Field a) (hb : Field b)
    (hr : Field r) (hs : Field s) : Test (fun x => pairOk (E x) (a x) (b x) (r x) (s x)) := by
  have h := hr.right.right.le hs.right.left
  exact ((edgeT he ha hb).imp h).both ((ha.eq hb).neg.imp
    ((hr.left.eq hs.left).imp (h.either (hs.right.right.le hr.right.left))))

private theorem coverT (hu : Field u) (hr : Field R) (ha : Field a) (hb : Field b) :
    Test (fun x => cover (u x) (R x) (a x) (b x)) := by
  unfold cover
  refine (edgeT hr ha hb).both (Test.neg (existsT hu ?_))
  exact (edgeT hr.lift ha.lift fieldId.right).both (edgeT hr.lift fieldId.right hb.lift)

private theorem tableT (hu : Field u) (he : Field E) (hr : Field R) :
    Test (fun x => tableOk (u x) (E x) (R x)) := by
  unfold tableOk
  have j := (fieldId (Γ := Γ × ℕ)).right
  have k := (fieldId (Γ := (Γ × ℕ) × ℕ)).right
  refine Test.both (allT hu (allT hu.lift ?_)) (allT hu (allT hu.lift (allT hu.lift.lift ?_)))
  · refine (edgeT hr.lift.lift j.lift k).iff
      ((edgeT he.lift.lift j.lift k).either (existsT hu.lift.lift ?_))
    exact (edgeT hr.lift.lift.lift j.lift.lift fieldId.right).both
      (edgeT he.lift.lift.lift fieldId.right k.lift)
  · have b := (fieldId (Γ := ((Γ × ℕ) × ℕ) × ℕ)).right
    exact ((coverT hu.lift.lift.lift hr.lift.lift.lift j.lift.lift k.lift).imp
      ((coverT hu.lift.lift.lift hr.lift.lift.lift j.lift.lift b).imp (k.lift.eq b))).both
      ((coverT hu.lift.lift.lift hr.lift.lift.lift k.lift j.lift.lift).imp
        ((coverT hu.lift.lift.lift hr.lift.lift.lift b j.lift.lift).imp (k.lift.eq b)))

end

private theorem checkT : Test (fun p : Inst × Cert => check p.1 p.2) := by
  have i := (fieldId (Γ := Inst × Cert)).left
  have c := (fieldId (Γ := Inst × Cert)).right
  have u := c.right.left
  have rs := c.right.right.left
  have j := (fieldId (Γ := (Inst × Cert) × ℕ)).right
  have k := (fieldId (Γ := ((Inst × Cert) × ℕ) × ℕ)).right
  unfold check
  refine (i.left.left.eq (constF 2)).both ((i.left.right.left.count c.left).both
    ((indicesT c.left u).both ((allT i.right ?_).both ((allT u ?_).both
      ((allT u (allT u.lift ?_)).both (tableT u i.right c.right.right.right))))))
  · exact (fieldId.right.left.lt c.left.lift).both (fieldId.right.right.lt c.left.lift)
  · exact localT i.left.right.right.lift (i.left.right.left.lift.get j [])
      (rs.lift.get j (0, 0, 0))
  · exact pairT i.right.lift.lift j.lift k (rs.lift.lift.get j.lift (0, 0, 0))
      (rs.lift.lift.get k (0, 0, 0))

/-! ### Checking the transitive closure -/

private theorem indices.mem {n : ℕ} {u : List ℕ} (h : indices n u) {j : ℕ} : j ∈ u ↔ j < n := by
  refine ⟨fun hj => (h.2 j hj).1, ?_⟩
  induction j with
  | zero => exact h.1
  | succ j ih =>
    intro hj
    rcases (h.2 j (ih (by omega))).2 with he | ⟨k, hk, he⟩
    · omega
    · exact he.symm ▸ hk

private theorem indices.all {n : ℕ} {u : List ℕ} (h : indices n u) {P : ℕ → Prop} :
    (∀ j ∈ u, P j) ↔ ∀ j : Fin n, P j.val :=
  ⟨fun f j => f _ (h.mem.mpr j.isLt), fun f j hj => f ⟨j, h.mem.mp hj⟩⟩

private theorem indices.ex {n : ℕ} {u : List ℕ} (h : indices n u) {P : ℕ → Prop} :
    (∃ j ∈ u, P j) ↔ ∃ j : Fin n, P j.val := by
  constructor
  · rintro ⟨j, hj, hP⟩
    exact ⟨⟨j, h.mem.mp hj⟩, hP⟩
  · rintro ⟨j, hP⟩
    exact ⟨j, h.mem.mpr j.isLt, hP⟩

private theorem range_indices (n : ℕ) : indices n (List.range n) := by
  simp only [indices, List.mem_range]
  refine ⟨id, fun j hj => ⟨hj, ?_⟩⟩
  by_cases h : j + 1 = n
  · exact .inl h
  · exact .inr ⟨j + 1, by omega, rfl⟩

private abbrev Idx (i : Inst) := Fin i.1.2.1.length

private theorem table_spec {i : Inst} {u : List ℕ} {R : Edges}
    (hu : indices i.1.2.1.length u)
    (hr : ∀ j k : Idx i, (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k) :
    tableOk u i.2 R ↔ IsChains i := by
  have hcov (j k : Idx i) : cover u R j k ↔ ImmediatePredecessor i.2 j k := by
    simp only [cover, hu.ex, hr, ImmediatePredecessor, not_exists]
  simp only [tableOk, hu.all, hu.ex, hcov, hr, Fin.val_inj, IsChains]
  have step (j k : Idx i) : Relation.TransGen (Prec i.2) j k ↔
      Prec i.2 j k ∨ ∃ z, Relation.TransGen (Prec i.2) j z ∧ Prec i.2 z k := by
    constructor
    · intro h
      cases h with
      | single e => exact .inl e
      | tail h e => exact .inr ⟨_, h, e⟩
    · rintro (h | ⟨z, h, e⟩)
      · exact .single h
      · exact h.tail e
  exact ⟨fun h => ⟨fun j a b => (h.2 j a b).1, fun j a b => (h.2 j a b).2⟩,
    fun h => ⟨step, fun j a b => ⟨h.1 j a b, h.2 j a b⟩⟩⟩

private theorem table_sound {i : Inst} {u : List ℕ} {R : Edges}
    (hu : indices i.1.2.1.length u) (ht : tableOk u i.2 R)
    (t : Idx i → ℕ) (inc : ∀ j k, Prec i.2 j k → t j < t k) : IsChains i := by
  have step := ht.1
  simp only [hu.all, hu.ex] at step
  suffices hr : ∀ j k : Idx i, (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k from
    (table_spec hu hr).mp ht
  intro j k
  constructor
  · induction k using (measure t).wf.induction with
    | h k ih =>
      intro h
      rcases (step j k).mp h with e | ⟨z, hz, e⟩
      · exact .single e
      · exact (ih z (inc z k e) hz).tail e
  · intro h
    induction h with
    | single h => exact (step _ _).mpr (.inl h)
    | tail _ e ih => exact (step _ _).mpr (.inr ⟨_, ih, e⟩)

/-! ### Soundness and completeness of the schedule checks -/

private theorem readJob (i : Inst) (j : Idx i) : i.1.2.1.getD j.val [] = i.1.2.1.get j := by
  simp [List.getD, j.isLt]

private theorem sound {i : Inst} {c : Cert} (hc : check i c) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesChainsMakespanFeasible i := by
  obtain ⟨hm, hn, hu, he, hl, hp, ht⟩ := hc
  rw [← hn] at hu he
  simp only [hu.all, readJob] at hl hp
  let r (j : Idx i) := row c.2.2.1 j
  have one (j : Idx i) := (hl j).1
  have allJobs (job : Job) (hj : job ∈ i.1.2.1) :
      job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ o.2 ≠ [] ∧ ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ 2 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    refine ⟨one j, fun o ho => ?_⟩
    obtain ⟨hpos, hvalid, hmem, -⟩ := (hl j).2 o ho
    exact ⟨hpos, List.ne_nil_of_mem hmem, hvalid⟩
  have atOp (t : Operation i.1) := (hl t.1).2 _ (List.get_mem _ t.2)
  have inc (j k : Idx i) (e : Prec i.2 j k) : (r j).2.1 < (r k).2.1 := by
    let t : Operation i.1 := ⟨j, ⟨0, by rw [one]; decide⟩⟩
    have hlt : (r j).2.1 < (r j).2.2 := (atOp t).2.2.2.1 ▸
      Nat.lt_add_of_pos_right (atOp t).1
    exact hlt.trans_le ((hp j k).1 e)
  have path {j k : Idx i} (h : Relation.TransGen (Prec i.2) j k) :
      (r j).2.1 < (r k).2.1 := by
    induction h with
    | single e => exact inc _ _ e
    | tail _ e ih => exact ih.trans (inc _ _ e)
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨he, fun j h => lt_irrefl _ (path h)⟩,
    table_sound hu ht (fun j => (r j).2.1) inc⟩,
    fun t => (r t.1).1, fun t => (r t.1).2.1, ⟨fun t => (atOp t).2.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj
    exact List.ne_nil_of_length_pos (by rw [(allJobs job hj).1]; decide)
  · exact fun job hj o ho => ((allJobs job hj).2 o ho).2.1
  · rw [hm]
    exact fun job hj o ho => ((allJobs job hj).2 o ho).2.2
  · exact fun job hj => ⟨(allJobs job hj).1, fun o ho => ((allJobs job hj).2 o ho).1⟩
  · intro t s hne heq _ _
    have hd : t.1.val ≠ s.1.val := by
      obtain ⟨j, a⟩ := t
      obtain ⟨k, b⟩ := s
      intro h
      obtain rfl : j = k := Fin.ext h
      have := one j
      have : a = b := Fin.ext (by omega)
      exact hne (by rw [this])
    simpa only [opLength, r, (atOp t).2.2.2.1, (atOp s).2.2.2.1] using
      (hp t.1 s.1).2 hd heq
  · intro j a b h
    have := one j
    omega
  · intro t s h
    simpa only [opLength, r, (atOp t).2.2.2.1] using (hp t.1 s.1).1 h
  · intro t
    exact (atOp t).2.2.2.1.le.trans (atOp t).2.2.2.2

private theorem complete {i : Inst} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesChainsMakespanFeasible i) :
    ∃ (rs : List Row) (R : Edges), let n := i.1.2.1.length
      check i (n, List.range n, rs, R) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2 ≤ i.1.2.2) ∧
      R.length ≤ n * n ∧ ∀ e ∈ R, e.1 < n ∧ e.2 < n := by
  classical
  obtain ⟨⟨hm, -, -, hm'⟩, hj, he, hc⟩ := hw
  rw [hm] at hm'
  obtain ⟨a, σ, ⟨ha, hs, -⟩, hp, hk⟩ := hf
  let n := i.1.2.1.length
  let u := List.range n
  let R := (u ×ˢ u).filter fun e => decide (∃ j k : Idx i,
    j.val = e.1 ∧ k.val = e.2 ∧ Relation.TransGen (Prec i.2) j k)
  have hr (j k : Idx i) : (j.val, k.val) ∈ R ↔ Relation.TransGen (Prec i.2) j k := by
    simp [R, u, n, j.isLt, k.isLt, Fin.val_inj]
  have hjob (j : Idx i) := hj _ (List.get_mem _ j)
  let op (j : Idx i) : Operation i.1 := ⟨j, ⟨0, by rw [(hjob j).1]; decide⟩⟩
  let r (j : Idx i) : Row := (a (op j), σ (op j), σ (op j) + opLength i.1 (op j))
  have read (j : Idx i) : row (List.ofFn r) j.val = r j := by
    simp [row, List.getD, j.isLt]
  have pos (j : Idx i) : 0 < opLength i.1 (op j) := (hjob j).2 _ (List.get_mem _ (op j).2)
  have machines (j : Idx i) := hm' _ (List.get_mem _ j) _ (List.get_mem _ (op j).2)
  have hi := range_indices n
  refine ⟨List.ofFn r, R, ⟨hm, rfl, hi, he.1, ?_, ?_, (table_spec hi hr).mpr hc⟩,
    List.length_ofFn, ?_, ?_, ?_⟩
  · rw [hi.all]
    intro j
    rw [readJob, read]
    refine ⟨(hjob j).1, fun o ho => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have hk' : k = (op j).2 := by
      have := (hjob j).1
      change k = (⟨0, _⟩ : Fin (i.1.2.1.get j).length)
      exact Fin.ext (by simp only; omega)
    rw [hk']
    exact ⟨pos j, machines j, ha _, rfl, hk _⟩
  · rw [hi.all]
    intro j
    rw [hi.all]
    intro k
    rw [read, read]
    refine ⟨fun h => hp _ _ h, fun hne heq => hs _ _ ?_ heq (pos j) (pos k)⟩
    exact fun h => hne (congrArg (fun t : Operation i.1 => t.1.val) h)
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨(machines j _ (ha _)).2, (Nat.le_add_right _ _).trans (hk _), hk _⟩
  · exact (List.length_filter_le _ _).trans (by rw [List.length_product]; simp [u, n])
  · rintro ⟨j, k⟩ h
    simpa [u, n] using (List.mem_filter.mp h).1

/-! ### The certificate has polynomial length even on noncanonical inputs -/

open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private theorem short {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    {rs : List Row} {R : Edges} (hl : rs.length = i.1.2.1.length)
    (hs : ∀ r ∈ rs, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2 ≤ i.1.2.2)
    (hr : R.length ≤ i.1.2.1.length * i.1.2.1.length)
    (he : ∀ e ∈ R, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length) :
    (bitEncode (i.1.2.1.length, List.range i.1.2.1.length, rs, R)).length ≤
      64 * (x.length + 1) ^ 3 := by
  let n := i.1.2.1.length
  let X := x.length
  have bounds : n ≤ X ∧ i.1.2.2.size ≤ X + 1 := by
    obtain ⟨p, q, hx', hp, -⟩ := decoded_pair_parts hx
    have hn : i.1.2.1.length ≤ p.length := decoded_middle_list_length_le hp
    obtain ⟨m, t, hp', -, ht⟩ := decoded_pair_parts hp
    obtain ⟨jobs, K, ht', -, hK⟩ := decoded_pair_parts ht
    have hd : decodeNat K = i.1.2.2 := Option.some.inj hK
    have hk := size_decodeNat_le K
    rw [hd] at hk
    dsimp only [n, X]
    rw [hx', hp', ht']
    rw [hp', ht'] at hn
    simp only [List.length_append, length_delimit] at hn ⊢
    omega
  have hn : n.size ≤ X := Nat.size_le.mpr (lt_of_le_of_lt bounds.1 (Nat.lt_two_pow_self))
  have hids : (bitEncode (List.range n)).length ≤ X * (2 * X + 1) :=
    bounded_nat_list_encode_length_le _ X (by simpa using bounds.1)
      (fun _ h => (List.mem_range.mp h).trans_le bounds.1)
  have hrows : (bitEncode rs).length ≤ X * (2 * (3 * X + 9) + 1) := by
    refine (length_encode_list_le rs (3 * X + 9) ?_).trans
      (Nat.mul_le_mul_right _ (hl.le.trans bounds.1))
    rintro ⟨m, s, f⟩ h
    obtain ⟨hm, hstart, hfinish⟩ := hs _ h
    have hm' : m.size ≤ 2 := (Nat.size_le_size hm).trans (by decide)
    have hs' := (Nat.size_le_size hstart).trans bounds.2
    have hf' := (Nat.size_le_size hfinish).trans bounds.2
    change (delimit (bitEncode m) ++ bitEncode (s, f)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only at hs' hf' ⊢
    omega
  have hreach : (bitEncode R).length ≤ X * X * (2 * (3 * X + 1) + 1) := by
    refine (length_encode_list_le R (3 * X + 1) ?_).trans
      (Nat.mul_le_mul_right _ (hr.trans (Nat.mul_le_mul bounds.1 bounds.1)))
    rintro ⟨j, k⟩ h
    have hj := (Nat.size_le_size (he _ h).1.le).trans hn
    have hk := (Nat.size_le_size (he _ h).2.le).trans hn
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    dsimp only at hj hk ⊢
    omega
  change (delimit (bitEncode n) ++ (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode rs) ++ bitEncode R))).length ≤ 64 * (X + 1) ^ 3
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### From raw input and witness bits to NP -/

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ check i c := by
  obtain ⟨r, hr, er⟩ := checkT
  have hi : PolyDecodable Inst := by
    unfold Inst MultipurposeParallelTwoMachinesChainsMakespanInstance
      MultiPurposeJobShopThreeJobs.MPMJobShopInstance
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have hc : PolyDecodable Cert := by
    unfold Cert Row Edges
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  let V (p : Bits × Bits) := (bitDecode (α := Inst) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && r (delimit p.1 ++ p.2)
  refine ⟨V, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
      ((polyPack hx hw).comp hr)) ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  · cases hx : bitDecode (α := Inst) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c => simp [V, hx, hw, er _ _ (readPair hx hw)]

/-- **`PMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsMakespan_mem_NP :
    multipurposeParallelTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hV, spec⟩ := verifier
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 3, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multipurposeParallelTwoMachinesChainsMakespanDec, hx, spec]
  | some i =>
    simp only [multipurposeParallelTwoMachinesChainsMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, R, hc, hl, hs, hr, he⟩ := complete hw hf
      refine ⟨_, ?_, (spec _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, hc⟩⟩
      simpa using short hx hl hs hr he
    · rintro ⟨w, -, h⟩
      obtain ⟨j, c, hj, -, hc⟩ := (spec _ _).mp h
      obtain rfl := Option.some.inj (hj.symm.trans hx)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan
