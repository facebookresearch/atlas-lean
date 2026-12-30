/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le)
open Decoded (Readable)
open DecodedInputTests
open MultiPurposeJobShopThreeJobs (MPMWellFormed Operation opLength eligible IsMPMJobShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

private abbrev Bits := List Bool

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

private theorem indicesT (hn : Reads a) (hu : Reads u) : Checks (fun x => indices (a x) (u x)) := by
  unfold indices
  refine ((Checks.lt (Reads.const 0) hn).imp (Checks.mem (Reads.const 0) hu)).and (Checks.all hu ?_)
  have j := (Reads.self (α := Γ × ℕ)).snd
  have next := Readable.add j (Reads.const 1)
  exact (Checks.lt j hn.lift).and ((Checks.eq next hn.lift).or
    (Checks.any hu.lift (Checks.eq next.lift Reads.self.snd)))

private theorem localT {job : Γ → Job} {r : Γ → Row} (hK : Reads a) (hj : Reads job)
    (hr : Reads r) : Checks (fun x => localOk (a x) (job x) (r x)) := by
  unfold localOk
  refine (Checks.lengthEq hj (Reads.const 1)).and (Checks.all hj ?_)
  have o := (Reads.self (α := Γ × (ℕ × List ℕ))).snd
  refine (Checks.lt (Reads.const 0) o.fst).and <| (Checks.all o.snd ?_).and <|
    (Checks.mem hr.fst.lift o.snd).and <|
    (Checks.eq (Readable.add hr.snd.fst.lift o.fst) hr.snd.snd.lift).and <|
    Decoded.Test.le hr.snd.snd.lift hK.lift
  exact Checks.and (Decoded.Test.le (Reads.const 1) Reads.self.snd)
    (Decoded.Test.le Reads.self.snd (Reads.const 2))

private theorem pairT {r s : Γ → Row} (he : Reads E) (ha : Reads a) (hb : Reads b)
    (hr : Reads r) (hs : Reads s) : Checks (fun x => pairOk (E x) (a x) (b x) (r x) (s x)) := by
  have h := Decoded.Test.le hr.snd.snd hs.snd.fst
  exact ((Checks.edge he ha hb).imp h).and ((Checks.eq ha hb).not.imp
    ((Checks.eq hr.fst hs.fst).imp (Checks.or h (Decoded.Test.le hs.snd.snd hr.snd.fst))))

private theorem coverT (hu : Reads u) (hr : Reads R) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => cover (u x) (R x) (a x) (b x)) := by
  unfold cover
  refine (Checks.edge hr ha hb).and (Checks.not (Checks.any hu ?_))
  exact (Checks.edge hr.lift ha.lift Reads.self.snd).and
    (Checks.edge hr.lift Reads.self.snd hb.lift)

private theorem tableT (hu : Reads u) (he : Reads E) (hr : Reads R) :
    Checks (fun x => tableOk (u x) (E x) (R x)) := by
  unfold tableOk
  have j := (Reads.self (α := Γ × ℕ)).snd
  have k := (Reads.self (α := (Γ × ℕ) × ℕ)).snd
  refine Checks.and (Checks.all hu (Checks.all hu.lift ?_))
    (Checks.all hu (Checks.all hu.lift (Checks.all hu.lift.lift ?_)))
  · have lhs := Checks.edge hr.lift.lift j.lift k
    have rhs := (Checks.edge he.lift.lift j.lift k).or (Checks.any
      (p := fun x z => (x.1.2, z) ∈ R x.1.1 ∧ (z, x.2) ∈ E x.1.1) hu.lift.lift
      ((Checks.edge hr.lift.lift.lift j.lift.lift Reads.self.snd).and
        (Checks.edge he.lift.lift.lift Reads.self.snd k.lift)))
    simpa only [iff_iff_implies_and_implies] using (lhs.imp rhs).and (rhs.imp lhs)
  · have b := (Reads.self (α := ((Γ × ℕ) × ℕ) × ℕ)).snd
    exact ((coverT hu.lift.lift.lift hr.lift.lift.lift j.lift.lift k.lift).imp
      ((coverT hu.lift.lift.lift hr.lift.lift.lift j.lift.lift b).imp (Checks.eq k.lift b))).and
      ((coverT hu.lift.lift.lift hr.lift.lift.lift k.lift j.lift.lift).imp
        ((coverT hu.lift.lift.lift hr.lift.lift.lift b j.lift.lift).imp (Checks.eq k.lift b)))

end

private theorem checkT : Checks (fun p : Inst × Cert => check p.1 p.2) := by
  have i := (Reads.self (α := Inst × Cert)).fst
  have c := (Reads.self (α := Inst × Cert)).snd
  have u := c.snd.fst
  have rs := c.snd.snd.fst
  have j := (Reads.self (α := (Inst × Cert) × ℕ)).snd
  have k := (Reads.self (α := ((Inst × Cert) × ℕ) × ℕ)).snd
  unfold check
  refine (Checks.eq i.fst.fst (Reads.const 2)).and <| (Checks.lengthEq i.fst.snd.fst c.fst).and <|
    (indicesT c.fst u).and <| (Checks.all i.snd ?_).and <| (Checks.all u ?_).and <|
    (Checks.all u (Checks.all u.lift ?_)).and (tableT u i.snd c.snd.snd.snd)
  · exact (Checks.lt Reads.self.snd.fst c.fst.lift).and (Checks.lt Reads.self.snd.snd c.fst.lift)
  · exact localT i.fst.snd.snd.lift (Readable.get i.fst.snd.fst.lift j [])
      (Readable.get rs.lift j (0, 0, 0))
  · exact pairT i.snd.lift.lift j.lift k (Readable.get rs.lift.lift j.lift (0, 0, 0))
      (Readable.get rs.lift.lift k (0, 0, 0))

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
    have hk := Cslib.Complexity.FramedCNF.length_normalizeNat_le K
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat, hd] at hk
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
    refine (length_bitEncode_list_le (l := rs) (m := 3 * X + 9) ?_).trans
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
    refine (length_bitEncode_list_le (l := R) (m := 3 * X + 1) ?_).trans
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

/-- **`PMPM2|chains|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsMakespan_mem_NP :
    multipurposeParallelTwoMachinesChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Inst := by
    unfold Inst MultipurposeParallelTwoMachinesChainsMakespanInstance
      MultiPurposeJobShopThreeJobs.MPMJobShopInstance
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have hc : PolyDecodable Cert := by
    unfold Cert Row Edges
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  refine mem_NP_of_checks (check := check)
    (good := fun i => WellFormed i ∧ MultipurposeParallelTwoMachinesChainsMakespanFeasible i)
    hi hc (Polynomial.C 64 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    checkT (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;>
      simp [multipurposeParallelTwoMachinesChainsMakespanDec, hx]
  · obtain ⟨rs, R, hcheck, hl, hs, hr, he⟩ := complete hg.1 hg.2
    exact ⟨_, hcheck, by simpa using short hx hl hs hr he⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsMakespan
