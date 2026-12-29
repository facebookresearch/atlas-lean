/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanDefs
public import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Membership in NP of `FMPT|prec; p_ij = 1|C_max`

`multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP` takes as certificate a table of start
times, one row per job, together with a list of indices with unary counts, so that the verifier
can quantify over all jobs and stages by scanning explicitly encoded lists. Acyclicity of the
precedence arcs is not checked separately: a schedule that obeys the arcs strictly increases
the start time of the first operation along every arc.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MetaMathlibExt BitstringEncoding ComplexityTheory

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open Computability (decodeNat)
open DecodedInputTests (Reads Checks)

local notation "Bits" => List Bool
abbrev Input := MultiprocessorTaskFlowShopPrecedenceMakespanInstance
abbrev Indices := List ℕ × List (List ℕ)
abbrev Table := List (List ℕ)
abbrev Cert := Indices × Table

variable {E A : Type} [BitstringEncoding E] [BitstringEncoding A]

-- The list operations in `Decoded` use the same successful-decoding specification,
-- with explicit rather than implicit arguments for the bits and their decoded value.
open Decoded.Reads (getD ltLen cons)

def Covers (u : Indices) (xs : List A) : Prop :=
  xs.length ∈ u.1 ∧ ∀ n ∈ u.1, n ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
    l.length = m ∧ (0 :: l).length = n

private theorem coversTest {f : E → Indices} {g : E → List A} (h : Reads f) (k : Reads g) :
    Checks (fun e => Covers (f e) (g e)) := by
  have v : Reads (fun e : E × ℕ => e.2) := Reads.self.snd
  have w : Reads (fun e : (E × ℕ) × ℕ => e.2) := Reads.self.snd
  have l : Reads (fun e : ((E × ℕ) × ℕ) × List ℕ => e.2) := Reads.self.snd
  have a := Checks.any (p := fun e n => (g e).length = n) h.fst (Checks.lengthEq k.lift v)
  unfold Covers
  refine Checks.and (by simpa using a) ?_
  apply Checks.all h.fst
  apply Checks.imp (Checks.eq v (Reads.const 0)).not
  apply Checks.any h.fst.lift
  apply Checks.any h.snd.lift.lift
  exact (Checks.lengthEq l w.lift).and (Checks.lengthEq (cons (Reads.const 0) l) v.lift.lift)

def Loop (u : Indices) (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ u.1, n < xs.length → p n

private theorem loopTest {f : E → Indices} {g : E → List A} {p : E × ℕ → Prop}
    (h : Reads f) (k : Reads g) (a : Checks p) :
    Checks (fun e => Loop (f e) (g e) (fun n => p (e, n))) := by
  unfold Loop
  apply Checks.all h.fst
  exact Checks.imp (ltLen Reads.self.snd k.lift) a

omit [BitstringEncoding A] in
private theorem loop_iff {u : Indices} {xs : List A} (h : Covers u xs) (p : ℕ → Prop) :
    Loop u xs p ↔ ∀ i : Fin xs.length, p i.val := by
  have mem (n : ℕ) (hn : n ≤ xs.length) : n ∈ u.1 := by
    induction hn using Nat.decreasingInduction with
    | self => exact h.1
    | of_succ n _ ih =>
      obtain ⟨m, hm, l, _, hl, he⟩ := h.2 _ ih (Nat.succ_ne_zero _)
      rw [List.length_cons, hl] at he
      exact Nat.succ.inj he ▸ hm
  exact ⟨fun a i => a _ (mem _ i.isLt.le) i.isLt, fun a n _ hn => a ⟨n, hn⟩⟩

def Different (l r : List ℕ) : Prop :=
  ¬ ((∀ n ∈ l, n ∈ r) ∧ ∀ n ∈ r, n ∈ l)

private theorem differentTest {f g : E → List ℕ} (h : Reads f) (k : Reads g) :
    Checks (fun e => Different (f e) (g e)) := by
  unfold Different
  apply Checks.not
  exact Checks.and (Checks.all h (Checks.mem Reads.self.snd k.lift))
    (Checks.all k (Checks.mem Reads.self.snd h.lift))

def Stages (u : Indices) (m : ℕ) (xs : List (List ℕ)) : Prop :=
  0 < xs.length ∧ (∀ l ∈ xs, ∀ n ∈ l, n < m) ∧
    Loop u xs fun i => Loop u xs fun j => i ≠ j →
      Different (xs.getD i []) (xs.getD j [])

private theorem stageTest {f : E → Indices} {g : E → ℕ} {l : E → List (List ℕ)}
    (h : Reads f) (k : Reads g) (t : Reads l) :
    Checks (fun e => Stages (f e) (g e) (l e)) := by
  have i : Reads (fun e : E × ℕ => e.2) := Reads.self.snd
  have j : Reads (fun e : (E × ℕ) × ℕ => e.2) := Reads.self.snd
  unfold Stages
  refine Checks.and (ltLen (Reads.const 0) t) (Checks.and ?_ ?_)
  · apply Checks.all t
    exact Checks.all Reads.self.snd (Checks.lt Reads.self.snd k.lift.lift)
  · exact loopTest h t (loopTest h.lift t.lift ((Checks.eq i.lift j).not.imp
      (differentTest (getD t.lift.lift i.lift []) (getD t.lift.lift j []))))

/- Every job lists one processing time per stage (its length is an index equal to the number
of stages), and all of them are `1`. -/
def UnitCheck (u : Indices) (xs : List (List ℕ)) (jobs : List (List ℕ)) : Prop :=
  ∀ job ∈ jobs, (∃ n ∈ u.1, xs.length = n ∧ job.length = n) ∧ ∀ p ∈ job, p = 1

private theorem unitTest {f : E → Indices} {g l : E → List (List ℕ)}
    (h : Reads f) (k : Reads g) (t : Reads l) :
    Checks (fun e => UnitCheck (f e) (g e) (l e)) := by
  have v : Reads (fun e : E × List ℕ => e.2) := Reads.self.snd
  have n : Reads (fun e : (E × List ℕ) × ℕ => e.2) := Reads.self.snd
  unfold UnitCheck
  apply Checks.all t
  refine Checks.and (Checks.any h.fst.lift ?_) (Checks.all v (Checks.eq n (Reads.const 1)))
  exact (Checks.lengthEq k.lift.lift n).and (Checks.lengthEq v.lift n)

/- Both endpoints of every arc are jobs. -/
def ArcCheck (jobs : List (List ℕ)) (es : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ es, p.1 < jobs.length ∧ p.2 < jobs.length

private theorem arcTest {g : E → List (List ℕ)} {l : E → List (ℕ × ℕ)}
    (k : Reads g) (t : Reads l) :
    Checks (fun e => ArcCheck (g e) (l e)) := by
  have p : Reads (fun e : E × (ℕ × ℕ) => e.2) := Reads.self.snd
  unfold ArcCheck
  apply Checks.all t
  exact Checks.and (ltLen p.fst k.lift) (ltLen p.snd k.lift)

def cell (z : Table) (i s : ℕ) : ℕ :=
  (z.getD i []).getD s 0

private theorem cellAt {f : E → Table} {a b : E → ℕ}
    (h : Reads f) (i : Reads a) (s : Reads b) :
    Reads (fun e => cell (f e) (a e) (b e)) :=
  getD (getD h i []) s 0

variable (rel : ℕ → ℕ → Prop)

/- A polynomial-time test for `rel` on any two readable natural numbers. We compare both
stage indices and start times, using `<` in the flow shop and `≠` in the open shop. -/
def TestRel : Prop :=
  ∀ {α : Type} [_enc : BitstringEncoding α] {a b : α → ℕ},
    Reads a → Reads b → Checks (fun e => rel (a e) (b e))

/- Two operations must respect the within-job relation, avoid simultaneous use of a shared
machine, and obey the precedence arcs. -/
def PairCheck (x : Input) (z : Table) (i s j t : ℕ) : Prop :=
  (i = j → rel s t → rel (cell z i s) (cell z j t)) ∧
    (¬ (i = j ∧ s = t) → (∃ k ∈ x.2.1.getD s [], k ∈ x.2.1.getD t []) →
      cell z i s ≠ cell z j t) ∧
    ((i, j) ∈ x.2.2.2.1 → cell z i s < cell z j t)

private theorem pairTest (testRel : TestRel rel) {f : E → Input} {g : E → Table} {a b c d : E → ℕ}
    (x : Reads f) (z : Reads g) (i : Reads a) (s : Reads b) (j : Reads c) (t : Reads d) :
    Checks (fun e => PairCheck rel (f e) (g e) (a e) (b e) (c e) (d e)) := by
  have u := cellAt z i s
  have v := cellAt z j t
  have share := Checks.any (p := fun e k => k ∈ (f e).2.1.getD (d e) [])
    (getD x.snd.fst s []) (Checks.mem Reads.self.snd (getD x.snd.fst.lift t.lift []))
  exact ((Checks.eq i j).imp ((testRel s t).imp (testRel u v))).and
    ((((Checks.eq i j).and (Checks.eq s t)).not.imp (share.imp (Checks.eq u v).not)).and
      ((Checks.edge x.snd.snd.snd.fst i j).imp (Checks.lt u v)))

def Schedule (x : Input) (u : Indices) (z : Table) : Prop :=
  Loop u x.2.2.1 fun i => Loop u x.2.1 fun s =>
    cell z i s < x.2.2.2.2 ∧ Loop u x.2.2.1 fun j => Loop u x.2.1 fun t => PairCheck rel x z i s j t

private theorem scheduleTest (testRel : TestRel rel) {f : E → Input} {g : E → Indices}
    {l : E → Table} (x : Reads f) (h : Reads g) (z : Reads l) :
    Checks (fun e => Schedule rel (f e) (g e) (l e)) := by
  have i : Reads (fun e : E × ℕ => e.2) := Reads.self.snd
  have s : Reads (fun e : (E × ℕ) × ℕ => e.2) := Reads.self.snd
  have j : Reads (fun e : ((E × ℕ) × ℕ) × ℕ => e.2) := Reads.self.snd
  have t : Reads (fun e : (((E × ℕ) × ℕ) × ℕ) × ℕ => e.2) := Reads.self.snd
  have p := pairTest rel testRel x.lift.lift.lift.lift z.lift.lift.lift.lift
    i.lift.lift.lift s.lift.lift j.lift t
  have q := Checks.lt (cellAt z.lift.lift i.lift s) x.snd.snd.snd.snd.lift.lift
  have r := x.snd.snd.fst
  have m := x.snd.fst
  exact loopTest h r (loopTest h.lift m.lift (q.and (loopTest h.lift.lift r.lift.lift
    (loopTest h.lift.lift.lift m.lift.lift.lift p))))

def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.2.1 ∧ Covers w.1 x.2.2.1 ∧ Stages w.1 x.1 x.2.1 ∧
    UnitCheck w.1 x.2.1 x.2.2.1 ∧ ArcCheck x.2.2.1 x.2.2.2.1 ∧ Schedule rel x w.1 w.2

private theorem acceptTest (testRel : TestRel rel) :
    Checks (fun e : Input × Cert => Accept rel e.1 e.2) := by
  have x : Reads (fun e : Input × Cert => e.1) := Reads.self.fst
  have w : Reads (fun e : Input × Cert => e.2) := Reads.self.snd
  have u := w.fst
  have m := x.snd.fst
  have r := x.snd.snd.fst
  exact (coversTest u m).and ((coversTest u r).and ((stageTest u x.fst m).and
    ((unitTest u m r).and ((arcTest r x.snd.snd.snd.fst).and
      (scheduleTest rel testRel x u w.snd)))))

theorem stage_iff {u : Indices} {xs : List (List ℕ)} (h : Covers u xs) (m : ℕ) :
    Stages u m xs ↔ StagesWellFormed m xs := by
  have hd (l r : List ℕ) : Different l r ↔ l.toFinset ≠ r.toFinset := by
    simp only [Different, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      List.mem_toFinset]
  simp only [Stages, loop_iff h, List.getD_eq_getElem _ _ (Fin.isLt _), hd,
    StagesWellFormed, List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j he
    by_contra ne
    have hi : i.val < xs.length := by simpa using i.isLt
    have hj : j.val < xs.length := by simpa using j.isLt
    apply hc ⟨_, hi⟩ ⟨_, hj⟩ (fun e => ne (Fin.ext e))
    simpa [List.get_eq_getElem] using he
  · rintro ⟨ha, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    intro i j ne he
    have hi : i.val < (xs.map List.toFinset).length := by simp
    have hj : j.val < (xs.map List.toFinset).length := by simp
    have hij := hc (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) (by simpa [List.get_eq_getElem] using he)
    exact ne (by simpa [Fin.ext_iff] using hij)

theorem unit_iff {u : Indices} {xs jobs : List (List ℕ)} (h : Covers u xs) :
    UnitCheck u xs jobs ↔ UnitJobs xs.length jobs := by
  simp only [UnitCheck, UnitJobs]
  constructor
  · intro a job hj
    obtain ⟨⟨n, -, h₁, h₂⟩, h₃⟩ := a job hj
    exact ⟨h₂.trans h₁.symm, h₃⟩
  · intro a job hj
    exact ⟨⟨xs.length, h.1, rfl, (a job hj).1⟩, (a job hj).2⟩

theorem finish_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ d ↔ ∀ s, σ j s < d := by
  simp [completionTime, Finset.sup_le_iff]

private theorem chain_lt {n r : ℕ} (σ : Fin n → Fin r → ℕ)
    (h : ∀ i (s : Fin r) (hs : s.1 + 1 < r), σ i s + 1 ≤ σ i ⟨s.1 + 1, hs⟩)
    (i : Fin n) {s t : Fin r} (hst : s < t) : σ i s < σ i t := by
  have key : ∀ d (tv : ℕ) (ht : tv < r), tv = s.1 + d + 1 → σ i s < σ i ⟨tv, ht⟩ := by
    intro d
    induction d with
    | zero =>
      rintro tv ht rfl
      exact h i s ht
    | succ d ih =>
      rintro tv ht rfl
      have h₁ := ih (s.1 + d + 1) (by omega) rfl
      have h₂ := h i ⟨s.1 + d + 1, by omega⟩ ht
      exact Nat.lt_of_lt_of_le h₁ (Nat.le_of_succ_le h₂)
  obtain ⟨tv, ht⟩ := t
  have hv := Fin.lt_def.mp hst
  simp only at hv
  exact key (tv - s.1 - 1) tv ht (by omega)

theorem schedule_iff (x : Input) {u : Indices} (z : Table)
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Schedule rel x u z ↔ ∀ i : Fin x.2.2.1.length, ∀ s : Fin x.2.1.length,
      cell z i s < x.2.2.2.2 ∧ ∀ j : Fin x.2.2.1.length, ∀ t : Fin x.2.1.length,
        (i = j → rel s t → rel (cell z i s) (cell z j t)) ∧
        ((i, s) ≠ (j, t) → (∃ k, k ∈ x.2.1.get s ∧ k ∈ x.2.1.get t) →
          cell z i s ≠ cell z j t) ∧
        (Prec x.2.2.2.1 i j → cell z i s < cell z j t) := by
  simp only [Schedule, loop_iff hr, loop_iff hs, PairCheck, Prec, List.get_eq_getElem,
    List.getD_eq_getElem _ _ (Fin.isLt _), Fin.val_inj, ne_eq, Prod.mk.injEq]

private theorem sound {x : Input} {w : Cert} (h : Accept (· < ·) x w) :
    WellFormed x ∧ MultiprocessorTaskFlowShopPrecedenceMakespanFeasible x := by
  obtain ⟨hs, hr, hm, hu, ha, hz⟩ := h
  have a := (schedule_iff (· < ·) x w.2 hs hr).mp hz
  have hw := (stage_iff hs x.1).mp hm
  let σ := fun (i : Fin x.2.2.1.length) (s : Fin x.2.1.length) => cell w.2 i s
  have hlen : 0 < x.2.1.length := List.length_pos_iff.mpr hw.1
  let s₀ : Fin x.2.1.length := ⟨0, hlen⟩
  have hstep : ∀ i j, Relation.TransGen (Prec x.2.2.2.1) i j → σ i s₀ < σ j s₀ := by
    intro i j hij
    induction hij with
    | single hp => exact ((a i s₀).2 _ s₀).2.2 hp
    | tail _ hp ih => exact ih.trans (((a _ s₀).2 _ s₀).2.2 hp)
  refine ⟨⟨hw, (unit_iff hs).mp hu, ha, fun j hj => (hstep j j hj).false⟩, σ,
    ⟨⟨fun i s hs' => ((a i s).2 i ⟨s.1 + 1, hs'⟩).1 rfl
      (Nat.lt_succ_self _), ?_⟩, ?_⟩,
    fun i => (finish_iff σ i _).mpr fun s => (a i s).1⟩
  · intro i s j t ne he
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using ((a i s).2 j t).2.1 ne he
  · exact fun i j hij t => (finish_iff σ i _).mpr fun s => ((a i s).2 j t).2.2 hij

def indicesOf (N : ℕ) : Indices :=
  (List.range (N + 1), (List.range N).map fun k => List.replicate k 0)

omit [BitstringEncoding A] in
theorem covers_indicesOf {xs : List A} {N : ℕ} (h : xs.length ≤ N) :
    Covers (indicesOf N) xs := by
  refine ⟨List.mem_range.mpr (by omega), fun n hn h0 => ?_⟩
  have hn' := List.mem_range.mp hn
  refine ⟨n - 1, List.mem_range.mpr (by omega), List.replicate (n - 1) 0,
    List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, ?_⟩
  simp only [List.length_cons, List.length_replicate]
  omega

def tableOf (x : Input) (σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ) : Table :=
  List.ofFn fun i => List.ofFn fun s => σ i s

theorem cell_tableOf (x : Input) (σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ)
    (i : Fin x.2.2.1.length) (s : Fin x.2.1.length) :
    cell (tableOf x σ) i s = σ i s := by
  simp [cell, tableOf]

private theorem complete {x : Input} (hw : WellFormed x)
    {σ : Fin x.2.2.1.length → Fin x.2.1.length → ℕ}
    (hs : IsMPTPrecedenceSchedule x.2.1 x.2.2.2.1 σ)
    (hk : ∀ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) :
    Accept (· < ·) x (indicesOf (x.2.1.length + x.2.2.1.length), tableOf x σ) := by
  have cs : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.1 :=
    covers_indicesOf (by omega)
  have cr : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.2.1 :=
    covers_indicesOf (by omega)
  obtain ⟨hm, hu, ha, -⟩ := hw
  refine ⟨cs, cr, (stage_iff cs x.1).mpr hm, (unit_iff cs).mpr hu, ha,
    (schedule_iff (· < ·) x _ cs cr).mpr fun i s => ?_⟩
  obtain ⟨⟨hchain, hconf⟩, hprec⟩ := hs
  simp only [cell_tableOf]
  refine ⟨(finish_iff σ i _).mp (hk i) s, fun j t => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl hst
    exact chain_lt σ hchain i hst
  · intro ne he
    simpa only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] using hconf i s j t ne he
  · intro hp
    exact (finish_iff σ i _).mp (hprec i j hp t) s

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem size_decodeNat_le (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      i.2.2.2.2.size ≤ x.length := by
  obtain ⟨m, S, R, P, K⟩ := i
  obtain ⟨Mp, r₁, rfl, hM, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Sp, r₂, rfl, hS, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Rp, r₃, rfl, hR, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Pp, Kp, rfl, -, hK⟩ := decoded_pair_parts hr₃
  have h₁ := size_decodeNat_le Mp
  have h₂ := decoded_list_length_le hS
  have h₃ := decoded_list_length_le hR
  have h₄ := size_decodeNat_le Kp
  rw [natRead hM] at h₁
  rw [natRead hK] at h₄
  simp only [List.length_append, length_delimit]
  omega

open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self) in
theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ) (hk : ∀ j s, σ j s < i.2.2.2.2) :
    (bitEncode ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ) : Cert)).length ≤
      80 * (x.length + 1) ^ 3 := by
  obtain ⟨hm, hr, hn, hK⟩ := input_bounds hx
  have hcell : ∀ j s, (bitEncode (σ j s)).length ≤ x.length + 1 := by
    intro j s
    rw [BinaryNatEncoding.length_bitEncode]
    have h₁ := Nat.size_le_size (hk j s).le
    omega
  have hrow : ∀ row ∈ tableOf i σ,
      (bitEncode row).length ≤ (x.length + 1) * (7 * (x.length + 1)) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (length_bitEncode_list_le (m := x.length + 1) fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hcell j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have htab : (bitEncode (tableOf i σ)).length ≤
      (x.length + 1) * (15 * (x.length + 1) ^ 2) := by
    refine (length_bitEncode_list_le hrow).trans ?_
    rw [tableOf, List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have hu₁ : (bitEncode (List.range (i.2.1.length + i.2.2.1.length + 1))).length ≤
      (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (length_bitEncode_list_le (m := 2 * (x.length + 1)) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have := size_le_self k
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₂ : (bitEncode ((List.range (i.2.1.length + i.2.2.1.length)).map
      fun k => List.replicate k 0)).length ≤ (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (length_bitEncode_list_le (m := 2 * (x.length + 1)) fun l hl => ?_).trans ?_
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
      refine (length_bitEncode_list_le (m := 0) fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
      · have := List.mem_range.mp hk'
        simp only [List.length_replicate]
        omega
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  simp only [indicesOf, length_bitEncode_prod]
  have h₃ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem verifier_exists_of_testRel (testRel : TestRel rel) :
    ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept rel i c := by
  obtain ⟨r, hr, hs⟩ := acceptTest rel testRel
  have hll : PolyDecodable (List (List ℕ)) :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hdec : PolyDecodable (Input × Cert) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hll
      (polyDecodable_prod hll (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat))))
      (polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat) hll) hll)
  refine ⟨fun q => (bitDecode (α := Input × Cert) (delimit q.1 ++ q.2)).isSome &&
    r (delimit q.1 ++ q.2), ?_, fun x w => ⟨fun h => ?_, ?_⟩⟩
  · have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hy := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
    refine polyFromRaw (IsPolyTime.combine Bool.and (hdec _ hy) (hy.comp hr)) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨i, c⟩, he⟩, hrt⟩ := h
    have hf := decode_pair_fields he
    simp only [firstFrame_delimit, afterFrame_delimit] at hf
    exact ⟨i, c, hf.1, hf.2, (hs he).mp hrt⟩
  · rintro ⟨i, c, hi, hc, ha⟩
    have he : bitDecode (α := Input × Cert) (delimit x ++ w) = some (i, c) := by
      simp [GraphColoring.Verification.Top.decode_delimit_append, hi, hc]
    simp [he, (hs he).mpr ha]

private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept (· < ·) i c :=
  verifier_exists_of_testRel (· < ·) @Checks.lt

end Helpers

/-- **`FMPT|prec; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopPrecedenceMakespan_mem_NP :
    multiprocessorTaskFlowShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, hx, hiff]
  | some i =>
    simp only [multiprocessorTaskFlowShopPrecedenceMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hk⟩
      refine ⟨bitEncode ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ) : Cert),
        ?_, (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hw hs hk⟩⟩
      simpa using cert_length_le hx σ fun j s => (finish_iff σ j _).mp (hk j) s
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hi'] at hx
      cases hx
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
