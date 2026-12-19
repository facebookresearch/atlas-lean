/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Membership in NP for `OMPM|prec; p_ij = 1|ΣC_i`

`multipurposeOpenShopPrecedenceTotalCompletionTime_mem_NP` uses a certificate with three parts:
a list of indices with unary counts, so that the verifier can quantify over all jobs and stages by
scanning explicitly encoded lists; a table of start times and machines, one row per job and one
entry per stage; and a list of pairs `(j, t)` that contains every pair with `t < C_j` and is no
longer than the bound `K`, which bounds the total completion time `Σ_j C_j` without arithmetic on
binary numbers. A feasible schedule yields such a certificate after each start time is replaced by
its rank among all start times, which keeps all compressed start times below `n · r`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MultipurposeFlowShopPrecedenceMakespan (MultipurposeFlowShopPrecedenceMakespanInstance
  WellFormed Job Stage completionTime StagesWellFormed PrecedenceWellFormed Prec)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule)

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Computability (decodeNat)

private abbrev Bits := List Bool
private abbrev Input := MultipurposeFlowShopPrecedenceMakespanInstance
private abbrev Indices := List ℕ × List (List ℕ)
private abbrev Table := List (List (ℕ × ℕ))
private abbrev Tokens := List (ℕ × ℕ)
private abbrev Cert := Indices × Table × Tokens

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

/-- A polynomial-time reader works on every successful decoding of its argument. -/
private def Read (f : E → A) : Prop :=
  ∃ r : Bits → Bits, IsPolyTime r ∧ ∀ x e, bitDecode x = some e → bitDecode (r x) = some (f e)

/-- A polynomial-time test on the decoded context. -/
private def Test (p : E → Prop) : Prop :=
  ∃ r : Bits → Bool, IsPolyTime r ∧ ∀ x e, bitDecode x = some e → (r x = true ↔ p e)

private theorem polyIdentity : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime _⟩

private theorem selfRead : Read (fun e : E => e) :=
  ⟨id, polyIdentity, fun _ _ h => h⟩

private theorem constantRead (a : A) : Read (fun _ : E => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Read.left {f : E → A × B} (h : Read f) : Read (fun e => (f e).1) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨_, hr.comp polyFirstFrame, fun x e he => (decode_pair_fields (hs x e he)).1⟩

private theorem Read.right {f : E → A × B} (h : Read f) : Read (fun e => (f e).2) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨_, hr.comp polyAfterFrame, fun x e he => (decode_pair_fields (hs x e he)).2⟩

private theorem Read.up {f : E → A} (h : Read f) : Read (fun e : E × B => f e.1) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨_, polyFirstFrame.comp hr, fun _ _ he => hs _ _ (decode_pair_fields he).1⟩

private theorem Test.both {p q : E → Prop} (h : Test p) (k : Test q) :
    Test (fun e => p e ∧ q e) := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨s, ht, hu⟩ := k
  refine ⟨_, IsPolyTime.combine Bool.and hr ht, fun x e he => ?_⟩
  simp only [Bool.and_eq_true, hs x e he, hu x e he]

private theorem Test.neg {p : E → Prop} (h : Test p) : Test (fun e => ¬ p e) := by
  obtain ⟨r, hr, hs⟩ := h
  exact ⟨_, polyNotB hr, fun x e he => by simp [← hs x e he]⟩

private theorem Test.imp {p q : E → Prop} (h : Test p) (k : Test q) :
    Test (fun e => p e → q e) := by
  classical
  simpa only [not_and, not_not] using (h.both k.neg).neg

private theorem Read.all {f : E → List A} (h : Read f) {p : E × A → Prop} (k : Test p) :
    Test (fun e => ∀ a ∈ f e, p (e, a)) := by
  classical
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨s, ht, hu⟩ := k
  let P := fun x y => s (delimit x ++ y)
  have hp : IsPolyTime fun x => P (firstFrame x) (afterFrame x) :=
    (polyPack polyFirstFrame polyAfterFrame).comp ht
  refine ⟨_, polyAllF (P := P) hp polyIdentity hr, fun x e he => ?_⟩
  rw [allF_decode (Q := fun a => decide (p (e, a))) (hs x e he)]
  · simp
  intro y a ha
  have hd : bitDecode (delimit x ++ y) = some (e, a) := by
    change (match undelimit (delimit x ++ y) with
      | none => none
      | some (u, v) => match bitDecode u, bitDecode v with
        | some b, some c => some (b, c)
        | _, _ => none) = some (e, a)
    simp [he, ha]
  exact Bool.eq_iff_iff.mpr ((hu _ _ hd).trans (by simp))

private theorem Read.any {f : E → List A} (h : Read f) {p : E × A → Prop} (k : Test p) :
    Test (fun e => ∃ a ∈ f e, p (e, a)) := by
  classical
  simpa only [not_forall, exists_prop, not_not] using (h.all k.neg).neg

private theorem natRead {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem Read.lt {f g : E → ℕ} (h : Read f) (k : Read g) :
    Test (fun e => f e < g e) := by
  obtain ⟨_, hr, hs⟩ := h
  obtain ⟨_, ht, hu⟩ := k
  exact ⟨_, polyNatLt hr ht, fun x e he => by simp [natRead (hs x e he), natRead (hu x e he)]⟩

private theorem Read.eqN {f g : E → ℕ} (h : Read f) (k : Read g) :
    Test (fun e => f e = g e) := by
  obtain ⟨_, hr, hs⟩ := h
  obtain ⟨_, ht, hu⟩ := k
  exact ⟨_, polyNatEq hr ht, fun x e he => by simp [natRead (hs x e he), natRead (hu x e he)]⟩

private theorem Read.below {f : E → ℕ} {g : E → List A} (h : Read f) (k : Read g) :
    Test (fun e => f e < (g e).length) := by
  obtain ⟨_, hr, hs⟩ := h
  obtain ⟨_, ht, hu⟩ := k
  exact ⟨_, polyFrameLt hr ht, fun x e he => by
    simp [frameLt_decode (hu x e he), natRead (hs x e he)]⟩

private theorem Read.count {f : E → List A} {g : E → ℕ} (h : Read f) (k : Read g) :
    Test (fun e => (f e).length = g e) := by
  obtain ⟨_, hr, hs⟩ := h
  obtain ⟨_, ht, hu⟩ := k
  exact ⟨_, polyFrameCountEq ht hr, fun x e he => by
    simp [frameCountEq_decode (hs x e he), natRead (hu x e he)]⟩

private theorem Read.lookup {f : E → List A} {g : E → ℕ} (h : Read f) (k : Read g) (d : A) :
    Read (fun e => (f e).getD (g e) d) := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨s, ht, hu⟩ := k
  refine ⟨_, polyIte (polyFrameLt ht hr) (polyFrameAt ht hr) (polyConst (bitEncode d)),
    fun x e he => ?_⟩
  dsimp only
  rw [frameLt_decode (hs x e he), ← natRead (hu x e he)]
  by_cases hj : decodeNat (s x) < (f e).length
  · simp only [hj, decide_true, ite_true, List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (hs x e he) hj
  · simp [hj, List.getD, bitDecode_bitEncode]

private theorem Read.more {f : E → List ℕ} (h : Read f) :
    Read (fun e => 0 :: f e) := by
  obtain ⟨r, hr, hs⟩ := h
  refine ⟨_, polyPack (polyConst []) hr, fun x e he => ?_⟩
  have hd := hs x e he
  change (undelimitBlocks (r x)).bind (List.mapM bitDecode) = some (f e) at hd
  obtain ⟨bs, hb, ha⟩ := Option.bind_eq_some_iff.mp hd
  change (undelimitBlocks (false :: r x)).bind (List.mapM bitDecode) = some (0 :: f e)
  have hh : undelimitBlocks (false :: r x) = some ([] :: bs) := by
    change Option.map ([] :: ·) (undelimitBlocks (r x)) = _
    rw [hb]
    rfl
  rw [hh, Option.bind_some, List.mapM_cons, ha]
  rfl

private theorem lastRead : Read (fun e : E × A => e.2) := selfRead.right

private theorem Read.member {f : E → ℕ} {g : E → List ℕ} (h : Read f) (k : Read g) :
    Test (fun e => f e ∈ g e) := by
  simpa using k.any (lastRead.eqN h.up)

private theorem Read.edge {f g : E → ℕ} {l : E → List (ℕ × ℕ)}
    (h : Read f) (k : Read g) (t : Read l) :
    Test (fun e => (f e, g e) ∈ l e) := by
  have v : Read (fun e : E × (ℕ × ℕ) => e.2) := lastRead
  simpa [Prod.exists, and_assoc] using
    t.any ((v.left.eqN h.up).both (v.right.eqN k.up))

private def Covers (u : Indices) (xs : List A) : Prop :=
  xs.length ∈ u.1 ∧ ∀ n ∈ u.1, n ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
    l.length = m ∧ (0 :: l).length = n

private theorem Read.covers {f : E → Indices} {g : E → List A} (h : Read f) (k : Read g) :
    Test (fun e => Covers (f e) (g e)) := by
  have v : Read (fun e : E × ℕ => e.2) := lastRead
  have w : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have l : Read (fun e : ((E × ℕ) × ℕ) × List ℕ => e.2) := lastRead
  have a := h.left.any (k.up.count v)
  have b := h.left.all ((v.eqN (constantRead 0)).neg.imp (h.left.up.any
    (h.right.up.up.any ((l.count w.up).both (l.more.count v.up.up)))))
  simpa [Covers] using a.both b

private def Loop (u : Indices) (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ u.1, n < xs.length → p n

private theorem Read.loop {f : E → Indices} {g : E → List A} {p : E × ℕ → Prop}
    (h : Read f) (k : Read g) (a : Test p) :
    Test (fun e => Loop (f e) (g e) (fun n => p (e, n))) :=
  h.left.all ((lastRead.below k.up).imp a)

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

private def Different (l r : List ℕ) : Prop :=
  ¬ ((∀ n ∈ l, n ∈ r) ∧ ∀ n ∈ r, n ∈ l)

private theorem Read.different {f g : E → List ℕ} (h : Read f) (k : Read g) :
    Test (fun e => Different (f e) (g e)) :=
  ((h.all (lastRead.member k.up)).both (k.all (lastRead.member h.up))).neg

private def Stages (u : Indices) (m : ℕ) (xs : List (List ℕ)) : Prop :=
  0 < xs.length ∧ (∀ l ∈ xs, 0 < l.length ∧ ∀ n ∈ l, n < m) ∧
    Loop u xs fun i => Loop u xs fun j => i ≠ j →
      Different (xs.getD i []) (xs.getD j [])

private theorem stageTest {f : E → Indices} {g : E → ℕ} {l : E → List (List ℕ)}
    (h : Read f) (k : Read g) (t : Read l) :
    Test (fun e => Stages (f e) (g e) (l e)) := by
  have v : Read (fun e : E × List ℕ => e.2) := lastRead
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have a := t.all (((constantRead 0).below v).both (v.all (lastRead.lt k.up.up)))
  have b := h.loop t (h.up.loop t.up ((i.up.eqN j).neg.imp
    ((t.up.up.lookup i.up []).different (t.up.up.lookup j []))))
  exact ((constantRead 0).below t).both (a.both b)

private def JobsCheck (u : Indices) (x : Input) : Prop :=
  ∀ job ∈ x.2.2.1, (∀ n ∈ u.1, x.2.1.length = n → job.length = n) ∧ ∀ p ∈ job, p = 1

private theorem jobsTest {f : E → Indices} {g : E → Input} (h : Read f) (x : Read g) :
    Test (fun e => JobsCheck (f e) (g e)) := by
  have v : Read (fun e : E × List ℕ => e.2) := lastRead
  have n : Read (fun e : (E × List ℕ) × ℕ => e.2) := lastRead
  exact x.right.right.left.all ((h.up.left.all ((x.up.up.right.left.count n).imp
    (v.up.count n))).both (v.all (lastRead.eqN (constantRead 1))))

private theorem jobs_iff {u : Indices} {x : Input} (hs : Covers u x.2.1) :
    JobsCheck u x ↔ ∀ job ∈ x.2.2.1, job.length = x.2.1.length ∧ ∀ p ∈ job, p = 1 := by
  constructor
  · intro h job hj
    exact ⟨(h job hj).1 _ hs.1 rfl, (h job hj).2⟩
  · intro h job hj
    refine ⟨fun n _ hn => ?_, (h job hj).2⟩
    rw [← hn]
    exact (h job hj).1

private def OrderCheck (u : Indices) (xs : List A) (es : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ es, p.1 < xs.length ∧ p.2 < xs.length) ∧
    (Loop u xs fun i => (i, i) ∉ es) ∧
    Loop u xs fun i => Loop u xs fun j => Loop u xs fun k =>
      (i, j) ∈ es → (j, k) ∈ es → (i, k) ∈ es

private theorem orderTest {f : E → Indices} {g : E → List A} {l : E → List (ℕ × ℕ)}
    (h : Read f) (k : Read g) (t : Read l) :
    Test (fun e => OrderCheck (f e) (g e) (l e)) := by
  have p : Read (fun e : E × (ℕ × ℕ) => e.2) := lastRead
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have r : Read (fun e : ((E × ℕ) × ℕ) × ℕ => e.2) := lastRead
  have a := t.all ((p.left.below k.up).both (p.right.below k.up))
  have b := h.loop k (i.edge i t.up).neg
  have c := (i.up.up.edge j.up t.up.up.up).imp ((j.up.edge r t.up.up.up).imp
    (i.up.up.edge r t.up.up.up))
  exact a.both (b.both (h.loop k (h.up.loop k.up (h.up.up.loop k.up.up c))))

private def cell (z : Table) (i s : ℕ) : ℕ × ℕ :=
  (z.getD i []).getD s (0, 0)

private theorem Read.cellAt {f : E → Table} {a b : E → ℕ}
    (h : Read f) (i : Read a) (s : Read b) :
    Read (fun e => cell (f e) (a e) (b e)) :=
  (h.lookup i []).lookup s (0, 0)


private def LocalCheck (x : Input) (z : Table) (i s : ℕ) : Prop :=
  (cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.getD s []

private theorem localTest {f : E → Input} {g : E → Table} {a b : E → ℕ}
    (x : Read f) (z : Read g) (i : Read a) (s : Read b) :
    Test (fun e => LocalCheck (f e) (g e) (a e) (b e)) := by
  have c := z.cellAt i s
  exact (c.right.lt x.left).both (c.right.member (x.right.left.lookup s []))

private def PairCheck (x : Input) (z : Table) (i s j t : ℕ) : Prop :=
  (i = j → s ≠ t → (cell z i s).1 ≠ (cell z j t).1) ∧
    (¬ (i = j ∧ s = t) → (cell z i s).2 = (cell z j t).2 →
      (cell z i s).1 ≠ (cell z j t).1) ∧
    ((i, j) ∈ x.2.2.2.1 → (cell z i s).1 < (cell z j t).1)

private theorem pairTest {f : E → Input} {g : E → Table} {a b c d : E → ℕ}
    (x : Read f) (z : Read g) (i : Read a) (s : Read b) (j : Read c) (t : Read d) :
    Test (fun e => PairCheck (f e) (g e) (a e) (b e) (c e) (d e)) := by
  have u := z.cellAt i s
  have v := z.cellAt j t
  have ne := (u.left.eqN v.left).neg
  exact ((i.eqN j).imp ((s.eqN t).neg.imp ne)).both
    ((((i.eqN j).both (s.eqN t)).neg.imp ((u.right.eqN v.right).imp ne)).both
      ((i.edge j x.right.right.right.left).imp (u.left.lt v.left)))

private def Schedule (x : Input) (u : Indices) (z : Table) : Prop :=
  Loop u x.2.2.1 fun i => Loop u x.2.1 fun s =>
    LocalCheck x z i s ∧ Loop u x.2.2.1 fun j => Loop u x.2.1 fun t => PairCheck x z i s j t

private theorem scheduleTest {f : E → Input} {g : E → Indices} {l : E → Table}
    (x : Read f) (h : Read g) (z : Read l) :
    Test (fun e => Schedule (f e) (g e) (l e)) := by
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have s : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have j : Read (fun e : ((E × ℕ) × ℕ) × ℕ => e.2) := lastRead
  have t : Read (fun e : (((E × ℕ) × ℕ) × ℕ) × ℕ => e.2) := lastRead
  have p := pairTest x.up.up.up.up z.up.up.up.up i.up.up.up s.up.up j.up t
  have q := localTest x.up.up z.up.up i.up s
  have r := x.right.right.left
  have m := x.right.left
  exact h.loop r (h.up.loop m.up (q.both (h.up.up.loop r.up.up
    (h.up.up.up.loop m.up.up.up p))))

/-- The listed pairs are closed under decreasing the time by one and number at most `K`.
They include the job and start time of every operation visited by `Loop`. The two `Covers`
clauses of `Accept` ensure that all operations are visited. -/
private def TokenCheck (x : Input) (u : Indices) (z : Table) (P : Tokens) : Prop :=
  (∀ q ∈ P, q.2 ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
      l.length = m ∧ (0 :: l).length = q.2 ∧ (q.1, m) ∈ P) ∧
    (Loop u x.2.2.1 fun i => Loop u x.2.1 fun s => (i, (cell z i s).1) ∈ P) ∧
    ¬ x.2.2.2.2 < P.length

private theorem tokenTest {f : E → Input} {g : E → Indices} {l : E → Table} {p : E → Tokens}
    (x : Read f) (h : Read g) (z : Read l) (t : Read p) :
    Test (fun e => TokenCheck (f e) (g e) (l e) (p e)) := by
  have q : Read (fun e : E × (ℕ × ℕ) => e.2) := lastRead
  have m : Read (fun e : (E × (ℕ × ℕ)) × ℕ => e.2) := lastRead
  have k : Read (fun e : ((E × (ℕ × ℕ)) × ℕ) × List ℕ => e.2) := lastRead
  have a := t.all ((q.right.eqN (constantRead 0)).neg.imp (h.up.left.any (h.up.up.right.any
    ((k.count m.up).both ((k.more.count q.up.up.right).both
      (q.up.up.left.edge m.up t.up.up.up))))))
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have s : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have b := h.loop x.right.right.left (h.up.loop x.up.right.left
    (i.up.edge (z.up.up.cellAt i.up s).left t.up.up))
  have c := (x.right.right.right.right.below t).neg
  exact a.both (b.both c)

private def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.2.1 ∧ Covers w.1 x.2.2.1 ∧ Stages w.1 x.1 x.2.1 ∧ JobsCheck w.1 x ∧
    OrderCheck w.1 x.2.2.1 x.2.2.2.1 ∧ Schedule x w.1 w.2.1 ∧ TokenCheck x w.1 w.2.1 w.2.2

private theorem acceptTest : Test (fun e : Input × Cert => Accept e.1 e.2) := by
  have x : Read (fun e : Input × Cert => e.1) := selfRead.left
  have w : Read (fun e : Input × Cert => e.2) := lastRead
  have u := w.left
  have m := x.right.left
  have r := x.right.right.left
  exact (u.covers m).both ((u.covers r).both ((stageTest u x.left m).both
    ((jobsTest u x).both ((orderTest u r x.right.right.right.left).both
      ((scheduleTest x u w.right.left).both (tokenTest x u w.right.left w.right.right))))))

private theorem stage_iff {u : Indices} {xs : List (List ℕ)} (h : Covers u xs) (m : ℕ) :
    Stages u m xs ↔ StagesWellFormed m xs ∧ ∀ l ∈ xs, l ≠ [] := by
  have hd (l r : List ℕ) : Different l r ↔ l.toFinset ≠ r.toFinset := by
    simp only [Different, ne_eq, Finset.Subset.antisymm_iff, Finset.subset_iff,
      List.mem_toFinset]
  simp only [Stages, loop_iff h, List.getD_eq_getElem _ _ (Fin.isLt _), hd,
    StagesWellFormed, List.length_pos_iff, List.nodup_iff_injective_get]
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨ha, fun l hl => (hb l hl).2, ?_⟩, fun l hl => (hb l hl).1⟩
    intro i j he
    by_contra ne
    have hi : i.val < xs.length := by simpa using i.isLt
    have hj : j.val < xs.length := by simpa using j.isLt
    apply hc ⟨_, hi⟩ ⟨_, hj⟩ (fun e => ne (Fin.ext e))
    simpa [List.get_eq_getElem] using he
  · rintro ⟨⟨ha, hb, hc⟩, hd'⟩
    refine ⟨ha, fun l hl => ⟨hd' l hl, hb l hl⟩, ?_⟩
    intro i j ne he
    have hi : i.val < (xs.map List.toFinset).length := by simp
    have hj : j.val < (xs.map List.toFinset).length := by simp
    have hij := hc (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) (by simpa [List.get_eq_getElem] using he)
    exact ne (by simpa [Fin.ext_iff] using hij)

private theorem wellFormed_iff (x : Input) {u : Indices}
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Stages u x.1 x.2.1 ∧ JobsCheck u x ∧ OrderCheck u x.2.2.1 x.2.2.2.1 ↔ WellFormed x := by
  simp only [stage_iff hs, jobs_iff hs, OrderCheck, loop_iff hr, WellFormed,
    PrecedenceWellFormed]
  constructor
  · rintro ⟨⟨a, b⟩, c, d, e, f⟩
    exact ⟨a, b, c, d, { irrefl := e, trans := f }⟩
  · rintro ⟨a, b, c, d, f⟩
    exact ⟨⟨a, b⟩, c, d, f.irrefl, f.trans⟩

private theorem unit_disjoint (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  simp only [Finset.disjoint_left, Finset.mem_Ico]
  constructor
  · intro h he
    exact h (a := a) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩
  · rintro h n ⟨_, _⟩ ⟨_, _⟩
    omega

private theorem finish_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (d : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ d ↔ ∀ s, σ j s < d := by
  simp [completionTime, Finset.sup_le_iff]


private theorem schedule_iff (x : Input) {u : Indices} (z : Table)
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Schedule x u z ↔ ∀ i : Job x, ∀ s : Stage x,
      ((cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.get s) ∧
      ∀ j : Job x, ∀ t : Stage x,
        (i = j → s ≠ t → (cell z i s).1 ≠ (cell z j t).1) ∧
        ((i, s) ≠ (j, t) → (cell z i s).2 = (cell z j t).2 →
          (cell z i s).1 ≠ (cell z j t).1) ∧
        (Prec x.2.2.2.1 i j → (cell z i s).1 < (cell z j t).1) := by
  simp only [Schedule, loop_iff hr, loop_iff hs, LocalCheck, PairCheck, Prec,
    List.get_eq_getElem, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, ne_eq, Prod.mk.injEq]

private theorem token_down {u : Indices} {P : Tokens}
    (h : ∀ q ∈ P, q.2 ≠ 0 → ∃ m ∈ u.1, ∃ l ∈ u.2,
      l.length = m ∧ (0 :: l).length = q.2 ∧ (q.1, m) ∈ P) :
    ∀ k j t, (j, t + k) ∈ P → (j, t) ∈ P := by
  intro k
  induction k with
  | zero => exact fun _ _ hp => hp
  | succ k ih =>
    intro j t hp
    obtain ⟨m, -, l, -, hl, he, hm⟩ := h _ hp (by dsimp only; omega)
    rw [List.length_cons, hl] at he
    have hmk : m = t + k := by
      dsimp only at he
      omega
    subst hmk
    exact ih j t hm

private theorem sum_le_length {n r : ℕ} (σ : Fin n → Fin r → ℕ) (P : Tokens)
    (h : ∀ (j : Fin n) (t : ℕ), t < completionTime (fun _ _ => 1) σ j → ((j : ℕ), t) ∈ P) :
    ∑ j, completionTime (fun _ _ => 1) σ j ≤ P.length := by
  classical
  calc ∑ j, completionTime (fun _ _ => 1) σ j
      = ∑ j, (Finset.range (completionTime (fun _ _ => 1) σ j)).card := by simp
    _ = (Finset.univ.sigma fun j => Finset.range (completionTime (fun _ _ => 1) σ j)).card :=
      (Finset.card_sigma _ _).symm
    _ ≤ P.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => ((p.1 : ℕ), p.2)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
        rw [Finset.mem_coe, List.mem_toFinset]
        exact h p.1 p.2 hp.2
      · intro p _ q _ he
        simp only [Prod.mk.injEq] at he
        exact Sigma.ext (Fin.ext he.1) (heq_of_eq he.2)
    _ ≤ P.length := List.toFinset_card_le P

private theorem lt_completion {n r : ℕ} {σ : Fin n → Fin r → ℕ} {j : Fin n} {t : ℕ}
    (h : t < completionTime (fun _ _ => 1) σ j) : ∃ s, t ≤ σ j s := by
  unfold completionTime at h
  obtain ⟨s, -, hs⟩ := Finset.lt_sup_iff.mp h
  exact ⟨s, Nat.lt_succ_iff.mp hs⟩

private theorem token_sound {x : Input} {u : Indices} {z : Table} {P : Tokens}
    (hr : Covers u x.2.2.1) (hs : Covers u x.2.1) (h : TokenCheck x u z P) :
    ∑ j : Job x, completionTime (fun _ _ => 1)
      (fun (i : Job x) (s : Stage x) => (cell z i s).1) j ≤ x.2.2.2.2 := by
  obtain ⟨hd, hb, hc⟩ := h
  simp only [loop_iff hr, loop_iff hs] at hb
  refine (sum_le_length _ P fun j t ht => ?_).trans (not_lt.mp hc)
  obtain ⟨s, hts⟩ := lt_completion ht
  have hts' : t ≤ (cell z j s).1 := hts
  have hm : ((j : ℕ), t + ((cell z j s).1 - t)) ∈ P := by
    rw [Nat.add_sub_cancel' hts']
    exact hb j s
  exact token_down hd _ _ _ hm

private theorem sound {x : Input} {w : Cert} (h : Accept x w) :
    WellFormed x ∧ MultipurposeOpenShopPrecedenceTotalCompletionTimeFeasible x := by
  obtain ⟨hs, hr, hm, hj, ho, hz, ht⟩ := h
  have a := (schedule_iff x w.2.1 hs hr).mp hz
  refine ⟨(wellFormed_iff x hs hr).mp ⟨hm, hj, ho⟩, fun i s => (cell w.2.1 i s).1,
    fun i s => ⟨(cell w.2.1 i s).2, (a i s).1.1⟩,
    ⟨⟨fun i s => (a i s).1.2, ?_, ?_⟩, ?_⟩, token_sound hr hs ht⟩
  · exact fun i s s' ne => (unit_disjoint _ _).mpr (((a i s).2 i s').1 rfl ne)
  · exact fun i s j t ne he =>
      (unit_disjoint _ _).mpr (((a i s).2 j t).2.1 ne (congrArg Fin.val he))
  · exact fun i j hij t => (finish_iff _ i _).mpr fun s => ((a i s).2 j t).2.2 hij

private def indicesOf (N : ℕ) : Indices :=
  (List.range (N + 1), (List.range N).map fun k => List.replicate k 0)

omit [BitstringEncoding A] in
private theorem covers_indicesOf {xs : List A} {N : ℕ} (h : xs.length ≤ N) :
    Covers (indicesOf N) xs := by
  refine ⟨List.mem_range.mpr (by omega), fun n hn h0 => ?_⟩
  have hn' := List.mem_range.mp hn
  refine ⟨n - 1, List.mem_range.mpr (by omega), List.replicate (n - 1) 0,
    List.mem_map.mpr ⟨n - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, ?_⟩
  simp only [List.length_cons, List.length_replicate]
  omega

private def tableOf (x : Input) (σ : Job x → Stage x → ℕ) (a : Job x → Stage x → Fin x.1) :
    Table :=
  List.ofFn fun i => List.ofFn fun s => (σ i s, (a i s : ℕ))

private theorem cell_tableOf (x : Input) (σ : Job x → Stage x → ℕ)
    (a : Job x → Stage x → Fin x.1) (i : Job x) (s : Stage x) :
    cell (tableOf x σ a) i s = (σ i s, (a i s : ℕ)) := by
  simp [cell, tableOf]

/-- The number of values of `S` below `v`. -/
private def startRank (S : Finset ℕ) (v : ℕ) : ℕ := (S.filter (· < v)).card

private theorem startRank_le (S : Finset ℕ) (v : ℕ) : startRank S v ≤ v := by
  calc startRank S v ≤ (Finset.range v).card := Finset.card_le_card fun y hy => by
        rw [Finset.mem_filter] at hy
        exact Finset.mem_range.mpr hy.2
    _ = v := Finset.card_range v

private theorem startRank_lt_card {S : Finset ℕ} {v : ℕ} (hv : v ∈ S) :
    startRank S v < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, hv, lt_irrefl v⟩)

private theorem startRank_lt {S : Finset ℕ} {v w : ℕ} (hv : v ∈ S) (h : v < w) :
    startRank S v < startRank S w := by
  have sub : S.filter (· < v) ⊆ S.filter (· < w) := fun y hy => by
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, hy.2.trans h⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩, fun hm => lt_irrefl v (Finset.mem_filter.mp hm).2⟩)

/-- Each start time replaced by its rank among all start times. -/
private def compress {n r : ℕ} (σ : Fin n → Fin r → ℕ) (i : Fin n) (s : Fin r) : ℕ :=
  startRank (Finset.univ.image fun p : Fin n × Fin r => σ p.1 p.2) (σ i s)

private theorem mem_starts {n r : ℕ} (σ : Fin n → Fin r → ℕ) (i : Fin n) (s : Fin r) :
    σ i s ∈ Finset.univ.image fun p : Fin n × Fin r => σ p.1 p.2 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ (i, s))

private theorem compress_lt {n r : ℕ} (σ : Fin n → Fin r → ℕ) {i j : Fin n} {s t : Fin r}
    (h : σ i s < σ j t) : compress σ i s < compress σ j t :=
  startRank_lt (mem_starts σ i s) h

private theorem compress_ne {n r : ℕ} (σ : Fin n → Fin r → ℕ) {i j : Fin n} {s t : Fin r}
    (h : σ i s ≠ σ j t) : compress σ i s ≠ compress σ j t := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (compress_lt σ h).ne
  · exact (compress_lt σ h).ne'

private theorem compress_lt_mul {n r : ℕ} (σ : Fin n → Fin r → ℕ) (i : Fin n) (s : Fin r) :
    compress σ i s < n * r := by
  refine (startRank_lt_card (mem_starts σ i s)).trans_le (Finset.card_image_le.trans ?_)
  simp

private theorem completion_compress_le {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) (compress σ) j ≤ completionTime (fun _ _ => 1) σ j := by
  unfold completionTime
  exact Finset.sup_mono_fun fun s _ => Nat.add_le_add_right (startRank_le _ _) 1

private theorem completion_compress_le_mul {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) (compress σ) j ≤ n * r :=
  (finish_iff _ j _).mpr fun s => compress_lt_mul σ j s

/-- The pairs `(j, t)` with `t < C_j`. -/
private def tokenList {n r : ℕ} (σ : Fin n → Fin r → ℕ) : Tokens :=
  (List.ofFn fun j : Fin n =>
    (List.range (completionTime (fun _ _ => 1) σ j)).map fun t => ((j : ℕ), t)).flatten

private theorem mem_tokenList {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j t : ℕ) :
    (j, t) ∈ tokenList σ ↔ ∃ h : j < n, t < completionTime (fun _ _ => 1) σ ⟨j, h⟩ := by
  constructor
  · intro hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨t', ht', he⟩ := List.mem_map.mp hq
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i.isLt, List.mem_range.mp ht'⟩
  · rintro ⟨h, ht⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨⟨j, h⟩, rfl⟩,
      List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩

private theorem length_tokenList {n r : ℕ} (σ : Fin n → Fin r → ℕ) :
    (tokenList σ).length = ∑ j, completionTime (fun _ _ => 1) σ j := by
  simp [tokenList, List.sum_ofFn]

/-- The largest index in the index list, which covers the jobs, the stages, and all compressed
times. -/
private def bigN (x : Input) : ℕ := (x.2.1.length + 1) * (x.2.2.1.length + 1)

private theorem complete {x : Input} (hw : WellFormed x) {σ : Job x → Stage x → ℕ}
    {a : Job x → Stage x → Fin x.1}
    (hs : IsMPMOpenShopPrecedenceSchedule x.1 x.2.1 x.2.2.2.1 σ a)
    (hk : ∑ j, completionTime (fun _ _ => 1) σ j ≤ x.2.2.2.2) :
    Accept x (indicesOf (bigN x), tableOf x (compress σ) a, tokenList (compress σ)) := by
  have cs : Covers (indicesOf (bigN x)) x.2.1 :=
    covers_indicesOf (by simp only [bigN]; nlinarith)
  have cr : Covers (indicesOf (bigN x)) x.2.2.1 :=
    covers_indicesOf (by simp only [bigN]; nlinarith)
  have hN : x.2.2.1.length * x.2.1.length < bigN x := by
    simp only [bigN]
    nlinarith
  obtain ⟨hm, hj, ho⟩ := (wellFormed_iff x cs cr).mpr hw
  obtain ⟨⟨hμ, hjob, hmach⟩, hprec⟩ := hs
  have hz : Schedule x (indicesOf (bigN x)) (tableOf x (compress σ) a) := by
    refine (schedule_iff x _ cs cr).mpr fun i s => ?_
    simp only [cell_tableOf]
    refine ⟨⟨(a i s).isLt, hμ i s⟩, fun j t => ⟨?_, ?_, ?_⟩⟩
    · rintro rfl hst
      exact compress_ne σ ((unit_disjoint _ _).mp (hjob i s t hst))
    · intro ne he
      exact compress_ne σ ((unit_disjoint _ _).mp (hmach i s j t ne (Fin.ext he)))
    · intro hp
      exact compress_lt σ ((finish_iff σ i _).mp (hprec i j hp t) s)
  have ht : TokenCheck x (indicesOf (bigN x)) (tableOf x (compress σ) a)
      (tokenList (compress σ)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, t⟩ hq h0
      change t ≠ 0 at h0
      obtain ⟨hj', ht⟩ := (mem_tokenList _ j t).mp hq
      have hc := completion_compress_le_mul σ ⟨j, hj'⟩
      refine ⟨t - 1, List.mem_range.mpr (by omega), List.replicate (t - 1) 0,
        List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), rfl⟩, by simp, ?_,
        (mem_tokenList _ j (t - 1)).mpr ⟨hj', by omega⟩⟩
      change (0 :: List.replicate (t - 1) 0).length = t
      simp only [List.length_cons, List.length_replicate]
      omega
    · refine (loop_iff cr _).mpr fun i => (loop_iff cs _).mpr fun s => ?_
      rw [cell_tableOf]
      exact (mem_tokenList _ _ _).mpr ⟨i.isLt, (finish_iff (compress σ) i _).mp le_rfl s⟩
    · rw [length_tokenList, not_lt]
      exact (Finset.sum_le_sum fun j _ => completion_compress_le σ j).trans hk
  exact ⟨cs, cr, hm, hj, ho, hz, ht⟩

private theorem list_encode_le (l : List A) (c : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ c) :
    (bitEncode l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil =>
    change (0 : ℕ) ≤ _
    exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (by simp [hb])
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem pair_length (a : A) (b : B) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]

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

private theorem size_le_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self


private theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hk : ∑ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    (bitEncode ((indicesOf (bigN i), tableOf i (compress σ) a, tokenList (compress σ)) :
      Cert)).length ≤ 100 * (x.length + 1) ^ 5 := by
  obtain ⟨hm, hr, hn, hK⟩ := input_bounds hx
  have hM1 : 1 ≤ x.length + 1 := by omega
  have hNM : bigN i ≤ (x.length + 1) ^ 2 := by
    simp only [bigN, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hnr : i.2.2.1.length * i.2.1.length ≤ (x.length + 1) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hM2 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have hσ : ∀ j s, compress σ j s < i.2.2.2.2 := by
    intro j s
    have h1 := startRank_le (Finset.univ.image fun p : Job i × Stage i => σ p.1 p.2) (σ j s)
    have h2 := (finish_iff σ j _).mp le_rfl s
    have h3 : completionTime (fun _ _ => 1) σ j ≤ ∑ j, completionTime (fun _ _ => 1) σ j :=
      Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
    exact h1.trans_lt (by omega)
  have hpair : ∀ j s,
      (bitEncode ((compress σ j s, (a j s : ℕ)))).length ≤ 3 * (x.length + 1) := by
    intro j s
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le_size (hσ j s).le
    have h₂ := Nat.size_le_size (a j s).isLt.le
    dsimp only
    omega
  have hrow : ∀ row ∈ tableOf i (compress σ) a,
      (bitEncode row).length ≤ (x.length + 1) * (7 * (x.length + 1)) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_encode_le _ (3 * (x.length + 1)) fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hpair j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have htab : (bitEncode (tableOf i (compress σ) a)).length ≤
      (x.length + 1) * (15 * (x.length + 1) ^ 2) := by
    refine (list_encode_le _ _ hrow).trans ?_
    rw [tableOf, List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have hu₁ : (bitEncode (List.range (bigN i + 1))).length ≤
      ((x.length + 1) ^ 2 + 1) * (2 * (x.length + 1) ^ 2 + 1) := by
    refine (list_encode_le _ ((x.length + 1) ^ 2) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have := size_le_self k
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) le_rfl
  have hu₂ : (bitEncode ((List.range (bigN i)).map fun k => List.replicate k 0)).length ≤
      (x.length + 1) ^ 2 * (2 * (x.length + 1) ^ 2 + 1) := by
    refine (list_encode_le _ ((x.length + 1) ^ 2) fun l hl => ?_).trans ?_
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
      refine (list_encode_le _ 0 fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
      · have := List.mem_range.mp hk'
        simp only [List.length_replicate]
        omega
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul hNM le_rfl
  have htl : (tokenList (compress σ)).length ≤ (x.length + 1) ^ 3 := by
    rw [length_tokenList]
    calc ∑ j, completionTime (fun _ _ => 1) (compress σ) j
        ≤ ∑ _j : Job i, i.2.2.1.length * i.2.1.length :=
          Finset.sum_le_sum fun j _ => completion_compress_le_mul σ j
      _ = i.2.2.1.length * (i.2.2.1.length * i.2.1.length) := by simp
      _ ≤ (x.length + 1) * (x.length + 1) ^ 2 := Nat.mul_le_mul (by omega) hnr
      _ = (x.length + 1) ^ 3 := by ring
  have hte : ∀ q ∈ tokenList (compress σ), (bitEncode q).length ≤ 4 * (x.length + 1) ^ 2 := by
    rintro ⟨j, t⟩ hq
    obtain ⟨hj, ht⟩ := (mem_tokenList _ j t).mp hq
    have hc := completion_compress_le_mul σ ⟨j, hj⟩
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := size_le_self j
    have h₂ := size_le_self t
    dsimp only
    omega
  have htok : (bitEncode (tokenList (compress σ))).length ≤
      (x.length + 1) ^ 3 * (8 * (x.length + 1) ^ 2 + 1) :=
    (list_encode_le _ _ hte).trans (Nat.mul_le_mul htl (by omega))
  simp only [indicesOf, pair_length]
  have p4 : (x.length + 1) ^ 4 ≤ (x.length + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : (x.length + 1) ^ 3 ≤ (x.length + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have p0 : 1 ≤ (x.length + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem decode_delimit {x w : Bits} {e : E} {c : A} (he : bitDecode x = some e)
    (hc : bitDecode w = some c) : bitDecode (delimit x ++ w) = some (e, c) := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some b, some c => some (b, c)
      | _, _ => none) = some (e, c)
  simp [he, hc]

private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨r, hr, hs⟩ := acceptTest
  have hdec : PolyDecodable (Input × Cert) :=
    polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)) (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          polyDecodable_nat))))
      (polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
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
    exact ⟨i, c, hf.1, hf.2, (hs _ _ he).mp hrt⟩
  · rintro ⟨i, c, hi, hc, ha⟩
    have he : bitDecode (α := Input × Cert) (delimit x ++ w) = some (i, c) := decode_delimit hi hc
    simp [he, (hs _ _ he).mpr ha]


end Helpers

/-- **`OMPM|prec; p_ij = 1|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopPrecedenceTotalCompletionTime_mem_NP :
    multipurposeOpenShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 5, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [multipurposeOpenShopPrecedenceTotalCompletionTimeDec, hx, hiff]
  | some i =>
    simp only [multipurposeOpenShopPrecedenceTotalCompletionTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      refine ⟨bitEncode ((indicesOf (bigN i), tableOf i (compress σ) a,
        tokenList (compress σ)) : Cert), ?_,
        (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hw hs hk⟩⟩
      simpa using cert_length_le hx σ a hk
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopPrecedenceTotalCompletionTime
