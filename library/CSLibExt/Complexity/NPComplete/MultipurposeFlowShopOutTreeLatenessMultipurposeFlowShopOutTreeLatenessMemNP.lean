/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Membership in NP for the unit-time multipurpose flow shop with out-tree precedence and
maximum lateness

`multipurposeFlowShopOutTreeLateness_mem_NP` uses a table of start times and machines, one row
per job and one entry per stage. A second table lists indices with unary counts so the verifier
can quantify over all jobs and stages by scanning explicitly encoded lists. Every start time is
below `d_j + K`, so the binary start times form a certificate of polynomial length; the lateness
bound `C_j - d_j ≤ K` is checked on the positive and negative parts of the integers with
binary sums.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec PrecedenceWellFormed
  IsPrecedenceSchedule completionTime)

open MetaMathlibExt BitstringEncoding ComplexityTheory

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Computability (decodeNat)

private abbrev Bits := List Bool
private abbrev Input := MultipurposeFlowShopOutTreeLatenessInstance
private abbrev Indices := List ℕ × List (List ℕ)
private abbrev Table := List (List (ℕ × ℕ))
private abbrev Cert := Indices × Table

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

private theorem Read.cons {f : E → A} {g : E → List A} (h : Read f) (k : Read g) :
    Read (fun e => f e :: g e) := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨s, ht, hu⟩ := k
  refine ⟨fun x => delimit (r x) ++ s x, polyPack hr ht, fun x e he => ?_⟩
  rw [decode_list_delimit, hs x e he, hu x e he]
  rfl

private theorem Read.sum {f : E → List ℕ} (h : Read f) : Read (fun e => (f e).sum) := by
  obtain ⟨r, hr, hs⟩ := h
  refine ⟨fun x => firstFrame (Partition.reduceToSubsetSum (r x)),
    (hr.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame,
    fun x e he => ?_⟩
  have hx : Partition.reduceToSubsetSum (r x) =
      Cslib.Complexity.Karp.encodeSS ((f e).map (· * 2)) (f e).sum := by
    unfold Partition.reduceToSubsetSum
    rw [hs x e he]
  change bitDecode (firstFrame (Partition.reduceToSubsetSum (r x))) = some (f e).sum
  rw [hx, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode (f e).sum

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
  0 < xs.length ∧ (∀ l ∈ xs, ∀ n ∈ l, n < m) ∧
    Loop u xs fun i => Loop u xs fun j => i ≠ j →
      Different (xs.getD i []) (xs.getD j [])

private theorem stageTest {f : E → Indices} {g : E → ℕ} {l : E → List (List ℕ)}
    (h : Read f) (k : Read g) (t : Read l) :
    Test (fun e => Stages (f e) (g e) (l e)) := by
  have v : Read (fun e : E × List ℕ => e.2) := lastRead
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have a := t.all (v.all (lastRead.lt k.up.up))
  have b := h.loop t (h.up.loop t.up ((i.up.eqN j).neg.imp
    ((t.up.up.lookup i.up []).different (t.up.up.lookup j []))))
  exact ((constantRead 0).below t).both (a.both b)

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

/-- The pair `(a, k)` is listed, and no `c` in `u.1` below `xs.length` has both `(a, c)` and
`(c, k)` listed. -/
private def Imm (u : Indices) (xs : List A) (es : List (ℕ × ℕ)) (a k : ℕ) : Prop :=
  (a, k) ∈ es ∧ Loop u xs fun c => ¬ ((a, c) ∈ es ∧ (c, k) ∈ es)

private theorem immTest {f : E → Indices} {g : E → List A} {l : E → List (ℕ × ℕ)}
    {a k : E → ℕ} (h : Read f) (xs : Read g) (t : Read l) (ra : Read a) (rk : Read k) :
    Test (fun e => Imm (f e) (g e) (l e) (a e) (k e)) := by
  have c : Read (fun e : E × ℕ => e.2) := lastRead
  exact (ra.edge rk t).both (h.loop xs ((ra.up.edge c t.up).both (c.edge rk.up t.up)).neg)

private def TreeCheck (u : Indices) (xs : List A) (es : List (ℕ × ℕ)) : Prop :=
  Loop u xs fun k => Loop u xs fun a => Loop u xs fun b =>
    Imm u xs es a k → Imm u xs es b k → a = b

private theorem treeTest {f : E → Indices} {g : E → List A} {l : E → List (ℕ × ℕ)}
    (h : Read f) (xs : Read g) (t : Read l) :
    Test (fun e => TreeCheck (f e) (g e) (l e)) := by
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have r : Read (fun e : ((E × ℕ) × ℕ) × ℕ => e.2) := lastRead
  have H : Read (fun e : ((E × ℕ) × ℕ) × ℕ => f e.1.1.1) := h.up.up.up
  have X : Read (fun e : ((E × ℕ) × ℕ) × ℕ => g e.1.1.1) := xs.up.up.up
  have L : Read (fun e : ((E × ℕ) × ℕ) × ℕ => l e.1.1.1) := t.up.up.up
  have p := immTest H X L j.up i.up.up
  have q := immTest H X L r i.up.up
  exact h.loop xs (h.up.loop xs.up (h.up.up.loop xs.up.up (p.imp (q.imp (j.up.eqN r)))))

private def cell (z : Table) (i s : ℕ) : ℕ × ℕ :=
  (z.getD i []).getD s (0, 0)

private theorem Read.cellAt {f : E → Table} {a b : E → ℕ}
    (h : Read f) (i : Read a) (s : Read b) :
    Read (fun e => cell (f e) (a e) (b e)) :=
  (h.lookup i []).lookup s (0, 0)

/-- The lateness bound `C - d ≤ K` for an operation starting at `(cell z i s).1`, on the
positive and negative parts of `d` and `K`. -/
private def Late (x : Input) (z : Table) (i s : ℕ) : Prop :=
  ¬ [x.2.2.2.2.1, (x.2.2.1.getD i (0, 0)).1].sum <
    [(cell z i s).1, 1, (x.2.2.1.getD i (0, 0)).2, x.2.2.2.2.2].sum

private theorem lateTest {f : E → Input} {g : E → Table} {a b : E → ℕ}
    (x : Read f) (z : Read g) (i : Read a) (s : Read b) :
    Test (fun e => Late (f e) (g e) (a e) (b e)) := by
  have c := z.cellAt i s
  have d := x.right.right.left.lookup i (0, 0)
  have k := x.right.right.right.right
  have nil : Read (fun _ : E => ([] : List ℕ)) := constantRead []
  have one : Read (fun _ : E => (1 : ℕ)) := constantRead 1
  exact ((k.left.cons (d.left.cons nil)).sum.lt
    (c.left.cons (one.cons (d.right.cons (k.right.cons nil)))).sum).neg

private def LocalCheck (x : Input) (z : Table) (i s : ℕ) : Prop :=
  (cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.getD s [] ∧ Late x z i s

private theorem localTest {f : E → Input} {g : E → Table} {a b : E → ℕ}
    (x : Read f) (z : Read g) (i : Read a) (s : Read b) :
    Test (fun e => LocalCheck (f e) (g e) (a e) (b e)) := by
  have c := z.cellAt i s
  exact (c.right.lt x.left).both ((c.right.member (x.right.left.lookup s [])).both
    (lateTest x z i s))

private def PairCheck (x : Input) (z : Table) (i s j t : ℕ) : Prop :=
  (i = j → s < t → (cell z i s).1 < (cell z j t).1) ∧
    (¬ (i = j ∧ s = t) → (cell z i s).2 = (cell z j t).2 →
      (cell z i s).1 ≠ (cell z j t).1) ∧
    ((i, j) ∈ x.2.2.2.1 → (cell z i s).1 < (cell z j t).1)

private theorem pairTest {f : E → Input} {g : E → Table} {a b c d : E → ℕ}
    (x : Read f) (z : Read g) (i : Read a) (s : Read b) (j : Read c) (t : Read d) :
    Test (fun e => PairCheck (f e) (g e) (a e) (b e) (c e) (d e)) := by
  have u := z.cellAt i s
  have v := z.cellAt j t
  have ne := (u.left.eqN v.left).neg
  exact ((i.eqN j).imp ((s.lt t).imp (u.left.lt v.left))).both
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

private def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.2.1 ∧ Covers w.1 x.2.2.1 ∧ Stages w.1 x.1 x.2.1 ∧ 0 < x.2.2.1.length ∧
    OrderCheck w.1 x.2.2.1 x.2.2.2.1 ∧ TreeCheck w.1 x.2.2.1 x.2.2.2.1 ∧ Schedule x w.1 w.2

private theorem acceptTest : Test (fun e : Input × Cert => Accept e.1 e.2) := by
  have x : Read (fun e : Input × Cert => e.1) := selfRead.left
  have w : Read (fun e : Input × Cert => e.2) := lastRead
  have u := w.left
  have m := x.right.left
  have r := x.right.right.left
  have es := x.right.right.right.left
  exact (u.covers m).both ((u.covers r).both ((stageTest u x.left m).both
    (((constantRead 0).below r).both ((orderTest u r es).both
      ((treeTest u r es).both (scheduleTest x u w.right))))))

private theorem stage_iff {u : Indices} {xs : List (List ℕ)} (h : Covers u xs) (m : ℕ) :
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

private theorem tree_iff (x : Input) {u : Indices} (hr : Covers u x.2.2.1) :
    TreeCheck u x.2.2.1 x.2.2.2.1 ↔
      ∀ k a b, ImmediatePredecessor x a k → ImmediatePredecessor x b k → a = b := by
  simp only [TreeCheck, Imm, loop_iff hr, ImmediatePredecessor, Prec, Fin.val_inj]

private theorem wellFormed_iff (x : Input) {u : Indices}
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Stages u x.1 x.2.1 ∧ 0 < x.2.2.1.length ∧ OrderCheck u x.2.2.1 x.2.2.2.1 ∧
      TreeCheck u x.2.2.1 x.2.2.2.1 ↔ WellFormed x := by
  rw [stage_iff hs, tree_iff x hr]
  simp only [OrderCheck, loop_iff hr, WellFormed, PrecedenceWellFormed, List.length_pos_iff]
  constructor
  · rintro ⟨a, b, ⟨c, d, e⟩, f⟩
    exact ⟨a, b, ⟨c, { irrefl := d, trans := e }⟩, f⟩
  · rintro ⟨a, b, ⟨c, g⟩, f⟩
    exact ⟨a, b, ⟨c, g.irrefl, g.trans⟩, f⟩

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

private theorem chain_lt {r : ℕ} (f : Fin r → ℕ)
    (h : ∀ (s : Fin r) (hs : s.1 + 1 < r), f s < f ⟨s.1 + 1, hs⟩) (s t : Fin r)
    (hst : s.1 < t.1) : f s < f t := by
  obtain ⟨t, ht⟩ := t
  induction t with
  | zero => exact absurd hst (Nat.not_lt_zero _)
  | succ k ih =>
    have hk : k < r := by omega
    have step := h ⟨k, hk⟩ ht
    rcases Nat.lt_or_ge s.1 k with h1 | h1
    · exact (ih hk h1).trans step
    · have h2 : s.1 < k + 1 := hst
      have he : s = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
      subst he
      exact step

private theorem late_iff (x : Input) (z : Table) (i : Job x) (s : Stage x) :
    Late x z i s ↔ (((cell z i s).1 + 1 : ℕ) : ℤ) - dueDate x i ≤ bound x := by
  simp only [Late, dueDate, bound, List.sum_cons, List.sum_nil,
    List.getD_eq_getElem _ _ i.isLt, List.get_eq_getElem]
  omega

private theorem lateness_iff {x : Input} (hn : x.2.1 ≠ []) (σ : Job x → Stage x → ℕ)
    (j : Job x) :
    ((completionTime (fun _ _ => 1) σ j : ℕ) : ℤ) - dueDate x j ≤ bound x ↔
      ∀ s, ((σ j s + 1 : ℕ) : ℤ) - dueDate x j ≤ bound x := by
  constructor
  · intro h s
    have := (finish_iff σ j _).mp le_rfl s
    omega
  · intro h
    have h0 := h ⟨0, List.length_pos_iff.mpr hn⟩
    have hnat : completionTime (fun _ _ => 1) σ j ≤ (dueDate x j + bound x).toNat :=
      (finish_iff σ j _).mpr fun t => by
        have := h t
        omega
    omega

private theorem schedule_iff (x : Input) {u : Indices} (z : Table)
    (hs : Covers u x.2.1) (hr : Covers u x.2.2.1) :
    Schedule x u z ↔ ∀ i : Job x, ∀ s : Stage x,
      ((cell z i s).2 < x.1 ∧ (cell z i s).2 ∈ x.2.1.get s ∧ Late x z i s) ∧
      ∀ j : Job x, ∀ t : Stage x,
        (i = j → (s : ℕ) < t → (cell z i s).1 < (cell z j t).1) ∧
        ((i, s) ≠ (j, t) → (cell z i s).2 = (cell z j t).2 →
          (cell z i s).1 ≠ (cell z j t).1) ∧
        (Prec x.2.2.2.1 i j → (cell z i s).1 < (cell z j t).1) := by
  simp only [Schedule, loop_iff hr, loop_iff hs, LocalCheck, PairCheck, Prec,
    List.get_eq_getElem, List.getD_eq_getElem _ _ (Fin.isLt _),
    Fin.val_inj, ne_eq, Prod.mk.injEq]

private theorem sound {x : Input} {w : Cert} (h : Accept x w) :
    WellFormed x ∧ MultipurposeFlowShopOutTreeLatenessFeasible x := by
  obtain ⟨hs, hr, hm, hn, ho, ht, hz⟩ := h
  have hw := (wellFormed_iff x hs hr).mp ⟨hm, hn, ho, ht⟩
  have a := (schedule_iff x w.2 hs hr).mp hz
  let σ := fun (i : Job x) (s : Stage x) => (cell w.2 i s).1
  let m := fun (i : Job x) (s : Stage x) => (⟨(cell w.2 i s).2, (a i s).1.1⟩ : Fin x.1)
  refine ⟨hw, σ, m, ⟨⟨fun i s => (a i s).1.2.1, ?_, ?_⟩, ?_⟩,
    fun i => (lateness_iff hw.1.1 σ i).mpr fun s => (late_iff x w.2 i s).mp (a i s).1.2.2⟩
  · exact fun i s hs => ((a i s).2 i ⟨s.1 + 1, hs⟩).1 rfl (Nat.lt_succ_self _)
  · exact fun i s j t ne he =>
      (unit_disjoint _ _).mpr (((a i s).2 j t).2.1 ne (congrArg Fin.val he))
  · exact fun i j hij t => (finish_iff σ i _).mpr fun s => ((a i s).2 j t).2.2 hij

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

private theorem complete {x : Input} (hw : WellFormed x) {σ : Job x → Stage x → ℕ}
    {a : Job x → Stage x → Fin x.1}
    (hs : IsPrecedenceSchedule x.1 x.2.1 x.2.2.2.1 σ a)
    (hk : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate x j ≤ bound x) :
    Accept x (indicesOf (x.2.1.length + x.2.2.1.length), tableOf x σ a) := by
  have cs : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.1 :=
    covers_indicesOf (by omega)
  have cr : Covers (indicesOf (x.2.1.length + x.2.2.1.length)) x.2.2.1 :=
    covers_indicesOf (by omega)
  obtain ⟨hm, hn, ho, ht⟩ := (wellFormed_iff x cs cr).mpr hw
  refine ⟨cs, cr, hm, hn, ho, ht, (schedule_iff x _ cs cr).mpr fun i s => ?_⟩
  obtain ⟨⟨hμ, hflow, hmach⟩, hprec⟩ := hs
  have hl : Late x (tableOf x σ a) i s := by
    rw [late_iff, cell_tableOf]
    exact (lateness_iff hw.1.1 σ i).mp (hk i) s
  simp only [cell_tableOf]
  refine ⟨⟨(a i s).isLt, hμ i s, hl⟩, fun j t => ⟨?_, ?_, ?_⟩⟩
  · rintro rfl hst
    exact chain_lt (σ i) (fun s hs => hflow i s hs) s t hst
  · intro ne he
    exact (unit_disjoint _ _).mp (hmach i s j t ne (Fin.ext he))
  · intro hp
    exact (finish_iff σ i _).mp (hprec i j hp t) s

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

private theorem le_sum_of_mem {n : ℕ} {ns : List ℕ} (h : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => simp at h
  | cons m ms ih =>
    rw [List.mem_cons] at h
    rw [List.sum_cons]
    rcases h with rfl | hm
    · omega
    · have := ih hm
      omega

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.size ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      i.2.2.2.2.1.size ≤ x.length ∧ ∀ d ∈ i.2.2.1, d.1.size ≤ x.length := by
  obtain ⟨m, S, D, P, K₁, K₂⟩ := i
  obtain ⟨Mp, r₁, rfl, hM, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Sp, r₂, rfl, hS, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Dp, r₃, rfl, hD, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Pp, r₄, rfl, -, hr₄⟩ := decoded_pair_parts hr₃
  obtain ⟨Kp, Lp, rfl, hK, -⟩ := decoded_pair_parts hr₄
  have h₁ := size_decodeNat_le Mp
  have h₂ := decoded_list_length_le hS
  have h₃ := decoded_list_length_le hD
  have h₄ := size_decodeNat_le Kp
  rw [natRead hM] at h₁
  rw [natRead hK] at h₄
  have h₅ := sum_le_of_decode (fun d : ℕ × ℕ => d.1.size - 1) (by
    rintro b ⟨u, v⟩ h
    obtain ⟨up, vp, rfl, hu, -⟩ := decoded_pair_parts h
    have := size_decodeNat_le up
    rw [natRead hu] at this
    simp only [List.length_append, length_delimit]
    omega) hD
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, by omega, by omega, fun d hd => ?_⟩
  have hle : d.1.size - 1 ≤ (D.map fun d : ℕ × ℕ => d.1.size - 1).sum :=
    le_sum_of_mem (List.mem_map_of_mem hd)
  omega

private theorem size_le_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem start_size {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ)
    (hk : ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i)
    (j : Job i) (s : Stage i) : (σ j s).size ≤ x.length + 1 := by
  obtain ⟨-, -, -, hK, hD⟩ := input_bounds hx
  have h₁ := (finish_iff σ j _).mp le_rfl s
  have h₂ := hk j
  have h₃ := Nat.size_le.mp (hD _ (List.mem_iff_get.mpr ⟨j, rfl⟩))
  have h₄ := Nat.size_le.mp hK
  unfold dueDate bound at h₂
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

private theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hk : ∀ j s, (σ j s).size ≤ x.length + 1) :
    (bitEncode ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ a) : Cert)).length ≤
      80 * (x.length + 1) ^ 3 := by
  obtain ⟨hm, hr, hn, -, -⟩ := input_bounds hx
  have hpair : ∀ j s, (bitEncode ((σ j s, (a j s : ℕ)))).length ≤ 3 * (x.length + 1) := by
    intro j s
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := hk j s
    have h₂ := Nat.size_le_size (a j s).isLt.le
    dsimp only
    omega
  have hrow : ∀ row ∈ tableOf i σ a,
      (bitEncode row).length ≤ (x.length + 1) * (7 * (x.length + 1)) := by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (list_encode_le _ (3 * (x.length + 1)) fun p hp => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
      exact hpair j s
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have htab : (bitEncode (tableOf i σ a)).length ≤
      (x.length + 1) * (15 * (x.length + 1) ^ 2) := by
    refine (list_encode_le _ _ hrow).trans ?_
    rw [tableOf, List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by nlinarith)
  have hu₁ : (bitEncode (List.range (i.2.1.length + i.2.2.1.length + 1))).length ≤
      (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (list_encode_le _ (2 * (x.length + 1)) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have := size_le_self k
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₂ : (bitEncode ((List.range (i.2.1.length + i.2.2.1.length)).map
      fun k => List.replicate k 0)).length ≤ (2 * (x.length + 1)) * (5 * (x.length + 1)) := by
    refine (list_encode_le _ (2 * (x.length + 1)) fun l hl => ?_).trans ?_
    · obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hl
      refine (list_encode_le _ 0 fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
      · have := List.mem_range.mp hk'
        simp only [List.length_replicate]
        omega
    · rw [List.length_map, List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  simp only [indicesOf, pair_length]
  have h₃ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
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
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
      (polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
        (polyDecodable_list (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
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

/-- **`FMPM|outtree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeFlowShopOutTreeLateness_mem_NP :
    multipurposeFlowShopOutTreeLatenessDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 80 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [multipurposeFlowShopOutTreeLatenessDec, hx, hiff]
  | some i =>
    simp only [multipurposeFlowShopOutTreeLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, a, hs, hk⟩
      refine ⟨bitEncode ((indicesOf (i.2.1.length + i.2.2.1.length), tableOf i σ a) : Cert),
        ?_, (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, complete hw hs hk⟩⟩
      simpa using cert_length_le hx σ a (start_size hx σ hk)
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
