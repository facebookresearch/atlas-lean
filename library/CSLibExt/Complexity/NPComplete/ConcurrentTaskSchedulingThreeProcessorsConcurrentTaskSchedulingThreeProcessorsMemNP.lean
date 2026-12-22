/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Concurrent task scheduling on three processors belongs to NP

`concurrentTaskSchedulingThreeProcessors_mem_NP` checks a list of binary start times.
A supplementary list of indices, with unary witnesses for consecutive indices, lets
the verifier scan all tasks. At each start time it checks the remaining capacity by
removing a running task and charging its degree. This takes at most three removals.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors

open MetaMathlibExt BitstringEncoding ComplexityTheory
open ResourceConstrainedScheduling (Task req running bound)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceWellFormed PrecedenceFeasible Prec)

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Computability (decodeNat)

private abbrev Bits := List Bool
private abbrev Input := PrecedenceResourceSchedulingInstance
private abbrev Indices := List ℕ × List (List ℕ)
private abbrev Table := List ℕ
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

private theorem Test.either {p q : E → Prop} (h : Test p) (k : Test q) :
    Test (fun e => p e ∨ q e) := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨s, ht, hu⟩ := k
  refine ⟨_, IsPolyTime.combine Bool.or hr ht, fun x e he => ?_⟩
  simp only [Bool.or_eq_true, hs x e he, hu x e he]

private abbrev Rows := List (List ℕ)

private def degree (r : Rows) (i : ℕ) := (r.getD i []).getD 0 0

private theorem Read.degreeAt {f : E → Rows} {g : E → ℕ} (r : Read f) (i : Read g) :
    Read (fun e => degree (f e) (g e)) :=
  (r.lookup i []).lookup (constantRead 0) 0

private def Shape (x : Input) : Prop :=
  x.1.1 = 3 ∧ x.1.2.1 = 1 ∧ x.1.2.2.1.length = 1 ∧ bound x.1 0 = 3 ∧
    0 < x.1.2.2.2.2 ∧ ∀ row ∈ x.1.2.2.2.1, row.length = 1 ∧
      (row.getD 0 0 = 1 ∨ row.getD 0 0 = 2)

private theorem shapeTest {f : E → Input} (x : Read f) : Test (fun e => Shape (f e)) := by
  have b := x.left.right.right.left
  have r := x.left.right.right.right
  have v : Read (fun e : E × List ℕ => e.2) := lastRead
  have d := v.lookup (constantRead 0) 0
  exact (x.left.left.eqN (constantRead 3)).both ((x.left.right.left.eqN (constantRead 1)).both
    ((b.count (constantRead 1)).both (((b.lookup (constantRead 0) 0).eqN (constantRead 3)).both
      (((constantRead 0).lt r.right).both (r.left.all ((v.count (constantRead 1)).both
        ((d.eqN (constantRead 1)).either (d.eqN (constantRead 2)))))))))

private theorem wf_iff (x : Input) {u : Indices} (h : Covers u x.1.2.2.2.1) :
    Shape x ∧ OrderCheck u x.1.2.2.2.1 x.2 ↔ WellFormed x := by
  simp only [Shape, OrderCheck, loop_iff h, WellFormed, PrecedenceWellFormed,
    ResourceConstrainedScheduling.WellFormed, bound, req]
  constructor
  · rintro ⟨⟨hm, hr, hl, hb, hd, rows⟩, pairs, irr, tr⟩
    refine ⟨⟨⟨by omega, by omega, by omega, ?_, ?_, hd⟩, pairs,
      { irrefl := irr, trans := tr }⟩, hm, hr, hb, ?_⟩
    · intro b hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hi0 : i = 0 := by omega
      subst i
      rw [List.getD_eq_getElem _ _ hi] at hb
      omega
    · intro row hrow
      obtain ⟨hlen, hdeg⟩ := rows row hrow
      refine ⟨by omega, fun k hk => ?_⟩
      have : k = 0 := by omega
      subst k
      omega
    · intro t
      rw [List.getD_eq_getElem _ _ t.isLt]
      exact (rows _ (List.getElem_mem _)).2
  · rintro ⟨⟨⟨-, -, hl, -, rows, hd⟩, pairs, ord⟩, hm, hr, hb, deg⟩
    refine ⟨⟨hm, hr, hl.trans hr, hb, hd, fun row hrow => ?_⟩, pairs, ord.irrefl, ord.trans⟩
    refine ⟨(rows row hrow).1.trans hr, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    simpa only [List.getD_eq_getElem _ _ hi] using deg ⟨i, hi⟩

private def Limit (u : Indices) (r : Rows) : ℕ → (ℕ → Prop) → Prop
  | 0, p => Loop u r fun i => ¬ p i
  | n + 1, p => Loop u r fun i => p i →
      (degree r i = 1 → Limit u r n (fun j => p j ∧ j ≠ i)) ∧
      (degree r i = 2 → 0 < n ∧ Limit u r (n - 1) (fun j => p j ∧ j ≠ i))

private theorem decode_delimit {x w : Bits} {e : E} {c : A} (he : bitDecode x = some e)
    (hc : bitDecode w = some c) : bitDecode (delimit x ++ w) = some (e, c) := by
  change (match undelimit (delimit x ++ w) with
    | none => none
    | some (u, v) => match bitDecode u, bitDecode v with
      | some b, some c => some (b, c)
      | _, _ => none) = some (e, c)
  simp [he, hc]

private theorem limitTest (n : ℕ) {f : E → Indices} {g : E → Rows} {p : E × ℕ → Prop}
    (u : Read f) (r : Read g) (h : Test p) :
    Test (fun e => Limit (f e) (g e) n (fun i => p (e, i))) := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    cases n with
    | zero => simp only [Limit]; exact u.loop r h.neg
    | succ n =>
      have i : Read (fun e : E × ℕ => e.2) := lastRead
      have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
      have hp : Test (fun e : (E × ℕ) × ℕ => p (e.1.1, e.2)) := by
        obtain ⟨s, hs, hv⟩ := h
        refine ⟨_, (polyPack (polyFirstFrame.comp polyFirstFrame) polyAfterFrame).comp hs,
          fun x e he => hv _ _ ?_⟩
        exact decode_delimit (decode_pair_fields (decode_pair_fields he).1).1
          (decode_pair_fields he).2
      have rest := hp.both (j.eqN i.up).neg
      have d := r.up.degreeAt i
      have a := ih n (by omega) u.up r.up rest
      have b := ih (n - 1) (by omega) u.up r.up rest
      simp only [Limit]
      exact u.loop r (h.imp (((d.eqN (constantRead 1)).imp a).both
        ((d.eqN (constantRead 2)).imp (((constantRead 0).lt (constantRead n)).both b))))

private theorem limit_iff {u : Indices} {r : Rows} (hc : Covers u r)
    (hd : ∀ i : Fin r.length, degree r i = 1 ∨ degree r i = 2)
    (n : ℕ) (p : ℕ → Prop) (s : Finset (Fin r.length))
    (hs : ∀ i, i ∈ s ↔ p i.val) :
    Limit u r n p ↔ ∑ i ∈ s, degree r i ≤ n := by
  induction n using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    have split (i) (hi : i ∈ s) := Finset.add_sum_erase s (fun j => degree r j.val) hi
    cases n with
    | zero =>
      rw [Limit, loop_iff hc]
      constructor
      · intro h
        have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => h i ((hs i).mp hi)
        simp [he]
      · intro h i hi
        have := split i ((hs i).mpr hi)
        have := hd i
        omega
    | succ n =>
      rw [Limit, loop_iff hc]
      have step (i : Fin r.length) (hi : p i.val) :
          ((degree r i = 1 → Limit u r n (fun j => p j ∧ j ≠ i.val)) ∧
            (degree r i = 2 → 0 < n ∧ Limit u r (n - 1) (fun j => p j ∧ j ≠ i.val))) ↔
            ∑ j ∈ s, degree r j ≤ n + 1 := by
        have he (j : Fin r.length) : j ∈ s.erase i ↔ p j.val ∧ j.val ≠ i.val := by
          simp only [Finset.mem_erase, hs, ne_eq, Fin.ext_iff, and_comm]
        rw [ih n (by omega) _ _ he, ih (n - 1) (by omega) _ _ he]
        have := split i ((hs i).mpr hi)
        have := hd i
        omega
      constructor
      · intro h
        rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
        · simp [he]
        · exact (step i ((hs i).mp hi)).mp (h i ((hs i).mp hi))
      · exact fun h i hi => (step i hi).mpr h

private def Schedule (x : Input) (u : Indices) (z : Table) : Prop :=
  Loop u x.1.2.2.2.1 fun i =>
    z.getD i 0 < x.1.2.2.2.2 ∧
    (Loop u x.1.2.2.2.1 fun j => (i, j) ∈ x.2 → z.getD i 0 < z.getD j 0) ∧
    Limit u x.1.2.2.2.1 3 (fun j => z.getD j 0 = z.getD i 0)

private def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.1.2.2.2.1 ∧ (Shape x ∧ OrderCheck w.1 x.1.2.2.2.1 x.2) ∧ Schedule x w.1 w.2

private theorem acceptTest : Test (fun e : Input × Cert => Accept e.1 e.2) := by
  have x : Read (fun e : Input × Cert => e.1) := selfRead.left
  have w : Read (fun e : Input × Cert => e.2) := lastRead
  have u := w.left
  have z := w.right
  have r := x.left.right.right.right.left
  have i : Read (fun e : (Input × Cert) × ℕ => e.2) := lastRead
  have j : Read (fun e : ((Input × Cert) × ℕ) × ℕ => e.2) := lastRead
  have a := z.up.lookup i 0
  have b := z.up.up.lookup j 0
  have prec := u.up.loop r.up ((i.up.edge j x.right.up.up).imp (a.up.lt b))
  have cap := limitTest 3 u.up r.up (b.eqN a.up)
  exact (u.covers r).both (((shapeTest x).both (orderTest u r x.right)).both
    (u.loop r ((a.lt x.left.right.right.right.right.up).both (prec.both cap))))

private theorem schedule_iff {x : Input} {u : Indices} (hc : Covers u x.1.2.2.2.1)
    (hw : WellFormed x) (z : Table) (σ : Task x.1 → ℕ) (hz : ∀ i, z.getD i.val 0 = σ i) :
    Schedule x u z ↔ (∀ t, σ t + 1 ≤ x.1.2.2.2.2) ∧
      (∀ a, (running x.1 σ a).card ≤ x.1.1) ∧
      (∀ i j, Prec x i j → σ i + 1 ≤ σ j) ∧
      ∀ a, ∀ k < x.1.2.1, ∑ t ∈ running x.1 σ a, req x.1 t k ≤ bound x.1 k := by
  obtain ⟨-, hm, hr, hb, hd⟩ := hw
  have cap (i : Task x.1) :
      Limit u x.1.2.2.2.1 3 (fun j => z.getD j 0 = z.getD i.val 0) ↔
        ∑ j ∈ running x.1 σ (σ i), req x.1 j 0 ≤ 3 := by
    apply limit_iff hc hd
    intro j
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hz]
    omega
  unfold Schedule
  simp only [loop_iff hc]
  constructor
  · intro h
    have load (a : ℕ) : ∑ t ∈ running x.1 σ a, req x.1 t 0 ≤ 3 := by
      rcases (running x.1 σ a).eq_empty_or_nonempty with he | ⟨i, hi⟩
      · simp [he]
      · obtain ⟨hl, hu⟩ := (Finset.mem_filter.mp hi).2
        have ha : a = σ i := by omega
        rw [ha]
        exact (cap i).mp (h i).2.2
    refine ⟨fun i => ?_, fun a => ?_, fun i j hij => ?_, fun a k hk => ?_⟩
    · rw [← hz i]
      exact (h i).1
    · rw [hm]
      calc
        _ = ∑ _t ∈ running x.1 σ a, (1 : ℕ) := by simp
        _ ≤ ∑ t ∈ running x.1 σ a, req x.1 t 0 := by
          exact Finset.sum_le_sum fun t _ => by have := hd t; omega
        _ ≤ 3 := load a
    · rw [← hz i, ← hz j]
      exact (h i).2.1 j hij
    · have : k = 0 := by omega
      rw [this, hb]
      exact load a
  · rintro ⟨dl, -, pr, res⟩ i
    refine ⟨?_, fun j hij => ?_, (cap i).mpr ?_⟩
    · rw [hz]
      exact dl i
    · rw [hz, hz]
      exact pr i j hij
    · rw [← hb]
      exact res _ _ (by omega)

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
    i.1.2.2.2.1.length ≤ x.length ∧ i.1.2.2.2.2.size ≤ x.length := by
  obtain ⟨⟨m, r, b, rows, D⟩, edges⟩ := i
  obtain ⟨s, _, rfl, hs, -⟩ := decoded_pair_parts hx
  obtain ⟨_, s₁, rfl, -, h₁⟩ := decoded_pair_parts hs
  obtain ⟨_, s₂, rfl, -, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨_, s₃, rfl, -, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨_, d, rfl, hrows, hd⟩ := decoded_pair_parts h₃
  have := decoded_list_length_le hrows
  have h := size_decodeNat_le d
  rw [natRead hd] at h
  simp only [List.length_append, length_delimit]
  omega

private theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Task i.1 → ℕ) (hk : ∀ j, σ j + 1 ≤ i.1.2.2.2.2) :
    (bitEncode ((indicesOf i.1.2.2.2.1.length, List.ofFn σ) : Cert)).length ≤
      40 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hD⟩ := input_bounds hx
  have htab : (bitEncode (List.ofFn σ)).length ≤ (x.length + 1) * (3 * (x.length + 1)) := by
    refine (list_encode_le _ x.length fun a ha => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (Nat.le_of_succ_le (hk j))).trans hD
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₁ : (bitEncode (List.range (i.1.2.2.2.1.length + 1))).length ≤
      (x.length + 1) * (5 * (x.length + 1)) := by
    refine (list_encode_le _ (2 * (x.length + 1)) fun k hk' => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk'
      have : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    · rw [List.length_range]
      exact Nat.mul_le_mul (by omega) (by omega)
  have hu₂ : (bitEncode ((List.range (i.1.2.2.2.1.length)).map
      fun k => List.replicate k 0)).length ≤ (x.length + 1) * (5 * (x.length + 1)) := by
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
  nlinarith

private theorem verifier_exists : ∃ R : Bits × Bits → Bool, IsPolyTime R ∧
    ∀ x w, R (x, w) = true ↔
      ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨r, hr, hs⟩ := acceptTest
  have hdec : PolyDecodable (Input × Cert) :=
    polyDecodable_prod (polyDecodable_prod
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
            polyDecodable_nat))))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      (polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
        (polyDecodable_list polyDecodable_nat))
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

/-- **CONCURRENT TASK SCHEDULING ON THREE PROCESSORS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem concurrentTaskSchedulingThreeProcessors_mem_NP :
    concurrentTaskSchedulingThreeProcessorsDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [concurrentTaskSchedulingThreeProcessorsDec, hx, hiff]
  | some i =>
    simp only [concurrentTaskSchedulingThreeProcessorsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, dl, card, pr, res⟩
      have hc : Covers (indicesOf i.1.2.2.2.1.length) i.1.2.2.2.1 := covers_indicesOf le_rfl
      refine ⟨bitEncode ((indicesOf i.1.2.2.2.1.length, List.ofFn σ) : Cert), ?_,
        (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _, hc, (wf_iff i hc).mpr hw,
          (schedule_iff hc hw _ σ ?_).mpr ⟨dl, card, pr, res⟩⟩⟩
      · simpa using cert_length_le hx σ dl
      · intro j
        simp
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, hc, hw, hs⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      have h := (wf_iff _ hc).mp hw
      exact ⟨h, fun i => c.2.getD i.val 0, (schedule_iff hc h _ _ (fun _ => rfl)).mp hs⟩

end MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
