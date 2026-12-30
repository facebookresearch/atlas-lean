/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# NP membership for two multipurpose machines with chains and unit times

The certificate lists a machine and start time per job, then a table of reachable pairs. The
schedule doubles as a ranking of the precedence graph. Each table entry must be an arc or follow
from a table entry and a final arc, so induction on the destination time validates the table.
The table need not be complete: the verifier uses it only to discard arcs with an intermediate
vertex before testing uniqueness of predecessors and successors. The full transitive closure
suffices for completeness.

Only the schedule part of the certificate must use canonical numbers, so that counting equal
frames detects collisions. Input numbers, including arc endpoints, are compared by decoded value.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MultiPurposeJobShopThreeJobs (Operation opLength)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

public abbrev Inst := MultipurposeParallelTwoMachinesUnitChainsMakespanInstance
public abbrev Pairs := List (ℕ × ℕ)
public abbrev Job := List (ℕ × List ℕ)

/-! ### Certifying which arcs may be discarded -/

public def via (E R : Pairs) (e : ℕ × ℕ) : Prop :=
  ∃ f ∈ E, f.2 = e.2 ∧ (e.1, f.1) ∈ R

public def justified (E R : Pairs) : Prop := ∀ e ∈ R, e ∈ E ∨ via E R e

public def forks (E R : Pairs) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, via E R e ∨ via E R f ∨ e = f ∨ (e.1 ≠ f.1 ∧ e.2 ≠ f.2)

public def respects (S E : Pairs) : Prop :=
  ∀ e ∈ E, e.1 < S.length ∧ e.2 < S.length ∧
    (S.getD e.1 (0, 0)).2 < (S.getD e.2 (0, 0)).2

private theorem table_sound {E R : Pairs} {n : ℕ} {t : Fin n → ℕ}
    (bounds : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (inc : ∀ j k, Prec E j k → t j < t k)
    (valid : justified E R) (j k : Fin n) (h : (j.val, k.val) ∈ R) :
    Relation.TransGen (Prec E) j k := by
  rcases valid _ h with arc | ⟨⟨a, b⟩, hab, hbk, hja⟩
  · exact .single arc
  change b = k.val at hbk
  subst b
  let c : Fin n := ⟨a, (bounds _ hab).1⟩
  have step : Prec E c k := hab
  have := inc c k step
  exact .tail (table_sound bounds inc valid j c hja) step
termination_by t k

private theorem chains_of_forks {i : Inst} {R : Pairs} {t : Fin i.1.2.1.length → ℕ}
    (bounds : ∀ e ∈ i.2, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length)
    (inc : ∀ j k, Prec i.2 j k → t j < t k) (valid : justified i.2 R)
    (hf : forks i.2 R) : IsChains i := by
  have cover : ∀ j k : Fin i.1.2.1.length, ImmediatePredecessor i.2 j k →
      (j.val, k.val) ∈ i.2 ∧ ¬via i.2 R (j.val, k.val) := by
    rintro j k ⟨path, direct⟩
    constructor
    · cases path with
      | single h => exact h
      | tail h e => exact (direct _ ⟨h, .single e⟩).elim
    · rintro ⟨⟨a, b⟩, hab, hbk, hja⟩
      change b = k.val at hbk
      subst b
      let c : Fin i.1.2.1.length := ⟨a, (bounds _ hab).1⟩
      exact direct c ⟨table_sound bounds inc valid j c hja, .single hab⟩
  constructor
  · intro j a b ha hb
    obtain ⟨ea, na⟩ := cover j a ha
    obtain ⟨eb, nb⟩ := cover j b hb
    rcases hf _ ea _ eb with h | h | h | h
    · exact (na h).elim
    · exact (nb h).elim
    · exact Fin.ext (congrArg Prod.snd h)
    · exact (h.1 rfl).elim
  · intro j a b ha hb
    obtain ⟨ea, na⟩ := cover a j ha
    obtain ⟨eb, nb⟩ := cover b j hb
    rcases hf _ ea _ eb with h | h | h | h
    · exact (na h).elim
    · exact (nb h).elim
    · exact Fin.ext (congrArg Prod.fst h)
    · exact (h.2 rfl).elim

open Classical in
public noncomputable def table (n : ℕ) (E : Pairs) : Pairs :=
  (((List.finRange n) ×ˢ (List.finRange n)).filter fun p =>
    decide (Relation.TransGen (Prec E) p.1 p.2)).map fun p => (p.1.val, p.2.val)

private theorem mem_table {n : ℕ} {E : Pairs} {e : ℕ × ℕ} : e ∈ table n E ↔
    ∃ j k : Fin n, Relation.TransGen (Prec E) j k ∧ (j.val, k.val) = e := by
  simp [table, List.mem_product]

public theorem table_complete (i : Inst) (hw : WellFormed i) :
    justified i.2 (table i.1.2.1.length i.2) ∧ forks i.2 (table i.1.2.1.length i.2) := by
  let n := i.1.2.1.length
  let R := table n i.2
  have path : ∀ j k : Fin n, Relation.TransGen (Prec i.2) j k → (j.val, k.val) ∈ R :=
    fun j k h => mem_table.mpr ⟨j, k, h, rfl⟩
  have direct : ∀ e ∈ i.2, ¬via i.2 R e → ∃ j k : Fin n,
      ImmediatePredecessor i.2 j k ∧ (j.val, k.val) = e := by
    rintro ⟨a, b⟩ h hn
    obtain ⟨ha, hb⟩ := hw.2.2.1.1 _ h
    let j : Fin n := ⟨a, ha⟩
    let k : Fin n := ⟨b, hb⟩
    refine ⟨j, k, ⟨.single h, ?_⟩, rfl⟩
    rintro c ⟨h₁, h₂⟩
    apply hn
    cases h₂ with
    | single e => exact ⟨_, e, rfl, path j c h₁⟩
    | tail h' e => exact ⟨_, e, rfl, path j _ (h₁.trans h')⟩
  constructor
  · intro e he
    obtain ⟨j, k, h, rfl⟩ := mem_table.mp he
    cases h with
    | single e => exact .inl e
    | tail h' e => exact .inr ⟨_, e, rfl, path j _ h'⟩
  · intro e he f hf
    by_cases h : via i.2 R e
    · exact .inl h
    by_cases h' : via i.2 R f
    · exact .inr (.inl h')
    obtain ⟨a, b, hab, rfl⟩ := direct _ he h
    obtain ⟨c, d, hcd, rfl⟩ := direct _ hf h'
    right; right
    by_cases hac : a = c
    · subst c
      rw [hw.2.2.2.1 a b d hab hcd]
      exact .inl rfl
    by_cases hbd : b = d
    · subst d
      exact (hac (hw.2.2.2.2 b a c hab hcd)).elim
    exact .inr ⟨fun h => hac (Fin.ext h), fun h => hbd (Fin.ext h)⟩

/-! ### Reading the schedule -/

public def row (K : ℕ) (job : Job) (s : ℕ × ℕ) : Prop :=
  s.2 < K ∧ job.length = 1 ∧ ∀ o ∈ job,
    o.1 = 1 ∧ (∀ m ∈ o.2, m = 1 ∨ m = 2) ∧ s.1 ∈ o.2

public def good (i : Inst) (S R : Pairs) : Prop :=
  i.1.1 = 2 ∧ S.length = i.1.2.1.length ∧
  (∀ p ∈ i.1.2.1.zip S, row i.1.2.2 p.1 p.2) ∧ S.Nodup ∧ respects S i.2 ∧
    justified i.2 R ∧ forks i.2 R

public theorem sound {i : Inst} {S R : Pairs} (h : good i S R) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i := by
  obtain ⟨hm, hl, rows, distinct, arcs, valid, hf⟩ := h
  let slot := fun j : Fin i.1.2.1.length => S.getD j.val (0, 0)
  have each (j : Fin i.1.2.1.length) : row i.1.2.2 (i.1.2.1.get j) (slot j) := by
    have hj : j.val < S.length := hl.symm ▸ j.isLt
    have hz : j.val < (i.1.2.1.zip S).length := by simp [hl]
    have r := rows _ (List.getElem_mem hz)
    rw [List.getElem_zip] at r
    simpa only [List.get_eq_getElem, slot, List.getD_eq_getElem _ _ hj] using r
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    ((each t.1).2.2 _ (List.get_mem _ t.2)).1
  have bounds : ∀ e ∈ i.2, e.1 < i.1.2.1.length ∧ e.2 < i.1.2.1.length := by
    rw [← hl]
    exact fun e he => ⟨(arcs e he).1, (arcs e he).2.1⟩
  have inc : ∀ j k : Fin i.1.2.1.length, Prec i.2 j k → (slot j).2 < (slot k).2 :=
    fun _ _ he => (arcs _ he).2.2
  have acyclic : ∀ j k : Fin i.1.2.1.length, Relation.TransGen (Prec i.2) j k →
      (slot j).2 < (slot k).2 := by
    intro j k path
    induction path with
    | single h => exact inc _ _ h
    | tail _ h ih => exact ih.trans (inc _ _ h)
  constructor
  · refine ⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨bounds, fun j hj => lt_irrefl _ (acyclic j j hj)⟩,
      chains_of_forks (t := fun j => (slot j).2) bounds inc valid hf⟩
    · rw [List.forall_mem_iff_get]
      exact fun j => List.ne_nil_of_length_pos (by rw [(each j).2.1]; decide)
    · rw [List.forall_mem_iff_get]
      intro j o ho hn
      have := ((each j).2.2 _ ho).2.2
      simp [hn] at this
    · rw [List.forall_mem_iff_get]
      intro j o ho m hmo
      have := ((each j).2.2 _ ho).2.1 m hmo
      omega
    · rw [List.forall_mem_iff_get]
      exact fun j => ⟨(each j).2.1, fun o ho => ((each j).2.2 _ ho).1⟩
  · refine ⟨fun t => (slot t.1).1, fun t => (slot t.1).2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun t => ((each t.1).2.2 _ (List.get_mem _ t.2)).2.2
    · rintro ⟨j, k⟩ ⟨j', k'⟩ hne heq _ _
      rw [unit, unit]
      change (slot j).2 + 1 ≤ (slot j').2 ∨ (slot j').2 + 1 ≤ (slot j).2
      by_cases ht : (slot j).2 = (slot j').2
      · have hs : slot j = slot j' := Prod.ext heq ht
        have hj : j.val < S.length := by rw [hl]; exact j.isLt
        have hj' : j'.val < S.length := by rw [hl]; exact j'.isLt
        simp only [slot, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at hs
        have hjj : j = j' := Fin.ext (congrArg (@Fin.val S.length)
          (List.nodup_iff_injective_get.mp distinct (a₁ := ⟨_, hj⟩) (a₂ := ⟨_, hj'⟩) hs))
        subst j'
        have hk : k = k' := Fin.ext (by have := (each j).2.1; omega)
        exact (hne (by rw [hk])).elim
      · omega
    · intro j k k' hk
      have := (each j).2.1
      omega
    · intro t t' hp
      rw [unit]
      exact inc _ _ hp
    · intro t
      rw [unit]
      exact (each t.1).1

private theorem complete {i : Inst} (hw : WellFormed i)
    (hs : MultipurposeParallelTwoMachinesUnitChainsMakespanFeasible i) :
    ∃ S, good i S (table i.1.2.1.length i.2) := by
  obtain ⟨a, t, ⟨eligible', excl, -⟩, inc, fin⟩ := hs
  have len (j : Fin i.1.2.1.length) := (hw.2.1 _ (i.1.2.1.get_mem j)).1
  let op (j : Fin i.1.2.1.length) : Operation i.1 := ⟨j, ⟨0, by rw [len]; decide⟩⟩
  have unit (j) : opLength i.1 (op j) = 1 :=
    (hw.2.1 _ (i.1.2.1.get_mem j)).2 _ (List.get_mem _ (op j).2)
  let f (j : Fin i.1.2.1.length) := (a (op j), t (op j))
  have each (j) : row i.1.2.2 (i.1.2.1.get j) (f j) := by
    refine ⟨?_, len j, ?_⟩
    · have ht := fin (op j)
      rw [unit] at ht
      exact ht
    intro o ho
    obtain ⟨k, rfl⟩ := List.get_of_mem ho
    have hk : k = (op j).2 := by
      change k = (⟨0, _⟩ : Fin (i.1.2.1.get j).length)
      exact Fin.ext (by change k.val = 0; have := len j; omega)
    rw [hk]
    refine ⟨unit j, ?_, eligible' (op j)⟩
    intro m hm
    obtain ⟨lo, hi⟩ := hw.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) m hm
    rw [hw.1.1] at hi
    omega
  refine ⟨List.ofFn f, hw.1.1, List.length_ofFn, ?_, ?_, ?_, table_complete i hw⟩
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zip, List.getElem_ofFn]
    exact each ⟨k, by simpa using hk⟩
  · apply List.nodup_iff_injective_get.mpr
    intro j k h
    rw [List.get_ofFn, List.get_ofFn] at h
    have inj : Function.Injective f := by
      intro j k eq
      by_contra ne
      have hne : op j ≠ op k := fun e => ne (congrArg Sigma.fst e)
      have hm : a (op j) = a (op k) := congrArg Prod.fst eq
      have ht : t (op j) = t (op k) := congrArg Prod.snd eq
      have := excl _ _ hne hm (by rw [unit]; decide) (by rw [unit]; decide)
      rw [unit, unit] at this
      omega
    exact Fin.ext (congrArg (@Fin.val i.1.2.1.length) (inj h))
  · intro e he
    obtain ⟨hj, hk⟩ := hw.2.2.1.1 _ he
    have h := inc (op ⟨e.1, hj⟩) (op ⟨e.2, hk⟩) he
    rw [unit] at h
    have h₁ : e.1 < (List.ofFn f).length := by simpa using hj
    have h₂ : e.2 < (List.ofFn f).length := by simpa using hk
    refine ⟨h₁, h₂, ?_⟩
    rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, List.getElem_ofFn,
      List.getElem_ofFn]
    exact h

/-! ### Raw verifier -/

public abbrev Bits := List Bool
private abbrev pack (x y : Bits) := delimit x ++ y
private abbrev num (x : Bits) := decodeNat x
private abbrev pair (x : Bits) := (num (firstFrame x), num (afterFrame x))

private def pairTest (p q : Bits) : Bool :=
  decide ((pair p).1 = (pair q).1) && decide ((pair p).2 = (pair q).2)

-- The context is the pair (R, e); the candidate final arc is f.
private def stepTest (c f : Bits) : Bool :=
  decide ((pair f).2 = (pair (afterFrame c)).2) &&
    anyF pairTest (pack (firstFrame (afterFrame c)) (firstFrame f)) (firstFrame c)

private def viaTest (E R e : Bits) : Bool := anyF stepTest (pack R e) E

private def justifyTest (c e : Bits) : Bool :=
  anyF pairTest e (firstFrame c) || viaTest (firstFrame c) (afterFrame c) e

private def forkTest (c f : Bits) : Bool :=
  viaTest (firstFrame (firstFrame c)) (afterFrame (firstFrame c)) (afterFrame c) ||
    viaTest (firstFrame (firstFrame c)) (afterFrame (firstFrame c)) f ||
    pairTest (afterFrame c) f ||
    (!decide ((pair (afterFrame c)).1 = (pair f).1) &&
      !decide ((pair (afterFrame c)).2 = (pair f).2))

private def forksTest (c e : Bits) : Bool := allF forkTest (pack c e) (firstFrame c)

private def arcTest (S e : Bits) : Bool :=
  frameLt (firstFrame e) S && frameLt (afterFrame e) S &&
    decide ((pair (frameAt (firstFrame e) S)).2 < (pair (frameAt (afterFrame e) S)).2)

private def opTest (m o : Bits) : Bool :=
  decide (num (firstFrame o) = num [true]) &&
    allF (fun _ u => decide (num u = num [true]) || decide (num u = num [false, true])) []
      (afterFrame o) &&
    anyF (fun v u => decide (num u = num v)) m (afterFrame o)

private def rowTest (K job s : Bits) : Bool :=
  decide ((pair s).2 < num K) && frameCountEq [true] job && allF opTest (firstFrame s) job

-- A noncanonical payload gains its implicit leading one without changing the value.
private def canonical (p : Bits) : Bool := !decide (num p = num (p ++ [true]))

private def uniqueTest (S : Bits) : Bool :=
  allF (fun _ p => canonical (firstFrame p) && canonical (afterFrame p)) [] S &&
    FrameCount.countCheck false S [true, true]

@[no_expose] public def checkRaw (x w : Bits) : Bool :=
  let E := afterFrame x
  let S := firstFrame w
  let c := pack E (afterFrame w)
  let data := afterFrame (firstFrame x)
  decide (num (firstFrame (firstFrame x)) = num [false, true]) &&
    all2 rowTest (afterFrame data) (firstFrame data) S && uniqueTest S &&
    allF arcTest S E && allF justifyTest c (afterFrame w) && allF forksTest c E

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Pairs × Pairs) q.2).isSome &&
    checkRaw q.1 q.2

/-! ### Relating the raw checks to decoded data -/

private theorem all_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} (hx : bitDecode x = some l) (Q : α → Prop)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ l, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun p a hp =>
    Bool.eq_iff_iff.mpr (by simpa using h p a hp))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem any_spec {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} (hx : bitDecode x = some l) (Q : α → Prop)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ l, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun p a hp =>
    Bool.eq_iff_iff.mpr (by simpa using h p a hp))]
  simp only [List.any_eq_true, decide_eq_true_eq]

private theorem num_eq {x : Bits} {n : ℕ} (hx : bitDecode x = some n) : num x = n :=
  Option.some.inj hx

private theorem pair_eq {x : Bits} {e : ℕ × ℕ} (hx : bitDecode x = some e) : pair x = e :=
  Prod.ext (num_eq (decode_pair_fields hx).1) (num_eq (decode_pair_fields hx).2)

private theorem pairTest_iff (p q : Bits) : pairTest p q = true ↔ pair p = pair q := by
  simp only [pairTest, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, pair]

private theorem contains_iff {x : Bits} {l : Pairs} (hx : bitDecode x = some l) (p : Bits) :
    anyF pairTest p x = true ↔ pair p ∈ l := by
  rw [any_spec hx (fun e => pair p = e) (fun _ _ he => by rw [pairTest_iff, pair_eq he])]
  simp

private theorem viaTest_iff {x y : Bits} {E R : Pairs} (hx : bitDecode x = some E)
    (hy : bitDecode y = some R) (p : Bits) : viaTest x y p = true ↔ via E R (pair p) := by
  unfold viaTest via
  refine any_spec hx _ ?_
  intro q f hq
  simp only [stepTest, pack, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    decide_eq_true_eq, contains_iff hy, pair, num_eq (decode_pair_fields hq).1,
    num_eq (decode_pair_fields hq).2]

private theorem forksTest_iff {x y : Bits} {E R : Pairs} (hx : bitDecode x = some E)
    (hy : bitDecode y = some R) : allF forksTest (pack x y) x = true ↔ forks E R := by
  unfold forks
  refine all_spec hx _ ?_
  intro p e hp
  simp only [forksTest, pack, firstFrame_delimit]
  refine all_spec hx _ ?_
  intro q f hq
  simp only [forkTest, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
    Bool.and_eq_true, viaTest_iff hx hy, pairTest_iff, pair_eq hp, pair_eq hq,
    Bool.not_eq_true', decide_eq_false_iff_not, or_assoc, num_eq (decode_pair_fields hp).1,
    num_eq (decode_pair_fields hp).2, num_eq (decode_pair_fields hq).1,
    num_eq (decode_pair_fields hq).2]

private theorem arcTest_iff {s x : Bits} {S E : Pairs} (hs : bitDecode s = some S)
    (hx : bitDecode x = some E) : allF arcTest s x = true ↔ respects S E := by
  unfold respects
  refine all_spec hx _ ?_
  intro p e hp
  rw [← pair_eq hp]
  simp only [arcTest, Bool.and_eq_true, decide_eq_true_eq, frameLt_decode hs, and_assoc]
  by_cases hj : decodeNat (firstFrame p) < S.length
  · by_cases hk : decodeNat (afterFrame p) < S.length
    · rw [num_eq (decode_pair_fields (frameAt_decode hs hj)).2,
        num_eq (decode_pair_fields (frameAt_decode hs hk)).2]
      simp only [num, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      rfl
    · simp [num, hk]
  · simp [num, hj]

private theorem rowTest_iff {k x p : Bits} {K : ℕ} {J : Job} {s : ℕ × ℕ}
    (hk : bitDecode k = some K) (hx : bitDecode x = some J) (hp : bitDecode p = some s) :
    rowTest k x p = true ↔ row K J s := by
  have one : decodeNat [true] = 1 := rfl
  have two : num [false, true] = 2 := rfl
  simp only [rowTest, row, Bool.and_eq_true, decide_eq_true_eq, num_eq hk,
    num_eq (decode_pair_fields hp).2, frameCountEq_decode hx, one, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => all_spec hx _ ?_
  intro q o hq
  obtain ⟨hlen, hm⟩ := decode_pair_fields hq
  simp only [opTest, Bool.and_eq_true, decide_eq_true_eq, num_eq hlen, and_assoc]
  refine and_congr Iff.rfl (and_congr (all_spec hm _ ?_) ?_)
  · intro u m hu
    simp only [Bool.or_eq_true, decide_eq_true_eq, num_eq hu, two]
    rfl
  · rw [any_spec hm (fun m => m = s.1) (fun u m hu => by
      rw [decide_eq_true_eq, num_eq hu, num_eq (decode_pair_fields hp).1])]
    simp

/-! ### Collision check -/

open Cslib.Complexity.FramedCNF in
private theorem canonical_iff {p : Bits} {n : ℕ} (h : bitDecode p = some n) :
    canonical p = true ↔ p = bitEncode n := by
  have eq : encodeNat n = normalizeNat p := by
    rw [normalizeNat_eq_encode_decode, ← num_eq h]
  have app : encodeNat (decodeNat (p ++ [true])) = p ++ [true] := by
    rw [← normalizeNat_eq_encode_decode]
    simp [normalizeNat]
  have inj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  simp only [canonical, Bool.not_eq_true', decide_eq_false_iff_not, num_eq h]
  change (¬ n = decodeNat (p ++ [true])) ↔ p = encodeNat n
  rw [← inj.eq_iff, eq, app]
  unfold normalizeNat
  split <;> simp

private theorem canonical_pair {p : Bits} {e : ℕ × ℕ} (h : bitDecode p = some e) :
    (canonical (firstFrame p) && canonical (afterFrame p)) = true ↔ p = bitEncode e := by
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts h
  rw [Bool.and_eq_true, firstFrame_delimit, afterFrame_delimit, canonical_iff ha, canonical_iff hb]
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro he
    change delimit a ++ b = delimit (bitEncode e.1) ++ bitEncode e.2 at he
    exact ⟨by simpa only [firstFrame_delimit] using congrArg firstFrame he,
      by simpa only [afterFrame_delimit] using congrArg afterFrame he⟩

private theorem uniqueTest_iff {s : Bits} {S : Pairs} (hs : bitDecode s = some S) :
    uniqueTest s = true ↔ s = bitEncode S ∧ S.Nodup := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some S at hs
  obtain ⟨bs, hb, hmap⟩ := Option.bind_eq_some_iff.mp hs
  have hf := List.mapM_eq_some_iff_forall₂.mp hmap
  have hcanon : (∀ p ∈ bs, (canonical (firstFrame p) && canonical (afterFrame p)) = true) ↔
      bs = S.map bitEncode := by
    clear hb hmap hs
    induction hf with
    | nil => simp
    | cons he _ ih => simp only [List.forall_mem_cons, canonical_pair he, ih, List.map_cons,
        List.cons.injEq]
  have hbits : ∀ L : Pairs, ((L.map bitEncode).map delimit).flatten = bitEncode L := by
    intro L
    induction L with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.map_cons, List.flatten_cons, ih]; rfl
  have hcount : (∀ p ∈ bs, (decide (2 ≤ bs.count p) == false) = true) ↔ bs.Nodup := by
    simp only [beq_iff_eq, decide_eq_false_iff_not, List.nodup_iff_count_eq_one]
    exact forall_congr' fun p => forall_congr' fun hp => by
      have := List.count_pos_iff.mpr hp
      omega
  have hraw := blocks_decode_sound hb
  rw [uniqueTest, Bool.and_eq_true]
  simp only [allF, FrameCount.countCheck, hb, List.all_eq_true,
    List.length_cons, List.length_nil, hcanon, hcount]
  constructor
  · rintro ⟨rfl, hd⟩
    exact ⟨hraw.trans (hbits S), hd.of_map bitEncode⟩
  · rintro ⟨he, hd⟩
    have hblocks : ∀ L : Pairs, undelimitBlocks (bitEncode L) = some (L.map bitEncode) := by
      intro L
      induction L with
      | nil => rfl
      | cons a l ih =>
        change undelimitBlocks (delimit (bitEncode a) ++ bitEncode l) = _
        rw [blocks_delimit, ih]; rfl
    rw [he, hblocks] at hb
    have hinj : Function.Injective (bitEncode (α := ℕ × ℕ)) := fun a b h => by
      simpa using congrArg (bitDecode (α := ℕ × ℕ)) h
    have hbs := (Option.some.inj hb).symm
    exact ⟨hbs, hbs.symm ▸ hd.map hinj⟩

public theorem checkRaw_iff {x w : Bits} {i : Inst} {S R : Pairs} (hx : bitDecode x = some i)
    (hw : bitDecode w = some (S, R)) :
    checkRaw x w = true ↔ firstFrame w = bitEncode S ∧ good i S R := by
  classical
  obtain ⟨hmain, hE⟩ := decode_pair_fields hx
  obtain ⟨hm, hdata⟩ := decode_pair_fields hmain
  obtain ⟨hJ, hK⟩ := decode_pair_fields hdata
  obtain ⟨hS, hR⟩ := decode_pair_fields hw
  have hjust : allF justifyTest (pack (afterFrame x) (afterFrame w)) (afterFrame w) = true ↔
      justified i.2 R := by
    unfold justified
    refine all_spec hR _ ?_
    intro p e hp
    simp only [justifyTest, pack, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      contains_iff hE, viaTest_iff hE hR, pair_eq hp]
  have two : num [false, true] = 2 := rfl
  simp only [checkRaw, Bool.and_eq_true, decide_eq_true_eq, num_eq hm, two, hjust,
    uniqueTest_iff hS, arcTest_iff hS hE, forksTest_iff hE hR, good]
  rw [all2_decode (Q := fun j s => decide (row i.1.2.2 j s)) hJ hS (fun _ _ _ _ hj hs =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, rowTest_iff hK hj hs]))]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [eq_comm (a := S.length)]
  tauto

/-! ### Polynomial time -/

private theorem polyPairTest {p q : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun s => pairTest (p s) (q s) :=
  combine Bool.and (polyNatEq (hp.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (polyNatEq (hp.comp polyAfterFrame) (hq.comp polyAfterFrame))

private theorem polyVia {E R e : Bits → Bits} (hE : IsPolyTime E) (hR : IsPolyTime R)
    (he : IsPolyTime e) : IsPolyTime fun s => viaTest (E s) (R s) (e s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have step : IsPolyTime fun s => stepTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp A) ((F.comp A).comp A))
      (polyAnyF (P := pairTest) (polyPairTest F A)
        (polyPack ((F.comp A).comp F) (A.comp F)) (F.comp F))
  exact polyAnyF step (polyPack hR he) hE

private theorem polyForks : IsPolyTime fun s => forksTest (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have E := (F.comp F).comp F
  have R := (F.comp F).comp A
  have e := F.comp A
  have fork : IsPolyTime fun s => forkTest (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (polyVia E R e) (polyVia E R A))
      (polyPairTest e A)) (combine Bool.and (polyNotB (polyNatEq (e.comp F) (A.comp F)))
        (polyNotB (polyNatEq (e.comp A) (A.comp A))))
  exact polyAllF fork (polyPack F A) (F.comp F)

private theorem polyRow : IsPolyTime fun s => rowTest (firstFrame s) (firstFrame (afterFrame s))
    (afterFrame (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have one := polyConst [true]
  have two := polyConst [false, true]
  have op : IsPolyTime fun s => opTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (A.comp F) one)
      (polyAllF (P := fun _ u => decide (num u = num [true]) || decide (num u = num [false, true]))
        (combine Bool.or (polyNatEq A one) (polyNatEq A two)) (polyConst []) (A.comp A)))
      (polyAnyF (P := fun v u => decide (num u = num v)) (polyNatEq A F) F (A.comp A))
  exact combine Bool.and (combine Bool.and (polyNatLt ((A.comp A).comp A) F)
    (polyFrameCountEq one (A.comp F))) (polyAllF op ((A.comp A).comp F) (A.comp F))

private theorem polyUnique {S : Bits → Bits} (hS : IsPolyTime S) :
    IsPolyTime fun s => uniqueTest (S s) := by
  have can {p : Bits → Bits} (hp : IsPolyTime p) : IsPolyTime fun s => canonical (p s) :=
    polyNotB (polyNatEq hp (StreamScan.polyAppend hp (polyConst [true])))
  have count := (StreamScan.polyPair hS (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (polyAllF (P := fun _ p => canonical (firstFrame p) &&
    canonical (afterFrame p)) (combine Bool.and (can (polyAfterFrame.comp polyFirstFrame))
      (can (polyAfterFrame.comp polyAfterFrame))) (polyConst []) hS) count

public theorem polyCheck {X W : Bits → Bits} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => checkRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have arc : IsPolyTime fun s => arcTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (A.comp F) F) (polyFrameLt (A.comp A) F))
      (polyNatLt ((polyFrameAt (A.comp F) F).comp A) ((polyFrameAt (A.comp A) F).comp A))
  have just : IsPolyTime fun s => justifyTest (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF (P := pairTest) (polyPairTest F A) A (F.comp F))
      (polyVia (F.comp F) (F.comp A) A)
  have E := hX.comp A
  have S := hW.comp F
  have R := hW.comp A
  have c := polyPack E R
  have data := (hX.comp F).comp A
  have machines := polyNatEq ((hX.comp F).comp F) (polyConst [false, true])
  have rows := polyAll2 polyRow (data.comp A) (data.comp F) S
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and machines rows) (polyUnique S)) (polyAllF arc S E)) (polyAllF just c R))
    (polyAllF polyForks c E)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp unframe
  have W := polyAfterFrame.comp unframe
  have pairs : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have job : PolyDecodable Job := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))
  have inst : PolyDecodable Inst := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list job) polyDecodable_nat)) pairs
  have h := combine Bool.and (combine Bool.and (inst _ X) (polyDecodable_prod pairs pairs _ W))
    (polyCheck X W)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Certificate length -/

private theorem pairs_bound (L : Pairs) (B : ℕ)
    (h : ∀ p ∈ L, p.1.size ≤ B ∧ p.2.size ≤ B) :
    (bitEncode L).length ≤ L.length * (6 * B + 3) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons p L ih =>
    obtain ⟨hp, hL⟩ := List.forall_mem_cons.mp h
    have := ih hL
    change (delimit (bitEncode p) ++ bitEncode L).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul L.length 1, Nat.one_mul]
    omega

private theorem data_bound {x : Bits} {i : Inst} (hx : bitDecode x = some i) :
    i.1.2.1.length ≤ x.length ∧ i.1.2.2.size ≤ x.length + 1 := by
  obtain ⟨_, _, rfl, hmain, -⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, -, hdata⟩ := decoded_pair_parts hmain
  obtain ⟨j, k, rfl, hj, hk⟩ := decoded_pair_parts hdata
  have hlen := decoded_list_length_le hj
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le k
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    BinaryNatEncoding.length_encodeNat, show decodeNat k = i.1.2.2 from num_eq hk] at hsize
  simp only [List.length_append, length_delimit]
  exact ⟨hlen.trans (by omega), hsize.trans (by omega)⟩

public noncomputable def budget : Polynomial ℕ :=
  let B := Polynomial.X + Polynomial.C 2
  let perPair := Polynomial.C 6 * B + Polynomial.C 3
  Polynomial.C 2 * (B * perPair) + 1 + B * B * perPair

public theorem short {x : Bits} {i : Inst} {S : Pairs} (hx : bitDecode x = some i)
    (h : good i S (table i.1.2.1.length i.2)) :
    (bitEncode (S, table i.1.2.1.length i.2)).length ≤ budget.eval x.length := by
  let B := x.length + 2
  let R := table i.1.2.1.length i.2
  obtain ⟨hn, hk⟩ := data_bound hx
  obtain ⟨-, hl, rows, -⟩ := h
  have sizes (a : ℕ) (ha : a ≤ B) : a.size ≤ B :=
    (show a.size ≤ a from Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have sBound : (bitEncode S).length ≤ B * (6 * B + 3) := by
    refine (pairs_bound S B ?_).trans (Nat.mul_le_mul_right _ (by unfold B; omega))
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have hz : j < (i.1.2.1.zip S).length := by simp [← hl, hj]
    have r := rows _ (List.getElem_mem hz)
    rw [List.getElem_zip] at r
    obtain ⟨ht, hjob, hop⟩ := r
    have hpos : 0 < i.1.2.1[j].length := by rw [hjob]; decide
    obtain ⟨-, hm, hmem⟩ := hop _ (List.getElem_mem hpos)
    have hm' : S[j].1 = 1 ∨ S[j].1 = 2 := hm _ hmem
    exact ⟨sizes _ (by unfold B; omega), (Nat.size_le_size ht.le).trans
      (hk.trans (Nat.le_succ _))⟩
  have rBound : (bitEncode R).length ≤ B * B * (6 * B + 3) := by
    have hlen : R.length ≤ B * B := by
      unfold R table
      rw [List.length_map]
      refine (List.length_filter_le _ _).trans ?_
      rw [List.length_product, List.length_finRange]
      exact Nat.mul_le_mul (by unfold B; omega) (by unfold B; omega)
    refine (pairs_bound R B ?_).trans (Nat.mul_le_mul_right _ hlen)
    intro e he
    obtain ⟨j, k, -, rfl⟩ := mem_table.mp he
    exact ⟨sizes _ (by unfold B; omega), sizes _ (by unfold B; omega)⟩
  change (delimit (bitEncode S) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 sBound) 1) rBound

/-- **`PMPM2|chains; pᵢ = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesUnitChainsMakespan_mem_NP :
    multipurposeParallelTwoMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [multipurposeParallelTwoMachinesUnitChainsMakespanDec, hx, verify]
  | some i =>
    simp only [multipurposeParallelTwoMachinesUnitChainsMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hs⟩
      obtain ⟨S, h⟩ := complete hw hs
      let R := table i.1.2.1.length i.2
      refine ⟨bitEncode (S, R), short hx h, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      refine (checkRaw_iff hx (bitDecode_bitEncode (S, R))).mpr ⟨?_, h⟩
      exact firstFrame_delimit (bitEncode S) (bitEncode R)
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Pairs × Pairs) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((checkRaw_iff hx hw).mp hv).2

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsMakespan
