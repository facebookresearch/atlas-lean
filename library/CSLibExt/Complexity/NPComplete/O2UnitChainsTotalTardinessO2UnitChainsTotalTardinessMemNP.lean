/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# OPEN SHOP `O2|p_ij=1;chains|ΣT_i` belongs to NP

This module proves `o2UnitChainsTotalTardiness_mem_NP`.

A certificate has three parts: a list of indices `0, …, N` with unary witnesses of their
predecessors, so that the verifier can quantify over all jobs, all arcs and all small times; the
rows `(σ 0 j, σ 1 j)` of start times; and a list of tokens `(j, t)`. The verifier checks that the
arcs form chains, that the rows form a two-machine open-shop schedule obeying the arcs, and that
every unit `t` with `d_j ≤ t < C_j` of tardiness is covered by a token `(j, t)`, with at most
`K` tokens. Every test only compares numbers, so the verifier is built from the polynomial-time
loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`.

A feasible schedule is first compressed: replacing each start time by its rank among all start
times keeps the schedule feasible, does not increase any completion time, and makes every
start time smaller than `2 n`, so the certificate is polynomially short.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MetaMathlibExt BitstringEncoding ComplexityTheory

section Helpers

open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Computability (decodeNat)

private abbrev Bits := List Bool
private abbrev Input := F3UnitChainsLateJobsInstance
private abbrev Indices := List ℕ × List (List ℕ)
private abbrev Cert := Indices × List (ℕ × ℕ) × List (ℕ × ℕ)

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

/-! ### Polynomial-time readers and tests -/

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

private theorem Test.either {p q : E → Prop} (h : Test p) (k : Test q) :
    Test (fun e => p e ∨ q e) := by
  classical
  simpa only [imp_iff_not_or, not_not] using h.neg.imp k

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

/-! ### Quantifying over indices -/

/-- The index list `u.1` contains the length of `xs` and is closed downwards, as witnessed by the
unary lists `u.2`. -/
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

/-- `p n` holds for every index `n ∈ u.1` below the length of `xs`. -/
private def Loop (u : Indices) (xs : List A) (p : ℕ → Prop) : Prop :=
  ∀ n ∈ u.1, n < xs.length → p n

private theorem Read.loop {f : E → Indices} {g : E → List A} {p : E × ℕ → Prop}
    (h : Read f) (k : Read g) (a : Test p) :
    Test (fun e => Loop (f e) (g e) (fun n => p (e, n))) :=
  h.left.all ((lastRead.below k.up).imp a)

omit [BitstringEncoding A] in
private theorem covers_down {u : Indices} {xs : List A} (h : Covers u xs) {n : ℕ}
    (hn : n ∈ u.1) {m : ℕ} (hm : m ≤ n) : m ∈ u.1 := by
  induction hm using Nat.decreasingInduction with
  | self => exact hn
  | of_succ k _ ih =>
    obtain ⟨m', hm', l, _, hl, he⟩ := h.2 _ ih (Nat.succ_ne_zero _)
    rw [List.length_cons, hl] at he
    exact Nat.succ.inj he ▸ hm'

omit [BitstringEncoding A] in
private theorem loop_iff {u : Indices} {xs : List A} (h : Covers u xs) (p : ℕ → Prop) :
    Loop u xs p ↔ ∀ i : Fin xs.length, p i.val :=
  ⟨fun a i => a _ (covers_down h h.1 i.isLt.le) i.isLt, fun a n _ hn => a ⟨n, hn⟩⟩

/-! ### The check on decoded instances -/

/-- The certified start times `(σ 0 j, σ 1 j)` of job `j`. -/
private def row (z : List (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := z.getD j (0, 0)

/-- Job `j`: its start times are different indices, and every tardy time in `u.1` carries a
token. -/
private def JobCheck (d : List ℕ) (u : Indices) (z F : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  (row z j).1 ∈ u.1 ∧ (row z j).2 ∈ u.1 ∧
    ¬ (row z j).1 = (row z j).2 ∧
    ∀ t ∈ u.1, ¬ t < d.getD j 0 → (¬ (row z j).1 < t ∨ ¬ (row z j).2 < t) → (j, t) ∈ F

/-- Different jobs start at different times on each machine. -/
private def PairCheck (z : List (ℕ × ℕ)) (i j : ℕ) : Prop :=
  ¬ i = j → ¬ (row z i).1 = (row z j).1 ∧ ¬ (row z i).2 = (row z j).2

/-- Every operation of `a.2` starts after every operation of `a.1` is completed. -/
private def ArcCheck (z : List (ℕ × ℕ)) (a : ℕ × ℕ) : Prop :=
  ((row z a.1).1 < (row z a.2).1 ∧ (row z a.1).1 < (row z a.2).2) ∧
    (row z a.1).2 < (row z a.2).1 ∧ (row z a.1).2 < (row z a.2).2

/-- Assuming `Covers u A`, the arcs are distinct, name jobs, and no two share a tail or a head. -/
private def ChainCheck (u : Indices) (d : List ℕ) (A : List (ℕ × ℕ)) : Prop :=
  (Loop u A fun p => Loop u A fun q => ¬ p = q →
    ¬ ((A.getD p (0, 0)).1 = (A.getD q (0, 0)).1 ∧ (A.getD p (0, 0)).2 = (A.getD q (0, 0)).2)) ∧
    (∀ a ∈ A, a.1 < d.length ∧ a.2 < d.length) ∧
    (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a.2 = b.2) ∧
    ∀ a ∈ A, ∀ b ∈ A, a.2 = b.2 → a.1 = b.1

/-- The check of a certificate `(u, z, F)` against an instance `(d, A, K)`. -/
private def Accept (x : Input) (w : Cert) : Prop :=
  Covers w.1 x.1 ∧ Covers w.1 x.2.1 ∧ ChainCheck w.1 x.1 x.2.1 ∧
    (Loop w.1 x.1 fun j => JobCheck x.1 w.1 w.2.1 w.2.2 j) ∧
    (Loop w.1 x.1 fun i => Loop w.1 x.1 fun j => PairCheck w.2.1 i j) ∧
    (∀ a ∈ x.2.1, ArcCheck w.2.1 a) ∧ ¬ x.2.2 < w.2.2.length

private theorem chainTest {f : E → Indices} {g : E → List ℕ} {l : E → List (ℕ × ℕ)}
    (h : Read f) (k : Read g) (t : Read l) :
    Test (fun e => ChainCheck (f e) (g e) (l e)) := by
  have p : Read (fun e : E × (ℕ × ℕ) => e.2) := lastRead
  have q : Read (fun e : (E × (ℕ × ℕ)) × (ℕ × ℕ) => e.2) := lastRead
  have i : Read (fun e : E × ℕ => e.2) := lastRead
  have j : Read (fun e : (E × ℕ) × ℕ => e.2) := lastRead
  have a : Read (fun e : (E × ℕ) × ℕ => (l e.1.1).getD e.1.2 (0, 0)) :=
    t.up.up.lookup i.up (0, 0)
  have b : Read (fun e : (E × ℕ) × ℕ => (l e.1.1).getD e.2 (0, 0)) := t.up.up.lookup j (0, 0)
  exact (h.loop t (h.up.loop t.up ((i.up.eqN j).neg.imp
      ((a.left.eqN b.left).both (a.right.eqN b.right)).neg))).both
    ((t.all ((p.left.below k.up).both (p.right.below k.up))).both
      ((t.all (t.up.all ((p.up.left.eqN q.left).imp (p.up.right.eqN q.right)))).both
        (t.all (t.up.all ((p.up.right.eqN q.right).imp (p.up.left.eqN q.left))))))

private theorem jobTest {fd : E → List ℕ} {fu : E → Indices} {fz fF : E → List (ℕ × ℕ)}
    {fj : E → ℕ} (d : Read fd) (u : Read fu) (z : Read fz) (F : Read fF) (j : Read fj) :
    Test (fun e => JobCheck (fd e) (fu e) (fz e) (fF e) (fj e)) := by
  have r := z.lookup j (0, 0)
  have s : Read (fun e : E × ℕ => e.2) := lastRead
  exact (r.left.member u.left).both ((r.right.member u.left).both
    ((r.left.eqN r.right).neg.both
      (u.left.all ((s.lt (d.up.lookup j.up 0)).neg.imp
        (((r.left.up.lt s).neg.either (r.right.up.lt s).neg).imp (j.up.edge s F.up))))))

private theorem pairTest {fz : E → List (ℕ × ℕ)} {a b : E → ℕ} (z : Read fz) (i : Read a)
    (j : Read b) : Test (fun e => PairCheck (fz e) (a e) (b e)) := by
  have r := z.lookup i (0, 0)
  have s := z.lookup j (0, 0)
  exact (i.eqN j).neg.imp ((r.left.eqN s.left).neg.both (r.right.eqN s.right).neg)

private theorem arcTest {fz : E → List (ℕ × ℕ)} {fa : E → ℕ × ℕ} (z : Read fz) (a : Read fa) :
    Test (fun e => ArcCheck (fz e) (fa e)) := by
  have r := z.lookup a.left (0, 0)
  have s := z.lookup a.right (0, 0)
  exact ((r.left.lt s.left).both (r.left.lt s.right)).both
    ((r.right.lt s.left).both (r.right.lt s.right))

private theorem acceptTest : Test (fun e : Input × Cert => Accept e.1 e.2) := by
  have x : Read (fun e : Input × Cert => e.1) := selfRead.left
  have w : Read (fun e : Input × Cert => e.2) := lastRead
  have u := w.left
  have d := x.left
  have A := x.right.left
  have i : Read (fun e : (Input × Cert) × ℕ => e.2) := lastRead
  have j : Read (fun e : ((Input × Cert) × ℕ) × ℕ => e.2) := lastRead
  exact (u.covers d).both ((u.covers A).both ((chainTest u d A).both
    ((u.loop d (jobTest d.up u.up w.right.left.up w.right.right.up i)).both
      ((u.loop d (u.up.loop d.up (pairTest w.right.left.up.up i.up j))).both
        ((A.all (arcTest w.right.left.up lastRead)).both
          (x.right.right.below w.right.right).neg)))))

/-! ### Soundness -/

/-- Tokens covering every unit of tardiness bound the total tardiness. -/
private theorem sum_le_length {n : ℕ} (c d : Fin n → ℕ) (F : List (ℕ × ℕ))
    (h : ∀ j : Fin n, ∀ t, d j ≤ t → t < c j → ((j : ℕ), t) ∈ F) :
    ∑ j, (c j - d j) ≤ F.length := by
  classical
  calc ∑ j, (c j - d j) = ∑ j, (Finset.Ico (d j) (c j)).card := by simp
    _ = (Finset.univ.sigma fun j => Finset.Ico (d j) (c j)).card :=
        (Finset.card_sigma _ _).symm
    _ ≤ F.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => ((p.1 : ℕ), p.2)) ?_ ?_
      · intro p hp
        have hp' := Finset.mem_coe.mp hp
        rw [Finset.mem_sigma, Finset.mem_Ico] at hp'
        simpa using h p.1 p.2 hp'.2.1 hp'.2.2
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq] at hpq
        exact Sigma.ext (Fin.ext hpq.1) (heq_of_eq hpq.2)
    _ ≤ F.length := List.toFinset_card_le F

/-- The schedule of the certificate rows. -/
private def sched (z : List (ℕ × ℕ)) (k : Fin 2) (j : ℕ) : ℕ :=
  if (k : ℕ) = 0 then (row z j).1 else (row z j).2

private theorem sound {x : Input} {w : Cert} (h : Accept x w) :
    WellFormed x ∧ O2UnitChainsTotalTardinessFeasible x := by
  obtain ⟨d, A, K⟩ := x
  obtain ⟨u, z, F⟩ := w
  dsimp only [Accept] at h
  obtain ⟨hd, hA, ⟨hnd, hrange, hsucc, hpred⟩, hjob, hpair, harc, hK⟩ := h
  have hj := (loop_iff hd _).mp hjob
  have hp : ∀ i j : Fin d.length, PairCheck z i j :=
    fun i => (loop_iff hd _).mp ((loop_iff hd _).mp hpair i)
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ A) a b → (row z a).1 < (row z b).1 := by
    intro a b hab
    induction hab with
    | single e => exact (harc _ e).1.1
    | tail _ e ih => exact ih.trans (harc _ e).1.1
  refine ⟨⟨?_, hrange, fun a ha b hb e => Prod.ext e (hsucc a ha b hb e),
    fun a ha b hb e => Prod.ext (hpred a ha b hb e) e, fun i hi => lt_irrefl _ (key i i hi)⟩,
    fun k j => sched z k j, ⟨fun k i j he => ?_, fun j k k' he => ?_, fun i j hij k k' => ?_⟩,
    ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro p q he
    by_contra ne
    have := (loop_iff hA _).mp ((loop_iff hA _).mp hnd p) q (fun e => ne (Fin.ext e))
    simp only [List.getD_eq_getElem _ _ p.isLt, List.getD_eq_getElem _ _ q.isLt] at this
    simp only [List.get_eq_getElem] at he
    exact this ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · by_contra ne
    have := hp i j (fun e => ne (Fin.ext e))
    fin_cases k
    · exact this.1 (by simpa [sched] using he)
    · exact this.2 (by simpa [sched] using he)
  · have := (hj j).2.2.1
    fin_cases k <;> fin_cases k' <;> simp [sched] at he ⊢ <;> omega
  · have := harc ((i : ℕ), (j : ℕ)) hij
    simp only [ArcCheck] at this
    fin_cases k <;> fin_cases k' <;> simp [sched] <;> omega
  · refine le_trans (sum_le_length (fun j => max (sched z 0 j) (sched z 1 j) + 1)
      (fun j => d.get j) F fun j t h1 h2 => ?_) (not_lt.mp hK)
    obtain ⟨m1, m2, -, htard⟩ := hj j
    simp only [sched, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
      Nat.lt_succ_iff, le_max_iff] at h2
    have hm : t ∈ u.1 := h2.elim (covers_down hd m1) (covers_down hd m2)
    refine htard t hm ?_ (by omega)
    rw [List.getD_eq_getElem _ _ j.isLt]
    simp only [List.get_eq_getElem] at h1
    omega

/-! ### Compressing a schedule -/

/-- The start times of a schedule. -/
private def occ {m n : ℕ} (σ : Fin m → Fin n → ℕ) : Finset ℕ :=
  Finset.univ.image fun p : Fin m × Fin n => σ p.1 p.2

/-- The rank of `v` among the start times: the number of start times below `v`. -/
private def rank {m n : ℕ} (σ : Fin m → Fin n → ℕ) (v : ℕ) : ℕ :=
  ((occ σ).filter (· < v)).card

private theorem mem_occ {m n : ℕ} (σ : Fin m → Fin n → ℕ) (k : Fin m) (j : Fin n) :
    σ k j ∈ occ σ :=
  Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩

private theorem rank_lt {m n : ℕ} (σ : Fin m → Fin n → ℕ) {a b : ℕ} (ha : a ∈ occ σ)
    (hab : a < b) : rank σ a < rank σ b := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun v hv => ?_).mpr ⟨a, ?_, ?_⟩
  · simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans hab⟩
  · simp [Finset.mem_filter, ha, hab]
  · simp [Finset.mem_filter]

private theorem rank_le_self {m n : ℕ} (σ : Fin m → Fin n → ℕ) (v : ℕ) : rank σ v ≤ v := by
  calc rank σ v ≤ (Finset.range v).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx
        simpa using hx.2
    _ = v := Finset.card_range v

private theorem rank_lt_card {m n : ℕ} (σ : Fin m → Fin n → ℕ) {a : ℕ} (ha : a ∈ occ σ) :
    rank σ a < m * n := by
  calc rank σ a < (occ σ).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨a, ha, by simp⟩)
    _ ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_image_le
    _ = m * n := by simp

private theorem rank_inj {m n : ℕ} (σ : Fin m → Fin n → ℕ) {a b : ℕ} (ha : a ∈ occ σ)
    (hb : b ∈ occ σ) (h : rank σ a = rank σ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (rank_lt σ ha hab).ne
  · exact hab
  · exact absurd h (rank_lt σ hb hab).ne'

/-- **Compression.** Ranking the start times keeps a schedule feasible, does not increase any
start time and bounds them by `2 n`. -/
private theorem compress {n : ℕ} {A : List (ℕ × ℕ)} {σ : Fin 2 → Fin n → ℕ}
    (hs : IsUnitOpenShopSchedule 2 n A σ) :
    ∃ τ : Fin 2 → Fin n → ℕ, IsUnitOpenShopSchedule 2 n A τ ∧ (∀ k j, τ k j ≤ σ k j) ∧
        ∀ k j, τ k j < 2 * n := by
  obtain ⟨hmach, hjob, hprec⟩ := hs
  exact ⟨fun k j => rank σ (σ k j),
    ⟨fun k j j' h => hmach k (rank_inj σ (mem_occ σ _ _) (mem_occ σ _ _) h),
      fun j k k' h => hjob j (rank_inj σ (mem_occ σ _ _) (mem_occ σ _ _) h),
      fun i j hij k k' => rank_lt σ (mem_occ σ _ _) (hprec i j hij k k')⟩,
    fun k j => rank_le_self σ _, fun k j => rank_lt_card σ (mem_occ σ _ _)⟩

/-! ### Completeness -/

/-- The indices `0, …, N` with unary witnesses of their predecessors. -/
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

/-- The completion time of job `j`. -/
private def compl {n : ℕ} (τ : Fin 2 → Fin n → ℕ) (j : Fin n) : ℕ := max (τ 0 j) (τ 1 j) + 1

/-- The certificate rows of a schedule. -/
private def rowsOf {n : ℕ} (τ : Fin 2 → Fin n → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun j => (τ 0 j, τ 1 j)

/-- One token `(j, t)` for every unit `d_j ≤ t < C_j` of tardiness. -/
private def tokens (d : List ℕ) (τ : Fin 2 → Fin d.length → ℕ) : List (ℕ × ℕ) :=
  (List.ofFn fun j =>
    (List.range' (d.get j) (compl τ j - d.get j)).map fun t => ((j : ℕ), t)).flatten

private theorem row_rowsOf {n : ℕ} (τ : Fin 2 → Fin n → ℕ) (j : Fin n) :
    row (rowsOf τ) j = (τ 0 j, τ 1 j) := by
  simp [row, rowsOf]

private theorem mem_tokens {d : List ℕ} (τ : Fin 2 → Fin d.length → ℕ) (j : Fin d.length) {t : ℕ}
    (h1 : d.get j ≤ t) (h2 : t < compl τ j) : ((j : ℕ), t) ∈ tokens d τ := by
  rw [tokens, List.mem_flatten]
  exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩,
    List.mem_map.mpr ⟨t, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩⟩

private theorem tokens_length {d : List ℕ} (τ : Fin 2 → Fin d.length → ℕ) :
    (tokens d τ).length = ∑ j, (compl τ j - d.get j) := by
  simp [tokens, List.length_flatten, List.sum_ofFn]

private theorem of_mem_tokens {d : List ℕ} (τ : Fin 2 → Fin d.length → ℕ) {p : ℕ × ℕ}
    (hp : p ∈ tokens d τ) : ∃ j : Fin d.length, p.1 = j ∧ p.2 < compl τ j := by
  rw [tokens, List.mem_flatten] at hp
  obtain ⟨l, hl, hpl⟩ := hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpl
  rw [List.mem_range'_1] at ht
  exact ⟨j, rfl, by omega⟩

private theorem complete {x : Input} (hw : WellFormed x) {τ : Fin 2 → Fin x.1.length → ℕ}
    (hs : IsUnitOpenShopSchedule 2 x.1.length x.2.1 τ)
    (hlt : ∀ k j, τ k j < 2 * x.1.length)
    (hK : ∑ j, (compl τ j - x.1.get j) ≤ x.2.2) :
    Accept x (indicesOf (3 * x.1.length + x.2.1.length), rowsOf τ, tokens x.1 τ) := by
  have cd : Covers (indicesOf (3 * x.1.length + x.2.1.length)) x.1 :=
    covers_indicesOf (by omega)
  have cA : Covers (indicesOf (3 * x.1.length + x.2.1.length)) x.2.1 :=
    covers_indicesOf (by omega)
  obtain ⟨hnd, hrange, hsucc, hpred, -⟩ := hw
  obtain ⟨hmach, hjob, hprec⟩ := hs
  have mem : ∀ k j, τ k j ∈ (indicesOf (3 * x.1.length + x.2.1.length)).1 := fun k j =>
    List.mem_range.mpr (by have := hlt k j; omega)
  refine ⟨cd, cA, ⟨(loop_iff cA _).mpr fun p => (loop_iff cA _).mpr fun q ne he => ne ?_,
    hrange, fun a ha b hb e => congrArg Prod.snd (hsucc a ha b hb e),
    fun a ha b hb e => congrArg Prod.fst (hpred a ha b hb e)⟩,
    (loop_iff cd _).mpr fun j => ?_, (loop_iff cd _).mpr fun i => (loop_iff cd _).mpr
      fun j ne => ?_, fun a ha => ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ p.isLt, List.getD_eq_getElem _ _ q.isLt] at he
    exact (List.Nodup.getElem_inj_iff hnd).mp (Prod.ext he.1 he.2)
  · simp only [JobCheck, row_rowsOf]
    refine ⟨mem 0 j, mem 1 j, fun e => ?_, fun t _ h1 h2 => mem_tokens τ j ?_ ?_⟩
    · exact absurd (hjob j e) (by decide)
    · rw [List.getD_eq_getElem _ _ j.isLt] at h1
      simp only [List.get_eq_getElem]
      omega
    · simp only [compl]
      omega
  · simp only [row_rowsOf]
    exact ⟨fun e => ne (congrArg Fin.val (hmach 0 e)), fun e => ne (congrArg Fin.val (hmach 1 e))⟩
  · obtain ⟨h1, h2⟩ := hrange a ha
    have e1 : row (rowsOf τ) a.1 = (τ 0 ⟨a.1, h1⟩, τ 1 ⟨a.1, h1⟩) := row_rowsOf τ ⟨a.1, h1⟩
    have e2 : row (rowsOf τ) a.2 = (τ 0 ⟨a.2, h2⟩, τ 1 ⟨a.2, h2⟩) := row_rowsOf τ ⟨a.2, h2⟩
    have hp := hprec ⟨a.1, h1⟩ ⟨a.2, h2⟩ ha
    have := hp 0 0
    have := hp 0 1
    have := hp 1 0
    have := hp 1 1
    simp only [ArcCheck, e1, e2]
    omega
  · rw [tokens_length]
    omega

/-! ### Size of the certificate -/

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

private theorem size_le_self (k : ℕ) : k.size ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem input_bounds {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.length ≤ x.length := by
  obtain ⟨d, A, K⟩ := i
  obtain ⟨dp, r, rfl, hd, hr⟩ := decoded_pair_parts hx
  obtain ⟨Ap, Kp, rfl, hA, -⟩ := decoded_pair_parts hr
  have h₁ := decoded_list_length_le hd
  have h₂ := decoded_list_length_le hA
  simp only [List.length_append, length_delimit]
  omega

private theorem indices_length_le (N : ℕ) :
    (bitEncode (indicesOf N)).length ≤ 7 * (N + 1) ^ 2 := by
  have hu₁ : (bitEncode (List.range (N + 1))).length ≤ (N + 1) * (2 * N + 1) := by
    refine (list_encode_le _ N fun k hk => ?_).trans ?_
    · rw [BinaryNatEncoding.length_bitEncode]
      have := List.mem_range.mp hk
      have := size_le_self k
      omega
    · rw [List.length_range]
  have hu₂ : (bitEncode ((List.range N).map fun k => List.replicate k 0)).length ≤
      N * (2 * N + 1) := by
    refine (list_encode_le _ N fun l hl => ?_).trans ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      refine (list_encode_le _ 0 fun z hz => ?_).trans ?_
      · rw [List.eq_of_mem_replicate hz, BinaryNatEncoding.length_bitEncode, Nat.size_zero]
      · have := List.mem_range.mp hk
        simp only [List.length_replicate]
        omega
    · rw [List.length_map, List.length_range]
  simp only [indicesOf, pair_length]
  nlinarith

private theorem cert_length_le {x : Bits} {i : Input} (hx : bitDecode x = some i)
    {τ : Fin 2 → Fin i.1.length → ℕ} (hlt : ∀ k j, τ k j < 2 * i.1.length) :
    (bitEncode ((indicesOf (3 * i.1.length + i.2.1.length), rowsOf τ, tokens i.1 τ) :
      Cert)).length ≤ 300 * (x.length + 1) ^ 3 := by
  obtain ⟨hn, hA⟩ := input_bounds hx
  have hu := indices_length_le (3 * i.1.length + i.2.1.length)
  have hz : (bitEncode (rowsOf τ)).length ≤ x.length * (2 * (6 * (x.length + 1)) + 1) := by
    refine (list_encode_le _ (6 * (x.length + 1)) fun p hp => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ := (Nat.size_le_size (hlt 0 j).le).trans (size_le_self _)
      have h₂ := (Nat.size_le_size (hlt 1 j).le).trans (size_le_self _)
      dsimp only
      omega
    · rw [rowsOf, List.length_ofFn]
      exact Nat.mul_le_mul hn le_rfl
  have hcl : ∀ j, compl τ j ≤ 2 * i.1.length := fun j => by
    have := hlt 0 j
    have := hlt 1 j
    simp only [compl]
    omega
  have hFl : (tokens i.1 τ).length ≤ i.1.length * (2 * i.1.length) := by
    rw [tokens_length]
    calc ∑ j, (compl τ j - i.1.get j) ≤ ∑ _j : Fin i.1.length, 2 * i.1.length :=
          Finset.sum_le_sum fun j _ => (Nat.sub_le _ _).trans (hcl j)
      _ = i.1.length * (2 * i.1.length) := by simp
  have hF : (bitEncode (tokens i.1 τ)).length ≤
      (x.length * (2 * x.length)) * (2 * (6 * (x.length + 1)) + 1) := by
    refine (list_encode_le _ (6 * (x.length + 1)) fun p hp => ?_).trans ?_
    · obtain ⟨j, h1, h2⟩ := of_mem_tokens τ hp
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have h₁ : p.1.size ≤ i.1.length := by
        rw [h1]
        exact (size_le_self _).trans j.isLt.le
      have h₂ := (Nat.size_le_size (h2.trans_le (hcl j)).le).trans (size_le_self _)
      omega
    · exact Nat.mul_le_mul (hFl.trans (Nat.mul_le_mul hn (by omega))) le_rfl
  simp only [pair_length]
  have h₃ : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 7 * (3 * i.1.length + i.2.1.length + 1) ^ 2 ≤ 112 * (x.length + 1) ^ 2 := by
    have : 3 * i.1.length + i.2.1.length + 1 ≤ 4 * (x.length + 1) := by omega
    nlinarith
  nlinarith

/-! ### The verifier on bit strings -/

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
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hdec : PolyDecodable (Input × Cert) :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list hpair) polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
        (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_list hpair)))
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

/-- **OPEN SHOP `O2|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o2UnitChainsTotalTardiness_mem_NP :
    o2UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  obtain ⟨R, hR, hiff⟩ := verifier_exists
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 3, R, hR, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [o2UnitChainsTotalTardinessDec, hx, hiff]
  | some i =>
    simp only [o2UnitChainsTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hK⟩
      obtain ⟨τ, hτs, hτle, hτlt⟩ := compress hs
      have hK' : ∑ j, (compl τ j - i.1.get j) ≤ i.2.2 :=
        le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right
          (Nat.add_le_add_right (max_le_max (hτle 0 j) (hτle 1 j)) 1) _) hK
      refine ⟨bitEncode ((indicesOf (3 * i.1.length + i.2.1.length), rowsOf τ, tokens i.1 τ) :
        Cert), ?_, (hiff _ _).mpr ⟨i, _, hx, bitDecode_bitEncode _,
          complete hw hτs hτlt hK'⟩⟩
      simpa using cert_length_le hx hτlt
    · rintro ⟨w, -, hv⟩
      obtain ⟨i', c, hi', -, ha⟩ := (hiff _ _).mp hv
      rw [hx] at hi'
      cases hi'
      exact sound ha

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness
