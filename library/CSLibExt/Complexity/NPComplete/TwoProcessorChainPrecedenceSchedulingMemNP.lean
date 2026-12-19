/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Nodup

/-!
# Two-processor scheduling with chain precedences belongs to NP

The certificate lists start and finish times, together with a list covering the indices of
both the tasks and the arcs. Checking closure under successor up to each list length makes
these indices safe to use for bounded quantification, even on a dishonest certificate.
The time tables use zero for missing entries: only the values at task indices matter.

Checking triples of distinct tasks suffices for the processor bound: if their half-open
intervals overlap pairwise, all three run at the latest of their start times. No enumeration
up to the binary deadline is needed. Strict increase of start times along the arcs also
certifies acyclicity.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling

open PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible
    Task taskLength Prec running)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := PrecedenceConstrainedSchedulingInstance
private abbrev Cert := List ℕ × List ℕ × List ℕ

/-- The index list contains zero and a successor for every listed index below `n`. -/
private def Covers (r : List ℕ) (n : ℕ) : Prop :=
  (∃ j ∈ r, j = 0) ∧ ∀ i ∈ r, i < n → ∃ j ∈ r, i + 1 = j

/-- Iterate over the listed indices that are in bounds. -/
private def Each (r : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ i ∈ r, i < n → P i

private theorem each_iff {r : List ℕ} {n : ℕ} (h : Covers r n) (P : ℕ → Prop) :
    Each r n P ↔ ∀ i : Fin n, P i.val := by
  have mem (i : ℕ) (hi : i < n) : i ∈ r := by
    induction i with
    | zero => simpa using h.1
    | succ i ih =>
      obtain ⟨j, hj, he⟩ := h.2 i (ih (by omega)) (by omega)
      exact he.symm ▸ hj
  exact ⟨fun hp i => hp i (mem i i.isLt) i.isLt, fun hp i _ hi => hp ⟨i, hi⟩⟩

private def Overlap (s e : List ℕ) (a b : ℕ) : Prop :=
  s.getD a 0 < e.getD b 0 ∧ s.getD b 0 < e.getD a 0

/-- For each arc, check both endpoints and the precedence inequality. Distinct positions
must have distinct sources and distinct targets, excluding duplicate arcs as well. -/
private def ArcCheck (r s e : List ℕ) (n : ℕ) (arcs : List (ℕ × ℕ)) : Prop :=
  Each r arcs.length fun i =>
    let p := arcs.getD i (0, 0)
    p.1 < n ∧ p.2 < n ∧ e.getD p.1 0 ≤ s.getD p.2 0 ∧
      Each r arcs.length fun j =>
        let q := arcs.getD j (0, 0)
        i ≠ j → p.1 ≠ q.1 ∧ p.2 ≠ q.2

private def Check (x : Instance) (w : Cert) : Prop :=
  let r := w.1
  let s := w.2.1
  let e := w.2.2
  let n := x.1.length
  x.2.1 = 2 ∧ 0 < x.2.2.2 ∧ Covers r n ∧ Covers r x.2.2.1.length ∧
    (Each r n fun a => 0 < x.1.getD a 0 ∧ s.getD a 0 + x.1.getD a 0 = e.getD a 0 ∧
      e.getD a 0 ≤ x.2.2.2) ∧ ArcCheck r s e n x.2.2.1 ∧
    Each r n fun a => Each r n fun b => Each r n fun c =>
      a ≠ b → a ≠ c → b ≠ c → ¬ (Overlap s e a b ∧ Overlap s e a c ∧ Overlap s e b c)

/-! ### Correctness of the decoded check -/

private theorem arcCheck_iff {r s e : List ℕ} {n : ℕ} {arcs : List (ℕ × ℕ)}
    (hr : Covers r arcs.length) :
    ArcCheck r s e n arcs ↔
      (∀ p ∈ arcs, p.1 < n ∧ p.2 < n ∧ e.getD p.1 0 ≤ s.getD p.2 0) ∧
      arcs.Nodup ∧ (∀ p ∈ arcs, ∀ q ∈ arcs, p.1 = q.1 → p = q) ∧
      (∀ p ∈ arcs, ∀ q ∈ arcs, p.2 = q.2 → p = q) := by
  simp only [ArcCheck, each_iff hr, List.getD_eq_getElem _ _ (Fin.isLt _)]
  constructor
  · intro h
    have unique (i j : Fin arcs.length) (hij : i ≠ j) :=
      (h i).2.2.2 j (fun he => hij (Fin.ext he))
    refine ⟨?_, List.nodup_iff_injective_getElem.mpr ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      exact ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩
    · intro i j he
      exact by_contra fun hij => (unique i j hij).1 (congrArg Prod.fst he)
    · intro p hp q hq he
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      obtain ⟨j, rfl⟩ := List.get_of_mem hq
      exact congrArg arcs.get (by_contra fun hij => (unique i j hij).1 he)
    · intro p hp q hq he
      obtain ⟨i, rfl⟩ := List.get_of_mem hp
      obtain ⟨j, rfl⟩ := List.get_of_mem hq
      exact congrArg arcs.get (by_contra fun hij => (unique i j hij).2 he)
  · rintro ⟨hp, hd, hf, hs⟩ i
    have hi := List.getElem_mem (l := arcs) i.isLt
    obtain ⟨ha, hb, he⟩ := hp _ hi
    refine ⟨ha, hb, he, fun j hij => ?_⟩
    have hj := List.getElem_mem (l := arcs) j.isLt
    exact ⟨fun h => hij (hd.getElem_inj_iff.mp (hf _ hi _ hj h)),
      fun h => hij (hd.getElem_inj_iff.mp (hs _ hi _ hj h))⟩

private theorem sound {x : Instance} {w : Cert} (h : Check x w) :
    WellFormed x ∧ PrecedenceConstrainedSchedulingFeasible x := by
  obtain ⟨hm, hD, hr, hr', hj, ha, hc⟩ := h
  rw [arcCheck_iff hr'] at ha
  obtain ⟨hp, hd, hf, hs⟩ := ha
  simp only [each_iff hr, List.getD_eq_getElem _ _ (Fin.isLt _)] at hj hc
  let σ (i : ℕ) := w.2.1.getD i 0
  have finish (i : Task x) : σ i + taskLength x i = w.2.2.getD i 0 := (hj i).2.1
  have inc (i j : ℕ) (hij : (i, j) ∈ x.2.2.1) : σ i < σ j := by
    obtain ⟨hi, _, he⟩ := hp _ hij
    exact lt_of_lt_of_le ((finish ⟨i, hi⟩) ▸ Nat.lt_add_of_pos_right (hj ⟨i, hi⟩).1) he
  have path (i j : ℕ) (hij : Relation.TransGen (fun a b => (a, b) ∈ x.2.2.1) i j) :
      σ i < σ j := by
    induction hij with
    | single h => exact inc _ _ h
    | tail _ h ih => exact ih.trans (inc _ _ h)
  refine ⟨⟨hm, ?_, ⟨hd, fun p h => ⟨(hp p h).1, (hp p h).2.1⟩, hf, hs,
    fun i h => (lt_irrefl _ (path i i h))⟩, hD⟩, fun t => σ t, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨t, rfl⟩ := List.get_of_mem hl
    exact (hj t).1
  · intro u
    rw [hm]
    by_contra! hcard
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, finish] at ha hb hc'
    apply hc a b c (fun h => hab (Fin.ext h)) (fun h => hac (Fin.ext h))
      (fun h => hbc (Fin.ext h))
    exact ⟨⟨ha.1.trans_lt hb.2, hb.1.trans_lt ha.2⟩, ⟨ha.1.trans_lt hc'.2, hc'.1.trans_lt ha.2⟩,
      hb.1.trans_lt hc'.2, hc'.1.trans_lt hb.2⟩
  · intro t
    exact (finish t).trans_le (hj t).2.2
  · intro t t' ht
    exact (finish t).trans_le (hp (t.val, t'.val) ht).2.2

private def certificate (x : Instance) (σ : Task x → ℕ) : Cert :=
  (List.range (max x.1.length x.2.2.1.length + 1), List.ofFn σ,
    List.ofFn fun t => σ t + taskLength x t)

private theorem complete {x : Instance} (hw : WellFormed x) {σ : Task x → ℕ}
    (hc : ∀ u, (running x σ u).card ≤ x.2.1) (hd : ∀ t, σ t + taskLength x t ≤ x.2.2.2)
    (hp : ∀ t t', Prec x t t' → σ t + taskLength x t ≤ σ t') :
    Check x (certificate x σ) := by
  obtain ⟨hm, hpos, ⟨hnd, hb, hf, hs, -⟩, hD⟩ := hw
  have cover {n : ℕ} (hn : n ≤ max x.1.length x.2.2.1.length) :
      Covers (certificate x σ).1 n := by
    refine ⟨⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩, fun i _ hi =>
      ⟨i + 1, List.mem_range.mpr (Nat.succ_lt_succ (hi.trans_le hn)), rfl⟩⟩
  have hr := cover (le_max_left _ _)
  have hr' := cover (le_max_right _ _)
  have lookup (f : Task x → ℕ) (i : Task x) : (List.ofFn f).getD i 0 = f i := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  refine ⟨hm, hD, hr, hr', ?_, (arcCheck_iff hr').mpr ⟨?_, hnd, hf, hs⟩, ?_⟩
  · rw [each_iff hr]
    intro t
    simp only [certificate, lookup, List.getD_eq_getElem _ _ t.isLt]
    exact ⟨hpos _ (List.getElem_mem t.isLt), rfl, hd t⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := hb _ h
    refine ⟨ha, hb, ?_⟩
    exact (lookup (fun t => σ t + taskLength x t) ⟨a, ha⟩).trans_le
      ((hp ⟨a, ha⟩ ⟨b, hb⟩ h).trans_eq (lookup σ ⟨b, hb⟩).symm)
  · simp only [each_iff hr]
    simp only [Overlap, certificate, lookup]
    intro a b c hab hac hbc hover
    let u := max (σ a) (max (σ b) (σ c))
    have hu := hc u
    rw [hm] at hu
    apply (not_lt_of_ge hu)
    refine Finset.two_lt_card_iff.mpr ⟨a, b, c, ?_, ?_, ?_,
      fun h => hab (congrArg Fin.val h), fun h => hac (congrArg Fin.val h),
      fun h => hbc (congrArg Fin.val h)⟩
    all_goals
      have ha : 0 < taskLength x a := hpos _ (List.get_mem _ _)
      have hb : 0 < taskLength x b := hpos _ (List.get_mem _ _)
      have hc' : 0 < taskLength x c := hpos _ (List.get_mem _ _)
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, u]
      omega

/-! ### Polynomial-time operations on decoded data

`R` relates the bit string visible to a loop body to its decoded environment. Inside a
frame loop this environment gains one index. Only the outermost test needs to reject
malformed input; the operations below still run in polynomial time on all strings.
-/

private abbrev Bits := List Bool

private def Reads {A B : Type} [BitstringEncoding B] (R : Bits → A → Prop) (f : A → B) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x a, R x a → bitDecode (g x) = some (f a)

private def Tests {A : Type} (R : Bits → A → Prop) (P : A → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ x a, R x a → (g x = true ↔ P a)

private def extend {A : Type} (R : Bits → A → Prop) (x : Bits) (a : A × ℕ) : Prop :=
  R (firstFrame x) a.1 ∧ bitDecode (afterFrame x) = some a.2

section

variable {A B C : Type} [BitstringEncoding B] [BitstringEncoding C]
  {R : Bits → A → Prop} {f g h : A → ℕ} {P Q : A → Prop}

private theorem Reads.up {u : A → B} (hu : Reads R u) :
    Reads (extend R) (fun z => u z.1) := by
  obtain ⟨a, ha, he⟩ := hu
  exact ⟨_, polyFirstFrame.comp ha, fun _ _ hx => he _ _ hx.1⟩

private theorem index (R : Bits → A → Prop) : Reads (extend R) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ hx => hx.2⟩

private theorem literal (n : ℕ) : Reads R (fun _ => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ _ => bitDecode_bitEncode n⟩

private theorem Reads.fst {u : A → B × C} (hu : Reads R u) : Reads R (fun a => (u a).1) := by
  obtain ⟨a, ha, he⟩ := hu
  exact ⟨_, ha.comp polyFirstFrame, fun x y hx => (decode_pair_fields (he x y hx)).1⟩

private theorem Reads.snd {u : A → B × C} (hu : Reads R u) : Reads R (fun a => (u a).2) := by
  obtain ⟨a, ha, he⟩ := hu
  exact ⟨_, ha.comp polyAfterFrame, fun x y hx => (decode_pair_fields (he x y hx)).2⟩

private theorem Tests.and (hp : Tests R P) (hq : Tests R Q) : Tests R (fun a => P a ∧ Q a) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hp hq, fun x a hx => by
    rw [Bool.and_eq_true, ep x a hx, eq x a hx]⟩

private theorem Tests.not (hp : Tests R P) : Tests R (fun a => ¬ P a) := by
  obtain ⟨p, hp, ep⟩ := hp
  exact ⟨_, polyNotB hp, fun x a hx => by simp [← ep x a hx]⟩

private theorem Tests.imp (hp : Tests R P) (hq : Tests R Q) : Tests R (fun a => P a → Q a) := by
  obtain ⟨p, hp, ep⟩ := hp
  obtain ⟨q, hq, eq⟩ := hq
  refine ⟨_, IsPolyTime.combine (fun b c => !b || c) hp hq, fun x a hx => ?_⟩
  dsimp only
  rw [← ep x a hx, ← eq x a hx]
  cases p x <;> simp

private theorem value {x : Bits} {n : ℕ} (h : bitDecode x = some n) : decodeNat x = n :=
  Option.some.inj h

private theorem Reads.eq (hf : Reads R f) (hg : Reads R g) : Tests R (fun a => f a = g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatEq hp hq, fun x a hx => by simp [value (ep x a hx), value (eq x a hx)]⟩

private theorem Reads.lt (hf : Reads R f) (hg : Reads R g) : Tests R (fun a => f a < g a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨_, polyNatLt hp hq, fun x a hx => by simp [value (ep x a hx), value (eq x a hx)]⟩

private theorem Reads.le (hf : Reads R f) (hg : Reads R g) : Tests R (fun a => f a ≤ g a) := by
  simpa only [not_lt] using (hg.lt hf).not

/-- Use the full selection of a two-item SUBSET-SUM instance. Normalisation matters because
natural number payloads in a decodable instance need not be canonical. -/
private theorem Reads.sum (hf : Reads R f) (hg : Reads R g) (hh : Reads R h) :
    Tests R (fun a => f a + g a = h a) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  obtain ⟨t, ht, et⟩ := hh
  have norm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have data := polyPack (ht.comp norm) (polyPack (hp.comp norm)
    ((hq.comp norm).comp StreamScan.polyDelimit))
  have test := (StreamScan.polyPair data (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  refine ⟨_, test, fun x a hx => ?_⟩
  have spec := Cslib.Complexity.Karp.SSVerify.ssCheck_encode [f a, g a] (h a) [true, true]
  simpa [Function.comp_def, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    value (ep x a hx), value (eq x a hx), value (et x a hx), Cslib.Complexity.Karp.encodeSS,
    Cslib.Complexity.Karp.SSVerify.pick] using spec

private theorem Reads.bound {l : A → List B} (hf : Reads R f) (hl : Reads R l) :
    Tests R (fun a => f a < (l a).length) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hl
  exact ⟨_, polyFrameLt hp hq, fun x a hx => by
    rw [frameLt_decode (eq x a hx), value (ep x a hx), decide_eq_true_eq]⟩

private theorem Reads.getD {l : A → List B} (hl : Reads R l) (hf : Reads R f) (d : B) :
    Reads R (fun a => (l a).getD (f a) d) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hl
  refine ⟨_, polyIte (polyFrameLt hp hq) (polyFrameAt hp hq) (polyConst (bitEncode d)),
    fun x a hx => ?_⟩
  dsimp only
  rw [frameLt_decode (eq x a hx), ← value (ep x a hx)]
  by_cases hj : decodeNat (p x) < (l a).length
  · rw [ite_eq_left (decide_eq_true hj), List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (eq x a hx) hj
  · simp [hj, bitDecode_bitEncode]

private theorem Reads.all {r : A → List ℕ} {U : A → ℕ → Prop} (hr : Reads R r)
    (hu : Tests (extend R) (fun z => U z.1 z.2)) : Tests R (fun a => ∀ i ∈ r a, U a i) := by
  classical
  obtain ⟨p, hp, ep⟩ := hr
  obtain ⟨q, hq, eq⟩ := hu
  have idPoly : IsPolyTime (fun x : Bits => x) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyDecode
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
  refine ⟨_, polyAllF (P := fun c b => q (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hq) idPoly hp, fun x a hx => ?_⟩
  rw [allF_decode (Q := fun i => decide (U a i)) (ep x a hx) ?_]
  · simp [List.all_eq_true]
  · intro b i hi
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact eq _ (a, i) (by simp [extend, hx, hi])

private theorem Reads.any {r : A → List ℕ} {U : A → ℕ → Prop} (hr : Reads R r)
    (hu : Tests (extend R) (fun z => U z.1 z.2)) : Tests R (fun a => ∃ i ∈ r a, U a i) := by
  simpa only [not_forall, exists_prop, not_not] using
    (hr.all (U := fun a i => ¬ U a i) hu.not).not

private theorem Reads.each {r : A → List ℕ} {l : A → List B} {U : A → ℕ → Prop}
    (hr : Reads R r) (hl : Reads R l) (hu : Tests (extend R) (fun z => U z.1 z.2)) :
    Tests R (fun a => Each (r a) (l a).length (U a)) :=
  hr.all (U := fun a i => i < (l a).length → U a i) (((index R).bound hl.up).imp hu)

private theorem Reads.covers {r : A → List ℕ} {l : A → List B} (hr : Reads R r)
    (hl : Reads R l) : Tests R (fun a => Covers (r a) (l a).length) := by
  unfold Covers
  refine Tests.and (hr.any ?_) (hr.all ?_)
  · exact (index R).eq (literal 0)
  · refine ((index R).bound hl.up).imp (hr.up.any ?_)
    exact (index R).up.sum (literal 1) (index _)

private theorem overlapTest {s e : A → List ℕ} (hs : Reads R s) (he : Reads R e)
    (hf : Reads R f) (hg : Reads R g) : Tests R (fun a => Overlap (s a) (e a) (f a) (g a)) :=
  ((hs.getD hf 0).lt (he.getD hg 0)).and ((hs.getD hg 0).lt (he.getD hf 0))

private theorem arcTest {r s e l : A → List ℕ} {arcs : A → List (ℕ × ℕ)}
    (hr : Reads R r) (hs : Reads R s) (he : Reads R e) (hl : Reads R l) (ha : Reads R arcs) :
    Tests R (fun a => ArcCheck (r a) (s a) (e a) (l a).length (arcs a)) := by
  unfold ArcCheck
  apply hr.each ha
  have p := ha.up.getD (index R) (0, 0)
  refine (p.fst.bound hl.up).and ((p.snd.bound hl.up).and
    (((he.up.getD p.fst 0).le (hs.up.getD p.snd 0)).and ?_))
  apply hr.up.each ha.up
  have q := ha.up.up.getD (index (extend R)) (0, 0)
  exact ((index R).up.eq (index _)).not.imp
    ((p.up.fst.eq q.fst).not.and (p.up.snd.eq q.snd).not)

private theorem checkTest {x : A → Instance} {w : A → Cert} (hx : Reads R x) (hw : Reads R w) :
    Tests R (fun a => Check (x a) (w a)) := by
  have l := hx.fst
  have r := hw.fst
  have s := hw.snd.fst
  have e := hw.snd.snd
  have d := hx.snd.snd.snd
  have arcs := hx.snd.snd.fst
  unfold Check
  refine (hx.snd.fst.eq (literal 2)).and (((literal 0).lt d).and ((r.covers l).and
    ((r.covers arcs).and (Tests.and ?_ ((arcTest r s e l arcs).and ?_)))))
  · apply r.each l
    have len := l.up.getD (index R) 0
    have stop := e.up.getD (index R) 0
    exact ((literal 0).lt len).and (((s.up.getD (index R) 0).sum len stop).and (stop.le d.up))
  · apply r.each l
    apply r.up.each l.up
    apply r.up.up.each l.up.up
    have a := (index R).up.up
    have b := (index (extend R)).up
    have c := index (extend (extend R))
    have ab := overlapTest s.up.up.up e.up.up.up a b
    have ac := overlapTest s.up.up.up e.up.up.up a c
    have bc := overlapTest s.up.up.up e.up.up.up b c
    exact (a.eq b).not.imp ((a.eq c).not.imp ((b.eq c).not.imp (ab.and (ac.and bc)).not))

end

/-! ### Verification of the actual bit strings -/

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Instance) q.1, bitDecode (α := Cert) q.2 with
  | some x, some w => decide (Check x w)
  | _, _ => false

private theorem polyVerify : IsPolyTime verify := by
  let input (z : Bits) := StreamScan.unframeBits (firstFrame z)
  let witness (z : Bits) := StreamScan.unframeBits (afterFrame z)
  let R (z : Bits) (a : Instance × Cert) :=
    bitDecode (input z) = some a.1 ∧ bitDecode (witness z) = some a.2
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hi : IsPolyTime input := polyFirstFrame.comp hu
  have hw : IsPolyTime witness := polyAfterFrame.comp hu
  have hx : Reads R Prod.fst := ⟨_, hi, fun _ _ h => h.1⟩
  have hc : Reads R Prod.snd := ⟨_, hw, fun _ _ h => h.2⟩
  obtain ⟨p, hp, spec⟩ := checkTest hx hc
  have nat := polyDecodable_nat
  have ns := polyDecodable_list nat
  have inst : PolyDecodable Instance := polyDecodable_prod ns (polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat nat)) nat))
  have cert : PolyDecodable Cert := polyDecodable_prod ns (polyDecodable_prod ns ns)
  refine polyFromRaw (IsPolyTime.combine Bool.and (inst _ hi)
    (IsPolyTime.combine Bool.and (cert _ hw) hp)) ?_
  rintro ⟨x, w⟩
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  have ix : input (bitEncode (x, w)) = x := by simp [input, enc, StreamScan.unframeBits_encode]
  have iw : witness (bitEncode (x, w)) = w := by simp [witness, enc, StreamScan.unframeBits_encode]
  simp only [verify, ix, iw]
  cases dx : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    cases dw : bitDecode (α := Cert) w with
    | none => simp
    | some c =>
      have ok := spec (bitEncode (x, w)) (i, c) (by simp [R, ix, iw, dx, dw])
      rw [Bool.eq_iff_iff]
      simpa using ok

/-! ### Certificate size and membership -/

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i) {σ : Task i → ℕ}
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2.2) :
    (bitEncode (certificate i σ)).length ≤ 17 * (x.length + 1) ^ 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have bounds : i.2.2.1.length ≤ x.length ∧ i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨l, y, rfl, _, hy⟩ := decoded_pair_parts hx
    obtain ⟨m, z, rfl, _, hz⟩ := decoded_pair_parts hy
    obtain ⟨a, d, rfl, ha, hd'⟩ := decoded_pair_parts hz
    have hlen := decoded_list_length_le ha
    have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, value hd',
      BinaryNatEncoding.length_encodeNat] at hsize
    simp only [List.length_append, length_delimit]
    exact ⟨hlen.trans (by omega), hsize.trans (by omega)⟩
  let N := x.length + 1
  have table (f : Task i → ℕ) (hf : ∀ t, f t ≤ i.2.2.2) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * N + 1) := by
    apply (list_nat_encode_length_le _ N ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro b hb
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
      exact (Nat.size_le_size (hf t)).trans bounds.2
    · rw [List.length_ofFn]
      exact hn.trans (Nat.le_succ _)
  have hs := table σ fun t => (Nat.le_add_right _ _).trans (hd t)
  have he := table (fun t => σ t + taskLength i t) hd
  let k := max i.1.length i.2.2.1.length + 1
  have hk : k ≤ N := Nat.succ_le_succ (max_le hn bounds.1)
  have hr := bounded_nat_list_encode_length_le (List.range k) N (by simpa using hk)
    (fun _ h => (List.mem_range.mp h).trans_le hk)
  change (delimit (bitEncode (List.range k)) ++ (delimit (bitEncode (List.ofFn σ)) ++
    bitEncode (List.ofFn fun t => σ t + taskLength i t))).length ≤ 17 * N ^ 2
  simp only [List.length_append, length_delimit]
  have hN : 1 ≤ N := Nat.succ_pos _
  nlinarith

/-- **IDENTICAL PARALLEL MACHINE SCHEDULING P2|chains|Cmax belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorChainPrecedenceScheduling_mem_NP :
    twoProcessorChainPrecedenceSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 17 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoProcessorChainPrecedenceSchedulingDec, hx, verify]
  | some i =>
    simp only [twoProcessorChainPrecedenceSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hc, hd, hp⟩
      refine ⟨bitEncode (certificate i σ), by simpa using short hx hd, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, complete hw hc hd hp]
    · rintro ⟨w, -, hv⟩
      cases h : bitDecode (α := Cert) w with
      | none => simp [verify, h, hx] at hv
      | some c => exact sound (w := c) (by simpa [verify, hx, h] using hv)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainPrecedenceScheduling
