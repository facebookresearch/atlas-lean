/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsUnitTaskTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin

/-!
# Single-machine total tardiness with chains and unit processing times belongs to NP

The certificate lists job indices (including the end marker `n`), completion times and
individual tardinesses. The index list lets the verifier quantify over jobs using only
loops over frames. Checking that it contains `n` and is closed under predecessors ensures
coverage. The target of the PARTITION to SUBSET-SUM reduction gives the sum of a list
of binary numbers, even for noncanonical inputs. This handles both addition and the budget.

For completeness, ranking jobs by their start times removes idle time. All three lists
then have length at most `n + 1` and entries at most `n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec
  PrecedenceUnitTaskTardinessFeasible)
open SequencingToMinimizeWeightedTardiness (Task taskLength deadline weight)

/-! ### Compiling checks on decoded data to polynomial-time checks on frames -/

private abbrev Bits := List Bool

section

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- The raw map must work on every successful decoding, not just on canonical encodings. -/
private def Reads (f : α → β) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ w a, bitDecode w = some a → bitDecode (g w) = some (f a)

private def Tests (P : α → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ w a, bitDecode w = some a → (g w = true ↔ P a)

private theorem source : Reads (fun a : α => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun _ _ h => h⟩

private theorem fixed (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Reads.left {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun w a hw => (decode_pair_fields (he w a hw)).1⟩

private theorem Reads.right {f : α → β × γ} (h : Reads f) : Reads (fun a => (f a).2) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun w a hw => (decode_pair_fields (he w a hw)).2⟩

private theorem Reads.up {f : α → β} (h : Reads f) : Reads (fun z : α × γ => f z.1) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hw => he _ _ (decode_pair_fields hw).1⟩

private theorem Reads.getD {f : α → List β} {j : α → ℕ} (hf : Reads f) (hj : Reads j) (d : β) :
    Reads (fun a => (f a).getD (j a) d) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst (bitEncode d)),
    fun w a hw => ?_⟩
  have e : decodeNat (k w) = j a := Option.some.inj (ek w a hw)
  dsimp only
  rw [frameLt_decode (eg w a hw), ← e]
  by_cases h : decodeNat (k w) < (f a).length
  · rw [ite_eq_left (decide_eq_true h), List.getD_eq_getElem _ _ h]
    exact frameAt_decode (eg w a hw) h
  · simp [h]

private theorem Reads.total {f : α → List ℕ} (h : Reads f) : Reads (fun a => (f a).sum) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨_, (hg.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, fun w a hw => ?_⟩
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, he w a hw,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  exact bitDecode_bitEncode _

private theorem Reads.cons {f : α → ℕ} {l : α → List ℕ} (hf : Reads f) (hl : Reads l) :
    Reads (fun a => f a :: l a) := by
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨k, hk, ek⟩ := hl
  exact ⟨_, polyPack hg hk, fun w a hw => by
    simp [decode_list_delimit, eg w a hw, ek w a hw]⟩

private theorem Reads.add {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => f a + g a) := by
  simpa using (hf.cons (hg.cons (fixed []))).total

private theorem Reads.lt {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a < g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatLt hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (eu w a hw), Option.some.inj (ev w a hw)]⟩

private theorem Reads.eq {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a = g a) := by
  obtain ⟨u, hu, eu⟩ := hf
  obtain ⟨v, hv, ev⟩ := hg
  exact ⟨_, polyNatEq hu hv, fun w a hw => by
    rw [decide_eq_true_eq, Option.some.inj (eu w a hw), Option.some.inj (ev w a hw)]⟩

private theorem Reads.ltLen {j : α → ℕ} {l : α → List β} (hj : Reads j) (hl : Reads l) :
    Tests (fun a => j a < (l a).length) := by
  obtain ⟨u, hu, eu⟩ := hj
  obtain ⟨v, hv, ev⟩ := hl
  exact ⟨_, polyFrameLt hu hv, fun w a hw => by
    rw [frameLt_decode (ev w a hw), decide_eq_true_eq, Option.some.inj (eu w a hw)]⟩

private theorem Reads.lenEq {l : α → List β} {j : α → ℕ} (hl : Reads l) (hj : Reads j) :
    Tests (fun a => (l a).length = j a) := by
  obtain ⟨u, hu, eu⟩ := hj
  obtain ⟨v, hv, ev⟩ := hl
  exact ⟨_, polyFrameCountEq hu hv, fun w a hw => by
    rw [frameCountEq_decode (ev w a hw), decide_eq_true_eq, Option.some.inj (eu w a hw)]⟩

variable {P Q : α → Prop}

private theorem Tests.neg (h : Tests P) : Tests (fun a => ¬P a) := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨_, polyNotB hg, fun w a hw => by simp [← he w a hw]⟩

private theorem Tests.both (h : Tests P) (k : Tests Q) : Tests (fun a => P a ∧ Q a) := by
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨v, hv, ev⟩ := k
  exact ⟨_, combine Bool.and hu hv, fun w a hw => by
    simp only [Bool.and_eq_true, eu w a hw, ev w a hw]⟩

private theorem Tests.imp (h : Tests P) (k : Tests Q) : Tests (fun a => P a → Q a) := by
  simpa only [not_and, not_not] using (h.both k.neg).neg

private theorem Reads.le {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Tests (fun a => f a ≤ g a) := by simpa only [not_lt] using (hg.lt hf).neg

/-- Feeding a test the two raw fields separately is useful both for a loop body and
for the outer instance-certificate pair. -/
private theorem Tests.pair {R : α × β → Prop} (h : Tests R) :
    ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ {w b : Bits} {a : α} {y : β},
      bitDecode w = some a → bitDecode b = some y → (g (delimit w ++ b) = true ↔ R (a, y)) := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g, hg, fun hw hb => he _ _ ?_⟩
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hw, hb]

private theorem Reads.all {f : α → List β} (hf : Reads f) {R : α → β → Prop}
    (h : Tests (fun z : α × β => R z.1 z.2)) : Tests (fun a => ∀ y ∈ f a, R a y) := by
  classical
  obtain ⟨g, hg, eg⟩ := hf
  obtain ⟨u, hu, eu⟩ := h.pair
  refine ⟨_, polyAllF (P := fun c b => u (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp hu) Cslib.Complexity.isPolyTime_id hg,
    fun w a hw => ?_⟩
  rw [allF_decode (eg w a hw) (Q := fun y => decide (R a y)) fun b y hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact eu hw hb]
  simp

private theorem Reads.ex {f : α → List β} (hf : Reads f) {R : α → β → Prop}
    (h : Tests (fun z : α × β => R z.1 z.2)) : Tests (fun a => ∃ y ∈ f a, R a y) := by
  simpa only [not_forall, not_not, exists_prop] using
    (hf.all (R := fun a y => ¬R a y) h.neg).neg

end

/-! ### The certificate and the checks -/

private abbrev Instance := PrecedenceUnitTaskTardinessInstance
private abbrev Certificate := List ℕ × List ℕ × List ℕ

private def covers (i : Instance) (c : Certificate) : Prop :=
  (∃ n ∈ c.1, i.1.1.length = n ∧ c.2.1.length = n ∧ c.2.2.length = n) ∧
    ∀ j ∈ c.1, 0 < j → ∃ k ∈ c.1, k + 1 = j

private def eachJob (i : Instance) (c : Certificate) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ c.1, j < i.1.1.length → P j

private def immediate (i : Instance) (c : Certificate) (a b : ℕ) : Prop :=
  (a, b) ∈ i.2 ∧ eachJob i c fun k => ¬((a, k) ∈ i.2 ∧ (k, b) ∈ i.2)

private def orderCheck (i : Instance) (c : Certificate) : Prop :=
  (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
  (eachJob i c fun a => (a, a) ∉ i.2) ∧
  eachJob i c fun a => eachJob i c fun b => eachJob i c fun d =>
    ((a, b) ∈ i.2 → (b, d) ∈ i.2 → (a, d) ∈ i.2) ∧
    (immediate i c b a → immediate i c d a → b = d) ∧
    (immediate i c a b → immediate i c a d → b = d)

private def jobsCheck (i : Instance) (c : Certificate) : Prop :=
  0 < i.1.2 ∧ (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2) ∧ orderCheck i c

private def scheduleCheck (i : Instance) (c : Certificate) : Prop :=
  c.2.2.sum ≤ i.1.2 ∧ eachJob i c fun a =>
    let u := c.2.1.getD a 0
    let d := (i.1.1.getD a (0, 0, 0)).2.2
    let t := c.2.2.getD a 0
    0 < u ∧ (u ≤ d → t = 0) ∧ (d < u → d + t = u) ∧
    eachJob i c fun b =>
      (u = c.2.1.getD b 0 → a = b) ∧ ((a, b) ∈ i.2 → u < c.2.1.getD b 0)

private def check (q : Instance × Certificate) : Prop :=
  covers q.1 q.2 ∧ jobsCheck q.1 q.2 ∧ scheduleCheck q.1 q.2

section

variable {α : Type} [BitstringEncoding α] {i : α → Instance} {c : α → Certificate}

private theorem indexTest (hi : Reads i) (hc : Reads c) : Tests (fun x => covers (i x) (c x)) := by
  unfold covers
  refine Tests.both (hc.left.ex ?_) (hc.left.all ?_)
  · exact (hi.left.left.up.lenEq source.right).both
      ((hc.right.left.up.lenEq source.right).both (hc.right.right.up.lenEq source.right))
  · refine ((fixed 0).lt source.right).imp (hc.left.up.ex ?_)
    exact (source.right.add (fixed 1)).eq source.left.right

private theorem loop (hi : Reads i) (hc : Reads c) {P : α → ℕ → Prop}
    (h : Tests (fun z : α × ℕ => P z.1 z.2)) : Tests (fun x => eachJob (i x) (c x) (P x)) := by
  unfold eachJob
  exact hc.left.all (R := fun x j => j < (i x).1.1.length → P x j)
    ((source.right.ltLen hi.left.left.up).imp h)

private theorem edgeTest (hi : Reads i) {a b : α → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests (fun x => (a x, b x) ∈ (i x).2) := by
  have h := hi.right.ex (R := fun x p => p.1 = a x ∧ p.2 = b x)
    ((source.right.left.eq ha.up).both (source.right.right.eq hb.up))
  simpa using h

private theorem immediateTest (hi : Reads i) (hc : Reads c) {a b : α → ℕ}
    (ha : Reads a) (hb : Reads b) : Tests (fun x => immediate (i x) (c x) (a x) (b x)) := by
  unfold immediate
  refine (edgeTest hi ha hb).both (loop hi hc ?_)
  exact ((edgeTest hi.up ha.up source.right).both (edgeTest hi.up source.right hb.up)).neg

private theorem orderTest (hi : Reads i) (hc : Reads c) :
    Tests (fun x => orderCheck (i x) (c x)) := by
  unfold orderCheck
  refine Tests.both (hi.right.all ?_) (Tests.both (loop hi hc ?_)
    (loop hi hc (loop hi.up hc.up (loop hi.up.up hc.up.up ?_))))
  · exact (source.right.left.ltLen hi.left.left.up).both
      (source.right.right.ltLen hi.left.left.up)
  · exact (edgeTest hi.up source.right source.right).neg
  · have hI : Reads (fun z : ((α × ℕ) × ℕ) × ℕ => i z.1.1.1) := hi.up.up.up
    have hC : Reads (fun z : ((α × ℕ) × ℕ) × ℕ => c z.1.1.1) := hc.up.up.up
    have s := source (α := ((α × ℕ) × ℕ) × ℕ)
    have ha := s.left.left.right
    have hb := s.left.right
    have hd := s.right
    exact ((edgeTest hI ha hb).imp ((edgeTest hI hb hd).imp (edgeTest hI ha hd))).both
      (((immediateTest hI hC hb ha).imp ((immediateTest hI hC hd ha).imp (hb.eq hd))).both
        ((immediateTest hI hC ha hb).imp ((immediateTest hI hC ha hd).imp (hb.eq hd))))

private theorem jobsTest (hi : Reads i) (hc : Reads c) :
    Tests (fun x => jobsCheck (i x) (c x)) := by
  unfold jobsCheck
  refine ((fixed 0).lt hi.left.right).both (Tests.both (hi.left.left.all ?_) (orderTest hi hc))
  exact (source.right.left.eq (fixed 1)).both ((source.right.right.left.eq (fixed 1)).both
    ((fixed 0).lt source.right.right.right))

private theorem scheduleTest (hi : Reads i) (hc : Reads c) :
    Tests (fun x => scheduleCheck (i x) (c x)) := by
  unfold scheduleCheck
  refine (hc.right.right.total.le hi.left.right).both (loop hi hc ?_)
  have ha := (source (α := α × ℕ)).right
  have hu := hc.right.left.up.getD ha 0
  have hd := (hi.left.left.up.getD ha (0, 0, 0)).right.right
  have ht := hc.right.right.up.getD ha 0
  refine ((fixed 0).lt hu).both (((hu.le hd).imp (ht.eq (fixed 0))).both
    (((hd.lt hu).imp ((hd.add ht).eq hu)).both (loop hi.up hc.up ?_)))
  have hb := (source (α := (α × ℕ) × ℕ)).right
  have hv := hc.right.left.up.up.getD hb 0
  exact ((hu.up.eq hv).imp (ha.up.eq hb)).both ((edgeTest hi.up.up ha.up hb).imp (hu.up.lt hv))

private theorem checkTest : Tests check := by
  have h := source (α := Instance × Certificate)
  exact (indexTest h.left h.right).both ((jobsTest h.left h.right).both
    (scheduleTest h.left h.right))

end

/-! ### Reading a passing certificate -/

variable {i : Instance} {c : Certificate}

private theorem eachJob_iff (hc : covers i c) (P : ℕ → Prop) :
    eachJob i c P ↔ ∀ a : Task i.1, P a.val := by
  obtain ⟨⟨n, hn, he, -⟩, hstep⟩ := hc
  have down (j : ℕ) (hj : j ∈ c.1) : ∀ k ≤ j, k ∈ c.1 := by
    induction j with
    | zero => intro k hk; rwa [Nat.eq_zero_of_le_zero hk]
    | succ j ih =>
      obtain ⟨m, hm, h⟩ := hstep _ hj (Nat.succ_pos _)
      have : m = j := Nat.succ.inj h
      subst m
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hj
      · exact ih hm _ (Nat.le_of_lt_succ hlt)
  exact ⟨fun h a => h _ (down n hn _ (he ▸ a.isLt.le)) a.isLt,
    fun h k _ hk => h ⟨k, hk⟩⟩

private theorem jobsCheck_iff (hc : covers i c) : jobsCheck i c ↔ WellFormed i := by
  simp only [jobsCheck, orderCheck, immediate, eachJob_iff hc, ← Fin.ext_iff]
  constructor
  · rintro ⟨hk, hu, hp, hirr, h⟩
    refine ⟨⟨⟨?_, hk⟩, ?_, hp, { irrefl := hirr, trans := fun a b d => (h a b d).1 }⟩,
      fun a b d => (h a b d).2.1, fun a b d => (h a b d).2.2⟩
    · intro x hx
      obtain ⟨hl, hw, hd⟩ := hu x hx
      exact ⟨hl.symm ▸ Nat.zero_lt_one, hw.symm ▸ Nat.zero_lt_one, hd⟩
    · exact fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩
  · rintro ⟨⟨⟨hpos, hk⟩, hu, hp, ho⟩, hpred, hsucc⟩
    exact ⟨hk, fun x hx => ⟨(hu x hx).1, (hu x hx).2, (hpos x hx).2.2⟩, hp,
      ho.irrefl, fun a b d => ⟨ho.trans a b d, hpred a b d, hsucc a b d⟩⟩

private theorem units (hw : WellFormed i) (a : Task i.1) :
    taskLength i.1 a = 1 ∧ weight i.1 a = 1 := hw.1.2.1 _ (List.get_mem _ a)

private theorem cost_eq (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∑ a ∈ Finset.univ.filter (fun a => deadline i.1 a < σ a + taskLength i.1 a),
      (σ a + taskLength i.1 a - deadline i.1 a) * weight i.1 a) =
      ∑ a, (σ a + 1 - deadline i.1 a) := by
  simp only [(fun a => (units hw a).1), (fun a => (units hw a).2), mul_one]
  exact Finset.sum_filter_of_ne fun _ _ h =>
    Nat.lt_of_not_le fun hle => h (Nat.sub_eq_zero_of_le hle)

private theorem sum_entries {n : ℕ} {l : List ℕ} (h : l.length = n) :
    (∑ a : Fin n, l.getD a.val 0) = l.sum := by
  subst n
  rw [← List.sum_ofFn]
  simp only [List.getD_eq_getElem _ _ (Fin.isLt _), List.ofFn_getElem]

private theorem schedule_iff (hc : covers i c) :
    scheduleCheck i c ↔ c.2.2.sum ≤ i.1.2 ∧ ∀ a : Task i.1,
      0 < c.2.1.getD a.val 0 ∧
      c.2.2.getD a.val 0 = c.2.1.getD a.val 0 - deadline i.1 a ∧
      ∀ b : Task i.1, (c.2.1.getD a.val 0 = c.2.1.getD b.val 0 → a = b) ∧
        (Prec i a b → c.2.1.getD a.val 0 < c.2.1.getD b.val 0) := by
  have ht (u d t : ℕ) (P : Prop) : ((u ≤ d → t = 0) ∧ (d < u → d + t = u) ∧ P) ↔
      (t = u - d ∧ P) := by
    rw [← and_assoc]
    exact and_congr (by omega) Iff.rfl
  simp only [scheduleCheck, eachJob_iff hc, ht, ← Fin.ext_iff, Prec, deadline,
    List.getD_eq_getElem _ _ (Fin.isLt _), List.get_eq_getElem]

private theorem sound (h : check (i, c)) :
    WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  obtain ⟨hc, hj, hs⟩ := h
  have hw := (jobsCheck_iff hc).mp hj
  obtain ⟨hK, he⟩ := (schedule_iff hc).mp hs
  obtain ⟨n, _, hn, _, ht⟩ := hc.1
  let σ (a : Task i.1) := c.2.1.getD a.val 0 - 1
  have eq (a : Task i.1) : σ a + 1 = c.2.1.getD a.val 0 := Nat.sub_add_cancel (he a).1
  refine ⟨hw, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    apply ((he a).2.2 b).1
    rw [← eq, ← eq, hab]
  · intro a b hab
    rw [(units hw b).1]
    exact hab
  · intro a b hab
    rw [(units hw a).1]
    have := ((he a).2.2 b).2 hab
    rw [← eq, ← eq] at this
    exact Nat.le_of_lt_succ this
  · rw [cost_eq hw]
    rw [← sum_entries (ht.trans hn.symm)] at hK
    simpa only [eq, (fun a => (he a).2.1)] using hK

/-! ### Removing idle time and bounding the certificate -/

/-- The compressed completion time is the number of strictly earlier jobs plus one. -/
private theorem compress {n : ℕ} {σ : Fin n → ℕ} (hinj : Function.Injective σ) :
    ∃ u : Fin n → ℕ, Function.Injective u ∧ (∀ a b, σ a < σ b → u a < u b) ∧
      ∀ a, 0 < u a ∧ u a ≤ n ∧ u a ≤ σ a + 1 := by
  let earlier (a : Fin n) := Finset.univ.filter fun b => σ b < σ a
  let u (a : Fin n) := (earlier a).card + 1
  have lt (a b : Fin n) (hab : σ a < σ b) : u a < u b := by
    apply Nat.succ_lt_succ
    refine Finset.card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2.trans hab)⟩
    · have ha : a ∈ earlier b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (h ha)).2
  refine ⟨u, ?_, lt, fun a => ⟨Nat.succ_pos _, ?_, ?_⟩⟩
  · intro a b h
    apply hinj
    exact le_antisymm (le_of_not_gt fun hba => (lt b a hba).ne h.symm)
      (le_of_not_gt fun hab => (lt a b hab).ne h)
  · have h : (earlier a).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, Finset.mem_univ _, lt_irrefl _⟩)
    simpa [u, Nat.succ_le_iff] using h
  · have h : (earlier a).card ≤ (Finset.range (σ a)).card :=
      Finset.card_le_card_of_injOn σ (fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
        hinj.injOn
    exact Nat.succ_le_succ (by simpa using h)

private def certificate (i : Instance) (u : Task i.1 → ℕ) : Certificate :=
  (List.range (i.1.1.length + 1), List.ofFn u, List.ofFn fun a => u a - deadline i.1 a)

private theorem complete (hw : WellFormed i) (hf : PrecedenceUnitTaskTardinessFeasible i) :
    ∃ u : Task i.1 → ℕ, (∀ a, u a ≤ i.1.1.length) ∧ check (i, certificate i u) := by
  obtain ⟨σ, hs, hp, hk⟩ := hf
  obtain ⟨u, hu, hlt, hb⟩ := compress hs.1
  have hc : covers i (certificate i u) := by
    simp only [covers, certificate, List.mem_range, List.length_ofFn]
    refine ⟨⟨_, Nat.lt_succ_self _, rfl, rfl, rfl⟩, fun j hj hpos => ⟨j - 1, ?_, ?_⟩⟩ <;> omega
  refine ⟨u, fun a => (hb a).2.1, hc, (jobsCheck_iff hc).mpr hw, (schedule_iff hc).mpr ?_⟩
  have get (f : Task i.1 → ℕ) (a : Task i.1) : (List.ofFn f).getD a.val 0 = f a := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [certificate, List.sum_ofFn, get]
  refine ⟨?_, fun a => ⟨(hb a).1, trivial, fun b => ⟨fun h => hu h, fun hab => hlt a b ?_⟩⟩⟩
  · rw [cost_eq hw] at hk
    exact (Finset.sum_le_sum fun a _ => Nat.sub_le_sub_right (hb a).2.2 (deadline i.1 a)).trans hk
  · have := hp a b hab
    rw [(units hw a).1] at this
    exact this

private theorem short {x : Bits} (hx : bitDecode x = some i) {u : Task i.1 → ℕ}
    (hu : ∀ a, u a ≤ i.1.1.length) :
    (bitEncode (certificate i u)).length ≤ 18 * (x.length + 1) ^ 2 := by
  have hn : i.1.1.length ≤ x.length := by
    refine (decoded_fst_list_length_le (decode_pair_fields hx).1).trans ?_
    have := length_frames x
    omega
  have bound (f : Task i.1 → ℕ) (hf : ∀ a, f a ≤ i.1.1.length) :=
    bounded_nat_list_encode_length_le (List.ofFn f) (x.length + 1)
      (by rw [List.length_ofFn]; omega) (fun y hy => by
        obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hy
        exact Nat.lt_succ_of_le ((hf a).trans hn))
  have h₁ := bounded_nat_list_encode_length_le (List.range (i.1.1.length + 1)) (x.length + 1)
    (by rw [List.length_range]; omega) (fun y hy => (List.mem_range.mp hy).trans_le (by omega))
  have h₂ := bound u hu
  have h₃ := bound (fun a => u a - deadline i.1 a) fun a => (Nat.sub_le _ _).trans (hu a)
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  rw [certificate, pair, pair]
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₁) 1)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h₂) 1) h₃)).trans ?_
  ring_nf
  omega

/-! ### The verifier rejects undecodable inputs before applying the checks -/

private def verify (g : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Certificate) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem polyVerify {g : Bits → Bool} (hg : IsPolyTime g) : IsPolyTime (verify g) := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn))) hn)
    (polyDecodable_list (polyDecodable_prod hn hn))
  have hl := polyDecodable_list hn
  have hc : PolyDecodable Certificate := polyDecodable_prod hl (polyDecodable_prod hl hl)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp hg)) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **SINGLE-MACHINE TOTAL TARDINESS with chains and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsUnitTaskTardiness_mem_NP :
    chainsUnitTaskTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, he⟩ := checkTest.pair
  refine ⟨Polynomial.C 18 * (Polynomial.X + 1) ^ 2, verify g, polyVerify hg, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [chainsUnitTaskTardinessDec, verify, hx]
  | some i =>
    simp only [chainsUnitTaskTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨u, hu, hc⟩ := complete hw hf
      refine ⟨bitEncode (certificate i u), by simpa using short hx hu, ?_⟩
      simpa only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and] using
        (he hx (bitDecode_bitEncode (certificate i u))).mpr hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact sound ((he hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.ChainsUnitTaskTardiness
