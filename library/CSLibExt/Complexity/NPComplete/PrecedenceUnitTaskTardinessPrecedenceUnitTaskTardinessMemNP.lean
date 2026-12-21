/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceUnitTaskTardinessDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Subperm
import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Precedence-constrained unit-task tardiness belongs to NP

This module proves `precedenceUnitTaskTardiness_mem_NP`. Certificates contain the number of
jobs, a list of job indices and completion times sorted by index, and a list of tardinesses.
Sorting and length checks guarantee coverage. Removing idle time bounds every completion time
and tardiness by the number of jobs. The verifier uses polynomial-time operations on frames.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline IsOneProcessorSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
  (frames_of_decode length_encode_list_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

section Helpers

private abbrev Bits := List Bool
private abbrev Inst := PrecedenceUnitTaskTardinessInstance
private abbrev Cert := ℕ × List (ℕ × ℕ) × List ℕ

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private structure Field (f : A → B) where
  raw : Bits → Bits
  time : IsPolyTime raw
  correct : ∀ s a, bitDecode s = some a → bitDecode (raw s) = some (f a)

private structure Test (P : A → Prop) where
  raw : Bits → Bool
  time : IsPolyTime raw
  correct : ∀ s a, bitDecode s = some a → (raw s = true ↔ P a)

private theorem decodePack {s t : Bits} {a : A} {b : B}
    (ha : bitDecode s = some a) (hb : bitDecode t = some b) :
    bitDecode (delimit s ++ t) = some (a, b) := by
  simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some, ha, hb, Option.map_some]

private noncomputable def contextField : Field (fun a : A => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun _ _ h => h⟩

private noncomputable def Field.left {f : A → B × D} (h : Field f) : Field (fun a => (f a).1) :=
  ⟨fun s => firstFrame (h.raw s), h.time.comp polyFirstFrame,
    fun s a hs => (decode_pair_fields (h.correct s a hs)).1⟩

private noncomputable def Field.right {f : A → B × D} (h : Field f) : Field (fun a => (f a).2) :=
  ⟨fun s => afterFrame (h.raw s), h.time.comp polyAfterFrame,
    fun s a hs => (decode_pair_fields (h.correct s a hs)).2⟩

private noncomputable def Field.pair {f : A → B} {g : A → D} (h : Field f) (k : Field g) :
    Field (fun a => (f a, g a)) :=
  ⟨fun s => delimit (h.raw s) ++ k.raw s, polyPack h.time k.time,
    fun s a hs => decodePack (h.correct s a hs) (k.correct s a hs)⟩

private noncomputable def Test.congr {P Q : A → Prop} (h : Test P) (he : ∀ a, P a ↔ Q a) : Test Q :=
  ⟨h.raw, h.time, fun s a hs => (h.correct s a hs).trans (he a)⟩

private noncomputable def Test.and {P Q : A → Prop} (h : Test P) (k : Test Q) :
    Test (fun a => P a ∧ Q a) :=
  ⟨fun s => h.raw s && k.raw s, IsPolyTime.combine Bool.and h.time k.time,
    fun s a hs => by rw [Bool.and_eq_true, h.correct s a hs, k.correct s a hs]⟩

private noncomputable def Test.not {P : A → Prop} (h : Test P) : Test (fun a => ¬P a) :=
  ⟨fun s => !h.raw s, polyNotB h.time, fun s a hs => by simp [← h.correct s a hs]⟩

private noncomputable def Test.imp {P Q : A → Prop} (h : Test P) (k : Test Q) :
    Test (fun a => P a → Q a) :=
  ((h.and k.not).not).congr fun _ => by tauto

private noncomputable def natComparison {f g : A → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (h.raw s) < decodeNat (k.raw s)), polyNatLt h.time k.time,
    fun s a hs => by
      rw [decide_eq_true_eq, Option.some.inj (h.correct s a hs),
        Option.some.inj (k.correct s a hs)]⟩

private noncomputable def Field.lt {f g : A → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a < g a) := natComparison h k

private noncomputable def Field.le {f g : A → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a ≤ g a) := (natComparison k h).not.congr fun _ => not_lt

private noncomputable def Field.eq {f g : A → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a = g a) := ((h.le k).and (k.le h)).congr fun _ => le_antisymm_iff.symm

private noncomputable def Field.count {l : A → List B} {n : A → ℕ} (h : Field l) (k : Field n) :
    Test (fun a => (l a).length = n a) :=
  ⟨fun s => frameCountEq (k.raw s) (h.raw s), polyFrameCountEq k.time h.time,
    fun s a hs => by
      rw [frameCountEq_decode (h.correct s a hs), decide_eq_true_eq,
        Option.some.inj (k.correct s a hs)]⟩

private noncomputable def Field.all {l : A → List B} {P : A × B → Prop} (h : Field l) (k : Test P) :
    Test (fun a => ∀ b ∈ l a, P (a, b)) := by
  classical
  let check (s t : Bits) := k.raw (delimit s ++ t)
  refine ⟨fun s => allF check s (h.raw s),
    polyAllF ((polyPack polyFirstFrame polyAfterFrame).comp k.time)
      Cslib.Complexity.isPolyTime_id h.time, ?_⟩
  intro s a hs
  have hc (t : Bits) (b : B) (ht : bitDecode t = some b) :
      check s t = decide (P (a, b)) := by
    apply Bool.eq_iff_iff.mpr
    exact by simpa only [decide_eq_true_eq] using k.correct _ _ (decodePack hs ht)
  rw [allF_decode (h.correct s a hs) hc]
  simp only [List.all_eq_true, decide_eq_true_eq]

private noncomputable def Field.any {l : A → List B} {P : A × B → Prop} (h : Field l) (k : Test P) :
    Test (fun a => ∃ b ∈ l a, P (a, b)) :=
  (h.all k.not).not.congr fun _ => by simp

private theorem appendShift {s : Bits} {l : List B} {t : Bits} {b : B}
    (hs : bitDecode s = some l) (ht : bitDecode t = some b) :
    bitDecode (afterFrame (s ++ delimit t)) = some (l ++ [b]).tail := by
  obtain ⟨blocks, rfl, hb⟩ := frames_of_decode hs
  have ht' : List.Forall₂ (fun p a => bitDecode p = some a) [t] [b] := .cons ht .nil
  have hh := List.rel_append hb ht'
  have tailrel {xs : List Bits} {ys : List B}
      (hh : List.Forall₂ (fun p a => bitDecode p = some a) xs ys) :
      List.Forall₂ (fun p a => bitDecode p = some a) xs.tail ys.tail := by
    cases hh with
    | nil => exact .nil
    | cons _ rest => exact rest
  have htail := tailrel hh
  have he : afterFrame ((blocks.map delimit).flatten ++ delimit t) =
      (((blocks ++ [t]).tail).map delimit).flatten := by
    cases blocks with
    | nil => simpa using afterFrame_delimit t []
    | cons p ps => simp only [List.map_cons, List.flatten_cons, List.append_assoc,
        afterFrame_delimit, List.cons_append, List.tail_cons, List.map_append,
        List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr htail

private noncomputable def Field.sorted {l : A → List B} {b : A → B} {R : B → B → Prop}
    [Trans R R R] (h : Field l) (k : Field b) (t : Test (fun p : B × B => R p.1 p.2)) :
    Test (fun a => (l a ++ [b a]).Pairwise R) := by
  classical
  let cmp (_ s u : Bits) := t.raw (delimit s ++ u)
  have pt : IsPolyTime (fun s => cmp (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s))) :=
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp t.time
  refine ⟨fun s => all2 cmp [] (h.raw s) (afterFrame (h.raw s ++ delimit (k.raw s))),
    polyAll2 pt (polyConst []) h.time
      ((StreamScan.polyAppend h.time (k.time.comp StreamScan.polyDelimit)).comp polyAfterFrame),
    ?_⟩
  intro s a hs
  have ht p u y z (hy : bitDecode p = some y) (hz : bitDecode u = some z) :
      cmp [] p u = decide (R y z) :=
    Bool.eq_iff_iff.mpr (by
      simpa only [decide_eq_true_eq] using t.correct _ _ (decodePack hy hz))
  rw [all2_decode (h.correct s a hs) (appendShift (h.correct s a hs) (k.correct s a hs)) ht]
  simp only [List.length_tail, List.length_append, List.length_cons, List.length_nil,
    Nat.add_sub_cancel, decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  rw [← List.isChain_iff_pairwise, List.isChain_iff_forall₂, List.forall₂_iff_zip]
  simp only [List.dropLast_concat, List.length_tail, List.length_append,
    List.length_cons, List.length_nil, Nat.add_sub_cancel, true_and, Prod.forall]

private noncomputable def constantField (b : B) : Field (fun _ : A => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ _ _ => bitDecode_bitEncode b⟩

private noncomputable def liftField {f : A → B} (h : Field f) : Field (fun z : A × D => f z.1) := by
  rcases h with ⟨g, hg, hdecode⟩
  exact ⟨fun s => g (firstFrame s), polyFirstFrame.comp hg,
    fun s z hz => hdecode _ _ (decode_pair_fields hz).1⟩

private noncomputable def lookupField {l : A → List B} {j : A → ℕ} (hl : Field l) (hj : Field j)
    (b : B) : Field (fun a => (l a).getD (j a) b) := by
  rcases hl with ⟨g, hg, eg⟩
  rcases hj with ⟨k, hk, ek⟩
  refine ⟨fun s => if frameLt (k s) (g s) then frameAt (k s) (g s) else bitEncode b,
    polyIte (polyFrameLt hk hg) (polyFrameAt hk hg) (polyConst _), ?_⟩
  intro s a ha
  have ej : decodeNat (k s) = j a := Option.some.inj (ek s a ha)
  rw [frameLt_decode (eg s a ha), ej]
  by_cases h : j a < (l a).length
  · simp only [h, decide_true, ite_true, List.getD_eq_getElem _ _ h]
    have hj : decodeNat (k s) < (l a).length := by omega
    have hf := frameAt_decode (j := k s) (eg s a ha) hj
    rw [← List.getD_eq_getElem _ b hj, ej, List.getD_eq_getElem _ b h] at hf
    exact hf
  · simp only [h, decide_false, Bool.false_eq_true, ite_false,
      List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact bitDecode_bitEncode b

private noncomputable def sumField {l : A → List ℕ} (hl : Field l) :
    Field (fun a => (l a).sum) := by
  rcases hl with ⟨g, hg, eg⟩
  refine ⟨fun s => firstFrame (Partition.reduceToSubsetSum (g s)),
    (hg.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame, ?_⟩
  intro s a ha
  simp only [Partition.reduceToSubsetSum, eg s a ha, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit]
  exact bitDecode_bitEncode _

private noncomputable def addField {f g : A → ℕ} (hf : Field f) (hg : Field g) :
    Field (fun a => f a + g a) := by
  rcases hf with ⟨u, hu, eu⟩
  rcases hg with ⟨v, hv, ev⟩
  have hlist : Field (fun a => [f a, g a]) := by
    refine ⟨fun s => delimit (u s) ++ delimit (v s),
      StreamScan.polyAppend (hu.comp StreamScan.polyDelimit) (hv.comp StreamScan.polyDelimit), ?_⟩
    intro s a ha
    have ht : bitDecode (α := List ℕ) (delimit (v s)) = some [g a] := by
      rw [← List.append_nil (delimit (v s)), decode_list_delimit, ev s a ha]
      rfl
    rw [decode_list_delimit, eu s a ha, Option.bind_some, ht]
    rfl
  simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using sumField hlist

private noncomputable def indexBound {j : A → ℕ} {l : A → List B} (hj : Field j) (hl : Field l) :
    Test (fun a => j a < (l a).length) := by
  rcases hj with ⟨u, hu, eu⟩
  rcases hl with ⟨v, hv, ev⟩
  refine ⟨fun s => frameLt (u s) (v s), polyFrameLt hu hv, ?_⟩
  intro s a ha
  rw [frameLt_decode (ev s a ha), decide_eq_true_eq, Option.some.inj (eu s a ha)]

private def relationCheck (i : Inst) : Prop :=
  (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length ∧ p.1 ≠ p.2) ∧
    ∀ p ∈ i.2, ∀ q ∈ i.2, p.2 = q.1 → (p.1, q.2) ∈ i.2

private def accepts (i : Inst) (c : Cert) : Prop :=
  i.1.1.length = c.1 ∧ c.2.1.length = c.1 ∧ c.2.2.length = c.1 ∧
  (c.2.1 ++ [(c.1, 0)]).Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) ∧
  (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1 ∧ 0 < x.2.2) ∧ 0 < i.1.2 ∧
  relationCheck i ∧ c.2.2.sum ≤ i.1.2 ∧
  ∀ a ∈ c.2.1,
    0 < a.2 ∧
    (a.2 ≤ (i.1.1.getD a.1 (0, 0, 0)).2.2 → c.2.2.getD a.1 0 = 0) ∧
    ((i.1.1.getD a.1 (0, 0, 0)).2.2 < a.2 →
      (i.1.1.getD a.1 (0, 0, 0)).2.2 + c.2.2.getD a.1 0 = a.2) ∧
    ∀ b ∈ c.2.1, (a.2 = b.2 → a.1 = b.1) ∧ ((a.1, b.1) ∈ i.2 → a.2 < b.2)

private noncomputable def edgeTest {i : A → Inst} {a b : A → ℕ} (hi : Field i)
    (ha : Field a) (hb : Field b) : Test (fun x => (a x, b x) ∈ (i x).2) := by
  exact (hi.right.any (((contextField.right.left).eq (liftField ha)).and
    ((contextField.right.right).eq (liftField hb)))).congr fun _ => by simp

private noncomputable def relationTest {i : A → Inst} (hi : Field i) :
    Test (fun a => relationCheck (i a)) := by
  unfold relationCheck
  have s := contextField (A := A × (ℕ × ℕ))
  have bounds := (indexBound s.right.left (liftField hi.left.left)).and
    ((indexBound s.right.right (liftField hi.left.left)).and (s.right.left.eq s.right.right).not)
  have t := contextField (A := (A × (ℕ × ℕ)) × (ℕ × ℕ))
  have trans := (t.left.right.right.eq t.right.left).imp
    (edgeTest (liftField (liftField hi)) t.left.right.left t.right.right)
  exact (hi.right.all bounds).and ((hi.right.all ((liftField hi.right).all trans)))

private noncomputable def acceptsTest : Test (fun q : Inst × Cert => accepts q.1 q.2) := by
  unfold accepts
  have s := contextField (A := Inst × Cert)
  have i := s.left
  have c := s.right
  have counts := (i.left.left.count c.left).and ((c.right.left.count c.left).and
    (c.right.right.count c.left))
  letI : Trans (fun a b : ℕ × ℕ => a.1 < b.1) (fun a b : ℕ × ℕ => a.1 < b.1)
      (fun a b : ℕ × ℕ => a.1 < b.1) := ⟨fun h k => h.trans k⟩
  have sorted := c.right.left.sorted (R := fun a b : ℕ × ℕ => a.1 < b.1)
    (c.left.pair (constantField 0))
    ((contextField (A := (ℕ × ℕ) × (ℕ × ℕ))).left.left.lt contextField.right.left)
  have jobs := i.left.left.all ((contextField.right.left.eq (constantField 1)).and
    ((contextField.right.right.left.eq (constantField 1)).and
      ((constantField 0).lt contextField.right.right.right)))
  have r := contextField (A := (Inst × Cert) × (ℕ × ℕ))
  have ri := liftField (D := ℕ × ℕ) i
  have rc := liftField (D := ℕ × ℕ) c
  have u := r.right.right
  have d := (lookupField ri.left.left r.right.left (0, 0, 0)).right.right
  have cost := lookupField rc.right.right r.right.left 0
  have t := contextField (A := ((Inst × Cert) × (ℕ × ℕ)) × (ℕ × ℕ))
  have pairs := ((liftField u).eq t.right.right).imp (t.left.right.left.eq t.right.left)
  have prec := (edgeTest (liftField ri) t.left.right.left t.right.left).imp
    (t.left.right.right.lt t.right.right)
  have row := ((constantField 0).lt u).and (((u.le d).imp (cost.eq (constantField 0))).and
    (((d.lt u).imp ((addField d cost).eq u)).and ((liftField c.right.left).all (pairs.and prec))))
  exact (counts.and (sorted.and (jobs.and (((constantField 0).lt i.left.right).and
    ((relationTest i).and (((sumField c.right.right).le i.left.right).and
      (c.right.left.all row))))))).congr fun _ => by simp only [and_assoc]

private theorem relation_iff (i : Inst) : relationCheck i ↔
    (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
      IsStrictOrder (Task i.1) (Prec i) := by
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨fun p h => ⟨(hp p h).1, (hp p h).2.1⟩,
      { irrefl := fun a h => (hp _ h).2.2 rfl,
        trans := fun a b d h k => ht _ h _ k rfl }⟩
  · rintro ⟨hp, ho⟩
    refine ⟨fun p h => ⟨(hp p h).1, (hp p h).2, ?_⟩, ?_⟩
    · intro he
      rcases p with ⟨a, b⟩
      change a = b at he
      subst b
      exact ho.irrefl ⟨a, (hp (a, a) h).1⟩ h
    · intro p h q k he
      exact ho.trans ⟨p.1, (hp p h).1⟩ ⟨p.2, (hp p h).2⟩ ⟨q.2, (hp q k).2⟩ h
        (by simpa [Prec, he] using k)

private theorem list_indices {n : ℕ} {r : List (ℕ × ℕ)} (hlen : r.length = n)
    (hs : (r ++ [(n, 0)]).Pairwise (fun a b : ℕ × ℕ => a.1 < b.1)) :
    r.map Prod.fst = List.range n := by
  have hp : (r.map Prod.fst ++ [n]).Pairwise (· < ·) := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using List.pairwise_map.mpr hs
  have hparts := List.pairwise_append.mp hp
  have hsub : List.Subperm (r.map Prod.fst) (List.range n) := by
    apply hparts.1.nodup.subperm
    intro j hj
    exact List.mem_range.mpr (hparts.2.2 j hj n (by simp))
  have hperm := hsub.perm_of_length_le (by simp [hlen])
  exact hperm.eq_of_pairwise (fun a b _ _ hab hba => (lt_asymm hab hba).elim)
    hparts.1 List.pairwise_lt_range

private theorem unit_cost (i : Inst) (hw : WellFormed i) (σ : Task i.1 → ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + taskLength i.1 t),
      (σ t + taskLength i.1 t - deadline i.1 t) * weight i.1 t) =
      ∑ t, (σ t + 1 - deadline i.1 t) := by
  have hu t : taskLength i.1 t = 1 ∧ weight i.1 t = 1 := hw.2.1 _ (List.get_mem _ t)
  simp only [(fun t => (hu t).1), (fun t => (hu t).2), mul_one]
  apply Finset.sum_filter_of_ne
  intro t _ ht
  omega

private theorem soundness {i : Inst} {c : Cert} (h : accepts i c) :
    WellFormed i ∧ PrecedenceUnitTaskTardinessFeasible i := by
  rcases h with ⟨hn, hr, hc, hs, hj, hk, ho, hb, he⟩
  have hw : WellFormed i := ⟨⟨fun x hx => by
    rcases hj x hx with ⟨hl, hw, hd⟩
    exact ⟨hl ▸ Nat.zero_lt_one, hw ▸ Nat.zero_lt_one, hd⟩, hk⟩,
    fun x hx => ⟨(hj x hx).1, (hj x hx).2.1⟩, (relation_iff i).mp ho⟩
  have hi := list_indices hr hs
  have rows (a : Task i.1) :
      (c.2.1.getD a.val (0, 0)).1 = a.val ∧ c.2.1.getD a.val (0, 0) ∈ c.2.1 := by
    have ha : a.val < c.2.1.length := by omega
    rw [List.getD_eq_getElem _ _ ha]
    refine ⟨?_, List.getElem_mem ha⟩
    have h := congrArg (fun l => l[a.val]?) hi
    simpa [List.getElem?_eq_getElem ha, show a.val < c.1 by omega] using h
  let u (a : Task i.1) := (c.2.1.getD a.val (0, 0)).2
  have job (a : Task i.1) := he _ (rows a).2
  have ej (a : Task i.1) :
      0 < u a ∧ c.2.2.getD a.val 0 = u a - deadline i.1 a := by
    have h := job a
    rw [(rows a).1] at h
    have hd : (i.1.1.getD a.val (0, 0, 0)).2.2 = deadline i.1 a := by
      simp [deadline]
    rw [hd] at h
    exact ⟨h.1, by change _ = (c.2.1.getD a.val (0, 0)).2 - deadline i.1 a; omega⟩
  have comparisons (a b : Task i.1) :
      (u a = u b → a = b) ∧ (Prec i a b → u a < u b) := by
    have h := (job a).2.2.2 _ (rows b).2
    simpa only [(rows a).1, (rows b).1, ← Fin.ext_iff, Prec] using h
  let σ (a : Task i.1) := u a - 1
  have eu (a : Task i.1) : σ a + 1 = u a := by
    have := (ej a).1
    dsimp only [σ]
    omega
  have ul (a : Task i.1) : taskLength i.1 a = 1 := (hw.2.1 _ (List.get_mem _ a)).1
  refine ⟨hw, σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    apply (comparisons a b).1
    rw [← eu a, ← eu b, hab]
  · intro a b hab
    rw [ul b]
    exact hab
  · intro a b hab
    have h := (comparisons a b).2 hab
    rw [← eu a, ← eu b] at h
    rw [ul a]
    omega
  · rw [unit_cost i hw]
    have hsum : (∑ a : Task i.1, c.2.2.getD a.val 0) = c.2.2.sum := by
      have hlen : c.2.2.length = i.1.1.length := hc.trans hn.symm
      have generic (l : List ℕ) : (∑ a : Fin l.length, l.getD a.val 0) = l.sum := by
        rw [← List.sum_ofFn]
        simp only [List.getD_eq_getElem _ _ (Fin.isLt _), List.ofFn_getElem]
      convert generic c.2.2 using 1; rw [hlen]
    simpa only [eu, ← (fun a => (ej a).2), hsum] using hb

private theorem ranked {n : ℕ} (σ : Fin n → ℕ) (hinj : Function.Injective σ) :
    ∃ u : Fin n → ℕ, Function.Injective u ∧
      (∀ a b, σ a < σ b → u a < u b) ∧ ∀ a, 0 < u a ∧ u a ≤ n ∧ u a ≤ σ a + 1 := by
  classical
  let S := Finset.univ.image σ
  have hcard : S.card = n := by simp [S, Finset.card_image_of_injective _ hinj]
  let e := S.orderIsoOfFin hcard
  let r (a : Fin n) : Fin n := e.symm ⟨σ a, Finset.mem_image_of_mem σ (Finset.mem_univ a)⟩
  have er (a : Fin n) : (e (r a)).val = σ a := by simp [r]
  have mono : StrictMono (fun a : Fin n => (e a).val) := e.strictMono
  have bound : ∀ k (hk : k < n), k ≤ (e ⟨k, hk⟩).val := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hz : k = 0
      · omega
      · have hj : k - 1 < n := by omega
        have hprev := ih (k - 1) (by omega) hj
        have hlt := mono (show (⟨k - 1, hj⟩ : Fin n) < ⟨k, hk⟩ from by
          change k - 1 < k
          omega)
        change (e ⟨k - 1, hj⟩).val < (e ⟨k, hk⟩).val at hlt
        omega
  refine ⟨fun a => (r a).val + 1, ?_, ?_, ?_⟩
  · intro a b h
    apply hinj
    have hr : r a = r b := Fin.ext (Nat.add_right_cancel h)
    rw [← er a, ← er b, hr]
  · intro a b h
    have hr : r a < r b := e.symm.strictMono h
    exact Nat.add_lt_add_right hr 1
  · intro a
    exact ⟨Nat.succ_pos _, (r a).isLt,
      Nat.add_le_add_right (by simpa [er] using bound (r a).val (r a).isLt) 1⟩

private def makeCert (i : Inst) (u : Task i.1 → ℕ) : Cert :=
  (i.1.1.length, List.ofFn (fun a => (a.val, u a)),
    List.ofFn (fun a => u a - deadline i.1 a))

private theorem completeness {i : Inst} (hw : WellFormed i)
    (hf : PrecedenceUnitTaskTardinessFeasible i) :
    ∃ u : Task i.1 → ℕ, (∀ a, u a ≤ i.1.1.length) ∧ accepts i (makeCert i u) := by
  classical
  rcases hf with ⟨σ, hs, hp, hk⟩
  rcases ranked σ hs.1 with ⟨u, hu, ho, hbound⟩
  have get (f : Task i.1 → ℕ) (a : Task i.1) : (List.ofFn f).getD a.val 0 = f a := by
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact a.isLt),
      List.getElem_ofFn]
  refine ⟨u, fun a => (hbound a).2.1, rfl, ?_, ?_, ?_,
    fun x hx => ⟨(hw.2.1 x hx).1, (hw.2.1 x hx).2, (hw.1.1 x hx).2.2⟩,
    hw.1.2, (relation_iff i).mpr hw.2.2, ?_, ?_⟩
  · exact List.length_ofFn
  · exact List.length_ofFn
  · change (List.ofFn (fun a : Task i.1 => (a.val, u a)) ++ [(i.1.1.length, 0)]).Pairwise _
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_iff_getElem.mpr ?_, List.pairwise_singleton _ _, ?_⟩
    · intro a b ha hb hab
      simpa only [List.getElem_ofFn] using hab
    · intro row hrow last hlast
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hrow
      obtain rfl := List.mem_singleton.mp hlast
      exact a.isLt
  · rw [unit_cost i hw] at hk
    simp only [makeCert, List.sum_ofFn]
    exact (Finset.sum_le_sum fun a _ => Nat.sub_le_sub_right (hbound a).2.2 _).trans hk
  · intro a ha
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ha
    simp only [makeCert, get]
    have hd : (i.1.1.getD a.val (0, 0, 0)).2.2 = deadline i.1 a := by
      simp [deadline]
    rw [hd]
    refine ⟨(hbound a).1, fun h => Nat.sub_eq_zero_of_le h, fun h => by omega, ?_⟩
    intro b hb
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨fun h => congrArg Fin.val (hu h), fun h => ho a b ?_⟩
    have hprec := hp a b h
    have hl : taskLength i.1 a = 1 := (hw.2.1 _ (List.get_mem _ a)).1
    rw [hl] at hprec
    omega

private theorem certificate_bound {i : Inst} {x : Bits} (hx : bitDecode x = some i)
    {u : Task i.1 → ℕ} (hu : ∀ a, u a ≤ i.1.1.length) :
    (bitEncode (makeCert i u)).length ≤ 100 * (x.length + 1) ^ 2 := by
  have hn : i.1.1.length ≤ x.length := by
    obtain ⟨p, r, rfl, hp, _⟩ := decoded_pair_parts hx
    have h := decoded_fst_list_length_le hp
    change i.1.1.length ≤ p.length at h
    simp only [List.length_append, length_delimit]
    omega
  have hsize : i.1.1.length.size ≤ x.length + 1 := Nat.size_le.mpr
    ((Nat.lt_succ_of_le hn).trans (Nat.lt_two_pow_self))
  have rows : (bitEncode (List.ofFn fun a : Task i.1 => (a.val, u a))).length ≤
      i.1.1.length * (6 * (x.length + 1) + 3) := by
    have h := length_encode_list_le (3 * (x.length + 1) + 1)
      (List.ofFn fun a : Task i.1 => (a.val, u a))
    simp only [List.length_ofFn] at h
    have ar : 2 * (3 * (x.length + 1) + 1) + 1 = 6 * (x.length + 1) + 3 := by omega
    rw [ar] at h
    apply h
    intro b hb
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    change 2 * a.val.size + (u a).size + 1 ≤ _
    have ha : a.val.size ≤ x.length + 1 := Nat.size_le.mpr
      ((Nat.lt_succ_of_le (a.isLt.le.trans hn)).trans Nat.lt_two_pow_self)
    have hb : (u a).size ≤ x.length + 1 := (Nat.size_le_size (hu a)).trans hsize
    omega
  have costs := bounded_nat_list_encode_length_le
    (List.ofFn fun a => u a - deadline i.1 a) (x.length + 1)
    (by simp; omega) (fun b hb => by
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hb
      exact Nat.lt_succ_of_le ((Nat.sub_le _ _).trans ((hu a).trans hn)))
  change (delimit (bitEncode i.1.1.length) ++
    (delimit (bitEncode (List.ofFn fun a : Task i.1 => (a.val, u a))) ++
      bitEncode (List.ofFn fun a : Task i.1 => u a - deadline i.1 a))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right (6 * (x.length + 1) + 3) hn]

private def verifier (g : Bits → Bool) (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    g (delimit q.1 ++ q.2)

private theorem verifier_poly {g : Bits → Bool} (hg : IsPolyTime g) : IsPolyTime (verifier g) := by
  have unframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable Inst := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod nat pair)) nat)
    (polyDecodable_list pair)
  have cert : PolyDecodable Cert := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_list nat))
  apply polyFromRaw (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (inst _ x) (cert _ w)) ((polyPack x w).comp hg))
  rintro ⟨a, b⟩
  simp only [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl,
    firstFrame_delimit, afterFrame_delimit, Function.comp_apply,
    StreamScan.unframeBits_encode, verifier]

end Helpers

/-- **SEQUENCING TO MINIMIZE WEIGHTED TARDINESS with precedence constraints and unit tasks belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceUnitTaskTardiness_mem_NP :
    precedenceUnitTaskTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨g, hg, he⟩ := acceptsTest
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verifier g, verifier_poly hg, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [precedenceUnitTaskTardinessDec, verifier, hx]
  | some i =>
    simp only [precedenceUnitTaskTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨u, hu, hc⟩ := completeness hw hf
      refine ⟨bitEncode (makeCert i u), by simpa using certificate_bound hx hu, ?_⟩
      simp only [verifier, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (he _ _ (decodePack hx (bitDecode_bitEncode _))).mpr hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verifier, hw] at hv
      | some c =>
        simp only [verifier, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact soundness ((he _ _ (decodePack hx hw)).mp hv)

end MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitTaskTardiness
