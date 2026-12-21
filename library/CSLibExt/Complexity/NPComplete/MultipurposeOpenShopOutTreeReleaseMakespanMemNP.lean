/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

/-!
# NP membership for the unit-time multipurpose open shop with out-trees and release dates

The certificate supplies the job and stage index lists as well as matrices of start times and
machines. Checking the two index lists against the input lets us quantify over operations by
nested frame loops. No loop runs up to the binary machine count or makespan bound. For unit
operations disjointness is just inequality of starts, and completion bounds are pointwise.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed Prec
  completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule)
open MultipurposeFlowShopInTreeReleaseMakespan
  (MultipurposeFlowShopInTreeReleaseMakespanInstance Job Stage releaseDate ImmediateSuccessor)
open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open IsPolyTime (combine)

/-! ### Checking predicates on the decoded fields of a frame loop

`R s g` relates the current raw loop environment to its decoded values. Correctness is required
only under `R`, but the running time is polynomial on *all* raw strings. -/

private def Reads {G A : Type} [BitstringEncoding A] (R : Bits → G → Prop) (f : G → A) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s g, R s g → bitDecode (F s) = some (f g)

private def Tests {G : Type} (R : Bits → G → Prop) (P : G → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s g, R s g → (F s = true ↔ P g)

section
variable {G A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {R : Bits → G → Prop} {P Q : G → Prop} {a b : G → ℕ}

private theorem Tests.congr (h : Tests R P) (e : ∀ g, P g ↔ Q g) : Tests R Q := by
  rwa [← funext fun g => propext (e g)]

private theorem Tests.and (h : Tests R P) (k : Tests R Q) : Tests R (fun g => P g ∧ Q g) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, combine Bool.and hf hu, fun s g r => by simp [ef s g r, eu s g r]⟩

private theorem Tests.not (h : Tests R P) : Tests R (fun g => ¬ P g) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, polyNotB hf, fun s g r => by simp [← ef s g r]⟩

private theorem Tests.imp (h : Tests R P) (k : Tests R Q) : Tests R (fun g => P g → Q g) :=
  (h.and k.not).not.congr fun _ => by tauto

private theorem Reads.fst {p : G → A × B} (h : Reads R p) : Reads R (fun g => (p g).1) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun s g r => (decode_pair_fields (ef s g r)).1⟩

private theorem Reads.snd {p : G → A × B} (h : Reads R p) : Reads R (fun g => (p g).2) := by
  obtain ⟨f, hf, ef⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun s g r => (decode_pair_fields (ef s g r)).2⟩

private theorem natValue {s : Bits} {n : ℕ} (h : bitDecode s = some n) : decodeNat s = n :=
  Option.some.inj h

private theorem Reads.eq (h : Reads R a) (k : Reads R b) : Tests R (fun g => a g = b g) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, polyNatEq hf hu, fun s g r => by simp [natValue (ef s g r), natValue (eu s g r)]⟩

private theorem Reads.lt (h : Reads R a) (k : Reads R b) : Tests R (fun g => a g < b g) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, polyNatLt hf hu, fun s g r => by simp [natValue (ef s g r), natValue (eu s g r)]⟩

private theorem Reads.inBounds {l : G → List A} (h : Reads R a) (k : Reads R l) :
    Tests R (fun g => a g < (l g).length) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  exact ⟨_, polyFrameLt hf hu, fun s g r => by
    simp [frameLt_decode (eu s g r), natValue (ef s g r)]⟩

-- Empty payloads represent both the empty list and zero. Missing matrix entries are read
-- with these defaults: even a ragged witness specifies a total assignment.
private theorem Reads.atD {l : G → List A} (k : Reads R l) (h : Reads R a) (d : A)
    (hd : bitDecode [] = some d) : Reads R (fun g => (l g).getD (a g) d) := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨u, hu, eu⟩ := k
  refine ⟨_, polyFrameAt hf hu, fun s g r => ?_⟩
  dsimp only
  rw [← natValue (ef s g r)]
  by_cases hj : decodeNat (f s) < (l g).length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (eu s g r) hj
  · have e := eu s g r
    change (undelimitBlocks (u s)).bind (List.mapM bitDecode) = some (l g) at e
    obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp e
    have hlen := length_eq_of_mapM_eq_some bitDecode he
    simp only [frameAt, hb, List.getD_eq_default _ _ (not_lt.mp hj),
      List.getD_eq_default bs [] (show bs.length ≤ decodeNat (f s) by omega), hd]

private def extend (R : Bits → G → Prop) (A : Type) [BitstringEncoding A] : Bits → G × A → Prop :=
  fun s p => R (firstFrame s) p.1 ∧ bitDecode (afterFrame s) = some p.2

private theorem Reads.up {f : G → A} (h : Reads R f) :
    Reads (extend R B) (fun p => f p.1) := by
  obtain ⟨u, hu, eu⟩ := h
  exact ⟨_, polyFirstFrame.comp hu, fun _ _ r => eu _ _ r.1⟩

private theorem lastField : Reads (extend R A) Prod.snd :=
  ⟨_, polyAfterFrame, fun _ _ r => r.2⟩

private theorem Reads.all {l : G → List A} (h : Reads R l) {p : G → A → Prop}
    (k : Tests (extend R A) (fun z => p z.1 z.2)) : Tests R (fun g => ∀ x ∈ l g, p g x) := by
  classical
  obtain ⟨u, hu, eu⟩ := h
  obtain ⟨f, hf, ef⟩ := k
  have hi : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  let loop := fun (c x : Bits) => f (delimit c ++ x)
  refine ⟨_, polyAllF (P := loop) ((polyPack polyFirstFrame polyAfterFrame).comp hf) hi hu,
    fun s g r => ?_⟩
  rw [allF_decode (Q := fun x => decide (p g x)) (eu s g r) (by
    intro x a e
    exact Bool.eq_iff_iff.mpr ((ef _ (g, a) (by simp [extend, r, e])).trans
      (by simp)))]
  simp

private theorem Reads.mem {l : G → List ℕ} (h : Reads R a) (k : Reads R l) :
    Tests R (fun g => a g ∈ l g) := by
  have hn : Tests R (fun g => ∀ x ∈ l g, ¬ a g = x) := k.all (h.up.eq lastField).not
  exact hn.not.congr fun g => by simp

private theorem Reads.arc {l : G → List (ℕ × ℕ)} (k : Reads R l) (h : Reads R a)
    (i : Reads R b) : Tests R (fun g => (a g, b g) ∈ l g) := by
  have hn : Tests R (fun g => ∀ x ∈ l g, ¬ (a g = x.1 ∧ b g = x.2)) :=
    k.all ((h.up.eq lastField.fst).and (i.up.eq lastField.snd)).not
  exact hn.not.congr fun g => by simp

private theorem Reads.nonempty {l : G → List A} (h : Reads R l) : Tests R (fun g => l g ≠ []) := by
  have hz : Reads R (fun _ => (0 : ℕ)) := ⟨_, polyConst [], fun _ _ _ => rfl⟩
  exact (hz.inBounds h).congr fun g => List.length_pos_iff

private theorem Reads.sameSet {l m : G → List ℕ} (h : Reads R l) (k : Reads R m) :
    Tests R (fun g => (l g).toFinset = (m g).toFinset) := by
  have hsub : Tests R (fun g => ∀ x ∈ l g, x ∈ m g) := h.all (lastField.mem k.up)
  have hsup : Tests R (fun g => ∀ x ∈ m g, x ∈ l g) := k.all (lastField.mem h.up)
  exact (hsub.and hsup).congr fun g => by simp [Finset.ext_iff]; grind

end

/-! ### Validating the two index lists -/

private abbrev Indices := ℕ × List ℕ
private abbrev Matrix := List (List ℕ)
private abbrev Input := MultipurposeFlowShopInTreeReleaseMakespanInstance
private abbrev Cert := Indices × Indices × Matrix × Matrix

-- Append the length as the right endpoint and compare each entry to its successor.
private theorem shifted {s t : Bits} {l : List ℕ} {n : ℕ} (hs : bitDecode s = some l)
    (ht : bitDecode t = some n) :
    bitDecode (afterFrame (s ++ delimit t)) = some (l ++ [n]).tail := by
  rw [decode_list_nat] at hs ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hs
  rw [blocks_decode_sound hb, ← natValue ht]
  have e : afterFrame ((bs.map delimit).flatten ++ delimit t) =
      ((bs ++ [t]).tail.map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit t []
    | cons b bs => simp [afterFrame_delimit]
  rw [e, undelimitBlocks_flatten_delimit]
  cases bs <;> simp

private theorem adjacent (l : List ℕ) (n : ℕ) :
    ((l.zip (l ++ [n]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (l ++ [n]).IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.isChain_cons_cons] at ih ⊢
      exact and_congr_right fun _ => ih

private theorem indices_iff (l : List ℕ) (n : ℕ) :
    l.length = n ∧ (l ++ [n]).IsChain (· < ·) ↔ l = List.range n := by
  constructor
  · rintro ⟨hl, hc⟩
    obtain ⟨hp, -, hb⟩ := List.pairwise_append.mp (List.isChain_iff_pairwise.mp hc)
    have hs : l ⊆ List.range n := fun a ha => List.mem_range.mpr (hb a ha n (by simp))
    exact List.Perm.eq_of_pairwise' hp List.pairwise_lt_range
      ((hp.sortedLT.nodup.subperm hs).perm_of_length_le (by simp [hl]))
  · rintro rfl
    rw [← List.range_succ]
    exact ⟨List.length_range, List.pairwise_lt_range.isChain⟩

private theorem Reads.indices {G A : Type} [BitstringEncoding A] {R : Bits → G → Prop}
    {z : G → Indices} {l : G → List A} (hz : Reads R z) (hl : Reads R l) :
    Tests R (fun g => (l g).length = (z g).1 ∧ (z g).2 = List.range (z g).1) := by
  obtain ⟨f, hf, ef⟩ := hz.fst
  obtain ⟨u, hu, eu⟩ := hz.snd
  obtain ⟨v, hv, ev⟩ := hl
  let cmp := fun (_ x y : Bits) => decide (decodeNat x < decodeNat y)
  have hcmp := polyAll2 (P := cmp) (polyNatLt (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame)) (polyConst []) hu
    ((polyAppend hu (hf.comp polyDelimit)).comp polyAfterFrame)
  refine ⟨_, combine Bool.and (polyFrameCountEq hf hv)
    (combine Bool.and (polyFrameCountEq hf hu) hcmp), fun s g r => ?_⟩
  have hc := all2_decode (P := cmp) (Q := fun x y => decide (x < y)) (c := [])
    (eu s g r) (shifted (eu s g r) (ef s g r)) (fun _ _ _ _ ex ey => by
      simp [cmp, natValue ex, natValue ey])
  simp only [Function.comp_apply, hc, frameCountEq_decode (ev s g r),
    frameCountEq_decode (eu s g r), natValue (ef s g r), Bool.and_eq_true, decide_eq_true_eq,
    List.length_tail, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    true_and, adjacent, indices_iff]

/-! ### The decoded checker and its polynomial-time implementation -/

private def immediate (E : List (ℕ × ℕ)) (J : List ℕ) (j k : ℕ) : Prop :=
  (j, k) ∈ E ∧ ∀ c ∈ J, ¬ ((j, c) ∈ E ∧ (c, k) ∈ E)

private def environment (i : Input) (J S : List ℕ) : Prop :=
  let μ := i.2.1
  let r := i.2.2.1
  let E := i.2.2.2.1
  μ ≠ [] ∧ (∀ M ∈ μ, ∀ k ∈ M, k < i.1) ∧
    (∀ s ∈ S, ∀ t ∈ S, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t) ∧
    (∀ M ∈ μ, M ≠ []) ∧ r ≠ [] ∧
    (∀ q ∈ E, q.1 < r.length ∧ q.2 < r.length) ∧
    (∀ j ∈ J, (j, j) ∉ E) ∧
    (∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J, (j, k) ∈ E → (k, l) ∈ E → (j, l) ∈ E) ∧
    ∀ k ∈ J, ∀ a ∈ J, ∀ b ∈ J, immediate E J a k → immediate E J b k → a = b

private def cell (M : Matrix) (j s : ℕ) := (M.getD j []).getD s 0

private def schedule (i : Input) (J S : List ℕ) (T A : Matrix) : Prop :=
  ∀ j ∈ J, ∀ s ∈ S,
    cell A j s < i.1 ∧ cell A j s ∈ i.2.1.getD s [] ∧
    ¬ cell T j s < i.2.2.1.getD j 0 ∧ cell T j s < i.2.2.2.2 ∧
    ∀ k ∈ J, ∀ t ∈ S,
      (j = k → s ≠ t → cell T j s ≠ cell T k t) ∧
      (¬ (j = k ∧ s = t) → cell A j s = cell A k t → cell T j s ≠ cell T k t) ∧
      ((j, k) ∈ i.2.2.2.1 → cell T j s < cell T k t)

private def accepts (i : Input) (w : Cert) : Prop :=
  (i.2.2.1.length = w.1.1 ∧ w.1.2 = List.range w.1.1) ∧
    (i.2.1.length = w.2.1.1 ∧ w.2.1.2 = List.range w.2.1.1) ∧
    environment i w.1.2 w.2.1.2 ∧ schedule i w.1.2 w.2.1.2 w.2.2.1 w.2.2.2

section
variable {G : Type} {R : Bits → G → Prop} {i : G → Input} {J S : G → List ℕ}
  {j k : G → ℕ} {T A : G → Matrix}

private theorem Reads.immediateTest {E : G → List (ℕ × ℕ)} (he : Reads R E) (hj : Reads R J)
    (ha : Reads R j) (hb : Reads R k) : Tests R (fun g => immediate (E g) (J g) (j g) (k g)) := by
  refine (he.arc ha hb).and (hj.all ?_)
  exact ((he.up.arc ha.up lastField).and (he.up.arc lastField hb.up)).not

private theorem environmentTest (hi : Reads R i) (hj : Reads R J) (hs : Reads R S) :
    Tests R (fun g => environment (i g) (J g) (S g)) := by
  have hμ := hi.snd.fst
  have hr := hi.snd.snd.fst
  have he := hi.snd.snd.snd.fst
  unfold environment
  refine hμ.nonempty.and (Tests.and ?_ (Tests.and ?_ ((hμ.all lastField.nonempty).and
    (hr.nonempty.and (Tests.and ?_ (Tests.and ?_ (Tests.and ?_ ?_)))))))
  · refine hμ.all (lastField.all ?_)
    exact lastField.lt hi.fst.up.up
  · refine hs.all (hs.up.all ?_)
    exact ((hμ.up.up.atD lastField.up [] rfl).sameSet
      (hμ.up.up.atD lastField [] rfl)).imp (lastField.up.eq lastField)
  · exact he.all ((lastField.fst.inBounds hr.up).and (lastField.snd.inBounds hr.up))
  · exact hj.all (he.up.arc lastField lastField).not
  · refine hj.all (hj.up.all (hj.up.up.all ?_))
    have e := he.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ)
    exact (e.arc lastField.up.up lastField.up).imp ((e.arc lastField.up lastField).imp
      (e.arc lastField.up.up lastField))
  · refine hj.all (hj.up.all (hj.up.up.all ?_))
    have e := he.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ)
    exact (e.immediateTest hj.up.up.up lastField.up lastField.up.up).imp
      ((e.immediateTest hj.up.up.up lastField lastField.up.up).imp (lastField.up.eq lastField))

private theorem Reads.cellAt (h : Reads R T) (hj : Reads R j) (hk : Reads R k) :
    Reads R (fun g => cell (T g) (j g) (k g)) :=
  (h.atD hj [] rfl).atD hk 0 rfl

private theorem scheduleTest (hi : Reads R i) (hj : Reads R J) (hs : Reads R S)
    (ht : Reads R T) (ha : Reads R A) :
    Tests R (fun g => schedule (i g) (J g) (S g) (T g) (A g)) := by
  unfold schedule
  refine hj.all (hs.up.all ?_)
  have a := (ha.up (B := ℕ) |>.up (B := ℕ)).cellAt lastField.up lastField
  have t := (ht.up (B := ℕ) |>.up (B := ℕ)).cellAt lastField.up lastField
  refine (a.lt hi.fst.up.up).and ((a.mem (hi.snd.fst.up.up.atD lastField [] rfl)).and
    ((t.lt (hi.snd.snd.fst.up.up.atD lastField.up 0 rfl)).not.and
      ((t.lt hi.snd.snd.snd.snd.up.up).and (hj.up.up.all (hs.up.up.up.all ?_)))))
  have u := (ht.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ)).cellAt
    lastField.up lastField
  have dt := (t.up.up.eq u).not
  have dj : Tests (extend (extend (extend (extend R ℕ) ℕ) ℕ) ℕ)
      (fun z => z.1.1.1.2 = z.1.2) := lastField.up.up.up.eq lastField.up
  have ds : Tests (extend (extend (extend (extend R ℕ) ℕ) ℕ) ℕ)
      (fun z => z.1.1.2 = z.2) := lastField.up.up.eq lastField
  exact (dj.imp (ds.not.imp dt)).and (((dj.and ds).not.imp
    ((a.up.up.eq (ha.up.up.up.up.cellAt lastField.up lastField)).imp dt)).and
    ((hi.snd.snd.snd.fst.up.up.up.up.arc lastField.up.up.up lastField.up).imp (t.up.up.lt u)))

private theorem acceptsTest {w : G → Cert} (hi : Reads R i) (hw : Reads R w) :
    Tests R (fun g => accepts (i g) (w g)) :=
  (hw.fst.indices hi.snd.snd.fst).and ((hw.snd.fst.indices hi.snd.fst).and
    ((environmentTest hi hw.fst.snd hw.snd.fst.snd).and
      (scheduleTest hi hw.fst.snd hw.snd.fst.snd hw.snd.snd.fst hw.snd.snd.snd)))

end

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts i c := by
  let X := unframeBits ∘ firstFrame
  let W := unframeBits ∘ afterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx : IsPolyTime X := polyFirstFrame.comp hu
  have hw : IsPolyTime W := polyAfterFrame.comp hu
  let R := fun (s : Bits) (g : Input × Cert) =>
    bitDecode (X s) = some g.1 ∧ bitDecode (W s) = some g.2
  have hi : Reads R Prod.fst := ⟨X, hx, fun _ _ h => h.1⟩
  have hc : Reads R Prod.snd := ⟨W, hw, fun _ _ h => h.2⟩
  obtain ⟨f, hf, ef⟩ := acceptsTest hi hc
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hz := polyDecodable_prod hn hl
  have di : PolyDecodable Input := polyDecodable_prod hn (polyDecodable_prod hm
    (polyDecodable_prod hl (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn)))
  have dc : PolyDecodable Cert := polyDecodable_prod hz (polyDecodable_prod hz
    (polyDecodable_prod hm hm))
  have hp := combine Bool.and (combine Bool.and (di X hx) (dc W hw)) hf
  refine ⟨_, polyFromRaw hp (g := fun q : Bits × Bits =>
    (bitDecode (α := Input) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
      f (bitEncode q)) ?_, ?_⟩
  · rintro ⟨x, w⟩
    have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [e, X, W, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · intro x w
    cases ex : bitDecode (α := Input) x with
    | none => simp
    | some i =>
      cases ew : bitDecode (α := Cert) w with
      | none => simp
      | some c =>
        have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
        have er : R (bitEncode (x, w)) (i, c) := by simp [R, e, X, W, unframeBits_encode, ex, ew]
        simp [ef _ _ er]

/-! ### Agreement with the scheduling predicates -/

private theorem overRange {n : ℕ} {p : ℕ → Prop} :
    (∀ j ∈ List.range n, p j) ↔ ∀ j : Fin n, p j.val :=
  ⟨fun h j => h _ (List.mem_range.mpr j.isLt), fun h j e => h ⟨j, List.mem_range.mp e⟩⟩

private theorem getFin {α : Type} (l : List α) (d : α) (j : Fin l.length) :
    l.getD j.val d = l.get j := List.getD_eq_getElem l d j.isLt

private theorem distinctStages (μ : Matrix) :
    (∀ s t : Fin μ.length, (μ.get s).toFinset = (μ.get t).toFinset → s.val = t.val) ↔
      (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h s t he
    apply Fin.ext
    exact h ⟨s, by simpa using s.isLt⟩ ⟨t, by simpa using t.isLt⟩ (by
      simpa [List.get_eq_getElem] using he)
  · intro h s t he
    have e := @h ⟨s, by simp⟩ ⟨t, by simp⟩ (by simpa [List.get_eq_getElem] using he)
    simpa only [Fin.ext_iff] using e

private theorem environment_iff (i : Input) :
    environment i (List.range i.2.2.1.length) (List.range i.2.1.length) ↔ WellFormed i := by
  simp only [environment, immediate, overRange, getFin, distinctStages, WellFormed,
    StagesWellFormed, PrecedenceWellFormed, ImmediateSuccessor, Prec, Fin.ext_iff]
  constructor
  · rintro ⟨hμ, hb, hd, hm, hr, he, hirr, ht, ho⟩
    exact ⟨⟨hμ, hb, hd⟩, hm, hr, ⟨he, { irrefl := hirr, trans := ht }⟩, ho⟩
  · rintro ⟨⟨hμ, hb, hd⟩, hm, hr, ⟨he, horder⟩, ho⟩
    exact ⟨hμ, hb, hd, hm, hr, he, horder.toIrrefl.irrefl, horder.toIsTrans.trans, ho⟩

private def table (i : Input) (f : Job i → Stage i → ℕ) : Matrix :=
  List.ofFn fun j => List.ofFn (f j)

private theorem table_cell (i : Input) (f : Job i → Stage i → ℕ) (j : Job i) (s : Stage i) :
    cell (table i f) j s = f j s := by
  unfold cell table
  rw [List.getD_eq_getElem _ [] (by simp), List.getElem_ofFn,
    List.getD_eq_getElem _ 0 (by simp), List.getElem_ofFn]

private theorem schedule_sound {i : Input} {T A : Matrix}
    (h : schedule i (List.range i.2.2.1.length) (List.range i.2.1.length) T A) :
    MultipurposeOpenShopOutTreeReleaseMakespanFeasible i := by
  simp only [schedule, overRange, getFin] at h
  let σ := fun (j : Job i) (s : Stage i) => cell T j s
  let a := fun (j : Job i) (s : Stage i) => (⟨cell A j s, (h j s).1⟩ : Fin i.1)
  refine ⟨σ, a, ⟨⟨fun j s => (h j s).2.1, ?_, ?_⟩, ?_⟩,
    fun j s => le_of_not_gt (h j s).2.2.1, ?_⟩
  · intro j s t hst
    simpa [Nat.Ico_succ_singleton, σ] using
      ((h j s).2.2.2.2 j t).1 rfl (mt Fin.ext hst)
  · intro j s k t hne ha
    have hn : ¬ (j.val = k.val ∧ s.val = t.val) := fun e =>
      hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    simpa [Nat.Ico_succ_singleton, σ] using
      ((h j s).2.2.2.2 k t).2.1 hn (congrArg Fin.val ha)
  · intro j k hjk t
    exact Finset.sup_le fun s _ => ((h j s).2.2.2.2 k t).2.2 hjk
  · intro j
    exact Finset.sup_le fun s _ => (h j s).2.2.2.1

private theorem schedule_complete {i : Input} {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (h : IsMPMOpenShopPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a)
    (hr : ∀ j s, releaseDate i j ≤ σ j s)
    (hb : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    schedule i (List.range i.2.2.1.length) (List.range i.2.1.length)
      (table i σ) (table i fun j s => (a j s).val) := by
  simp only [schedule, overRange, getFin, table_cell]
  obtain ⟨⟨hm, hj, ha⟩, hp⟩ := h
  simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hj ha
  refine fun j s => ⟨(a j s).isLt, hm j s, not_lt_of_ge (hr j s),
    Finset.sup_le_iff.mp (hb j) s (Finset.mem_univ _), fun k t => ⟨?_, ?_, ?_⟩⟩
  · intro e hst
    obtain rfl := Fin.ext e
    exact hj j s t (mt (congrArg Fin.val) hst)
  · intro hn he
    exact ha j s k t (by simpa [Prod.ext_iff, Fin.ext_iff] using hn) (Fin.ext he)
  · intro he
    exact Finset.sup_le_iff.mp (hp j k he t) s (Finset.mem_univ _)

/-! ### The canonical witness has cubic bit length -/

private def witness (i : Input) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    Cert :=
  ((i.2.2.1.length, List.range i.2.2.1.length), (i.2.1.length, List.range i.2.1.length),
    table i σ, table i fun j s => (a j s).val)

private theorem matrix_length (M : Matrix) (b : ℕ) (h : ∀ row ∈ M, (bitEncode row).length ≤ b) :
    (bitEncode M).length ≤ M.length * (2 * b + 1) := by
  induction M with
  | nil => exact Nat.zero_le _
  | cons row rows ih =>
    have hr := h row List.mem_cons_self
    have hs := ih fun r e => h r (List.mem_cons_of_mem _ e)
    change (delimit (bitEncode row) ++ bitEncode rows).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem table_length {i : Input} {N : ℕ} (hj : i.2.2.1.length ≤ N) (hs : i.2.1.length ≤ N)
    (f : Job i → Stage i → ℕ) (hf : ∀ j s, (f j s).size ≤ N + 1) :
    (bitEncode (table i f)).length ≤ N * (2 * (N * (2 * (N + 1) + 1)) + 1) := by
  refine (matrix_length _ (N * (2 * (N + 1) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [table] using hj))
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine (list_nat_encode_length_le _ (N + 1) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hs))
  intro x hx
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
  exact hf j s

private theorem witness_length {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hb : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    (bitEncode (witness i σ a)).length ≤ 50 * (x.length + 1) ^ 3 := by
  have hj : i.2.2.1.length ≤ x.length :=
    (decoded_middle_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
  have hs : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have bound : ∀ {p : Bits} {n : ℕ}, bitDecode p = some n → p.length ≤ x.length →
      n.size ≤ x.length + 1 := by
    intro p n hp hlen
    rw [← natValue hp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (Nat.succ_le_succ hlen)
  have hm := bound (decode_pair_fields hx).1 (by have := length_frames x; omega)
  have hk := bound (decode_pair_fields (decode_pair_fields (decode_pair_fields
    (decode_pair_fields hx).2).2).2).2 (by
      iterate 4 refine (length_afterFrame_le _).trans ?_
      exact le_rfl)
  have ht := table_length hj hs σ fun j s => by
    have h : σ j s + 1 ≤ i.2.2.2.2 := Finset.sup_le_iff.mp (hb j) s (Finset.mem_univ _)
    exact (Nat.size_le_size (Nat.le_of_succ_le h)).trans hk
  have ha := table_length hj hs (fun j s => (a j s).val) fun j s =>
    (Nat.size_le_size (a j s).isLt.le).trans hm
  have indices : ∀ n ≤ x.length, (bitEncode (n, List.range n)).length ≤
      2 * x.length + 1 + x.length * (2 * x.length + 1) := by
    intro n hn
    change (delimit (bitEncode n) ++ bitEncode (List.range n)).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    exact Nat.add_le_add (by omega) (bounded_nat_list_encode_length_le _ _ (by simpa using hn)
      (fun _ h => (List.mem_range.mp h).trans_le hn))
  have hj' := indices _ hj
  have hs' := indices _ hs
  change (delimit (bitEncode (i.2.2.1.length, List.range i.2.2.1.length)) ++
    (delimit (bitEncode (i.2.1.length, List.range i.2.1.length)) ++
      (delimit (bitEncode (table i σ)) ++ bitEncode (table i fun j s => (a j s).val)))).length ≤ _
  simp only [List.length_append, length_delimit]
  ring_nf at ht ha hj' hs' ⊢
  omega

/-- **`OMPM|outtree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopOutTreeReleaseMakespan_mem_NP :
    multipurposeOpenShopOutTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 3, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multipurposeOpenShopOutTreeReleaseMakespanDec, hx, spec]
  | some i =>
    simp only [multipurposeOpenShopOutTreeReleaseMakespanDec, hx, decide_eq_true_eq, spec]
    constructor
    · rintro ⟨hw, σ, a, h, hr, hb⟩
      refine ⟨bitEncode (witness i σ a), ?_, i, witness i σ a, rfl, bitDecode_bitEncode _,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, (environment_iff i).mpr hw, schedule_complete h hr hb⟩
      simpa using witness_length hx σ a hb
    · rintro ⟨_, -, i', c, he, -, ⟨hj, hj'⟩, ⟨hs, hs'⟩, hw, h⟩
      obtain rfl := Option.some.inj he
      rw [hj', hs', ← hj, ← hs] at hw h
      exact ⟨(environment_iff _).mp hw, schedule_sound h⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan
