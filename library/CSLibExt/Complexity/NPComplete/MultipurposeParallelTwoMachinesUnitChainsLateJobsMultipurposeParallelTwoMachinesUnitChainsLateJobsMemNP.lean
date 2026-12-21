/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobsDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Two-machine multipurpose scheduling with unit jobs and chains belongs to NP

This module proves `multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs

section Helpers

open MultiPurposeJobShopThreeJobs (Operation opLength IsMPMJobShopSchedule eligible MPMWellFormed)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open MultipurposeParallelTwoMachinesUnitChainsMakespan (IsChains)
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Instance := MultipurposeParallelTwoMachinesUnitChainsLateJobsInstance
-- Index, machine, start time, late-job rank, and reachable vertices.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ
private abbrev Certificate := ℕ × List Row

private lemma decode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (x y : Bits) :
    bitDecode (α := α × β) (delimit x ++ y) =
      (do let a ← bitDecode (α := α) x; let b ← bitDecode (α := β) y; pure (a, b)) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  change (match bitDecode (α := α) x, bitDecode (α := β) y with
    | some a, some b => some (a, b)
    | _, _ => none) = _
  cases bitDecode (α := α) x <;> cases bitDecode (α := β) y <;> rfl

-- A view computes an encoded field, and a test relates a raw scan to its decoded predicate.
private structure View (α β : Type) [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) where
  read : Bits → Bits
  poly : IsPolyTime read
  spec : ∀ {s a}, bitDecode s = some a → bitDecode (read s) = some (f a)

private structure Test (α : Type) [BitstringEncoding α] (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  spec : ∀ {s a}, bitDecode s = some a → (run s = true ↔ P a)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private lemma polyId : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private def View.comp {f : α → β} {g : β → γ}
    (p : View α β f) (q : View β γ g) : View α γ (g ∘ f) :=
  ⟨q.read ∘ p.read, p.poly.comp q.poly, fun h => q.spec (p.spec h)⟩

private def View.fst : View (α × β) α Prod.fst :=
  ⟨firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def View.snd : View (α × β) β Prod.snd :=
  ⟨afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def View.const (b : β) : View α β (fun _ => b) :=
  ⟨fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode b⟩

private def View.pair {f : α → β} {g : α → γ} (p : View α β f) (q : View α γ g) :
    View α (β × γ) (fun a => (f a, g a)) where
  read s := delimit (p.read s) ++ q.read s
  poly := polyPack p.poly q.poly
  spec h := by rw [decode_pair, p.spec h, q.spec h]; rfl

private lemma nat_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    decodeNat s = n :=
  Option.some.inj h

private def View.atD {f : α → List β} {g : α → ℕ}
    (p : View α (List β) f) (q : View α ℕ g) (b : β) :
    View α β (fun a => (f a).getD (g a) b) where
  read s := if frameLt (q.read s) (p.read s) then frameAt (q.read s) (p.read s) else bitEncode b
  poly := polyIte (polyFrameLt q.poly p.poly) (polyFrameAt q.poly p.poly) (polyConst _)
  spec {s a} h := by
    have hn := nat_decode (q.spec h)
    rw [frameLt_decode (p.spec h), hn]
    by_cases hi : g a < (f a).length
    · simp only [hi, decide_true, ↓reduceIte]
      simpa [List.getD, List.getElem?_eq_getElem hi, hn] using
        (frameAt_decode (p.spec h) (j := q.read s) (hn ▸ hi))
    · simp [hi, List.getD, bitDecode_bitEncode]

private def Test.and {P Q : α → Prop} (p : Test α P) (q : Test α Q) :
    Test α (fun a => P a ∧ Q a) :=
  ⟨fun s => p.run s && q.run s, IsPolyTime.combine Bool.and p.poly q.poly,
    fun h => by simp [p.spec h, q.spec h]⟩

private def Test.or {P Q : α → Prop} (p : Test α P) (q : Test α Q) :
    Test α (fun a => P a ∨ Q a) :=
  ⟨fun s => p.run s || q.run s, IsPolyTime.combine Bool.or p.poly q.poly,
    fun h => by simp [p.spec h, q.spec h]⟩

private def Test.not {P : α → Prop} (p : Test α P) : Test α (fun a => ¬ P a) :=
  ⟨fun s => !p.run s, polyNotB p.poly,
    fun h => by simpa using not_congr (p.spec h)⟩

private def Test.imp {P Q : α → Prop} (p : Test α P) (q : Test α Q) :
    Test α (fun a => P a → Q a) where
  run := (p.not.or q).run
  poly := (p.not.or q).poly
  spec {s a} h := by
    classical
    refine ((p.not.or q).spec h).trans ⟨?_, ?_⟩
    · intro h' hp
      exact h'.elim (fun hn => (hn hp).elim) id
    · intro h'
      by_cases hp : P a
      · exact Or.inr (h' hp)
      · exact Or.inl hp

private def Test.iff {P Q : α → Prop} (p : Test α P) (q : Test α Q) :
    Test α (fun a => P a ↔ Q a) where
  run := ((p.imp q).and (q.imp p)).run
  poly := ((p.imp q).and (q.imp p)).poly
  spec h := (((p.imp q).and (q.imp p)).spec h).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def Test.on {f : α → β} {P : β → Prop} (v : View α β f) (p : Test β P) :
    Test α (P ∘ f) :=
  ⟨p.run ∘ v.read, v.poly.comp p.poly, fun h => p.spec (v.spec h)⟩

private def Test.lt {f g : α → ℕ} (p : View α ℕ f) (q : View α ℕ g) :
    Test α (fun a => f a < g a) :=
  ⟨fun s => decide (decodeNat (p.read s) < decodeNat (q.read s)), polyNatLt p.poly q.poly,
    fun h => by simp [nat_decode (p.spec h), nat_decode (q.spec h)]⟩

private def Test.eq {f g : α → ℕ} (p : View α ℕ f) (q : View α ℕ g) :
    Test α (fun a => f a = g a) :=
  ⟨fun s => decide (decodeNat (p.read s) = decodeNat (q.read s)), polyNatEq p.poly q.poly,
    fun h => by simp [nat_decode (p.spec h), nat_decode (q.spec h)]⟩

private def Test.count {f : α → List β} {g : α → ℕ}
    (p : View α (List β) f) (q : View α ℕ g) : Test α (fun a => (f a).length = g a) :=
  ⟨fun s => frameCountEq (q.read s) (p.read s), polyFrameCountEq q.poly p.poly,
    fun h => by simp [frameCountEq_decode (p.spec h), nat_decode (q.spec h)]⟩

private def Test.index {f : α → List β} {g : α → ℕ}
    (p : View α (List β) f) (q : View α ℕ g) : Test α (fun a => g a < (f a).length) :=
  ⟨fun s => frameLt (q.read s) (p.read s), polyFrameLt q.poly p.poly,
    fun h => by simp [frameLt_decode (p.spec h), nat_decode (q.spec h)]⟩

private def Test.all {f : α → List β} {P : α × β → Prop}
    (v : View α (List β) f) (p : Test (α × β) P) :
    Test α (fun a => ∀ b ∈ f a, P (a, b)) where
  run s := allF (fun c b => p.run (delimit c ++ b)) s (v.read s)
  poly := polyAllF (P := fun c b => p.run (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp p.poly) polyId v.poly
  spec {s a} h := by
    classical
    rw [allF_decode (Q := fun b => decide (P (a, b))) (v.spec h)]
    · simp
    · intro x b hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact p.spec (by rw [decode_pair, h, hb]; rfl)

private def Test.any {f : α → List β} {P : α × β → Prop}
    (v : View α (List β) f) (p : Test (α × β) P) :
    Test α (fun a => ∃ b ∈ f a, P (a, b)) where
  run s := anyF (fun c b => p.run (delimit c ++ b)) s (v.read s)
  poly := polyAnyF (P := fun c b => p.run (delimit c ++ b))
    ((polyPack polyFirstFrame polyAfterFrame).comp p.poly) polyId v.poly
  spec {s a} h := by
    classical
    rw [anyF_decode (Q := fun b => decide (P (a, b))) (v.spec h)]
    · simp
    · intro x b hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact p.spec (by rw [decode_pair, h, hb]; rfl)

private def Test.zip {f : α → List β} {g : α → List γ} {P : α × β × γ → Prop}
    (v : View α (List β) f) (w : View α (List γ) g) (p : Test (α × β × γ) P) :
    Test α (fun a => (f a).length = (g a).length ∧
      ∀ bc ∈ (f a).zip (g a), P (a, bc)) where
  run s := all2 (fun c b d => p.run (delimit c ++ (delimit b ++ d))) s (v.read s) (w.read s)
  poly := polyAll2 (P := fun c b d => p.run (delimit c ++ (delimit b ++ d)))
    ((polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp p.poly) polyId v.poly w.poly
  spec {s a} h := by
    classical
    rw [all2_decode (Q := fun b c => decide (P (a, b, c))) (v.spec h) (w.spec h)]
    · simp
    · intro x y b c hx hy
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact p.spec (by rw [decode_pair, decode_pair, h, hx, hy]; rfl)

private lemma decode_blocks {as : List β} {s : Bits} (h : bitDecode s = some as) :
    ∃ bs : List Bits, s = (bs.map delimit).flatten ∧ bs.mapM (bitDecode (α := β)) = some as := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, blocks_decode_sound hb, hm⟩

private def View.shift {f : α → List β} {g : α → β}
    (v : View α (List β) f) (w : View α β g) :
    View α (List β) (fun a => if (f a).isEmpty then [] else (f a).tail ++ [g a]) where
  read s := if (v.read s).isEmpty then [] else afterFrame (v.read s) ++ delimit (w.read s)
  poly := polyIte (v.poly.comp polyIsEmpty) (polyConst [])
    (polyAppend (v.poly.comp polyAfterFrame) (w.poly.comp polyDelimit))
  spec {s a} h := by
    obtain ⟨bs, hb, hm⟩ := decode_blocks (v.spec h)
    rw [hb]
    generalize f a = xs at hm ⊢
    have hrel := List.mapM_eq_some_iff_forall₂.mp hm
    cases hrel with
    | nil => rfl
    | @cons b c bs cs _ htail =>
      have hcs := List.mapM_eq_some_iff_forall₂.mpr htail
      have he : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> rfl
      simp only [List.map_cons, List.flatten_cons, he, Bool.false_eq_true, ↓reduceIte,
        List.isEmpty_cons, List.tail_cons, afterFrame_delimit]
      have he' : (bs.map delimit).flatten ++ delimit (w.read s) =
          (((bs ++ [w.read s]).map delimit).flatten) := by simp
      rw [he']
      change (undelimitBlocks _).bind (List.mapM bitDecode) = _
      rw [undelimitBlocks_flatten_delimit]
      simp [List.mapM_append, hcs, w.spec h]

private abbrev Input := Instance × Certificate

private def inputView : View Input Instance Prod.fst := View.fst
private def shop := inputView.comp (View.fst.comp View.fst)
private def jobs := shop.comp (View.snd.comp View.fst)
private def machines := shop.comp View.fst
private def limit := shop.comp (View.snd.comp View.snd)
private def arcs := inputView.comp (View.fst.comp View.snd)
private def due := inputView.comp View.snd
private def size := (View.snd : View Input Certificate Prod.snd).comp View.fst
private def rows := (View.snd : View Input Certificate Prod.snd).comp View.snd

private def rowIndex : View Row ℕ Prod.fst := View.fst
private def rowMachine := (View.snd : View Row _ Prod.snd).comp View.fst
private def rowTime := (View.snd : View Row _ Prod.snd).comp (View.snd.comp View.fst)
private def rowRank :=
  (View.snd : View Row _ Prod.snd).comp (View.snd.comp (View.snd.comp View.fst))
private def rowReach :=
  (View.snd : View Row _ Prod.snd).comp (View.snd.comp (View.snd.comp View.snd))

-- Polynomial-time predicates on fields of the input and of a fixed number of rows.
private def Test.congr {P Q : α → Prop} (p : Test α P) (h : ∀ a, P a ↔ Q a) :
    Test α Q :=
  ⟨p.run, p.poly, fun hd => (p.spec hd).trans (h _)⟩

private def Test.memNat {f : α → ℕ} {g : α → List ℕ}
    (v : View α ℕ f) (w : View α (List ℕ) g) :
    Test α (fun a => f a ∈ g a) := by
  apply (Test.any w (Test.eq (View.fst.comp v) View.snd)).congr
  intro a
  simp [eq_comm]

private def jobCheck :
    Test (Input × List (ℕ × List ℕ) × Row) (fun q =>
      q.2.1.length = 1 ∧ ∀ o ∈ q.2.1, o.1 = 1 ∧ q.2.2.2.1 ∈ o.2 ∧
        ∀ m ∈ o.2, 0 < m ∧ m < 3) :=
  let j : View (Input × List (ℕ × List ℕ) × Row) _ (fun q => q.2.1) :=
    View.snd.comp View.fst
  let r : View (Input × List (ℕ × List ℕ) × Row) _ (fun q => q.2.2) :=
    View.snd.comp View.snd
  (Test.count j (View.const 1)).and (Test.all j
    ((Test.eq (View.snd.comp View.fst) (View.const 1)).and
      ((Test.memNat (View.fst.comp (r.comp rowMachine)) (View.snd.comp View.snd)).and
        (Test.all (View.snd.comp View.snd)
          ((Test.lt (View.const 0) View.snd).and (Test.lt View.snd (View.const 3)))))))

private def sentinel := size.pair (View.const (0, 0, 0, ([] : List ℕ)))

private def indexCheck := Test.zip rows (rows.shift sentinel)
  (Test.lt (View.snd.comp (View.fst.comp rowIndex)) (View.snd.comp (View.snd.comp rowIndex)))

private def sameIndex {f g : α → Row} (u : View α Row f) (v : View α Row g) :=
  Test.eq (u.comp rowIndex) (v.comp rowIndex)

private def earlier {f g : α → Row} (u : View α Row f) (v : View α Row g) :=
  Test.lt (u.comp rowTime) (v.comp rowTime)

private def reach {f g : α → Row} (u : View α Row f) (v : View α Row g) :=
  Test.memNat (v.comp rowIndex) (u.comp rowReach)

private def edge {f : α → Input} {g h : α → Row} (i : View α Input f)
    (u : View α Row g) (v : View α Row h) :=
  Test.any (i.comp arcs)
    ((Test.eq (View.snd.comp View.fst) (View.fst.comp (u.comp rowIndex))).and
      (Test.eq (View.snd.comp View.snd) (View.fst.comp (v.comp rowIndex))))

private def late {f : α → Input} {g : α → Row} (i : View α Input f) (u : View α Row g) :=
  (Test.lt (u.comp rowTime) ((i.comp due).atD (u.comp rowIndex) 0)).not

private def pairCheck :
    Test (Input × Row × Row) (fun q =>
      (q.2.1.1 ≠ q.2.2.1 → q.2.1.2.1 = q.2.2.2.1 → q.2.1.2.2.1 ≠ q.2.2.2.2.1) ∧
      (q.2.1.1 ≠ q.2.2.1 →
        ¬ q.2.1.2.2.1 < q.1.1.2.getD q.2.1.1 0 →
        ¬ q.2.2.2.2.1 < q.1.1.2.getD q.2.2.1 0 → q.2.1.2.2.2.1 ≠ q.2.2.2.2.2.1)) :=
  let i := (View.fst : View (Input × Row × Row) Input Prod.fst)
  let u := (View.snd : View (Input × Row × Row) (Row × Row) Prod.snd).comp View.fst
  let v := (View.snd : View (Input × Row × Row) (Row × Row) Prod.snd).comp View.snd
  ((sameIndex u v).not.imp ((Test.eq (u.comp rowMachine) (v.comp rowMachine)).imp
    (Test.eq (u.comp rowTime) (v.comp rowTime)).not)).and
  ((sameIndex u v).not.imp ((late i u).imp ((late i v).imp
    (Test.eq (u.comp rowRank) (v.comp rowRank)).not)))

-- Each row lists vertices reachable by one or more arcs. Starts give a strict order for checking
-- the recursive reachability equation.
private def reachCheck :=
  let i := (View.fst : View (Input × Row × Row) Input Prod.fst)
  let u := (View.snd : View (Input × Row × Row) (Row × Row) Prod.snd).comp View.fst
  let v := (View.snd : View (Input × Row × Row) (Row × Row) Prod.snd).comp View.snd
  let c : View ((Input × Row × Row) × Row) Row Prod.snd := View.snd
  ((reach u v).imp (earlier u v)).and
    ((reach u v).iff ((edge i u v).or (Test.any (i.comp rows)
      ((edge (View.fst.comp i) (View.fst.comp u) c).and (reach c (View.fst.comp v))))))

private def cover {f : α → Input} {g h : α → Row} (i : View α Input f)
    (u : View α Row g) (v : View α Row h) :=
  (reach u v).and (Test.any (i.comp rows)
    ((reach (View.fst.comp u) View.snd).and (reach View.snd (View.fst.comp v)))).not

private def chainCheck :=
  let i := (View.fst : View (Input × Row × Row × Row) Input Prod.fst)
  let t := (View.snd : View (Input × Row × Row × Row) (Row × Row × Row) Prod.snd)
  let u := t.comp View.fst
  let v := t.comp (View.snd.comp View.fst)
  let w := t.comp (View.snd.comp View.snd)
  (((cover i u v).and (cover i u w)).or ((cover i v u).and (cover i w u))).imp
    (sameIndex v w)

private def arcCheck :=
  let i := (View.fst : View (Input × ℕ × ℕ) Input Prod.fst)
  let u := (View.snd : View (Input × ℕ × ℕ) (ℕ × ℕ) Prod.snd).comp View.fst
  let v := (View.snd : View (Input × ℕ × ℕ) (ℕ × ℕ) Prod.snd).comp View.snd
  (Test.index (i.comp rows) u).and (Test.index (i.comp rows) v)

private def lateCheck :=
  let i := (View.fst : View (Input × Row) Input Prod.fst)
  let u := (View.snd : View (Input × Row) Row Prod.snd)
  (late i u).imp (Test.lt (u.comp rowRank) (i.comp limit))

private def pairwiseTest {P : Input × Row × Row → Prop} (p : Test (Input × Row × Row) P) :=
  Test.all rows (Test.all (View.fst.comp rows)
    (Test.on (View.fst.comp View.fst |>.pair ((View.fst.comp View.snd).pair View.snd)) p))

private def tripletTest {P : Input × Row × Row × Row → Prop}
    (p : Test (Input × Row × Row × Row) P) :=
  pairwiseTest (Test.all (View.fst.comp rows)
    (Test.on ((View.fst.comp View.fst).pair
      ((View.fst.comp (View.snd.comp View.fst)).pair
        ((View.fst.comp (View.snd.comp View.snd)).pair View.snd))) p))

private def verifier :=
  (Test.eq machines (View.const 2)).and
  ((Test.count rows size).and
  (indexCheck.and
  ((Test.zip jobs rows jobCheck).and
  ((Test.count due size).and
  ((Test.all arcs arcCheck).and
  ((Test.all rows lateCheck).and
  ((pairwiseTest pairCheck).and
  ((pairwiseTest reachCheck).and
    (tripletTest chainCheck)))))))))

private lemma decoded : PolyDecodable Input := by
  unfold Input Instance Certificate Row
  repeat first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat

private def check (q : Bits × Bits) : Bool :=
  let s := delimit q.1 ++ q.2
  (bitDecode (α := Input) s).isSome && verifier.run s

private lemma check_poly : IsPolyTime check := by
  let f : Bits → Bits := fun s =>
    delimit (unframeBits (firstFrame s)) ++ unframeBits (afterFrame s)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hf : IsPolyTime f := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have h := IsPolyTime.combine Bool.and (decoded f hf) (hf.comp verifier.poly)
  apply polyEncoded (h.comp isPolyTime_singleton)
  intro q
  have he : f (bitEncode q) = delimit q.1 ++ q.2 := by
    change f (delimit (bitEncode q.1) ++ bitEncode q.2) = _
    simp [f, unframeBits_encode]
  change [((bitDecode (α := Input) (f (bitEncode q))).isSome &&
    verifier.run (f (bitEncode q)))] = [check q]
  simp only [he, check]

private abbrev Job (i : Instance) := Fin i.1.1.2.1.length

private def JobData (i : Instance) (a : Job i → ℕ) : Prop :=
  i.1.1.1 = 2 ∧ ∀ j : Job i, (i.1.1.2.1.get j).length = 1 ∧
    ∀ o ∈ i.1.1.2.1.get j, o.1 = 1 ∧ a j ∈ o.2 ∧ ∀ m ∈ o.2, 0 < m ∧ m < 3

private abbrev onTime (i : Instance) (t : Job i → ℕ) (j : Job i) : Prop :=
  t j < i.2.getD j 0

private def Late (i : Instance) (t : Job i → ℕ) :
    Finset (Job i) :=
  Finset.univ.filter fun j => ¬ onTime i t j

private structure Schedule (i : Instance) (a t : Job i → ℕ) : Prop where
  data : JobData i a
  dates : i.2.length = i.1.1.2.1.length
  bounds : ∀ e ∈ i.1.2, e.1 < i.1.1.2.1.length ∧ e.2 < i.1.1.2.1.length
  separate : ∀ j k, j ≠ k → a j = a k → t j ≠ t k
  precedence : ∀ j k, Prec i.1.2 j k → t j < t k
  chains : IsChains i.1
  budget : (Late i t).card ≤ i.1.1.2.2

private def operation {i : Instance}
    (hu : ∀ j : Job i, (i.1.1.2.1.get j).length = 1) : Job i ≃ Operation i.1.1 where
  toFun j := ⟨j, ⟨0, by rw [hu j]; decide⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    change (⟨j, _⟩ : Operation i.1.1) = ⟨j, k⟩
    apply congrArg (fun o : Fin (i.1.1.2.1.get j).length => (⟨j, o⟩ : Operation i.1.1))
    apply Fin.ext
    have hk : k.val < 1 := Nat.lt_of_lt_of_eq k.isLt (hu j)
    change 0 = k.val
    omega

private lemma no_cycle {i : Instance} {t : Job i → ℕ}
    (h : ∀ j k, Prec i.1.2 j k → t j < t k) {j k : Job i}
    (p : Relation.TransGen (Prec i.1.2) j k) : t j < t k := by
  induction p with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

private lemma late_card {i : Instance} {t : Job i → ℕ}
    (hu : ∀ j : Job i, (i.1.1.2.1.get j).length = 1)
    (hl : ∀ o : Operation i.1.1, opLength i.1.1 o = 1) :
    (Finset.univ.filter fun o : Operation i.1.1 =>
      i.2.getD o.1 0 < t o.1 + opLength i.1.1 o).card = (Late i t).card := by
  classical
  have hmap : ((Late i t).map (operation hu).toEmbedding).card = (Late i t).card :=
    Finset.card_map _
  rw [← hmap]
  congr 1
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl, Finset.mem_map,
    Equiv.toEmbedding_apply, Late, onTime]
  constructor
  · intro ho
    exact ⟨o.1, by omega, (operation hu).right_inv o⟩
  · rintro ⟨j, hj, rfl⟩
    change i.2.getD j 0 < t j + 1
    omega

private lemma schedule_sound {i : Instance} {a t : Job i → ℕ}
    (h : Schedule i a t) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  have hu (j : Job i) := (h.data.2 j).1
  have hd (o : Operation i.1.1) :=
    (h.data.2 o.1).2 _ (List.get_mem _ o.2)
  have hl (o : Operation i.1.1) : opLength i.1.1 o = 1 := (hd o).1
  have he (o : Operation i.1.1) : a o.1 ∈ eligible i.1.1 o := (hd o).2.1
  refine ⟨⟨⟨?_, ?_, ⟨h.bounds, fun j p => (Nat.lt_irrefl _) (no_cycle h.precedence p)⟩,
    h.chains⟩, h.dates⟩, ?_⟩
  · refine ⟨h.data.1, ?_, ?_, ?_⟩
    · intro l hm he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have := hu ⟨j, hj⟩
      simp_all
    · intro l hm o ho he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have := (h.data.2 ⟨j, hj⟩).2 o ho |>.2.1
      simp_all
    · intro l hm o ho m hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have hp := (h.data.2 ⟨j, hj⟩).2 o ho |>.2.2 m hmem
      rw [h.data.1]
      omega
  · intro l hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨hu ⟨j, hj⟩, fun o ho => ((h.data.2 ⟨j, hj⟩).2 o ho).1⟩
  · refine ⟨fun o => a o.1, fun o => t o.1, ⟨he, ?_, ?_⟩, ?_, ?_⟩
    · intro u v hne hm _ _
      have hj : u.1 ≠ v.1 := fun eq => hne ((operation hu).symm.injective eq)
      have hs := h.separate _ _ hj hm
      simp only [hl]
      change t u.1 + 1 ≤ t v.1 ∨ t v.1 + 1 ≤ t u.1
      omega
    · intro j k k' hk
      exfalso
      have hlt : k'.val < 1 := Nat.lt_of_lt_of_eq k'.isLt (hu j)
      omega
    · intro u v huv
      simp only [hl]
      exact Nat.succ_le_of_lt (h.precedence _ _ huv)
    · rw [late_card hu hl]
      exact h.budget

-- Replace a start time by its rank among the occupied slots.
private noncomputable def compress {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) : ℕ :=
  ((Finset.univ.image t).filter fun n => n < t j).card

private lemma compress_lt {ι : Type} [Fintype ι] (t : ι → ℕ) {j k : ι}
    (h : t j < t k) : compress t j < compress t k := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans h⟩
  · intro he
    have hj : t j ∈ (Finset.univ.image t).filter (· < t k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, h⟩
    rw [← he] at hj
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hj).2

private lemma compress_le {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) :
    compress t j ≤ t j := by
  have h : (Finset.univ.image t).filter (· < t j) ⊆ Finset.range (t j) := by
    intro n hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  simpa [compress] using Finset.card_le_card h

private lemma compress_size {ι : Type} [Fintype ι] (t : ι → ℕ) (j : ι) :
    compress t j ≤ Fintype.card ι := by
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

private lemma schedule_complete {i : Instance} (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ a t : Job i → ℕ, Schedule i a t ∧ ∀ j, t j ≤ i.1.1.2.1.length := by
  classical
  obtain ⟨a, t, hs, hp, hl⟩ := hf
  have hu (j : Job i) := (hw.1.2.1 _ (List.get_mem _ j)).1
  let e := operation hu
  have hlen (o : Operation i.1.1) : opLength i.1.1 o = 1 :=
    (hw.1.2.1 _ (List.get_mem _ o.1)).2 _ (List.get_mem _ o.2)
  let t' : Job i → ℕ := t ∘ e
  refine ⟨a ∘ e, compress t', ⟨?_, hw.2, hw.1.2.2.1.1, ?_, ?_,
    hw.1.2.2.2, ?_⟩, ?_⟩
  · refine ⟨hw.1.1.1, fun j => ⟨hu j, ?_⟩⟩
    intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
    have hk0 : k = 0 := by have := hu j; omega
    subst k
    refine ⟨hlen (e j), hs.1 (e j), fun m hm => ?_⟩
    have hb := hw.1.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ ⟨0, hk⟩) m hm
    rw [hw.1.1.1] at hb
    omega
  · intro j k hn hm
    have hd := hs.2.1 (e j) (e k) (fun eq => hn (e.injective eq)) hm
      (by rw [hlen]; decide) (by rw [hlen]; decide)
    rw [hlen, hlen] at hd
    rcases hd with hd | hd
    · exact (compress_lt t' (j := j) (k := k) (by change t (e j) < t (e k); omega)).ne
    · exact (compress_lt t' (j := k) (k := j) (by change t (e k) < t (e j); omega)).ne'
  · intro j k h
    have hd := hp (e j) (e k) h
    rw [hlen] at hd
    exact compress_lt t' (by change t (e j) < t (e k); omega)
  · have hsub : (Late i (compress t')).map e.toEmbedding ⊆
        (Finset.univ.filter fun o : Operation i.1.1 =>
          i.2.getD o.1 0 < t o + opLength i.1.1 o) := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ho
      have hn := (Finset.mem_filter.mp hj).2
      have hle := compress_le t' j
      simp only [onTime] at hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlen]
      change i.2.getD j 0 < t (e j) + 1
      change compress t' j ≤ t (e j) at hle
      omega
    simpa only [Finset.card_map] using (Finset.card_le_card hsub).trans hl
  · intro j
    simpa using compress_size t' j

private lemma transGen_step {α : Type} {E : α → α → Prop} {a b : α} :
    Relation.TransGen E a b ↔ E a b ∨ ∃ c, E a c ∧ Relation.TransGen E c b := by
  constructor
  · intro h
    induction h with
    | single h => exact Or.inl h
    | tail _ h ih =>
      rcases ih with he | ⟨c, hc, ht⟩
      · exact Or.inr ⟨_, he, Relation.TransGen.single h⟩
      · exact Or.inr ⟨c, hc, ht.tail h⟩
  · rintro (h | ⟨c, h, ht⟩)
    · exact .single h
    · exact (Relation.TransGen.single h).trans ht

private lemma reachability {ι : Type} {t : ι → ℕ} {E R : ι → ι → Prop}
    (hlt : ∀ j k, R j k → t j < t k)
    (hR : ∀ j k, R j k ↔ E j k ∨ ∃ c, E j c ∧ R c k) (j k : ι) :
    R j k ↔ Relation.TransGen E j k := by
  have he (j k : ι) (h : E j k) : R j k := (hR j k).mpr (Or.inl h)
  constructor
  · intro hj
    generalize hm : t k - t j = m
    induction m using Nat.strong_induction_on generalizing j with
    | ind m ih =>
      rcases (hR j k).mp hj with h | ⟨c, hc, hck⟩
      · exact .single h
      · have hjc := hlt _ _ (he _ _ hc)
        have hck' := hlt _ _ hck
        exact (Relation.TransGen.single hc).trans (ih (t k - t c) (by omega) c hck rfl)
  · intro h
    induction h using Relation.TransGen.head_induction_on
    · exact he _ _ (by assumption)
    · exact (hR _ _).mpr (Or.inr ⟨_, by assumption, by assumption⟩)

private def Test.property {P : α → Prop} (_ : Test α P) := P

private lemma zip_iff {α β : Type} {xs : List α} {ys : List β} (h : xs.length = ys.length)
    {P : α × β → Prop} :
    (∀ p ∈ xs.zip ys, P p) ↔ ∀ j (hj : j < xs.length), P (xs[j], ys[j]'(by omega)) := by
  constructor
  · intro hP j hj
    have hz : j < (xs.zip ys).length := by
      simpa only [List.length_zip, ← h, min_self] using hj
    have hm := List.getElem_mem (l := xs.zip ys) hz
    rw [List.getElem_zip] at hm
    exact hP _ hm
  · intro hP p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hx : j < xs.length := by simpa [h] using hj
    rw [List.getElem_zip]
    exact hP _ hx

private def shifted (rs : List Row) (n : ℕ) : List Row :=
  if rs.isEmpty then [] else rs.tail ++ [(n, 0, 0, 0, [])]

private lemma shifted_length (rs : List Row) (n : ℕ) :
    (shifted rs n).length = rs.length := by cases rs <;> simp [shifted]

private lemma shifted_get {rs : List Row} {n j : ℕ} (hj : j < rs.length) :
    ((shifted rs n)[j]'(by rw [shifted_length]; exact hj)).1 =
      if hk : j + 1 < rs.length then rs[j + 1].1 else n := by
  cases rs with
  | nil => simp at hj
  | cons r rs =>
    have h : j ≤ rs.length := by simpa using hj
    by_cases hk : j < rs.length
    · simp [shifted, hk, List.getElem_append_left]
    · have he : j = rs.length := by omega
      subst j
      simp [shifted]

private lemma ordered_indices (rs : List Row) :
    (∀ p ∈ rs.zip (shifted rs rs.length), p.1.1 < p.2.1) ↔
      ∀ j (hj : j < rs.length), rs[j].1 = j := by
  rw [zip_iff (shifted_length rs rs.length).symm]
  constructor
  · intro h
    have lower : ∀ j (hj : j < rs.length), j ≤ rs[j].1 := by
      intro j
      induction j with
      | zero => intro hj; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hj' : j < rs.length := by omega
        have prev := h j hj'
        change rs[j].1 < _ at prev
        rw [shifted_get hj', dite_eq_left hj] at prev
        have := ih hj'
        omega
    have upper : ∀ d j (hj : j < rs.length), rs.length - j = d → rs[j].1 ≤ j := by
      intro d
      induction d with
      | zero => intro j hj hd; omega
      | succ d ih =>
        intro j hj hd
        have hs := h j hj
        change rs[j].1 < _ at hs
        rw [shifted_get hj] at hs
        split at hs
        · rename_i hj'
          have := ih (j + 1) hj' (by omega)
          omega
        · omega
    exact fun j hj => le_antisymm (upper _ j hj rfl) (lower j hj)
  · intro h j hj
    rw [h j hj, shifted_get hj]
    split
    · rename_i hk
      rw [h _ hk]
      omega
    · exact hj

private lemma late_card_le {i : Instance} {t r : Job i → ℕ}
    (hl : ∀ j, ¬ onTime i t j → r j < i.1.1.2.2)
    (hi : ∀ j k, j ≠ k → ¬ onTime i t j → ¬ onTime i t k → r j ≠ r k) :
    (Late i t).card ≤ i.1.1.2.2 := by
  have he : Function.Injective (fun j : ↥(Late i t) =>
      (⟨r j, hl j (Finset.mem_filter.mp j.property).2⟩ : Fin i.1.1.2.2)) := by
    intro j k h
    apply Subtype.ext
    by_contra hn
    exact hi j k hn (Finset.mem_filter.mp j.property).2 (Finset.mem_filter.mp k.property).2
      (congrArg Fin.val h)
  simpa using Fintype.card_le_of_injective _ he

private lemma edge_iff (i : Instance) (j k : Job i) :
    (∃ p ∈ i.1.2, p.1 = j.val ∧ p.2 = k.val) ↔ Prec i.1.2 j k := by
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨(j.val, k.val), h, rfl, rfl⟩

private lemma rows_sound (i : Instance) (n : ℕ) (rs : List Row)
    (hv : verifier.property (i, n, rs)) :
    WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  classical
  obtain ⟨hm, hn, ⟨_, hi⟩, ⟨hj, hs⟩, hd, hb, hk, hp, hr, hc⟩ := hv
  change rs.length = n at hn
  change i.1.1.2.1.length = rs.length at hj
  subst n
  let u (j : Job i) : Row := rs[j.val]'(by rw [← hj]; exact j.isLt)
  have hu (j : Job i) : (u j).1 = j.val := (ordered_indices rs).mp hi _ _
  have mem (j : Job i) : u j ∈ rs := List.getElem_mem _
  have index : ∀ y ∈ rs, ∃ j : Job i, u j = y := by
    intro y hy
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨⟨j, by omega⟩, rfl⟩
  let a (j : Job i) := (u j).2.1
  let t (j : Job i) := (u j).2.2.1
  let r (j : Job i) := (u j).2.2.2.1
  let R (j k : Job i) := k.val ∈ (u j).2.2.2.2
  have reachSpec (j k : Job i) :
      R j k → t j < t k := by
    have h := hr (u j) (mem j) (u k) (mem k)
    change ((u k).1 ∈ (u j).2.2.2.2 → t j < t k) ∧ _ at h
    simpa [hu, R] using h.1
  have reachStep (j k : Job i) :
      R j k ↔ Prec i.1.2 j k ∨ ∃ c, Prec i.1.2 j c ∧ R c k := by
    have h := hr (u j) (mem j) (u k) (mem k)
    change _ ∧ ((u k).1 ∈ (u j).2.2.2.2 ↔
      (∃ e ∈ i.1.2, e.1 = (u j).1 ∧ e.2 = (u k).1) ∨
        ∃ c ∈ rs, (∃ e ∈ i.1.2, e.1 = (u j).1 ∧ e.2 = c.1) ∧ (u k).1 ∈ c.2.2.2.2) at h
    rw [hu j, hu k, edge_iff] at h
    change k.val ∈ (u j).2.2.2.2 ↔ _
    rw [h.2]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨c, hmem, he, hR⟩
      obtain ⟨l, rfl⟩ := index c hmem
      rw [hu, edge_iff] at he
      exact ⟨l, he, hR⟩
    · rintro ⟨l, he, hR⟩
      refine ⟨u l, mem l, ?_, hR⟩
      rw [hu, edge_iff]
      exact he
  have reachEq := reachability reachSpec reachStep
  have coverEq (j k : Job i) :
      (R j k ∧ ¬ ∃ c ∈ rs, c.1 ∈ (u j).2.2.2.2 ∧ k.val ∈ c.2.2.2.2) ↔
        ImmediatePredecessor i.1.2 j k := by
    unfold ImmediatePredecessor
    rw [← reachEq j k]
    apply and_congr_right
    intro _
    constructor
    · intro h c hc
      exact h ⟨u c, mem c, hu c ▸ (reachEq j c).mpr hc.1, (reachEq c k).mpr hc.2⟩
    · rintro h ⟨c, hmem, hjc, hck⟩
      obtain ⟨l, rfl⟩ := index c hmem
      rw [hu] at hjc
      exact h l ⟨(reachEq j l).mp hjc, (reachEq l k).mp hck⟩
  have pair (j k : Job i) :
      (j.val ≠ k.val → a j = a k → t j ≠ t k) ∧
      (j.val ≠ k.val → ¬ onTime i t j → ¬ onTime i t k → r j ≠ r k) := by
    have h := hp (u j) (mem j) (u k) (mem k)
    change ((u j).1 ≠ (u k).1 → a j = a k → t j ≠ t k) ∧
      ((u j).1 ≠ (u k).1 → ¬ t j < i.2.getD (u j).1 0 →
        ¬ t k < i.2.getD (u k).1 0 → r j ≠ r k) at h
    simpa only [hu, onTime] using h
  have covers (j k l : Job i)
      (h : (ImmediatePredecessor i.1.2 j k ∧ ImmediatePredecessor i.1.2 j l) ∨
        (ImmediatePredecessor i.1.2 k j ∧ ImmediatePredecessor i.1.2 l j)) : k = l := by
    have hh := hc (u j) (mem j) (u k) (mem k) (u l) (mem l)
    change _ → (u k).1 = (u l).1 at hh
    apply Fin.ext
    rw [← hu k, ← hu l]
    apply hh
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by simpa [R, hu] using (coverEq j k).mpr h₁,
        by simpa [R, hu] using (coverEq j l).mpr h₂⟩
    · exact Or.inr ⟨by simpa [R, hu] using (coverEq k j).mpr h₁,
        by simpa [R, hu] using (coverEq l j).mpr h₂⟩
  apply schedule_sound (a := a) (t := t)
  refine ⟨⟨hm, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact (zip_iff hj).mp hs j.val j.isLt
  · exact (show i.2.length = rs.length from hd).trans hj.symm
  · intro e he
    have h := hb e he
    change e.1 < rs.length ∧ e.2 < rs.length at h
    simpa only [← hj] using h
  · exact fun j k hn => (pair j k).1 (fun h => hn (Fin.ext h))
  · exact fun j k he => reachSpec j k ((reachStep j k).mpr (Or.inl he))
  · exact fun j k l h₁ h₂ => covers j k l (Or.inl ⟨h₁, h₂⟩)
  · exact fun j k l h₁ h₂ => covers j k l (Or.inr ⟨h₁, h₂⟩)
  · apply late_card_le (r := r)
    · intro j hl
      have h := hk (u j) (mem j)
      change (¬ t j < i.2.getD (u j).1 0) → r j < i.1.1.2.2 at h
      rw [hu] at h
      exact h hl
    · exact fun j k hn => (pair j k).2 (fun h => hn (Fin.ext h))

private lemma mem_rows {ι : Type} {n : ℕ} (u : Fin n → ι) (y : ι) :
    y ∈ List.ofFn u ↔ ∃ j, u j = y := by
  constructor
  · intro hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    exact ⟨⟨j, by simpa using hj⟩, by simp⟩
  · rintro ⟨j, rfl⟩
    have he : j.val < (List.ofFn u).length := by simp
    have hm := List.getElem_mem (l := List.ofFn u) he
    rw [List.getElem_ofFn] at hm
    exact hm

private lemma row_encode_bound (n j m t r : ℕ) (R : List ℕ)
    (hj : j ≤ n) (hm : m ≤ 2) (ht : t ≤ n) (hr : r ≤ n)
    (hR : ∀ k ∈ R, k ≤ n) (hRl : R.length ≤ n) :
    (bitEncode ((j, m, t, r, R) : Row)).length ≤ (n + 4) * (2 * n + 5) := by
  have hn {a : ℕ} (h : a ≤ n + 2) : (bitEncode a).length ≤ n + 2 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  have hb := list_nat_encode_length_le R (n + 2) (fun k hk =>
    (Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))).trans (by have := hR k hk; omega))
  have hle : (bitEncode R).length ≤ n * (2 * n + 5) :=
    hb.trans (by simpa [Nat.mul_add, Nat.add_assoc] using
      Nat.mul_le_mul_right (2 * (n + 2) + 1) hRl)
  change (delimit (bitEncode j) ++ (delimit (bitEncode m) ++
    (delimit (bitEncode t) ++ (delimit (bitEncode r) ++ bitEncode R)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ := hn (a := j) (by omega)
  have h₂ := hn (a := m) (by omega)
  have h₃ := hn (a := t) (by omega)
  have h₄ := hn (a := r) (by omega)
  nlinarith

private lemma list_encode_bound (rs : List Row) (b : ℕ)
    (h : ∀ r ∈ rs, (bitEncode r).length ≤ b) :
    (bitEncode rs).length ≤ rs.length * (2 * b + 1) := by
  induction rs with
  | nil => simp [show bitEncode ([] : List Row) = [] from rfl]
  | cons r rs ih =>
    change (delimit (bitEncode r) ++ bitEncode rs).length ≤ _
    have h₁ := h r (by simp)
    have h₂ := ih (fun v hv => h v (List.mem_cons_of_mem r hv))
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private def certBound (n : ℕ) := (2 * n + 1) + n * (2 * ((n + 4) * (2 * n + 5)) + 1)

private lemma rows_complete (i : Instance) (hw : WellFormed i)
    (hf : MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i) :
    ∃ c : Certificate, verifier.property (i, c) ∧
      (bitEncode c).length ≤ certBound i.1.1.2.1.length := by
  classical
  obtain ⟨a, t, h, ht⟩ := schedule_complete hw hf
  let n := i.1.1.2.1.length
  let e := (Late i t).equivFin
  let rank (j : Job i) : ℕ := if hj : j ∈ Late i t then (e ⟨j, hj⟩).val else 0
  let reachable (j : Job i) :=
    (Finset.univ.filter fun k => Relation.TransGen (Prec i.1.2) j k).toList.map Fin.val
  let u (j : Job i) : Row := (j.val, a j, t j, rank j, reachable j)
  let rs := List.ofFn u
  have hlen : rs.length = n := List.length_ofFn
  have ru (j k : Job i) :
      k.val ∈ reachable j ↔ Relation.TransGen (Prec i.1.2) j k := by
    simp only [reachable, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨l, hl, he⟩ => (Fin.ext he : l = k) ▸ hl, fun he => ⟨k, he, rfl⟩⟩
  have rank_lt (j : Job i) (hj : j ∈ Late i t) : rank j < (Late i t).card := by
    simp [rank, hj]
  have covers (j k : Job i) :
      (k.val ∈ reachable j ∧ ¬ ∃ c ∈ rs, c.1 ∈ reachable j ∧ k.val ∈ c.2.2.2.2) ↔
        ImmediatePredecessor i.1.2 j k := by
    unfold ImmediatePredecessor
    rw [ru]
    apply and_congr_right
    intro _
    constructor
    · intro hc l hl
      exact hc ⟨u l, (mem_rows u _).mpr ⟨l, rfl⟩, (ru j l).mpr hl.1, (ru l k).mpr hl.2⟩
    · rintro hc ⟨y, hy, hjy, hyk⟩
      obtain ⟨l, rfl⟩ := (mem_rows u y).mp hy
      exact hc l ⟨(ru j l).mp hjy, (ru l k).mp hyk⟩
  refine ⟨(n, rs), ?_, ?_⟩
  · refine ⟨h.data.1, hlen, ⟨?_, ?_⟩, ⟨hlen.symm, ?_⟩, h.dates, ?_, ?_, ?_, ?_, ?_⟩
    · exact (shifted_length rs n).symm
    · change ∀ p ∈ rs.zip (shifted rs n), p.1.1 < p.2.1
      rw [← hlen]
      apply (ordered_indices rs).mpr
      intro j hj
      simp [rs, u]
    · apply (zip_iff hlen.symm (P := fun p =>
        p.1.length = 1 ∧ ∀ o ∈ p.1, o.1 = 1 ∧ p.2.2.1 ∈ o.2 ∧
          ∀ m ∈ o.2, 0 < m ∧ m < 3)).mpr
      intro j hj
      simpa [rs, u] using h.data.2 ⟨j, hj⟩
    · intro p hp
      change p.1 < rs.length ∧ p.2 < rs.length
      simpa only [hlen] using h.bounds p hp
    · intro y hy
      obtain ⟨j, rfl⟩ := (mem_rows u y).mp hy
      intro hj
      have hm : j ∈ Late i t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (rank_lt j hm).trans_le h.budget
    · intro x hx y hy
      obtain ⟨j, rfl⟩ := (mem_rows u x).mp hx
      obtain ⟨k, rfl⟩ := (mem_rows u y).mp hy
      refine ⟨fun hjk => h.separate _ _ (fun he => hjk (congrArg Fin.val he)), ?_⟩
      intro hjk hj hk he
      have hj' : j ∈ Late i t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hk' : k ∈ Late i t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      apply hjk
      have hr : rank j = rank k := he
      simp only [rank, dite_eq_left hj', dite_eq_left hk'] at hr
      exact congrArg (fun z : ↥(Late i t) => z.val.val) (e.injective (Fin.ext hr))
    · intro x hx y hy
      obtain ⟨j, rfl⟩ := (mem_rows u x).mp hx
      obtain ⟨k, rfl⟩ := (mem_rows u y).mp hy
      refine ⟨fun he => no_cycle h.precedence ((ru j k).mp he), ?_⟩
      change k.val ∈ reachable j ↔ (∃ p ∈ i.1.2, p.1 = j.val ∧ p.2 = k.val) ∨
        ∃ c ∈ rs, (∃ p ∈ i.1.2, p.1 = j.val ∧ p.2 = c.1) ∧ k.val ∈ c.2.2.2.2
      rw [ru, transGen_step, edge_iff]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨l, hl, hR⟩
        exact ⟨u l, (mem_rows u _).mpr ⟨l, rfl⟩, (edge_iff i j l).mpr hl, (ru l k).mpr hR⟩
      · rintro ⟨c, hc, hl, hR⟩
        obtain ⟨l, rfl⟩ := (mem_rows u c).mp hc
        exact ⟨l, (edge_iff i j l).mp hl, (ru l k).mp hR⟩
    · intro x hx y hy z hz
      obtain ⟨j, rfl⟩ := (mem_rows u x).mp hx
      obtain ⟨k, rfl⟩ := (mem_rows u y).mp hy
      obtain ⟨l, rfl⟩ := (mem_rows u z).mp hz
      intro hh
      apply congrArg Fin.val
      rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h.chains.1 j k l ((covers j k).mp h₁) ((covers j l).mp h₂)
      · exact h.chains.2 j k l ((covers k j).mp h₁) ((covers l j).mp h₂)
  · have rowBound (y : Row) (hy : y ∈ rs) :
        (bitEncode y).length ≤ (n + 4) * (2 * n + 5) := by
      obtain ⟨j, rfl⟩ := (mem_rows u y).mp hy
      have hm : a j ≤ 2 := by
        have hu := (h.data.2 j).1
        let o := (i.1.1.2.1.get j).get ⟨0, by rw [hu]; decide⟩
        have hp := (h.data.2 j).2 o (List.get_mem _ _)
        have := hp.2.2 _ hp.2.1
        omega
      have hr : rank j ≤ n := by
        have hl : (Late i t).card ≤ n := by simpa using Finset.card_le_univ (Late i t)
        by_cases hj : j ∈ Late i t
        · exact (rank_lt j hj).le.trans hl
        · simp [rank, hj]
      apply row_encode_bound n _ _ _ _ _ j.isLt.le hm (ht j) hr
      · intro k hk
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hk
        exact l.isLt.le
      · simpa [reachable] using
          Finset.card_le_univ (Finset.univ.filter fun k : Job i =>
            Relation.TransGen (Prec i.1.2) j k)
    change (delimit (bitEncode n) ++ bitEncode rs).length ≤ certBound n
    have hb := list_encode_bound rs _ rowBound
    rw [hlen] at hb
    have hn : (bitEncode n).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [List.length_append, length_delimit, certBound]
    omega

private lemma dec_eq {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec x = true ↔
      WellFormed i ∧ MultipurposeParallelTwoMachinesUnitChainsLateJobsFeasible i := by
  simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, h]

private lemma job_count {x : Bits} {i : Instance} (h : bitDecode x = some i) :
    i.1.1.2.1.length ≤ x.length := by
  obtain ⟨p, r, hx, hp, _⟩ := decoded_pair_parts h
  obtain ⟨s, a, hp', hs, _⟩ := decoded_pair_parts hp
  apply (decoded_middle_list_length_le hs).trans
  simp only [hx, hp', List.length_append, length_delimit]
  omega

private lemma membership :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  let X : Polynomial ℕ := Polynomial.X
  let p := 2 * X + 1 + X * (2 * ((X + 4) * (2 * X + 5)) + 1)
  refine ⟨p, check, check_poly, fun x => ?_⟩
  have hp : p.eval x.length = certBound x.length := by
    simp [p, X, certBound]
  rw [hp]
  constructor
  · intro h
    cases hx : bitDecode (α := Instance) x with
    | none => simp [multipurposeParallelTwoMachinesUnitChainsLateJobsDec, hx] at h
    | some i =>
      obtain ⟨hw, hf⟩ := (dec_eq hx).mp h
      obtain ⟨c, hc, hl⟩ := rows_complete i hw hf
      refine ⟨bitEncode c, hl.trans ?_, ?_⟩
      · have hn := job_count hx
        unfold certBound
        gcongr
      · have hd : bitDecode (α := Input) (delimit x ++ bitEncode c) = some (i, c) := by
          rw [decode_pair, hx, bitDecode_bitEncode]
          rfl
        simp [check, hd, (verifier.spec hd).mpr hc]
  · rintro ⟨w, _, hw⟩
    have hw' : (bitDecode (α := Input) (delimit x ++ w)).isSome = true ∧
        verifier.run (delimit x ++ w) = true := by simpa [check] using hw
    obtain ⟨⟨i, n, rs⟩, hi⟩ := Option.isSome_iff_exists.mp hw'.1
    have hv := (verifier.spec hi).mp hw'.2
    have hx : bitDecode (α := Instance) x = some i := by
      simpa using (decode_pair_fields hi).1
    exact (dec_eq hx).mpr (rows_sound i n rs hv)

end Helpers

/-- **MPM PARALLEL MACHINES `PMPM2|chains; pᵢ = 1|ΣUᵢ` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesUnitChainsLateJobs_mem_NP :
    multipurposeParallelTwoMachinesUnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  exact membership

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesUnitChainsLateJobs
