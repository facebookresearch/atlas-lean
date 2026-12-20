/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to scheduling unit chains on uniform multipurpose machines

* `satDec_polyManyOneRed_multipurposeUniformMachinesUnitChainsMakespan`
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

section Helpers

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

-- The padded frame traversal is adapted from
-- TotalCompletionTimeWithReleaseTimesSatDecPolyManyOneRedTotalCompletionTimeWithReleaseTimes.
-- Prepending each block makes suffix lengths serve as increasing machine indices.
open BitstringEncoding ComplexityTheory Partition
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem polySelf : IsPolyTime (fun x : Bits => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

private def pop (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => (g x).drop (f x).length := by
  have hp : IsPolyTime pop := polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := hp.iterate 3 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold pop
    split
    · omega
    · rw [List.length_append, length_delimit, List.length_tail, List.length_tail]
      omega)
  have eq (u v : Bits) (k : ℕ) (hk : u.length ≤ k) :
      afterFrame (pop^[k] (delimit u ++ v)) = v.drop u.length := by
    induction k generalizing u v with
    | zero => simp_all
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases u with
      | nil => simpa [pop] using ih [] v (by simp)
      | cons b u =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
        simp only [pop, firstFrame_delimit, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, afterFrame_delimit, ih u v.tail hk]
        cases v <;> simp
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with x
  exact (eq _ _ _ (by rw [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

private def state (c xs acc pad : Bits) : Bits :=
  delimit c ++ (delimit xs ++ (delimit acc ++ pad))

private def emitStep (f : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := firstFrame (afterFrame (afterFrame s))
  let pad := afterFrame (afterFrame (afterFrame s))
  let out := f (delimit c ++ xs)
  if xs.isEmpty then s else if decide ((out ++ out).length ≤ pad.length) then
    state c (afterFrame xs) (out ++ acc) (pad.drop (out ++ out).length)
  else s

private theorem polyStep {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (emitStep f) := by
  have a := polyAfterFrame
  have b := polyFirstFrame
  have x := a.comp b
  have p := (a.comp a).comp a
  have o := (polyPack b x).comp hf
  have d := polyAppend o o
  exact polyIte (x.comp polyIsEmpty) polySelf
    (polyIte ((polyPair p d).comp polyLengthLe)
      (polyPack b (polyPack (x.comp a)
        (polyPack (polyAppend o ((a.comp a).comp b)) (polyDrop d p)))) polySelf)

private theorem stepLen (f : Bits → Bits) (s : Bits) : (emitStep f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_afterFrame_le (firstFrame (afterFrame s))
  simp only [emitStep, decide_eq_true_eq, List.length_append]
  split
  · omega
  split
  · simp only [state, List.length_append, length_delimit, List.length_drop]
    omega
  · omega

private def each (f : Bits → Bits) (c : Bits) : List ℕ → Bits
  | [] => []
  | a :: l => each f c l ++ f (delimit c ++ bitEncode (a :: l))

private theorem encCons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

private theorem emitRun (f : Bits → Bits) (c : Bits) (l : List ℕ) (acc pad : Bits)
    (k : ℕ) (hk : l.length ≤ k) (hp : 2 * (each f c l).length ≤ pad.length) :
    firstFrame (afterFrame (afterFrame
      ((emitStep f)^[k] (state c (bitEncode l) acc pad)))) = each f c l ++ acc := by
  induction l generalizing acc pad k with
  | nil =>
    have h : emitStep f (state c (bitEncode ([] : List ℕ)) acc pad) =
        state c (bitEncode ([] : List ℕ)) acc pad := by
      change emitStep f (state c [] acc pad) = _
      simp [emitStep, state, show bitEncode ([] : List ℕ) = [] from rfl]
    rw [Function.iterate_fixed h]
    simp [state, each]
  | cons a l ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let o := f (delimit c ++ bitEncode (a :: l))
      simp only [each, List.length_append] at hp
      have ho : (o ++ o).length ≤ pad.length := by rw [List.length_append]; unfold o; omega
      have hn : (bitEncode (a :: l)).isEmpty = false := by
        have h : (bitEncode (a :: l)).length ≠ 0 := by
          rw [encCons, List.length_append, length_delimit]; omega
        simpa using h
      have hs : emitStep f (state c (bitEncode (a :: l)) acc pad) =
          state c (bitEncode l) (o ++ acc) (pad.drop (o ++ o).length) := by
        have ha : afterFrame (bitEncode (a :: l)) = bitEncode l := by rw [encCons]; simp
        simp only [emitStep, state, firstFrame_delimit, afterFrame_delimit, hn, ha,
          Bool.false_eq_true, ↓reduceIte, show decide ((o ++ o).length ≤ pad.length) = true
            from decide_eq_true ho, o]
      rw [Function.iterate_succ_apply, hs, ih _ _ _ (by simpa using hk) (by
        rw [List.length_drop, List.length_append]; unfold o; omega)]
      simp [each, o]

private def Emits (g : ℕ → List ℕ → Bits) : Prop :=
  ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ b l, f (delimit (bitEncode b) ++ bitEncode l) = g b l

private theorem eachLen (f : Bits → Bits) (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ (c : Bits) (l : List ℕ),
      2 * (each f c l).length ≤ p.eval (delimit c ++ bitEncode l).length := by
  obtain ⟨q, hq⟩ := hf.length_bound
  refine ⟨2 * Polynomial.X * q, fun c l => ?_⟩
  have aux (m : ℕ) (xs : List ℕ) (h : (delimit c ++ bitEncode xs).length ≤ m) :
      (each f c xs).length ≤ m * q.eval m := by
    suffices ∀ (ys : List ℕ), (delimit c ++ bitEncode ys).length ≤ m →
        (each f c ys).length ≤ (bitEncode ys).length * q.eval m from
      (this xs h).trans (Nat.mul_le_mul_right _ (by rw [List.length_append] at h; omega))
    intro ys
    induction ys with
    | nil => simp [each]
    | cons a ys ih =>
      intro hm
      have ho := (hq _).trans (TM2Composition.eval_mono q hm)
      rw [each, List.length_append]
      rw [Nat.add_comm (each f c ys).length]
      apply (Nat.add_le_add ho (ih (by
        simp only [List.length_append, encCons, length_delimit] at hm ⊢; omega))).trans
      rw [encCons, List.length_append, length_delimit, Nat.add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 (aux _ l le_rfl)

private theorem Emits.each' {g : ℕ → List ℕ → Bits} (hg : Emits g) :
    Emits (fun b l => (l.tails.dropLast.reverse.flatMap (g b))) := by
  obtain ⟨f, hf, he⟩ := hg
  obtain ⟨p, hp⟩ := eachLen f hf
  have hi := (polyStep hf).iterate 9 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := stepLen f s
    omega)
  have hs := polyPack polyFirstFrame (polyPack polyAfterFrame
    (polyPack (polyConst []) (polySize p)))
  refine ⟨_, ((hs.comp hi).comp polyAfterFrame).comp
    (polyAfterFrame.comp polyFirstFrame), fun b l => ?_⟩
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  let pad := List.replicate (p.eval (delimit (bitEncode b) ++ bitEncode l).length) false
  have hk : l.length ≤ (bitEncode l).length := by
    induction l with
    | nil => simp
    | cons a l ih => rw [encCons, List.length_append, length_delimit, List.length_cons]; omega
  have hr := emitRun f (bitEncode b) l [] pad
    ((bitEncode (state (bitEncode b) (bitEncode l) [] pad)).length + 1)
    (by simp only [state, length_bitEncode_bits, List.length_append, length_delimit]; omega)
    (by simpa only [pad, List.length_replicate] using hp (bitEncode b) l)
  refine hr.trans ?_
  rw [List.append_nil]
  clear hr hk pad
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hn : l.tails ≠ [] := by cases l <;> simp
    rw [each, he, ih, List.tails_cons, List.dropLast_cons_of_ne_nil hn,
      List.reverse_cons, List.flatMap_append, List.flatMap_singleton]

private theorem Emits.append {f g : ℕ → List ℕ → Bits} (hf : Emits f) (hg : Emits g) :
    Emits (fun b l => f b l ++ g b l) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyAppend h k, fun b l => by rw [e, d]⟩

private theorem Emits.frame {f : ℕ → List ℕ → Bits} (hf : Emits f) :
    Emits (fun b l => delimit (f b l)) := by
  obtain ⟨_, h, e⟩ := hf
  exact ⟨_, h.comp polyDelimit, fun b l => by simp only [Function.comp_apply, e]⟩

private def NumMap (f : ℕ → List ℕ → ℕ) := Emits (fun b l => bitEncode (f b l))

private theorem sumMap {f : ℕ → List ℕ → List ℕ}
    (hf : Emits (fun b l => bitEncode (f b l))) : NumMap (fun b l => (f b l).sum) := by
  obtain ⟨_, h, e⟩ := hf
  refine ⟨_, (h.comp MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    (polyField true false), fun b l => ?_⟩
  simp only [Function.comp_apply, e, bitDecode_bitEncode, reduceToSubsetSum,
    Cslib.Complexity.Karp.encodeSS, field_delimit]
  simp

private theorem NumMap.add {f g : ℕ → List ℕ → ℕ} (hf : NumMap f) (hg : NumMap g) :
    NumMap (fun b l => f b l + g b l) := by
  have h : Emits (fun b l => bitEncode [f b l, g b l]) :=
    hf.frame.append (hg.frame.append ⟨_, polyConst [], fun _ _ => rfl⟩)
  simpa only [List.sum_cons, List.sum_nil, Nat.add_zero] using sumMap h

private theorem constMap (n : ℕ) : NumMap (fun _ _ => n) :=
  ⟨_, polyConst (bitEncode n), fun _ _ => rfl⟩

private theorem baseMap : NumMap (fun b _ => b) :=
  ⟨_, polyFirstFrame, fun _ _ => firstFrame_delimit _ _⟩

private theorem totalMap : NumMap (fun _ l => l.sum) :=
  sumMap (f := fun _ l => l) ⟨_, polyAfterFrame, fun _ _ => afterFrame_delimit _ _⟩

private theorem NumMap.subst {f g : ℕ → List ℕ → ℕ} (hf : NumMap f) (hg : NumMap g) :
    NumMap (fun b l => f (g b l) l) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, (polyPack k polyAfterFrame).comp h, fun b l => by
    simp only [Function.comp_apply, d, afterFrame_delimit, e]⟩

private theorem NumMap.sumSuffix {f g : ℕ → List ℕ → ℕ} (hf : NumMap f)
    (hn : ∀ b, g b [] = 0)
    (hc : ∀ b a l, g b (a :: l) = f b (a :: l) + g b l) : NumMap g := by
  let terms (b : ℕ) (l : List ℕ) := l.tails.dropLast.reverse.map (f b)
  have he : Emits (fun b l => bitEncode (terms b l)) := by
    convert hf.frame.each' using 1
    funext b l
    unfold terms
    induction l.tails.dropLast.reverse with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, encCons, ih, List.flatMap_cons]
  convert sumMap he using 1
  funext b l
  unfold terms
  induction l with
  | nil => exact hn b
  | cons a l ih =>
    have h : l.tails ≠ [] := by cases l <;> simp
    rw [hc, ih, List.tails_cons, List.dropLast_cons_of_ne_nil h, List.reverse_cons,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.add_comm]

private theorem NumMap.times {f : ℕ → List ℕ → ℕ} (hf : NumMap f) :
    NumMap (fun b l => l.length * f b l) := by
  have h : NumMap (fun b l => l.length * b) :=
    baseMap.sumSuffix (by simp) (by intros; simp [Nat.succ_mul, Nat.add_comm])
  exact h.subst hf

private theorem Emits.subst {f : ℕ → List ℕ → Bits} {g : ℕ → List ℕ → ℕ} (hf : Emits f)
    (hg : NumMap g) : Emits (fun b l => f (g b l) l) := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, (polyPack k polyAfterFrame).comp h, fun b l => by
    simp only [Function.comp_apply, d, afterFrame_delimit, e]⟩

private abbrev Inst := MultipurposeUniformMachinesUnitChainsMakespanInstance
private abbrev Job := List (ℕ × List ℕ)

private def pairJobs (i : ℕ) : List Job :=
  [[(1, [i + 1, i + 2])], [(1, [i + 1, i + 2])]]

private def jobs : List ℕ → List Job
  | [] => pairJobs 0
  | _ :: l => jobs l ++ pairJobs (2 * l.length + 2)

private def arcs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | _ :: l => arcs l ++ [(2 * l.length, 2 * l.length + 2),
      (2 * l.length + 1, 2 * l.length + 3)]

private def rates (b : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, b), (1, b)]
  | a :: l => rates b l ++ [(1, b), (1, b + (a + a))]

private def limit (b : ℕ) (l : List ℕ) := l.length * b + b + l.sum

private def gadget (b : ℕ) (l : List ℕ) : Inst :=
  (((2 * l.length + 2, jobs l, limit b l), arcs l), rates b l)

private theorem listEmit {α : Type} [BitstringEncoding α] {g h : ℕ → List ℕ → List α}
    (hn : Emits (fun b _ => bitEncode (g b [])))
    (hc : ∀ b a l, g b (a :: l) = g b l ++ h b (a :: l))
    (he : Emits (fun b l => bitEncode (h b l))) :
    Emits (fun b l => bitEncode (g b l)) := by
  have app (u v : List α) : bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
    induction u with
    | nil => rfl
    | cons x u ih => rw [List.cons_append, encCons, ih, encCons, List.append_assoc]
  convert hn.append he.each' using 1
  funext b l
  induction l with
  | nil => exact (List.append_nil _).symm
  | cons a l ih =>
    have hn' : l.tails ≠ [] := by cases l <;> simp
    rw [hc, app, ih, List.tails_cons, List.dropLast_cons_of_ne_nil hn',
      List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem emptyEmit : Emits (fun _ _ => []) :=
  ⟨_, polyConst [], fun _ _ => rfl⟩

private theorem pairEmit {f g : ℕ → List ℕ → ℕ} (hf : NumMap f) (hg : NumMap g) :
    Emits (fun b l => delimit (bitEncode (f b l, g b l))) :=
  (hf.frame.append hg).frame

private theorem gadgetPoly : Emits (fun b l => bitEncode (gadget b l)) := by
  have len : NumMap (fun _ l => l.length) :=
    (constMap 1).sumSuffix (by simp) (by intros; simp [Nat.add_comm])
  have d : NumMap (fun _ l => 2 * l.tail.length) := by
    have ht : NumMap (fun _ l => l.tail.length) := by
      obtain ⟨_, hf, he⟩ := len
      refine ⟨_, (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)).comp hf,
        fun b l => ?_⟩
      have h : afterFrame (bitEncode l) = bitEncode l.tail := by
        cases l with
        | nil => rfl
        | cons a l => exact afterFrame_delimit (bitEncode a) _
      simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, h, he]
    simpa only [two_mul] using ht.add ht
  have m : NumMap (fun _ l => 2 * l.length + 2) := by
    simpa only [two_mul] using (len.add len).add (constMap 2)
  have j : Emits (fun _ l => bitEncode (jobs l)) := by
    apply listEmit (h := fun _ l => pairJobs (2 * l.tail.length + 2))
      ⟨_, polyConst (bitEncode (jobs [])), fun _ _ => rfl⟩ (fun _ _ _ => rfl)
    have i := d.add (constMap 2)
    have ms := (i.add (constMap 1)).frame.append ((i.add (constMap 2)).frame.append emptyEmit)
    have job := (((constMap 1).frame.append ms).frame.append emptyEmit).frame
    exact job.append (job.append emptyEmit)
  have p : Emits (fun _ l => bitEncode (arcs l)) := by
    apply listEmit (g := fun _ => arcs) (h := fun _ l =>
      [(2 * l.tail.length, 2 * l.tail.length + 2),
      (2 * l.tail.length + 1, 2 * l.tail.length + 3)]) emptyEmit (fun _ _ _ => rfl)
    exact (pairEmit d (d.add (constMap 2))).append
      ((pairEmit (d.add (constMap 1)) (d.add (constMap 3))).append emptyEmit)
  have s : Emits (fun b l => bitEncode (rates b l)) := by
    have hd : NumMap (fun _ l => l.headD 0) := by
      refine ⟨_, polyAfterFrame.comp polyFirstFrame, fun b l => ?_⟩
      simp only [Function.comp_apply, afterFrame_delimit]
      cases l with
      | nil => rfl
      | cons a l => exact firstFrame_delimit (bitEncode a) _
    have fast := pairEmit (constMap 1) baseMap
    apply listEmit (g := rates) (h := fun b l => [(1, b), (1, b + (l.headD 0 + l.headD 0))])
      (fast.append (fast.append emptyEmit)) (fun _ _ _ => rfl)
    exact fast.append ((pairEmit (constMap 1) (baseMap.add (hd.add hd))).append emptyEmit)
  have k := (baseMap.times.add baseMap).add totalMap
  exact ((m.frame.append (j.frame.append k)).frame.append p).frame.append s

-- Stage zero is a dummy pair. The remaining stages read the weights from the right.
private def weight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, k => if k = l.length + 1 then a else weight l k

private theorem jobsLen (l : List ℕ) : (jobs l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [jobs, pairJobs, ih, Nat.mul_add]

private theorem ratesLen (b : ℕ) (l : List ℕ) : (rates b l).length = 2 * l.length + 2 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [rates, ih, Nat.mul_add]

private theorem jobAt (l : List ℕ) (j : ℕ) (hj : j < (jobs l).length) :
    (jobs l)[j] = [(1, [2 * (j / 2) + 1, 2 * (j / 2) + 2])] := by
  induction l with
  | nil =>
    rw [jobsLen] at hj
    simp only [List.length_nil] at hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> rfl
  | cons a l ih =>
    simp only [jobs] at hj ⊢
    by_cases h : j < (jobs l).length
    · rw [List.getElem_append_left h, ih h]
    rw [List.getElem_append_right (by omega)]
    simp only [List.length_append, jobsLen, pairJobs, List.length_cons, List.length_nil] at hj
    rw [jobsLen] at h
    rw [show j / 2 = l.length + 1 by omega, Nat.mul_add, Nat.mul_one]
    rcases show j - (2 * l.length + 2) = 0 ∨ j - (2 * l.length + 2) = 1 by omega with e | e <;>
      simp [pairJobs, jobsLen, e]

private theorem rateAt (b : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    (rates b l)[2 * k]? = some (1, b) ∧
    (rates b l)[2 * k + 1]? = some (1, b + (weight l k + weight l k)) := by
  induction l with
  | nil => have : k = 0 := by simpa using hk
           subst k
           exact ⟨rfl, rfl⟩
  | cons a l ih =>
    rw [List.length_cons] at hk
    by_cases h : k = l.length + 1
    · subst k
      simp [rates, weight, ratesLen, Nat.mul_add, Nat.add_assoc]
    · have e := ih (by omega)
      rw [rates, weight, ite_eq_right h, List.getElem?_append_left (by rw [ratesLen]; omega),
        List.getElem?_append_left (by rw [ratesLen]; omega)]
      exact e

private theorem arcIff (l : List ℕ) (i j : ℕ) :
    (i, j) ∈ arcs l ↔ i < 2 * l.length ∧ j = i + 2 := by
  induction l with
  | nil => simp [arcs]
  | cons a l ih =>
    simp only [arcs, List.mem_append, ih, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, List.length_cons]
    omega

private theorem immediateArc {n : ℕ} {A : List (ℕ × ℕ)} {i j : Fin n}
    (h : ImmediatePredecessor A i j) : Prec A i j := by
  rcases h with ⟨h, hn⟩
  cases h with
  | single e => exact e
  | tail h e => exact (hn _ ⟨h, .single e⟩).elim

private theorem formed (b : ℕ) (l : List ℕ) (hb : 0 < b) : WellFormed (gadget b l) := by
  have hj (x : Job) (hx : x ∈ jobs l) :
      ∃ k ≤ l.length, x = [(1, [2 * k + 1, 2 * k + 2])] := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨j / 2, by rw [jobsLen] at hj; omega, jobAt l j hj⟩
  have ha {n : ℕ} {i j : Fin n} (h : Prec (arcs l) i j) : j.val = i.val + 2 :=
    ((arcIff l _ _).mp h).2
  have ht {n : ℕ} {i j : Fin n} (h : Relation.TransGen (Prec (arcs l)) i j) : i.val < j.val := by
    induction h with
    | single h => have := ha h; omega
    | tail _ h ih => have := ha h; omega
  refine ⟨⟨by change 0 < 2 * l.length + 2; omega, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ratesLen b l, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := hj x hx
    simp
  · intro x hx
    obtain ⟨k, _, rfl⟩ := hj x hx
    simp
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := hj x hx
    simp [gadget]
    omega
  · intro x hx
    obtain ⟨k, _, rfl⟩ := hj x hx
    simp
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, rfl⟩ := (arcIff l i j).mp h
    simp only [gadget, jobsLen]
    omega
  · exact fun _ h => (lt_irrefl _ (ht h))
  · intro i j k h g
    exact Fin.ext ((ha (immediateArc h)).trans (ha (immediateArc g)).symm)
  · intro i j k h g
    exact Fin.ext (Nat.add_right_cancel ((ha (immediateArc h)).symm.trans (ha (immediateArc g))))
  · change ∀ s ∈ rates b l, 0 < s.1 ∧ 0 < s.2
    clear hj ha ht
    induction l with
    | nil => simp [rates, hb]
    | cons a l ih =>
      rw [rates, List.forall_mem_append]
      exact ⟨ih, by simp [hb, Nat.add_pos_left hb]⟩

private def machines (j : ℕ) := [2 * (j / 2) + 1, 2 * (j / 2) + 2]

private def duration (b : ℕ) (l : List ℕ) (m : ℕ) : ℚ :=
  1 / speed (gadget b l) m

private theorem fastTime (b : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    duration b l (2 * k + 1) = b := by
  simp [duration, speed, gadget, List.getD, (rateAt b l k hk).1, one_div]

private theorem slowTime (b : ℕ) (l : List ℕ) (k : ℕ) (hk : k ≤ l.length) :
    duration b l (2 * k + 2) = (b : ℚ) + 2 * weight l k := by
  simp [duration, speed, gadget, List.getD, (rateAt b l k hk).2, one_div,
    two_mul (weight l k : ℚ)]

private abbrev Op (b : ℕ) (l : List ℕ) := Operation (gadget b l).1.1

private theorem jobGet (b : ℕ) (l : List ℕ) (j : Fin (gadget b l).1.1.2.1.length) :
    ((gadget b l).1.1.2.1.get j) = [(1, machines j)] := jobAt l j j.isLt

private def op (b : ℕ) (l : List ℕ) (j : ℕ) (h : j < (gadget b l).1.1.2.1.length) : Op b l :=
  ⟨⟨j, h⟩, ⟨0, by rw [jobGet]; simp⟩⟩

private theorem opExt {b : ℕ} {l : List ℕ} {u v : Op b l} (h : u.1.val = v.1.val) :
    u = v := by
  obtain ⟨j, x⟩ := u
  obtain ⟨k, y⟩ := v
  have e : j = k := Fin.ext h
  subst k
  have hs : ((gadget b l).1.1.2.1.get j).length = 1 := by rw [jobGet]; rfl
  have : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
  subst y
  rfl

private theorem opData {b : ℕ} {l : List ℕ} (t : Op b l) :
    eligible (gadget b l).1.1 t = machines t.1 ∧ opLength (gadget b l).1.1 t = 1 := by
  obtain ⟨j, x⟩ := t
  change (((gadget b l).1.1.2.1.get j).get x).2 = machines j ∧
    (((gadget b l).1.1.2.1.get j).get x).1 = 1
  revert x
  rw [jobGet]
  intro x
  have hx : x = ⟨0, by simp⟩ := Fin.ext (by simp)
  subst x
  exact ⟨rfl, rfl⟩

private def Plan (b : ℕ) (l : List ℕ) (a : ℕ → ℕ) (s : ℕ → ℚ) : Prop :=
  (∀ j, j < 2 * l.length + 2 → a j ∈ machines j) ∧
  (∀ j, j < 2 * l.length + 2 → 0 ≤ s j) ∧
  (∀ i j, i < 2 * l.length + 2 → j < 2 * l.length + 2 → i ≠ j → a i = a j →
    s i + duration b l (a i) ≤ s j ∨ s j + duration b l (a j) ≤ s i) ∧
  (∀ j, j < 2 * l.length → s j + duration b l (a j) ≤ s (j + 2)) ∧
  ∀ j, j < 2 * l.length + 2 → s j + duration b l (a j) ≤ limit b l

private theorem planIff (b : ℕ) (l : List ℕ) :
    MultipurposeUniformMachinesUnitChainsMakespanFeasible (gadget b l) ↔
      ∃ a s, Plan b l a s := by
  have bound (u : Op b l) : u.1.val < 2 * l.length + 2 := by
    rw [← jobsLen]
    exact u.1.isLt
  constructor
  · rintro ⟨a, s, he, hs, hn, hp, hf⟩
    let t (j : ℕ) := op b l (if j < (gadget b l).1.1.2.1.length then j else 0)
      (by split
          · assumption
          · change 0 < (jobs l).length
            rw [jobsLen]
            omega)
    have tv (j : ℕ) (h : j < 2 * l.length + 2) : (t j).1.val = j := by
      change (if j < (jobs l).length then j else 0) = j
      rw [jobsLen, ite_eq_left h]
    refine ⟨fun j => a (t j), fun j => s (t j), ?_, fun j _ => hs _, ?_, ?_, ?_⟩
    · intro j h
      simpa only [(opData (t j)).1, tv j h] using he (t j)
    · intro i j hi hj h e
      have ne : t i ≠ t j := fun eq => h ((tv i hi).symm.trans (by rw [eq, tv j hj]))
      simpa only [completion, (opData (t i)).2, (opData (t j)).2, Nat.cast_one, duration]
        using hn (t i) (t j) ne e
    · intro j h
      have p : Prec (arcs l) (t j).1 (t (j + 2)).1 := by
        rw [Prec, arcIff, tv j (by omega), tv (j + 2) (by omega)]
        exact ⟨h, rfl⟩
      simpa only [completion, (opData (t j)).2, Nat.cast_one, duration] using hp _ _ p
    · intro j _
      have h := hf (t j)
      rw [completion, (opData (t j)).2, Nat.cast_one] at h
      exact h
  · rintro ⟨a, s, he, hs, hn, hp, hf⟩
    refine ⟨fun u => a u.1, fun u => s u.1, ?_, fun u => hs _ (bound u), ?_, ?_, ?_⟩
    · intro u
      rw [(opData u).1]
      exact he _ (bound u)
    · intro u v ne e
      simpa only [completion, (opData u).2, (opData v).2, Nat.cast_one, duration]
        using hn _ _ (bound u) (bound v) (fun eq => ne (opExt eq)) e
    · intro u v h
      obtain ⟨hi, hj⟩ := (arcIff l u.1 v.1).mp h
      simp only [completion, (opData u).2, Nat.cast_one, hj]
      exact hp _ hi
    · intro u
      simp only [completion, (opData u).2, Nat.cast_one]
      exact hf _ (bound u)

-- The selected weight in the first n stages, with occurrences counted separately.
private def load (w : ℕ → ℕ) (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => load w p k + if p k then w k else 0

private theorem loadCong {w v : ℕ → ℕ} {p q : ℕ → Bool} {n : ℕ}
    (hw : ∀ k < n, w k = v k) (hp : ∀ k < n, p k = q k) :
    load w p n = load v q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [load, load, hw n (by omega), hp n (by omega),
      ih (fun k h => hw k (by omega)) (fun k h => hp k (by omega))]

private def total (l : List ℕ) (p : ℕ → Bool) := load (weight l) p (l.length + 1)

private theorem totalCons (a : ℕ) (l : List ℕ) (p : ℕ → Bool) :
    total (a :: l) p = total l p + if p (l.length + 1) then a else 0 := by
  unfold total
  rw [List.length_cons, load, show weight (a :: l) (l.length + 1) = a by simp [weight]]
  exact congrArg (· + _) (loadCong (fun k h => by rw [weight, ite_eq_right (by omega)])
    (fun _ _ => rfl))

private theorem totalNil (p : ℕ → Bool) : total [] p = 0 := by
  simp [total, load, weight]

private theorem selected (l : List ℕ) (p : ℕ → Bool) :
    (∃ s : List ℕ, s.Sublist l ∧ s.sum = total l p) ∧
      total l p + total l (fun k => !p k) = l.sum := by
  induction l with
  | nil => simp [totalNil]
  | cons a l ih =>
    obtain ⟨⟨s, hs, e⟩, h⟩ := ih
    simp only [totalCons, List.sum_cons]
    cases hp : p (l.length + 1) with
    | false => exact ⟨⟨s, hs.cons a, by simpa using e⟩, by simp; omega⟩
    | true => exact ⟨⟨a :: s, hs.cons_cons a, by simp [e, Nat.add_comm]⟩, by simp; omega⟩

private theorem chooseLoad {s l : List ℕ} (h : s.Sublist l) :
    ∃ p, total l p = s.sum := by
  have step (a : ℕ) (l : List ℕ) (p : ℕ → Bool) (c : Bool) :
      ∃ q, total (a :: l) q = total l p + if c then a else 0 := by
    let q := fun k => if k = l.length + 1 then c else p k
    have hq : total l q = total l p :=
      loadCong (fun _ _ => rfl) (fun k h => ite_eq_right (by omega))
    exact ⟨q, by rw [totalCons, hq]; simp [q]⟩
  induction h with
  | slnil => exact ⟨fun _ => false, totalNil _⟩
  | @cons s l a _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := step a l p false
    exact ⟨q, by simpa [hp] using hq⟩
  | @cons_cons s l a _ ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := step a l p true
    exact ⟨q, by simpa [hp, Nat.add_comm] using hq⟩

private def side (p : ℕ → Bool) (r : ℕ) : ℕ → Bool :=
  if r = 0 then p else fun k => !p k

private def assignment (p : ℕ → Bool) (j : ℕ) : ℕ :=
  if side p (j % 2) (j / 2) then 2 * (j / 2) + 2 else 2 * (j / 2) + 1

private theorem assignmentMem (p : ℕ → Bool) (j : ℕ) : assignment p j ∈ machines j := by
  unfold assignment
  split <;> simp [machines]

private theorem assignmentInj (p : ℕ → Bool) : Function.Injective (assignment p) := by
  intro i j h
  have hi := assignmentMem p i
  have hj := assignmentMem p j
  simp only [machines, List.mem_cons, List.not_mem_nil, or_false] at hi hj
  have e : i / 2 = j / 2 := by omega
  unfold assignment side at h
  rw [e] at h
  by_cases u : i % 2 = 0 <;> by_cases v : j % 2 = 0 <;> cases hp : p (j / 2) <;>
    simp only [u, v, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h <;>
    omega

private def elapsed (b : ℕ) (l : List ℕ) (p : ℕ → Bool) (k : ℕ) : ℚ :=
  ↑(k * b + 2 * load (weight l) p k)

private theorem elapsedMono (b : ℕ) (l : List ℕ) (p : ℕ → Bool) :
    Monotone (elapsed b l p) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold elapsed
  apply Nat.cast_le.mpr
  rw [Nat.succ_mul k b, load]
  omega

private theorem nextTime (b : ℕ) (l : List ℕ) (p : ℕ → Bool) (j : ℕ)
    (hj : j < 2 * l.length + 2) :
    elapsed b l (side p (j % 2)) (j / 2) + duration b l (assignment p j) =
      elapsed b l (side p (j % 2)) (j / 2 + 1) := by
  have hk : j / 2 ≤ l.length := by omega
  unfold assignment elapsed
  rw [load, Nat.succ_mul (j / 2) b]
  split
  · rw [slowTime b l _ hk]
    push_cast
    linarith
  · rw [fastTime b l _ hk]
    push_cast
    linarith

private theorem schedule (b : ℕ) (l : List ℕ) (h : PartitionFeasible l) :
    ∃ a s, Plan b l a s := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨p, hp⟩ := chooseLoad hu
  have ht := (selected l p).2
  refine ⟨assignment p, fun j => elapsed b l (side p (j % 2)) (j / 2),
    fun j _ => assignmentMem p j, fun _ _ => Nat.cast_nonneg _,
    fun _ _ _ _ ne e => (ne (assignmentInj p e)).elim, ?_, ?_⟩
  · intro j hj
    dsimp only
    rw [nextTime b l p j (by omega), show (j + 2) % 2 = j % 2 by omega,
      show (j + 2) / 2 = j / 2 + 1 by omega]
  · intro j hj
    rw [nextTime b l p j hj]
    apply (elapsedMono b l _ (show j / 2 + 1 ≤ l.length + 1 by omega)).trans
    apply Nat.cast_le.mpr
    change (l.length + 1) * b + 2 * total l (side p (j % 2)) ≤ limit b l
    rw [Nat.succ_mul, limit]
    unfold side
    split <;> omega

private theorem durationMin {b : ℕ} {l : List ℕ} {a : ℕ → ℕ} {s : ℕ → ℚ}
    (h : Plan b l a s) (j : ℕ) (hj : j < 2 * l.length + 2) :
    (b : ℚ) ≤ duration b l (a j) := by
  have hm := h.1 j hj
  have hk : j / 2 ≤ l.length := by omega
  simp only [machines, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e
  · rw [e, fastTime b l _ hk]
  · rw [e, slowTime b l _ hk]
    exact le_add_of_nonneg_right (mul_nonneg (by decide) (Nat.cast_nonneg _))

private theorem window {b : ℕ} {l : List ℕ} {a : ℕ → ℕ} {s : ℕ → ℚ}
    (h : Plan b l a s) (r : ℕ) (hr : r < 2) (k : ℕ) (hk : k ≤ l.length) :
    (k : ℚ) * b ≤ s (2 * k + r) ∧
      s (2 * k + r) + duration b l (a (2 * k + r)) ≤ (k : ℚ) * b + b + l.sum := by
  constructor
  · induction k with
    | zero => simpa using h.2.1 r (by omega)
    | succ k ih =>
      have step := h.2.2.2.1 (2 * k + r) (by omega)
      have hd := durationMin h (2 * k + r) (by omega)
      rw [show 2 * (k + 1) + r = 2 * k + r + 2 by omega, Nat.cast_succ]
      linarith [ih (by omega)]
  · induction hk using Nat.decreasingInduction with
    | self =>
      simpa only [limit, Nat.cast_add, Nat.cast_mul] using h.2.2.2.2 (2 * l.length + r) (by omega)
    | of_succ k hk ih =>
      have step := h.2.2.2.1 (2 * k + r) (by omega)
      have hd := durationMin h (2 * (k + 1) + r) (by omega)
      rw [show 2 * k + r + 2 = 2 * (k + 1) + r by omega] at step
      rw [Nat.cast_succ] at ih
      linarith

private theorem recoverAssignment {b : ℕ} {l : List ℕ} {a : ℕ → ℕ} {s : ℕ → ℚ}
    (h : Plan b l a s) (hb : l.sum < b) :
    ∃ p, ∀ j, j < 2 * l.length + 2 → a j = assignment p j := by
  have hs : (l.sum : ℚ) < b := Nat.cast_lt.mpr hb
  refine ⟨fun k => decide (a (2 * k) = 2 * k + 2), fun j hj => ?_⟩
  let k := j / 2
  have hk : k ≤ l.length := by unfold k; omega
  have ne : a (2 * k) ≠ a (2 * k + 1) := by
    intro e
    obtain ⟨u, v⟩ := window h 0 (by decide) k hk
    obtain ⟨x, y⟩ := window h 1 (by decide) k hk
    simp only [Nat.add_zero] at u v
    have m := durationMin h (2 * k) (by omega)
    have n := durationMin h (2 * k + 1) (by omega)
    rcases h.2.2.1 (2 * k) (2 * k + 1) (by omega) (by omega) (by omega) e with g | g <;>
      linarith
  have u := h.1 (2 * k) (by omega)
  have v := h.1 (2 * k + 1) (by omega)
  simp only [machines, List.mem_cons, List.not_mem_nil, or_false,
    show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega] at u v
  unfold assignment side
  change a j = if (if j % 2 = 0 then (fun i => decide (a (2 * i) = 2 * i + 2))
    else fun i => !decide (a (2 * i) = 2 * i + 2)) k then 2 * k + 2 else 2 * k + 1
  by_cases hr : j % 2 = 0
  · rw [ite_eq_left hr, show a j = a (2 * k) by congr 1; unfold k; omega]
    simp only [decide_eq_true_eq]
    split <;> omega
  · rw [ite_eq_right hr, show a j = a (2 * k + 1) by congr 1; unfold k; omega]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    split <;> omega

private theorem loadBound {b : ℕ} {l : List ℕ} {a : ℕ → ℕ} {s : ℕ → ℚ}
    (h : Plan b l a s) {p : ℕ → Bool}
    (ha : ∀ j, j < 2 * l.length + 2 → a j = assignment p j)
    (r : ℕ) (hr : r < 2) : 2 * total l (side p r) ≤ l.sum := by
  have step (k : ℕ) (hk : k ≤ l.length) :
      elapsed b l (side p r) k + duration b l (a (2 * k + r)) =
        elapsed b l (side p r) (k + 1) := by
    rw [ha _ (by omega)]
    have e := nextTime b l p (2 * k + r) (by omega)
    rw [show (2 * k + r) % 2 = r by omega, show (2 * k + r) / 2 = k by omega] at e
    exact e
  have lower (k : ℕ) (hk : k ≤ l.length) : elapsed b l (side p r) k ≤ s (2 * k + r) := by
    induction k with
    | zero => simpa [elapsed, load] using h.2.1 r (by omega)
    | succ k ih =>
      rw [← step k (by omega), show 2 * (k + 1) + r = 2 * k + r + 2 by omega]
      exact (add_le_add_left (ih (by omega)) _).trans (h.2.2.2.1 _ (by omega))
  have hf : elapsed b l (side p r) (l.length + 1) ≤ limit b l := by
    rw [← step l.length le_rfl]
    exact (add_le_add_left (lower _ le_rfl) _).trans (h.2.2.2.2 _ (by omega))
  have e : (l.length + 1) * b + 2 * total l (side p r) ≤ limit b l := Nat.cast_le.mp hf
  rw [Nat.succ_mul l.length b, limit] at e
  omega

private theorem gadgetIff (l : List ℕ) :
    PartitionFeasible l ↔ WellFormed (gadget (l.sum + 1) l) ∧
      MultipurposeUniformMachinesUnitChainsMakespanFeasible (gadget (l.sum + 1) l) := by
  rw [planIff]
  constructor
  · exact fun h => ⟨formed _ _ (by omega), schedule _ _ h⟩
  · rintro ⟨_, a, s, h⟩
    obtain ⟨p, ha⟩ := recoverAssignment h (by omega)
    obtain ⟨⟨u, hu, e⟩, ht⟩ := selected l p
    have x : 2 * total l p ≤ l.sum := loadBound h ha 0 (by decide)
    have y : 2 * total l (fun k => !p k) ≤ l.sum := loadBound h ha 1 (by decide)
    exact ⟨u, hu, by omega⟩

private theorem sumDouble (l : List ℕ) : (l.map (· * 2)).sum = l.sum * 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem partitionDouble (l : List ℕ) :
    PartitionFeasible (l.map (· * 2)) ↔ PartitionFeasible l := by
  constructor
  · rintro ⟨s, hs, he⟩
    obtain ⟨s', hs', rfl⟩ := List.sublist_map_iff.mp hs
    refine ⟨s', hs', ?_⟩
    rw [sumDouble, sumDouble] at he
    omega
  · rintro ⟨s, hs, he⟩
    refine ⟨s.map (· * 2), hs.map _, ?_⟩
    rw [sumDouble, sumDouble]
    omega

private theorem afterSS (as : List ℕ) (t : ℕ) :
    afterFrame (Cslib.Complexity.Karp.encodeSS as t) = bitEncode as := by
  rw [Cslib.Complexity.Karp.encodeSS, afterFrame_delimit]
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, ih, encCons]
    rfl

private def invalid : Inst := (((0, [], 0), []), [])

private theorem partitionRed :
    Cslib.Complexity.PolyManyOneRed partitionDec
      multipurposeUniformMachinesUnitChainsMakespanDec := by
  obtain ⟨F, hF, hFe⟩ := gadgetPoly.subst (totalMap.add (constMap 1))
  refine ⟨fun x => if (bitDecode (α := List ℕ) x).isSome then
      F (delimit (bitEncode (0 : ℕ)) ++ afterFrame (reduceToSubsetSum x))
    else bitEncode invalid, ?_, fun x => ?_⟩
  · exact polyIte (polyDecodable_list polyDecodable_nat _ polySelf)
      ((polyAppend (polyConst _)
        (MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAfterFrame)).comp hF)
      (polyConst _)
  · cases h : bitDecode (α := List ℕ) x with
    | none =>
      have hn : ¬ WellFormed invalid := fun h => Nat.lt_irrefl 0 h.1.1
      simp [partitionDec, multipurposeUniformMachinesUnitChainsMakespanDec, h, hn]
    | some l =>
      have hr : afterFrame (reduceToSubsetSum x) = bitEncode (l.map (· * 2)) := by
        simp only [reduceToSubsetSum, h, afterSS]
      simp only [h, Option.isSome_some, ↓reduceIte, hr, hFe, partitionDec,
        multipurposeUniformMachinesUnitChainsMakespanDec, bitDecode_bitEncode]
      exact decide_eq_decide.mpr ((partitionDouble l).symm.trans (gadgetIff _))

end Helpers

/-- **SAT reduces to `QMPM|chains;p_i=1|C_max`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (Kubiak 1988);
Hoogeveen, van de Velde and Veltman (1994), Theorem 2.7, via the case of two machines of speed
`1`. -/
public theorem satDec_polyManyOneRed_multipurposeUniformMachinesUnitChainsMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeUniformMachinesUnitChainsMakespanDec
    :=
  Cslib.Complexity.PolyManyOneRed.trans
    (Partition.partition_npComplete.2 _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    partitionRed

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
