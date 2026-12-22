/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP

The witness is the list of duties itself. We evaluate the predicates in the definition on
possibly noncanonical encodings, guarding the verifier by both decoding tests. Binary sums
use the SUBSET-SUM ripple adder. To collect lists of variable-size results (in particular,
the costs of successive trips), reserve space using the polynomial bound on a single output
and consume it as frames are written. Thus even a step copying costs from a large matrix has
bounded growth, as required by `IsPolyTime.iterate`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.Karp.SSVerify
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyLengthLe polySize)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le)

private abbrev Word := List Bool

/-! ### A ripple adder followed by a summation loop -/

private def adder (a b : Word) (c : Bool) (out : Word) : Word :=
  delimit a ++ (delimit b ++ (delimit [c] ++ out))

private def tick (s : Word) : Word :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := (firstFrame (afterFrame (afterFrame s))).headD false
  let out := afterFrame (afterFrame (afterFrame s))
  if a.isEmpty && b.isEmpty then s
  else adder a.tail b.tail (carry (a.headD false) (b.headD false) c)
    (out ++ [a.headD false ^^ b.headD false ^^ c])

private def finish (s : Word) : Word :=
  afterFrame (afterFrame (afterFrame s)) ++
    if (firstFrame (afterFrame (afterFrame s))).headD false then [true] else []

private theorem tick_run (k : ℕ) (a b : Word) (c : Bool) (out : Word)
    (h : a.length + b.length ≤ k) :
    finish (tick^[k] (adder a b c out)) = out ++ addB c a b := by
  induction k generalizing a b c out with
  | zero =>
    have ha : a = [] := List.length_eq_zero_iff.mp (by omega)
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [ha, hb, adder, finish, addB, incB]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases b with
    | nil =>
      cases a with
      | nil =>
        rw [show tick (adder [] [] c out) = adder [] [] c out by simp [tick, adder]]
        exact ih _ _ _ _ (by simp)
      | cons v a =>
        have e : tick (adder (v :: a) [] c out) =
            adder a [] (v && c) (out ++ [v ^^ c]) := by
          cases v <;> cases c <;> simp [tick, adder, carry]
        rw [e, ih _ _ _ _ (by simp at h ⊢; omega)]
        simp [addB, incB]
    | cons v b =>
      have e : tick (adder a (v :: b) c out) = adder a.tail b (carry (a.headD false) v c)
          (out ++ [a.headD false ^^ v ^^ c]) := by simp [tick, adder]
      rw [e, ih _ _ _ _ (by simp at h ⊢; omega)]
      simp [addB]

private theorem polyAddBits {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => addB false (a s) (b s) := by
  have hA := polyAfterFrame
  have hB := hA.comp polyFirstFrame
  have hC := polyHead ((hA.comp hA).comp polyFirstFrame)
  have hO := (hA.comp hA).comp hA
  have hbit {p : Word → Bool} (hp : IsPolyTime p) : IsPolyTime (fun s => [p s]) := by
    convert polyIte hp (polyConst [true]) (polyConst [false]) using 2 with s
    cases p s <;> rfl
  have hu := polyHead polyFirstFrame
  have hv := polyHead hB
  have hc := combine Bool.or (combine Bool.and hu hv) (combine Bool.and hC (combine Bool.xor hu hv))
  have ht : IsPolyTime tick := polyIte
    (combine Bool.and (polyFirstFrame.comp polyIsEmpty) (hB.comp polyIsEmpty))
    Cslib.Complexity.isPolyTime_id
    (polyPack (polyFirstFrame.comp polyTail) (polyPack (hB.comp polyTail)
      (polyPack (hbit hc) (polyAppend hO (hbit (combine Bool.xor (combine Bool.xor hu hv) hC))))))
  have hi := ht.iterate 18 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_afterFrame_le (afterFrame (afterFrame s))
    simp only [tick, adder]
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail, List.length_cons,
      List.length_nil]
    omega
  have hf : IsPolyTime finish := polyAppend hO (polyIte hC (polyConst [true]) (polyConst []))
  have hs : IsPolyTime fun s => adder (a s) (b s) false [] :=
    polyPack ha (polyPack hb (polyConst _))
  convert (hs.comp hi).comp hf using 2 with s
  simp only [Function.comp_apply]
  rw [tick_run, List.nil_append]
  rw [length_bitEncode_bits]
  simp only [adder, List.length_append, length_delimit]
  omega

private def plus (a b : Word) :=
  addB false (Cslib.Complexity.FramedCNF.normalizeNat a) (Cslib.Complexity.FramedCNF.normalizeNat b)

private theorem plus_eq (a b : Word) : plus a b = encodeNat (decodeNat a + decodeNat b) := by
  simp [plus, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, addB_encodeNat]

private theorem polyPlus {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => plus (a s) (b s) :=
  let hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  polyAddBits (ha.comp hn) (hb.comp hn)

private def sumStep (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else
    delimit (afterFrame (firstFrame s)) ++ plus (firstFrame (firstFrame s)) (afterFrame s)

private theorem polySumStep : IsPolyTime sumStep :=
  polyIte (polyFirstFrame.comp polyIsEmpty) Cslib.Complexity.isPolyTime_id
    (polyPack (polyFirstFrame.comp polyAfterFrame)
      (polyPlus (polyFirstFrame.comp polyFirstFrame) polyAfterFrame))

private theorem length_sumStep (s : Word) : (sumStep s).length ≤ s.length + 4 := by
  open Cslib.Complexity.FramedCNF in
    have hp : (plus (firstFrame (firstFrame s)) (afterFrame s)).length ≤
        (firstFrame (firstFrame s)).length + (afterFrame s).length + 3 := by
      unfold plus
      exact (length_addB _ _ _).trans (by
        have := length_normalizeNat_le (firstFrame (firstFrame s))
        have := length_normalizeNat_le (afterFrame s)
        omega)
    have := length_frames s
    have := length_frames (firstFrame s)
    unfold sumStep
    split
    · omega
    simp only [List.length_append, length_delimit]
    omega

private theorem sum_run {l : List ℕ} {xs : Word} (hd : bitDecode xs = some l)
    (k : ℕ) (h : l.length ≤ k) (acc : Word) :
    decodeNat (afterFrame (sumStep^[k] (delimit xs ++ acc))) = l.sum + decodeNat acc := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode hd
  clear hd
  induction hbs generalizing k acc with
  | nil =>
    rw [List.map_nil, List.flatten_nil,
      Function.iterate_fixed (show sumStep (delimit [] ++ acc) = delimit [] ++ acc by
        simp [sumStep])]
    simp
  | @cons b n bs ns hb _ ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      let r := (bs.map delimit).flatten
      have he : sumStep (delimit (delimit b ++ r) ++ acc) = delimit r ++ plus b acc := by
        have hn : delimit b ++ r ≠ [] := by
          intro e
          have := congrArg List.length e
          simp [length_delimit] at this
        simp only [sumStep, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_eq_false_iff.mpr hn, Bool.false_eq_true, ite_false]
      rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, he,
        ih k (by simpa using h), plus_eq, decode_encodeNat, show decodeNat b = n from
          Option.some.inj hb, List.sum_cons]
      omega

/-! ### Collection with a space reserve -/

private def debit (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDropLength {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => (g s).drop (f s).length := by
  have hd : IsPolyTime debit := polyIte (polyFirstFrame.comp polyIsEmpty)
    Cslib.Complexity.isPolyTime_id (polyPack (polyFirstFrame.comp polyTail)
      (polyAfterFrame.comp polyTail))
  have hi := hd.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    unfold debit
    split
    · omega
    simp only [List.length_append, length_delimit, List.length_tail]
    omega
  have run (x y : Word) (k : ℕ) (h : x.length ≤ k) :
      afterFrame (debit^[k] (delimit x ++ y)) = y.drop x.length := by
    induction x generalizing y k with
    | nil =>
      rw [Function.iterate_fixed (show debit (delimit [] ++ y) = delimit [] ++ y by simp [debit])]
      simp
    | cons b x ih =>
      cases k with
      | zero => simp at h
      | succ k =>
        rw [Function.iterate_succ_apply, show debit (delimit (b :: x) ++ y) =
          delimit x ++ y.tail by simp [debit], ih _ k (by simpa using h), List.drop_tail]
        rfl
  convert ((polyPack hf hg).comp hi).comp polyAfterFrame using 2 with s
  exact (run _ _ _ (by rw [length_bitEncode_bits, List.length_append, length_delimit]; omega)).symm

-- Each output block is charged to the reserve. Stalling if it runs out gives a growth
-- bound even on strings that could not arise from the initial state.
private def store (c xs pad out : Word) : Word :=
  delimit c ++ (delimit xs ++ (delimit pad ++ out))

private def emit (f : Word → Word) (s : Word) : Word :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let pad := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  let v := f (delimit c ++ xs)
  if xs.isEmpty then s else if v.length ≤ pad.length then
    store c (afterFrame xs) (pad.drop v.length) (out ++ v)
  else s

private theorem polyEmit {f : Word → Word} (hf : IsPolyTime f) : IsPolyTime (emit f) := by
  have hx := polyAfterFrame.comp polyFirstFrame
  have hp := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have ho := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hv := (polyPack polyFirstFrame hx).comp hf
  have h := polyIte (hx.comp polyIsEmpty) Cslib.Complexity.isPolyTime_id
    (polyIte ((polyPair hp hv).comp polyLengthLe)
      (polyPack polyFirstFrame (polyPack (hx.comp polyAfterFrame)
        (polyPack (polyDropLength hv hp) (polyAppend ho hv)))) Cslib.Complexity.isPolyTime_id)
  convert h using 2 with x
  simp only [Function.comp_apply, decide_eq_true_eq, id_eq, emit, store]

private theorem length_emit (f : Word → Word) (s : Word) : (emit f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  have := length_afterFrame_le (firstFrame (afterFrame s))
  simp only [emit, store]
  split
  · omega
  split
  · simp only [List.length_append, List.length_drop, length_delimit]
    omega
  · omega

private theorem emit_step (f : Word → Word) (c p r pad out : Word)
    (h : (f (delimit c ++ (delimit p ++ r))).length ≤ pad.length) :
    emit f (store c (delimit p ++ r) pad out) =
      store c r (pad.drop (f (delimit c ++ (delimit p ++ r))).length)
        (out ++ f (delimit c ++ (delimit p ++ r))) := by
  have hn : delimit p ++ r ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [length_delimit] at this
  simp only [emit, store, firstFrame_delimit, afterFrame_delimit, List.isEmpty_eq_false_iff.mpr hn,
    Bool.false_eq_true, ite_false, h, ite_true]

/-! ### Polynomial operations on decoded values -/

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

-- Correctness is on all successful decodes, not just canonical inputs.
private def Calc (f : A → B) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ {x a}, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Test (P : A → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ {x a}, bitDecode x = some a → (g x = true ↔ P a)

private theorem decodeAppend {x y : Word} {a b : List A}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (x ++ y) = some (a ++ b) := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode hx
  clear hx
  induction hbs with
  | nil => exact hy
  | cons hb _ ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, hb, ih]
    rfl

private theorem decodePair {x y : Word} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  unfold bitDecode BitstringEncoding.instProd
  simp [hx, hy]

private theorem decodeCons {x : Word} {a : A} {l : List A} (hx : bitDecode x = some (a :: l)) :
    ∃ p r, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some l := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode hx
  cases hbs with
  | @cons p _ ps _ hp _ =>
    refine ⟨p, (ps.map delimit).flatten, rfl, hp, ?_⟩
    rw [List.map_cons, List.flatten_cons, decode_list_delimit, hp] at hx
    simpa using hx

private theorem nilDecoded {x : Word} (hx : bitDecode x = some ([] : List A)) : x = [] := by
  obtain ⟨bs, rfl, hbs⟩ := frames_of_decode hx
  cases hbs
  rfl

-- A frame can inspect the whole remaining suffix, so the same loop supports adjacent pairs
-- and enumeration of the indices in descending order, as well as ordinary maps and filters.
private theorem collect (F : A × B × List B → List C) (G : A → List B → List C)
    (hf : Calc F) (hn : ∀ a, G a [] = [])
    (hs : ∀ a b l, G a (b :: l) = F (a, b, l) ++ G a l) :
    Calc (fun q : A × List B => G q.1 q.2) := by
  obtain ⟨f, hp, hF⟩ := hf
  obtain ⟨p, hbound⟩ := hp.length_bound
  have hi := (polyEmit hp).iterate 9 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_emit f s
    omega
  let init (s : Word) := store (firstFrame s) (afterFrame s)
    (List.replicate ((Polynomial.X * p).eval s.length) false) []
  have hinit : IsPolyTime init := polyPack polyFirstFrame (polyPack polyAfterFrame
    (polyPack (polySize _) (polyConst [])))
  let readOut := afterFrame ∘ afterFrame ∘ afterFrame
  have hread : IsPolyTime readOut := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  refine ⟨_, (hinit.comp hi).comp hread, ?_⟩
  rintro s ⟨a, l⟩ hd
  obtain ⟨c, xs, rfl, hc, hx⟩ := decoded_pair_parts hd
  let N := (delimit c ++ xs).length
  have run (ys : Word) (bs : List B) (hy : bitDecode ys = some bs)
      (hsize : (delimit c ++ ys).length ≤ N) (k : ℕ) (hk : bs.length ≤ k)
      (pad : Word) (hpad : bs.length * p.eval N ≤ pad.length) (out : Word) :
      ∃ z, readOut ((emit f)^[k] (store c ys pad out)) = out ++ z ∧
        bitDecode z = some (G a bs) := by
    induction bs generalizing ys k pad out with
    | nil =>
      rw [nilDecoded hy, Function.iterate_fixed (show emit f (store c [] pad out) =
        store c [] pad out by simp [emit, store]), hn]
      exact ⟨[], by simp [readOut, store], rfl⟩
    | cons b bs ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        obtain ⟨u, r, rfl, hu, hr⟩ := decodeCons hy
        have hv := (hbound _).trans (TM2Composition.eval_mono p hsize)
        simp only [List.length_cons, Nat.succ_mul] at hpad
        rw [Function.iterate_succ_apply, emit_step f _ _ _ _ _ (hv.trans (by omega))]
        obtain ⟨z, hz, hdec⟩ := ih r hr (by simp only [List.length_append] at hsize ⊢; omega)
          k (by simpa using hk) (pad.drop (f (delimit c ++ (delimit u ++ r))).length)
          (by rw [List.length_drop]; omega) (out ++ f (delimit c ++ (delimit u ++ r)))
        rw [hz, List.append_assoc, hs]
        exact ⟨_, rfl, decodeAppend (hF (decodePair hc (decodePair hu hr))) hdec⟩
  have hl := decoded_list_length_le hx
  have he : init (delimit c ++ xs) = store c xs (List.replicate (N * p.eval N) false) [] := by
    simp [init, N]
  simp only [Function.comp_apply, he]
  let pad := List.replicate (N * p.eval N) false
  obtain ⟨z, hz, hdec⟩ := run xs l hx le_rfl ((bitEncode (store c xs pad [])).length + 1)
    (by rw [length_bitEncode_bits]; simp only [store, List.length_append, length_delimit]; omega)
    pad (by
      unfold pad
      rw [List.length_replicate]
      exact Nat.mul_le_mul_right _ (by unfold N; rw [List.length_append]; omega)) []
  rw [hz, List.nil_append]
  exact hdec

private theorem Calc.ident : Calc (fun a : A => a) :=
  ⟨id, Cslib.Complexity.isPolyTime_id, fun h => h⟩

private theorem Calc.const (b : B) : Calc (fun _ : A => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode _⟩

private theorem Calc.comp {f : A → B} {g : B → C} (hf : Calc f) (hg : Calc g) :
    Calc (fun a => g (f a)) := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, hp.comp hq, fun hd => h' (h hd)⟩

private theorem Calc.fst {f : A → B × C} (hf : Calc f) : Calc (fun a => (f a).1) := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, hp.comp polyFirstFrame, fun hd => (decode_pair_fields (h hd)).1⟩

private theorem Calc.snd {f : A → B × C} (hf : Calc f) : Calc (fun a => (f a).2) := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, hp.comp polyAfterFrame, fun hd => (decode_pair_fields (h hd)).2⟩

private theorem Calc.pair {f : A → B} {g : A → C} (hf : Calc f) (hg : Calc g) :
    Calc (fun a => (f a, g a)) := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, h'⟩ := hg
  exact ⟨_, polyPack hp hq, fun hd => decodePair (h hd) (h' hd)⟩

private theorem Calc.single {f : A → B} (hf : Calc f) : Calc (fun a => [f a]) := by
  obtain ⟨u, hp, h⟩ := hf
  refine ⟨_, polyPack hp (polyConst []), fun hd => ?_⟩
  rw [decode_list_delimit, h hd]
  rfl

private theorem Test.and {P Q : A → Prop} (hp : Test P) (hq : Test Q) :
    Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, h'⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun hd => by rw [Bool.and_eq_true, h hd, h' hd]⟩

private theorem Test.congr {P Q : A → Prop} (hp : Test P) (h : ∀ a, P a ↔ Q a) : Test Q :=
  (funext fun a => propext (h a) : P = Q) ▸ hp

private theorem Test.branch {P : A → Prop} [DecidablePred P] (hp : Test P)
    {f g : A → B} (hf : Calc f) (hg : Calc g) : Calc (fun a => if P a then f a else g a) := by
  obtain ⟨_, ht, h⟩ := hp
  obtain ⟨_, hu, h'⟩ := hf
  obtain ⟨_, hv, h''⟩ := hg
  refine ⟨_, polyIte ht hu hv, fun hd => ?_⟩
  simp only [h hd]
  split
  · exact h' hd
  · exact h'' hd

private theorem Calc.lt {f g : A → ℕ} (hf : Calc f) (hg : Calc g) :
    Test (fun a => f a < g a) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, h'⟩ := hg
  refine ⟨_, polyNatLt hu hv, fun hd => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h hd), Option.some.inj (h' hd)]

private theorem Calc.le {f g : A → ℕ} (hf : Calc f) (hg : Calc g) :
    Test (fun a => f a ≤ g a) := by
  obtain ⟨_, hu, h⟩ := hg.lt hf
  refine ⟨_, polyNotB hu, fun hd => ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true, h hd, not_lt]

private theorem Calc.eq {f g : A → ℕ} (hf : Calc f) (hg : Calc g) :
    Test (fun a => f a = g a) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  refine ⟨_, polyNatEq hu hv, fun hd => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h hd), Option.some.inj (h' hd)]

private theorem Calc.add {f g : A → ℕ} (hf : Calc f) (hg : Calc g) :
    Calc (fun a => f a + g a) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  refine ⟨_, polyPlus hu hv, fun hd => ?_⟩
  rw [plus_eq, Option.some.inj (h hd), Option.some.inj (h' hd)]
  exact bitDecode_bitEncode _

private theorem Calc.sum {f : A → List ℕ} (hf : Calc f) : Calc (fun a => (f a).sum) := by
  obtain ⟨u, hu, h⟩ := hf
  have hi := polySumStep.iterate 12 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_sumStep s
    omega
  refine ⟨_, ((polyPack hu (polyConst [])).comp hi).comp polyAfterFrame, ?_⟩
  intro x a hd
  apply congrArg some
  simp only [Function.comp_apply]
  rw [sum_run (h hd), show decodeNat [] = 0 from rfl, Nat.add_zero]
  have := decoded_list_length_le (h hd)
  rw [length_bitEncode_bits, List.length_append, length_delimit]
  omega

private theorem Calc.getD {f : A → List B} {g : A → ℕ} (hf : Calc f) (hg : Calc g) (d : B) :
    Calc (fun a => (f a).getD (g a) d) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, h'⟩ := hg
  refine ⟨_, polyIte (polyFrameLt hv hu) (polyFrameAt hv hu) (polyConst (bitEncode d)), ?_⟩
  intro x a hd
  dsimp only
  rw [frameLt_decode (h hd), ← show decodeNat (v x) = g a from Option.some.inj (h' hd)]
  by_cases hl : decodeNat (v x) < (f a).length
  · simp only [hl, decide_true, ite_true, List.getD_eq_getElem _ _ hl]
    exact frameAt_decode (h hd) hl
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false,
      List.getD_eq_default _ _ (le_of_not_gt hl), bitDecode_bitEncode]

private theorem Calc.all {f : A → List B} (hf : Calc f) {P : A → B → Prop}
    (hp : Test (fun q : A × B => P q.1 q.2)) : Test (fun a => ∀ b ∈ f a, P a b) := by
  classical
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, h'⟩ := hp
  let check (c t : Word) := v (delimit c ++ t)
  have hc : IsPolyTime fun s => check (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hv
  refine ⟨_, polyAllF hc Cslib.Complexity.isPolyTime_id hu, ?_⟩
  intro x a hd
  have he (t : Word) (b : B) (ht : bitDecode t = some b) :
      check x t = decide (P a b) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact h' (decodePair hd ht)
  rw [id_eq, allF_decode (h hd) he]
  simp

private theorem Calc.flatMap {f : A → List B} (hf : Calc f) {g : A → B → List C}
    (hg : Calc (fun q : A × B => g q.1 q.2)) : Calc (fun a => (f a).flatMap (g a)) := by
  have t := Calc.ident (A := A × B × List B)
  exact (Calc.ident.pair hf).comp (collect (fun q => g q.1 q.2.1)
    (fun a bs => bs.flatMap (g a)) ((t.fst.pair t.snd.fst).comp hg) (fun _ => rfl)
    (fun _ _ _ => List.flatMap_cons))

private theorem Calc.map {f : A → List B} (hf : Calc f) {g : A → B → C}
    (hg : Calc (fun q : A × B => g q.1 q.2)) : Calc (fun a => (f a).map (g a)) := by
  have h := hf.flatMap (g := fun a b => [g a b]) hg.single
  simpa only [List.map_eq_flatMap] using h

private theorem Calc.length {f : A → List B} (hf : Calc f) : Calc (fun a => (f a).length) := by
  have h := (hf.map (g := fun _ _ => (1 : ℕ)) (Calc.const 1)).sum
  simpa [List.map_const', List.sum_replicate] using h

private theorem Calc.tail {f : A → List B} (hf : Calc f) : Calc (fun a => (f a).tail) := by
  obtain ⟨_, hp, h⟩ := hf
  refine ⟨_, hp.comp polyAfterFrame, ?_⟩
  intro x a hd
  have hx := h hd
  dsimp only [Function.comp_apply]
  cases e : f a with
  | nil => rw [nilDecoded (hx.trans (congrArg some e)), afterFrame_nil]; rfl
  | cons b l =>
    obtain ⟨p, r, he, -, hr⟩ := decodeCons (hx.trans (congrArg some e))
    rw [he, afterFrame_delimit]
    exact hr

private theorem Calc.filter {f : A → List B} (hf : Calc f) {P : A → B → Prop}
    [∀ a b, Decidable (P a b)] (hp : Test (fun q : A × B => P q.1 q.2)) :
    Calc (fun a => (f a).filter fun b => decide (P a b)) := by
  have t := Calc.ident (A := A × B × List B)
  have h := hp.branch (Calc.ident (A := A × B)).snd.single (Calc.const [])
  refine (Calc.ident.pair hf).comp (collect (fun q => if P q.1 q.2.1 then [q.2.1] else [])
    (fun a bs => bs.filter fun b => decide (P a b)) ((t.fst.pair t.snd.fst).comp h)
    (fun _ => rfl) ?_)
  intro a b l
  by_cases hb : P a b <;> simp [hb]

private theorem Calc.indices {f : A → List B} (hf : Calc f) :
    Calc (fun a => (List.range (f a).length).reverse) := by
  have t := Calc.ident (A := A × B × List B)
  exact (Calc.ident.pair hf).comp (collect (fun q => [q.2.2.length])
    (fun _ bs => (List.range bs.length).reverse) t.snd.snd.length.single (fun _ => rfl)
    (fun _ _ _ => by simp [List.range_succ]))

private theorem Calc.neighbors {f : A → List ℕ} (hf : Calc f) :
    Calc (fun a => (f a).zip (f a).tail) := by
  have t := Calc.ident (A := A × ℕ × List ℕ)
  have h := (t.snd.snd.length.eq (Calc.const 0)).branch (Calc.const [])
    (t.snd.fst.pair (t.snd.snd.getD (Calc.const 0) 0)).single
  refine (Calc.ident.pair hf).comp (collect _ (fun _ bs => bs.zip bs.tail) h (fun _ => rfl) ?_)
  intro a b l
  cases l <;> simp [List.getD_eq_getElem?_getD]

private theorem Calc.forIndices {f : A → List B} (hf : Calc f) {P : A → ℕ → Prop}
    (hp : Test (fun q : A × ℕ => P q.1 q.2)) : Test (fun a => ∀ d < (f a).length, P a d) :=
  (hf.indices.all (P := P) hp).congr fun _ => by simp

private theorem Calc.count {f : A → List ℕ} (hf : Calc f) {g : A → ℕ} (hg : Calc g) :
    Calc (fun a => (f a).count (g a)) := by
  have t := Calc.ident (A := A × ℕ)
  have h := (hf.filter (P := fun a b => b = g a) (t.snd.eq (t.fst.comp hg))).length
  simpa only [List.count_eq_length_filter, beq_eq_decide] using h

-- Test multiplicities on both supports; elsewhere both counts vanish.
private theorem Calc.perm {f g : A → List ℕ} (hf : Calc f) (hg : Calc g) :
    Test (fun a => (f a).Perm (g a)) := by
  have t := Calc.ident (A := A × ℕ)
  let P (a : A) (b : ℕ) := (f a).count b = (g a).count b
  have h : Test (fun q : A × ℕ => P q.1 q.2) :=
    ((t.fst.comp hf).count t.snd).eq ((t.fst.comp hg).count t.snd)
  refine ((hf.all (P := P) h).and (hg.all (P := P) h)).congr fun a => ?_
  rw [List.perm_iff_count]
  constructor
  · rintro ⟨h₁, h₂⟩ b
    by_cases h₃ : b ∈ f a
    · exact h₁ b h₃
    by_cases h₄ : b ∈ g a
    · exact h₂ b h₄
    rw [List.count_eq_zero_of_not_mem h₃, List.count_eq_zero_of_not_mem h₄]
  · exact fun he => ⟨fun b _ => he b, fun b _ => he b⟩

/-! ### The clauses of the scheduling verifier -/

private abbrev Instance := MultipleDepotVehicleSchedulingInstance
private abbrev Duty := ℕ × List ℕ
private abbrev Input := Instance × List Duty

private theorem wellFormedTest : Test (fun q : Input => WellFormed q.1) := by
  have i := (Calc.ident (A := Input)).fst
  have hd := i.snd.snd.snd.fst
  have hn := i.fst.length
  have m := Calc.ident (A := Input × List ℕ)
  have p := (Calc.ident (A := Input × ℕ × ℕ)).snd
  have d := Calc.ident (A := Input × ℕ × List ℕ × List ℕ)
  have hr : Test (fun q : Input × List ℕ => q.2.length = numTrips q.1.1) :=
    m.snd.length.eq (m.fst.comp hn)
  unfold WellFormed
  refine ((Calc.const 2).le hd.length).and ((i.fst.all ?_).and ((i.snd.fst.length.eq hn).and
    ((i.snd.fst.all hr).and ((i.snd.snd.fst.length.eq hn).and
      ((i.snd.snd.fst.all hr).and (hd.all ?_))))))
  · exact p.fst.lt p.snd
  · exact (d.snd.snd.fst.length.eq (d.fst.comp hn)).and (d.snd.snd.snd.length.eq (d.fst.comp hn))

private theorem chain_iff_neighbors {R : ℕ → ℕ → Prop} (l : List ℕ) :
    (∀ p ∈ l.zip l.tail, R p.1 p.2) ↔ l.IsChain R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l => simp [List.isChain_cons_cons, ← ih]

private theorem dutyTest : Test (fun q : Input × Duty => q.2.1 < (depots q.1.1).length ∧
    q.2.2 ≠ [] ∧ q.2.2.IsChain (FeasiblePair q.1.1)) := by
  have t := Calc.ident (A := Input × Duty)
  have h := Calc.ident (A := (Input × Duty) × ℕ × ℕ)
  have i := h.fst.fst.fst
  have a := h.snd.fst
  have b := h.snd.snd
  have travel := (i.snd.fst.getD a []).getD b 0
  have pair : Test (fun q : (Input × Duty) × ℕ × ℕ => FeasiblePair q.1.1.1 q.2.1 q.2.2) :=
    ((i.fst.getD a (0, 0)).snd.add travel).le (i.fst.getD b (0, 0)).fst
  refine (t.snd.fst.lt t.fst.fst.snd.snd.snd.fst.length).and (Test.and ?_ ?_)
  · exact ((Calc.const 0).lt t.snd.snd.length).congr fun _ => List.length_pos_iff
  · exact (t.snd.snd.neighbors.all (P := fun q p => FeasiblePair q.1.1 p.1 p.2) pair).congr
      fun _ => chain_iff_neighbors _

private theorem costCalc : Calc (fun q : Input × Duty => scheduleCost q.1.1 q.2.1 q.2.2) := by
  have t := Calc.ident (A := Input × Duty)
  have d := t.fst.fst.snd.snd.snd.fst.getD t.snd.fst (0, [], [])
  have l := t.snd.snd
  have first := l.getD (Calc.const 0) 0
  have last := l.getD l.tail.length 0
  have h := Calc.ident (A := (Input × Duty) × ℕ × ℕ)
  have edge := (h.fst.fst.fst.snd.snd.fst.getD h.snd.fst []).getD h.snd.snd 0
  have costs := l.neighbors.map
    (g := fun q p => (q.1.1.2.2.1.getD p.1 []).getD p.2 0) edge
  have he (xs : List ℕ) : xs.getLastD 0 = xs.getD xs.tail.length 0 := by
    rw [List.getD_eq_getElem?_getD, List.length_tail, ← List.getLast?_eq_getElem?]
    cases xs <;> rfl
  simp only [scheduleCost, List.headD_eq_getD, he]
  exact ((d.snd.fst.getD first 0).add costs.sum).add (d.snd.snd.getD last 0)

private theorem capacityTest : Test (fun q : Input × ℕ =>
    (q.1.2.filter fun D => D.1 = q.2).length ≤ ((depots q.1.1).getD q.2 (0, [], [])).1) := by
  have t := Calc.ident (A := Input × ℕ)
  have h := Calc.ident (A := (Input × ℕ) × Duty)
  have used := t.fst.snd.filter (P := fun q D => D.1 = q.2) (h.snd.fst.eq h.fst.snd)
  exact used.length.le (t.fst.fst.snd.snd.snd.fst.getD t.snd (0, [], [])).fst

-- The body of the existential in `MultipleDepotVehicleSchedulingFeasible`.
private def Valid (i : Instance) (ds : List Duty) : Prop :=
  (∀ D ∈ ds, D.1 < (depots i).length ∧ D.2 ≠ [] ∧ D.2.IsChain (FeasiblePair i)) ∧
    (ds.flatMap Prod.snd).Perm (List.range (numTrips i)) ∧
    (∀ d < (depots i).length,
      (ds.filter (fun D => D.1 = d)).length ≤ ((depots i).getD d (0, [], [])).1) ∧
    (ds.map (fun D => scheduleCost i D.1 D.2)).sum ≤ i.2.2.2.2

private theorem schedulingTest : Test (fun q : Input => WellFormed q.1 ∧ Valid q.1 q.2) := by
  have t := Calc.ident (A := Input)
  have trips := t.snd.flatMap (g := fun _ => Prod.snd) (Calc.ident (A := Input × Duty)).snd.snd
  have cost := t.snd.map (g := fun q D => scheduleCost q.1 D.1 D.2) costCalc
  unfold Valid
  refine wellFormedTest.and ((t.snd.all dutyTest).and (Test.and ?_
    ((t.fst.snd.snd.snd.fst.forIndices capacityTest).and (cost.sum.le t.fst.snd.snd.snd.snd))))
  refine (trips.perm t.fst.fst.indices).congr fun q => ?_
  exact ⟨fun h => h.trans (List.reverse_perm _), fun h => h.trans (List.reverse_perm _).symm⟩

private theorem polyInstance : PolyDecodable Instance := by
  have n := polyDecodable_nat
  have l := polyDecodable_list n
  have m := polyDecodable_list l
  have d := polyDecodable_list (polyDecodable_prod n (polyDecodable_prod l l))
  exact polyDecodable_prod (polyDecodable_list (polyDecodable_prod n n))
    (polyDecodable_prod m (polyDecodable_prod m (polyDecodable_prod d n)))

-- The two guards reject malformed words independently of the behaviour of the raw test there.
private theorem verifier : ∃ v : Word × Word → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i ds, bitDecode x = some i ∧ bitDecode w = some ds ∧
      WellFormed i ∧ Valid i ds := by
  obtain ⟨test, hp, ht⟩ := schedulingTest
  let v (q : Word × Word) := (bitDecode (α := Instance) q.1).isSome &&
    (bitDecode (α := List Duty) q.2).isSome && test (delimit q.1 ++ q.2)
  refine ⟨v, ?_, ?_⟩
  · have hw : PolyDecodable (List Duty) :=
      polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have x := polyFirstFrame.comp hu
    have w := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and (polyInstance _ x) (hw _ w))
      ((polyPack x w).comp hp)
    refine polyFromRaw h ?_
    rintro ⟨a, b⟩
    have e : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
    simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, v]
  · intro x w
    cases hx : bitDecode (α := Instance) x with
    | none => simp [v, hx]
    | some i =>
      cases hw : bitDecode (α := List Duty) w with
      | none => simp [v, hw]
      | some ds => simpa [v, hx, hw] using ht (decodePair hx hw)

/-! ### Polynomial bound on the list of duties -/

private noncomputable def bound : Polynomial ℕ :=
  let n := Polynomial.X
  let field := Polynomial.C 2 * n + 1
  n * (Polynomial.C 2 * (field + n * field) + 1)

private theorem dutyBound {x : Word} {i : Instance} (hx : bitDecode x = some i)
    {ds : List Duty} (h : Valid i ds) : (bitEncode ds).length ≤ bound.eval x.length := by
  have hn : numTrips i ≤ x.length := decoded_fst_list_length_le hx
  have hm : (depots i).length ≤ x.length := by
    have h₁ := (decode_pair_fields hx).2
    have h₂ := (decode_pair_fields h₁).2
    have h₃ := (decode_pair_fields h₂).2
    exact (decoded_fst_list_length_le h₃).trans ((length_afterFrame_le _).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _)))
  have htotal : (ds.map (fun D => D.2.length)).sum = numTrips i := by
    simpa only [List.length_flatMap, List.length_range] using h.2.1.length_eq
  have hds : ds.length ≤ x.length := by
    have hl : (ds.map (fun _ => (1 : ℕ))).sum ≤ (ds.map (fun D => D.2.length)).sum :=
      List.sum_le_sum fun D hD => List.length_pos_iff.mpr (h.1 D hD).2.1
    simpa [List.map_const', List.sum_replicate] using hl.trans (htotal.le.trans hn)
  simp only [bound, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  refine le_trans (length_encode_list_le _ ds ?_) (Nat.mul_le_mul_right _ hds)
  intro D hD
  have hd : D.1.size ≤ x.length :=
    Nat.size_le.mpr (((h.1 D hD).1.trans_le hm).trans (Nat.lt_two_pow_self))
  have hl : D.2.length ≤ x.length :=
    (List.le_sum_of_mem (List.mem_map_of_mem (f := fun D : Duty => D.2.length) hD)).trans
      (htotal.le.trans hn)
  have ht := bounded_nat_list_encode_length_le D.2 x.length hl fun b hb =>
    (List.mem_range.mp (h.2.1.mem_iff.mp (List.mem_flatMap.mpr ⟨D, hD, hb⟩))).trans_le hn
  change (delimit (bitEncode D.1) ++ bitEncode D.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

/-- **MULTIPLE-DEPOT VEHICLE SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipleDepotVehicleScheduling_mem_NP :
    multipleDepotVehicleSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hp, hv⟩ := verifier
  refine ⟨bound, v, hp, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipleDepotVehicleSchedulingDec, hx, hv]
  | some i =>
    simp only [multipleDepotVehicleSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ds, hd⟩
      exact ⟨bitEncode ds, dutyBound hx hd,
        (hv x _).mpr ⟨i, ds, hx, bitDecode_bitEncode ds, hw, hd⟩⟩
    · rintro ⟨w, -, h⟩
      obtain ⟨j, ds, hj, -, hw, hd⟩ := (hv x w).mp h
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact ⟨hw, ds, hd⟩

end MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling
