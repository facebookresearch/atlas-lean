/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrictSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.CookLevin
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.ProdSigma

/-!
# Strict serializability belongs to NP

The certificate gives a transaction order and a relation between writes of the two schedules.
Related writes must use the same function symbol and have pairwise matching inputs. It suffices
to relate the last writes and close under the reads on which they depend: comparing every read
would be too strong. The verifier never builds a tree of symbolic values.

`Computes` and `Tests` lift the frame operations to decoded lists, including an indexed flat map
for `flatten` and `serial`. `matches_sound` follows links backwards in the original schedule;
`matches_complete` takes all pairs of writes having equal values. `Pass` checks the transaction
order on the original steps, so even a step on no variables counts. `cert_length` bounds the
order and the links in terms of the raw input length, using the presence of every transaction
to bound the binary transaction count. `verifier` rejects decoding failures on either tape.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrictSerializability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule action standard finalValue serial values Value stepValue)

private abbrev Word := List Bool

/-! ### Polynomial-time operations on decoded data

A program may return any representation that decodes correctly. In particular, projections need
not normalise the binary numerals on the input tape. -/

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def Computes (f : A → B) : Prop :=
  ∃ g : Word → Word, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → bitDecode (g x) = some (f a)

private def Tests (P : A → Prop) : Prop :=
  ∃ g : Word → Bool, IsPolyTime g ∧ ∀ x a, bitDecode x = some a → (g x = true ↔ P a)

private theorem polyWord : IsPolyTime (fun x : Word => x) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => exact congrArg (b :: ·) ih

private theorem decodePair {x y : Word} {a : A} {b : B}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) => match bitDecode (α := A) u, bitDecode (α := B) v with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  simp only [hx, hy]

private theorem decodeCons {x : Word} {a : A} {l : List A} (h : bitDecode x = some (a :: l)) :
    ∃ p r, x = delimit p ++ r ∧ bitDecode p = some a ∧ bitDecode r = some l := by
  cases hu : undelimit x with
  | none =>
    by_cases he : x = []
    · subst x
      change some ([] : List A) = some (a :: l) at h
      cases h
    rw [decode_list_none_of_undelimit_none he hu] at h
    contradiction
  | some pr =>
    obtain ⟨p, r⟩ := pr
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
    refine ⟨p, r, rfl, ?_⟩
    rw [decode_list_delimit] at h
    cases hp : bitDecode (α := A) p <;> cases hr : bitDecode (α := List A) r <;>
      simp_all

private theorem decodeNil {x : Word} (h : bitDecode x = some ([] : List A)) : x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ([] : List A) at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hlen := (List.mapM_eq_some_iff_forall₂.mp hm).length_eq
  obtain rfl : bs = [] := List.length_eq_zero_iff.mp hlen
  exact blocks_decode_sound hb

private theorem decodeAppend {x y : Word} {l m : List A}
    (hx : bitDecode x = some l) (hy : bitDecode y = some m) :
    bitDecode (x ++ y) = some (l ++ m) := by
  induction l generalizing x with
  | nil => simpa [decodeNil hx] using hy
  | cons a l ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := decodeCons hx
    rw [List.append_assoc, decode_list_delimit, hp, ih hr]
    rfl

private theorem Computes.arg : Computes fun a : A => a := ⟨_, polyWord, fun _ _ h => h⟩

private theorem Computes.const (b : B) : Computes fun _ : A => b :=
  ⟨_, polyConst (bitEncode b), fun _ _ _ => bitDecode_bitEncode b⟩

private theorem Computes.pair {f : A → B} {g : A → C} (hf : Computes f) (hg : Computes g) :
    Computes fun a => (f a, g a) := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  exact ⟨_, polyPack hp hq, fun x a e => decodePair (h x a e) (k x a e)⟩

private theorem Computes.fst {f : A → B × C} (hf : Computes f) : Computes fun a => (f a).1 := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, hp.comp polyFirstFrame, fun x a e => (decode_pair_fields (h x a e)).1⟩

private theorem Computes.snd {f : A → B × C} (hf : Computes f) : Computes fun a => (f a).2 := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, hp.comp polyAfterFrame, fun x a e => (decode_pair_fields (h x a e)).2⟩

private theorem Computes.up {f : A → B} (hf : Computes f) : Computes fun a : A × C => f a.1 := by
  obtain ⟨_, hp, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ e => h _ _ (decode_pair_fields e).1⟩

private theorem Computes.single {f : A → B} (hf : Computes f) : Computes fun a => [f a] := by
  obtain ⟨_, hp, h⟩ := hf
  refine ⟨_, polyPack hp (polyConst []), fun x a e => ?_⟩
  rw [decode_list_delimit, h x a e]
  rfl

private theorem Tests.and {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∧ Q a := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.and hf hg, fun x a e => by simp [h x a e, k x a e]⟩

private theorem Tests.or {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a ∨ Q a := by
  obtain ⟨_, hf, h⟩ := hp
  obtain ⟨_, hg, k⟩ := hq
  exact ⟨_, combine Bool.or hf hg, fun x a e => by simp [h x a e, k x a e]⟩

private theorem Tests.not {P : A → Prop} (hp : Tests P) : Tests fun a => ¬ P a := by
  obtain ⟨_, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun x a e => by simp [← h x a e]⟩

private theorem Tests.imp {P Q : A → Prop} (hp : Tests P) (hq : Tests Q) :
    Tests fun a => P a → Q a := by simpa only [imp_iff_not_or] using hp.not.or hq

private theorem Computes.eq {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Tests fun a => f a = g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  refine ⟨_, polyNatEq hp hq, fun x a e => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h x a e), Option.some.inj (k x a e)]

private theorem Computes.lt {f g : A → ℕ} (hf : Computes f) (hg : Computes g) :
    Tests fun a => f a < g a := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hg
  refine ⟨_, polyNatLt hp hq, fun x a e => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h x a e), Option.some.inj (k x a e)]

private theorem Computes.bit {f : A → Bool} (hf : Computes f) : Tests fun a => f a = true := by
  obtain ⟨_, hp, h⟩ := hf
  refine ⟨_, polyHead hp, fun x a e => ?_⟩
  rw [bool_eq_of_decode (h x a e)]
  rfl

private theorem Computes.getD {f : A → List B} {j : A → ℕ} (hf : Computes f) (hj : Computes j)
    (b : B) : Computes fun a => (f a).getD (j a) b := by
  obtain ⟨_, hp, h⟩ := hf
  obtain ⟨_, hq, k⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hq hp) (polyFrameAt hq hp) (polyConst (bitEncode b)),
    fun x a e => ?_⟩
  have hn := Option.some.inj (k x a e)
  dsimp only
  rw [frameLt_decode (h x a e), ← hn]
  split
  · rename_i hl
    rw [List.getD_eq_getElem _ _ (of_decide_eq_true hl)]
    exact frameAt_decode (h x a e) (of_decide_eq_true hl)
  · rename_i hl
    simp only [decide_eq_true_eq, not_lt] at hl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]
    exact bitDecode_bitEncode _

private theorem Computes.all {f : A → List B} {P : A → B → Prop} (hf : Computes f)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∀ b ∈ f a, P a b := by
  classical
  obtain ⟨_, hq, k⟩ := hf
  obtain ⟨g, hg, h⟩ := hp
  refine ⟨_, polyAllF (P := fun c y => g (delimit c ++ y))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) polyWord hq, fun x a e => ?_⟩
  rw [allF_decode (Q := fun b => decide (P a b)) (k x a e) (fun y b hb =>
    Bool.eq_iff_iff.mpr ((h _ _ (decodePair e hb)).trans decide_eq_true_iff.symm))]
  simp

private theorem Computes.ex {f : A → List B} {P : A → B → Prop} (hf : Computes f)
    (hp : Tests fun z : A × B => P z.1 z.2) : Tests fun a => ∃ b ∈ f a, P a b := by
  simpa only [not_forall, not_not, exists_prop] using (hf.all (P := fun a b => ¬ P a b) hp.not).not

/-! ### Indexed list expansion

To compute a flat map, carry the remaining frames, an index and the output so far. Each iteration
appends at most a polynomial in the original input length. Reserve this much space per item in
advance. Cropping a padded word by XOR with zeros makes the step length-preserving even on
malformed states, as required by `IsPolyTime.iterate`. -/

private theorem polyInc : IsPolyTime incBits := by
  let step (q b : Bool) := (q && b, [xor q b])
  let stop (q : Bool) := if q then [true] else []
  have h (x : Word) : scan step stop false x = x := by
    induction x with
    | nil => rfl
    | cons b xs ih => cases b <;> simp [scan, step, ih]
  convert polyScan step stop true using 1
  funext x
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [scan, step, incBits, h, ih]

private def pad (n : ℕ) (w : Word) : Word := (delimit w ++ List.replicate n false).take n

private theorem length_pad (n : ℕ) (w : Word) : (pad n w).length = n := by
  simp [pad]

private theorem read_pad {n : ℕ} {w : Word} (h : 2 * w.length + 1 ≤ n) :
    firstFrame (pad n w) = w := by
  rw [pad, List.take_append, List.take_of_length_le (by simpa [length_delimit] using h),
    firstFrame_delimit]

private theorem polyPad {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => pad (g s).length (f s) := by
  have hz : IsPolyTime fun s => List.replicate (g s).length false := by
    simpa [Function.comp_def] using hg.comp (polySize Polynomial.X)
  have he (x : Word) (n : ℕ) : List.zipWith xor x (List.replicate n false) = x.take n := by
    induction x generalizing n with
    | nil => simp
    | cons b xs ih => cases n <;> simp [List.replicate_succ, ih]
  convert (polyPair (polyPack hf hz) hz).comp ZipXor.isPolyTime_zipWith_xor using 2 with s
  exact (he _ _).symm

private def state (c : Word) (i : ℕ) (xs out : Word) : Word :=
  delimit c ++ (delimit (encodeNat i) ++ (delimit xs ++ out))

private def advance (g : Word → Word) (s : Word) : Word :=
  let c := firstFrame s
  let i := firstFrame (afterFrame s)
  let xs := firstFrame (afterFrame (afterFrame s))
  let out := afterFrame (afterFrame (afterFrame s))
  if xs.isEmpty then s else
    delimit c ++ (delimit (incBits i) ++ (delimit (afterFrame xs) ++
      (out ++ g (delimit c ++ (delimit i ++ firstFrame xs)))))

private def tick (g : Word → Word) (s : Word) : Word := pad s.length (advance g (firstFrame s))

private theorem polyTick {g : Word → Word} (hg : IsPolyTime g) : IsPolyTime (tick g) := by
  have h := polyAfterFrame
  have p := polyFirstFrame
  have i := h.comp p
  have xs := (h.comp h).comp p
  have out := (h.comp h).comp h
  have ha : IsPolyTime (advance g) := polyIte (xs.comp polyIsEmpty) polyWord
    (polyPack p (polyPack (i.comp polyInc) (polyPack (xs.comp h)
      (polyAppend out ((polyPack p (polyPack i (xs.comp p))).comp hg)))))
  exact polyPad (p.comp ha) polyWord

private def result (s : Word) : Word :=
  let t := afterFrame (firstFrame s)
  delimit (firstFrame t) ++ afterFrame (afterFrame t)

private theorem polyResult : IsPolyTime result :=
  let h := polyFirstFrame.comp polyAfterFrame
  polyPack (h.comp polyFirstFrame) ((h.comp polyAfterFrame).comp polyAfterFrame)

private noncomputable def budget (q : Polynomial ℕ) : Polynomial ℕ :=
  open Polynomial in 12 * X + 7 + 2 * (X * q.comp (6 * X + 2))

private theorem state_fits {c xs out : Word} {i L : ℕ} {q : Polynomial ℕ}
    (hc : c.length ≤ L) (hi : i ≤ L) (hx : xs.length ≤ L)
    (ho : out.length ≤ i * q.eval (6 * L + 2)) :
    2 * (state c i xs out).length + 1 ≤ (budget q).eval L := by
  have hs : i.size ≤ i := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have := ho.trans (Nat.mul_le_mul_right _ hi)
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_ofNat, state, List.length_append, length_delimit,
    length_encodeNat]
  omega

private theorem expand_run {g : Word → Word} {f : A → ℕ → B → List C} {q : Polynomial ℕ}
    (hg : ∀ x : Word, (g x).length ≤ q.eval x.length)
    (hs : ∀ x (z : A × ℕ × B), bitDecode x = some z →
      bitDecode (g x) = some (f z.1 z.2.1 z.2.2))
    {c : Word} {a : A} (hc : bitDecode c = some a) {L : ℕ} (hl : c.length ≤ L)
    {xs out : Word} {bs : List B} {acc : List C} {i k : ℕ}
    (hx : bitDecode xs = some bs) (ho : bitDecode out = some acc)
    (hu : i + xs.length ≤ L) (hv : out.length ≤ i * q.eval (6 * L + 2)) (hk : bs.length ≤ k) :
    bitDecode (result ((tick g)^[k] (pad ((budget q).eval L) (state c i xs out)))) =
      some (i + bs.length, acc ++ (bs.zipIdx i).flatMap fun z => f a z.2 z.1) := by
  induction bs generalizing i xs out acc k with
  | nil =>
    obtain rfl := decodeNil hx
    have hr := read_pad (state_fits hl (by omega) (by omega : ([] : Word).length ≤ L) hv)
    have fix : tick g (pad ((budget q).eval L) (state c i [] out)) =
        pad ((budget q).eval L) (state c i [] out) := by
      rw [tick, length_pad, hr]
      simp [advance, state]
    rw [Function.iterate_fixed fix, result, hr]
    simp only [state, afterFrame_delimit, firstFrame_delimit, List.length_nil,
      Nat.add_zero, List.zipIdx_nil, List.flatMap_nil, List.append_nil]
    exact decodePair (bitDecode_bitEncode i) ho
  | cons b bs ih =>
    obtain ⟨p, r, rfl, hp, hr⟩ := decodeCons hx
    simp only [List.length_append, length_delimit] at hu
    cases k with
    | zero => simp at hk
    | succ k =>
      let t := delimit c ++ (delimit (encodeNat i) ++ p)
      have ht : bitDecode (g t) = some (f a i b) :=
        hs _ _ (decodePair hc (decodePair (bitDecode_bitEncode i) hp))
      have hlen : (g t).length ≤ q.eval (6 * L + 2) := by
        apply (hg _).trans
        apply TM2Composition.eval_mono
        have : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
        simp only [t, List.length_append, length_delimit, length_encodeNat]
        omega
      have ne : (delimit p ++ r).isEmpty = false := by
        cases p <;> rfl
      rw [Function.iterate_succ_apply, tick, length_pad,
        read_pad (state_fits hl (by omega)
          (by simp only [List.length_append, length_delimit]; omega) hv)]
      have he : advance g (state c i (delimit p ++ r) out) = state c (i + 1) r (out ++ g t) := by
        simp only [advance, state, firstFrame_delimit, afterFrame_delimit, ne, Bool.false_eq_true,
          ↓reduceIte, incBits_encodeNat, t]
      rw [he, ih hr (decodeAppend ho ht) (by omega)
        (by rw [List.length_append, Nat.add_mul, one_mul]; omega) (by simpa using hk)]
      simp [Nat.add_comm, Nat.add_left_comm]

private theorem Computes.expand {l : A → List B} {f : A → ℕ → B → List C} (hl : Computes l)
    (hf : Computes fun z : A × ℕ × B => f z.1 z.2.1 z.2.2) :
    Computes fun a => ((l a).length, (l a).zipIdx.flatMap fun z => f a z.2 z.1) := by
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hg
  obtain ⟨w, hw, h⟩ := hl
  have ht := IsPolyTime.iterate (polyTick hg) 0 fun s => by
    simp only [length_bitEncode_bits, tick, length_pad, Nat.add_zero, le_refl]
  have hi : IsPolyTime fun c => pad ((budget q).eval (delimit c ++ w c).length)
      (state c 0 (w c) []) := by
    have hz := (polyPack polyWord hw).comp (polySize (budget q))
    have hm := polyPad (polyPack polyWord (polyPack (polyConst (encodeNat 0))
      (polyPack hw (polyConst [])))) hz
    simpa only [Function.comp_def, List.length_replicate, state] using hm
  refine ⟨_, (hi.comp ht).comp polyResult, fun x a e => ?_⟩
  let L := (delimit x ++ w x).length
  have hk : (l a).length ≤
      (bitEncode (pad ((budget q).eval L) (state x 0 (w x) []))).length + 1 := by
    have hh : (l a).length ≤ L := (decoded_list_length_le (h x a e)).trans (by simp [L])
    rw [length_bitEncode_bits, length_pad]
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  simpa only [L, Function.comp_apply, Nat.zero_add, List.nil_append] using
    expand_run (f := f) hq hs e (by simp [L, length_delimit]; omega : x.length ≤ L) (h x a e)
      (show bitDecode [] = some ([] : List C) from rfl) (i := 0) (by simp [L]) (by simp) hk

private theorem Computes.len {l : A → List B} (hl : Computes l) :
    Computes fun a => (l a).length :=
  (hl.expand (f := fun _ _ _ => ([] : List ℕ)) (.const [])).fst

private theorem Computes.indices {l : A → List B} (hl : Computes l) :
    Computes fun a => List.range (l a).length := by
  have he (bs : List B) (i : ℕ) : (bs.zipIdx i).flatMap (fun z => [z.2]) =
      List.range' i bs.length := by
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih => simp [List.range', ih]
  simpa only [he, List.range_eq_range'] using
    (hl.expand (f := fun _ i _ => [i]) Computes.arg.snd.fst.single).snd

private theorem Computes.flatMap {l : A → List B} {f : A → B → List C} (hl : Computes l)
    (hf : Computes fun z : A × B => f z.1 z.2) : Computes fun a => (l a).flatMap (f a) := by
  have he (a : A) (bs : List B) (i : ℕ) : (bs.zipIdx i).flatMap (fun z => f a z.1) =
      bs.flatMap (f a) := by
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih => simp [ih]
  have h : Computes fun z : A × ℕ × B => f z.1 z.2.2 := by
    obtain ⟨_, hg, hs⟩ := hf
    refine ⟨_, (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)).comp hg,
      fun x a e => ?_⟩
    obtain ⟨p, r⟩ := decode_pair_fields e
    exact hs _ _ (decodePair p (decode_pair_fields r).2)
  simpa only [he] using (hl.expand (f := fun a _ b => f a b) h).snd

private theorem Computes.map {l : A → List B} {f : A → B → C} (hl : Computes l)
    (hf : Computes fun z : A × B => f z.1 z.2) : Computes fun a => (l a).map (f a) := by
  simp only [List.map_eq_flatMap]
  exact hl.flatMap (f := fun a b => [f a b]) hf.single

private theorem Computes.filter {l : A → List B} {f : A → B → Bool} (hl : Computes l)
    (hf : Tests fun z : A × B => f z.1 z.2 = true) : Computes fun a => (l a).filter (f a) := by
  have he (a : A) (bs : List B) : bs.filter (f a) =
      bs.flatMap fun b => if f a b then [b] else [] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases hh : f a b <;> simp [hh, ih]
  simp only [he]
  apply hl.flatMap (f := fun a b => if f a b then [b] else [])
  obtain ⟨g, hg, h⟩ := hf
  refine ⟨_, polyIte hg (polyPack polyAfterFrame (polyConst [])) (polyConst []), fun x a e => ?_⟩
  dsimp only
  rw [Bool.eq_iff_iff.mpr (h x a e)]
  split
  · rw [decode_list_delimit, (decode_pair_fields e).2]; rfl
  · rfl

private theorem Computes.tail {l : A → List B} (hl : Computes l) :
    Computes fun a => (l a).tail := by
  obtain ⟨_, hp, h⟩ := hl
  refine ⟨_, hp.comp polyAfterFrame, fun x a e => ?_⟩
  have hh := h x a e
  simp only [Function.comp_apply]
  cases he : l a with
  | nil => rw [he] at hh; rw [decodeNil hh]; rfl
  | cons b bs =>
    rw [he] at hh
    obtain ⟨p, r, hx, _, hr⟩ := decodeCons hh
    rw [hx, afterFrame_delimit]
    exact hr

private theorem Computes.initial {l : A → List B} {j : A → ℕ} (hl : Computes l)
    (hj : Computes j) : Computes fun a => List.range (min (j a) (l a).length) := by
  have he (n p : ℕ) : List.range (min p n) = (List.range n).filter (fun i => decide (i < p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, ← ih]
      by_cases hn : n < p
      · rw [min_eq_right hn, min_eq_right hn.le, List.range_succ]; simp [hn]
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp [hn]
  simp only [he]
  apply hl.indices.filter (f := fun a i => decide (i < j a))
  simp only [decide_eq_true_eq]
  exact Computes.arg.snd.lt hj.up

private theorem Computes.take {l : A → List B} {j : A → ℕ} (hl : Computes l)
    (hj : Computes j) (b : B) : Computes fun a => (l a).take (j a) := by
  have he (bs : List B) (i : ℕ) : bs.take i =
      (List.range (min i bs.length)).map fun k => bs.getD k b := by
    apply List.ext_getElem
    · simp
    intro k hk hk'
    simp only [List.length_take] at hk
    rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _
      (lt_min_iff.mp hk).2]
  simp only [he]
  exact (hl.initial hj).map (f := fun a k => (l a).getD k b) (hl.up.getD Computes.arg.snd b)

private theorem Computes.align {l m : A → List ℕ} {P : A → ℕ → ℕ → Prop}
    (hl : Computes l) (hm : Computes m)
    (hp : Tests fun z : A × ℕ × ℕ => P z.1 z.2.1 z.2.2) :
    Tests fun a => List.Forall₂ (P a) (l a) (m a) := by
  have he (a : A) : List.Forall₂ (P a) (l a) (m a) ↔ (l a).length = (m a).length ∧
      ∀ k ∈ List.range (l a).length, P a ((l a).getD k 0) ((m a).getD k 0) := by
    rw [List.forall₂_iff_get]
    refine and_congr_right fun h => ?_
    simp only [List.mem_range]
    constructor
    · intro e k hk
      have hk' : k < (m a).length := h ▸ hk
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk']
      exact e k hk hk'
    · intro e k hk hk'
      have h' := e k hk
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h'
      exact h'
  simp only [he]
  refine (hl.len.eq hm.len).and (hl.indices.all ?_)
  have h : Computes fun z : A × ℕ =>
      (z.1, (l z.1).getD z.2 0, (m z.1).getD z.2 0) :=
    Computes.arg.fst.pair ((hl.up.getD Computes.arg.snd 0).pair (hm.up.getD Computes.arg.snd 0))
  obtain ⟨_, hf, k⟩ := h
  obtain ⟨_, hg, j⟩ := hp
  exact ⟨_, hf.comp hg, fun x a e => j _ _ (k x a e)⟩

private theorem Computes.nodup {l : A → List ℕ} (hl : Computes l) :
    Tests fun a => (l a).Nodup := by
  have he (xs : List ℕ) : xs.Nodup ↔ ∀ i ∈ List.range xs.length, ∀ j ∈ List.range xs.length,
      i < j → ¬ xs.getD i 0 = xs.getD j 0 := by
    simp only [List.Nodup, List.pairwise_iff_getElem, List.mem_range]
    constructor
    · intro h i hi j hj hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact h i j hi hj hij
    · intro h i j hi hj hij
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using h i hi j hj hij
  simp only [he]
  refine hl.indices.all ?_
  refine hl.indices.up.all ?_
  exact (Computes.arg.fst.snd.lt Computes.arg.snd).imp
    ((hl.up.up.getD Computes.arg.fst.snd 0).eq (hl.up.up.getD Computes.arg.snd 0)).not

/-! ### The dependency graph of the final values -/

private abbrev Links := List (ℕ × ℕ)

private def writes (S : Schedule) (p x : ℕ) : List ℕ :=
  (List.range (min p S.length)).filter fun q => (action S q).2.2 && (action S q).2.1 == x

private def reads (S : Schedule) (p : ℕ) : List ℕ :=
  (List.range (min p S.length)).filter fun q =>
    (action S q).1 == (action S p).1 && !(action S q).2.2

private def rankIn (S : Schedule) (p : ℕ) : ℕ :=
  ((S.take p).filter fun a => a.1 == (action S p).1).length

private def valAt (S : Schedule) (p : ℕ) : Value := (values S (standard S)).getD p (.init 0)

private def lookup (S : Schedule) (p x : ℕ) : Value :=
  match (writes S p x).getLast? with
  | none => .init x
  | some q => valAt S q

private def inputs (S : Schedule) (p : ℕ) : List Value :=
  (reads S p).map fun r => lookup S r (action S r).2.1

private theorem source_info {S : Schedule} {p x q : ℕ} (h : (writes S p x).getLast? = some q) :
    q < p ∧ q < S.length ∧ (action S q).2.2 = true := by
  have hm : q ∈ writes S p x := by obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp h; simp [e]
  simp only [writes, List.mem_filter, List.mem_range, lt_min_iff, Bool.and_eq_true] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2.1⟩

private theorem read_info {S : Schedule} {p r : ℕ} (h : r ∈ reads S p) :
    r < p ∧ r < S.length ∧ (action S r).2.2 = false := by
  simp only [reads, List.mem_filter, List.mem_range, lt_min_iff, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2.2⟩

-- A run only appends values, never overwriting an earlier one.
private theorem run_suffix (S L : Schedule) (v : List Value) :
    ∃ u, L.foldl (fun vs a => vs ++ [stepValue S (standard S) vs a]) v = v ++ u ∧
      u.length = L.length := by
  induction L generalizing v with
  | nil => exact ⟨[], by simp⟩
  | cons a L ih =>
    obtain ⟨u, hu, h⟩ := ih (v ++ [stepValue S (standard S) v a])
    exact ⟨_ :: u, by rw [List.foldl_cons, hu, List.append_assoc]; rfl, by simp [h]⟩

private theorem get_prefix (v w : List Value) (d e : Value) {p : ℕ} (hp : p < v.length) :
    (v ++ w).getD p d = v.getD p e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, List.getElem?_eq_getElem hp,
    List.getD_eq_getElem _ _ hp]
  rfl

private theorem val_step {S : Schedule} {p : ℕ} (hp : p < S.length) :
    ∃ v, v.length = p ∧ valAt S p = stepValue S (standard S) v (action S p) ∧
      ∀ q < p, ∀ d, v.getD q d = valAt S q := by
  let F := fun v a => v ++ [stepValue S (standard S) v a]
  obtain ⟨v, hv, hl⟩ := run_suffix S (S.take p) []
  have he : (S.take p).foldl F [] = v := hv
  rw [List.length_take, min_eq_left hp.le] at hl
  let y := stepValue S (standard S) v (action S p)
  obtain ⟨u, hu, _⟩ := run_suffix S (S.drop (p + 1)) (v ++ [y])
  have hs : values S (standard S) = v ++ ([y] ++ u) := by
    have hd : S = S.take p ++ action S p :: S.drop (p + 1) := by
      rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp,
        List.take_append_drop]
    change S.foldl F [] = _
    conv => lhs; arg 3; rw [hd]
    rw [List.foldl_append, he, List.foldl_cons, ← List.append_assoc]
    exact hu
  refine ⟨v, hl, ?_, fun q hq d => ?_⟩
  · rw [valAt, hs, List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl,
      Nat.sub_self]
    rfl
  · rw [valAt, hs, get_prefix _ _ _ d (hq.trans_eq hl.symm)]

private theorem read_value {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hr : (action S p).2.2 = false) : valAt S p = lookup S p (action S p).2.1 := by
  obtain ⟨v, hv, h, e⟩ := val_step hp
  have hs : standard S p = (writes S p (action S p).2.1).getLast? := by
    simp [standard, writes, min_eq_left hp.le]
  rw [h, stepValue, hv, hr, lookup, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hq : (writes S p (action S p).2.1).getLast? with
  | none => rfl
  | some q =>
    exact e q (source_info hq).1 _

private theorem write_value {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hw : (action S p).2.2 = true) :
    valAt S p = .app (action S p).1 (rankIn S p) (inputs S p) := by
  obtain ⟨v, hv, h, e⟩ := val_step hp
  rw [h, stepValue, hw, ite_eq_left rfl, hv, inputs]
  have he : (List.range p).filter (fun q => (action S q).1 == (action S p).1 &&
      !(action S q).2.2) = reads S p := by rw [reads, min_eq_left hp.le]
  rw [he]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨hrp, hrS, hrw⟩ := read_info hr
  exact (e r hrp _).trans (read_value hrS hrw)

private theorem final_lookup (S : Schedule) (x : ℕ) :
    finalValue S (standard S) x = lookup S S.length x := by
  have he : (List.range S.length).filter (fun q => (action S q).2.2 && (action S q).2.1 == x) =
      writes S S.length x := by simp [writes]
  rw [finalValue, he, lookup]
  cases hq : (writes S S.length x).getLast? with
  | none => rfl
  | some q =>
    dsimp only
    obtain ⟨u, hu, hlen⟩ := run_suffix S S []
    have hv : values S (standard S) = u := hu
    have hl : q < (values S (standard S)).length := by rw [hv, hlen]; exact (source_info hq).1
    rw [valAt, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]

private def Agree (R : Links) (S T : Schedule) (p q x y : ℕ) : Prop :=
  match (writes S p x).getLast?, (writes T q y).getLast? with
  | none, none => x = y
  | some i, some j => (i, j) ∈ R
  | _, _ => False

private def Closed (R : Links) (S T : Schedule) : Prop :=
  ∀ z ∈ R, z.1 < S.length ∧ z.2 < T.length ∧
    (action S z.1).2.2 = true ∧ (action T z.2).2.2 = true ∧
    (action S z.1).1 = (action T z.2).1 ∧ rankIn S z.1 = rankIn T z.2 ∧
    List.Forall₂ (fun r s => Agree R S T r s (action S r).2.1 (action T s).2.1)
      (reads S z.1) (reads T z.2)

private def Covers (R : Links) (S T U : Schedule) : Prop :=
  ∀ a ∈ U, Agree R S T S.length T.length a.2.1 a.2.1

private def Matches (R : Links) (S T : Schedule) : Prop :=
  Closed R S T ∧ Covers R S T S ∧ Covers R S T T

-- For soundness the first coordinate alone is a decreasing measure.
private theorem agree_sound {R : Links} {S T : Schedule} {p q x y : ℕ}
    (h : Agree R S T p q x y)
    (e : ∀ i < p, ∀ j, (i, j) ∈ R → valAt S i = valAt T j) :
    lookup S p x = lookup T q y := by
  unfold Agree at h
  unfold lookup
  cases hi : (writes S p x).getLast? <;> cases hj : (writes T q y).getLast? <;>
    simp only [hi, hj] at h ⊢
  · rw [h]
  · exact e _ (source_info hi).1 _ h

private theorem links_sound {R : Links} {S T : Schedule} (h : Closed R S T)
    (p q : ℕ) (hpq : (p, q) ∈ R) : valAt S p = valAt T q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    obtain ⟨hp, hq, hw, hw', ht, hk, hr⟩ := h (p, q) hpq
    dsimp only at hp hq hw hw' ht hk hr
    rw [write_value hp hw, write_value hq hw', ht, hk, inputs, inputs]
    congr 1
    have hsub : ∀ r ∈ reads S p, r < p := fun _ e => (read_info e).1
    generalize reads S p = rs at hr hsub ⊢
    generalize reads T q = ss at hr ⊢
    induction hr with
    | nil => rfl
    | @cons r s rs ss e _ rec =>
      have hlt := hsub r (by simp)
      rw [List.map_cons, List.map_cons, agree_sound e (fun i hi => ih i (hi.trans hlt)),
        rec (fun u hu => hsub u (by simp [hu]))]

private theorem absent {S : Schedule} {x : ℕ} (h : ¬ ∃ a ∈ S, a.2.1 = x) :
    writes S S.length x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [writes, min_self, List.mem_filter, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hq
  exact h ⟨action S q, by rw [action, List.getD_eq_getElem _ _ hq.1]; exact List.getElem_mem _,
    hq.2.2⟩

private theorem matches_sound {R : Links} {S T : Schedule} (h : Matches R S T) (x : ℕ) :
    finalValue S (standard S) x = finalValue T (standard T) x := by
  rw [final_lookup, final_lookup]
  by_cases hs : ∃ a ∈ S, a.2.1 = x
  · obtain ⟨a, ha, rfl⟩ := hs
    exact agree_sound (h.2.1 a ha) fun i _ => links_sound h.1 i
  by_cases ht : ∃ a ∈ T, a.2.1 = x
  · obtain ⟨a, ha, rfl⟩ := ht
    exact agree_sound (h.2.2 a ha) fun i _ => links_sound h.1 i
  simp [lookup, absent hs, absent ht]

-- For completeness take every pair of writes with the same value. These symbolic terms are
-- used only to prove existence of a short certificate, never computed by the verifier.
private noncomputable def links (S T : Schedule) : Links := by
  classical
  exact (List.range S.length ×ˢ List.range T.length).filter fun z =>
    (action S z.1).2.2 && (action T z.2).2.2 && decide (valAt S z.1 = valAt T z.2)

private theorem links_iff (S T : Schedule) (p q : ℕ) :
    (p, q) ∈ links S T ↔ p < S.length ∧ q < T.length ∧ (action S p).2.2 = true ∧
      (action T q).2.2 = true ∧ valAt S p = valAt T q := by
  simp [links, and_assoc]

private theorem agree_complete {S T : Schedule} {p q x y : ℕ}
    (h : lookup S p x = lookup T q y) : Agree (links S T) S T p q x y := by
  unfold lookup at h
  unfold Agree
  cases hi : (writes S p x).getLast? <;> cases hj : (writes T q y).getLast? <;>
    simp only [hi, hj] at h ⊢
  · exact Value.init.inj h
  · obtain ⟨_, hq, hw⟩ := source_info hj
    rw [write_value hq hw] at h
    contradiction
  · obtain ⟨_, hp, hw⟩ := source_info hi
    rw [write_value hp hw] at h
    contradiction
  · obtain ⟨_, hp, hw⟩ := source_info hi
    obtain ⟨_, hq, hw'⟩ := source_info hj
    exact (links_iff _ _ _ _).mpr ⟨hp, hq, hw, hw', h⟩

private theorem matches_complete {S T : Schedule} (h : ∀ x,
    finalValue S (standard S) x = finalValue T (standard T) x) : Matches (links S T) S T := by
  have he (x : ℕ) : Agree (links S T) S T S.length T.length x x :=
    agree_complete (by simpa only [final_lookup] using h x)
  refine ⟨?_, fun a _ => he a.2.1, fun a _ => he a.2.1⟩
  rintro ⟨p, q⟩ e
  obtain ⟨hp, hq, hw, hw', hv⟩ := (links_iff _ _ _ _).mp e
  rw [write_value hp hw, write_value hq hw'] at hv
  obtain ⟨ht, hk, hr⟩ := Value.app.inj hv
  refine ⟨hp, hq, hw, hw', ht, hk, ?_⟩
  unfold inputs at hr
  have aux (rs ss : List ℕ) (heq : (rs.map fun r => lookup S r (action S r).2.1) =
      ss.map fun s => lookup T s (action T s).2.1) :
      List.Forall₂ (fun r s => Agree (links S T) S T r s (action S r).2.1 (action T s).2.1)
        rs ss := by
    induction rs generalizing ss with
    | nil =>
      cases ss with
      | nil => exact .nil
      | cons => simp at heq
    | cons r rs ih =>
      cases ss with
      | nil => simp at heq
      | cons s ss =>
        simp only [List.map_cons, List.cons.injEq] at heq
        exact .cons (agree_complete heq.1) (ih _ heq.2)
  exact aux _ _ hr

/-! ### Checking links in polynomial time -/

private theorem computesAction {s : A → Schedule} {p : A → ℕ} (hs : Computes s) (hp : Computes p) :
    Computes fun a => action (s a) (p a) := hs.getD hp (0, 0, false)

private theorem computesWrites {s : A → Schedule} {p x : A → ℕ}
    (hs : Computes s) (hp : Computes p) (hx : Computes x) :
    Computes fun a => writes (s a) (p a) (x a) := by
  unfold writes
  apply (hs.initial hp).filter
  simp only [Bool.and_eq_true, beq_iff_eq]
  have h := computesAction (s := fun z : A × ℕ => s z.1) hs.up Computes.arg.snd
  exact h.snd.snd.bit.and (h.snd.fst.eq hx.up)

private theorem computesReads {s : A → Schedule} {p : A → ℕ} (hs : Computes s) (hp : Computes p) :
    Computes fun a => reads (s a) (p a) := by
  unfold reads
  apply (hs.initial hp).filter
  simp only [Bool.and_eq_true, beq_iff_eq]
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [neg]
  have h := computesAction (s := fun z : A × ℕ => s z.1) hs.up Computes.arg.snd
  exact (h.fst.eq (computesAction hs hp).fst.up).and h.snd.snd.bit.not

private theorem computesRank {s : A → Schedule} {p : A → ℕ} (hs : Computes s) (hp : Computes p) :
    Computes fun a => rankIn (s a) (p a) := by
  unfold rankIn
  apply Computes.len
  apply (hs.take hp (0, 0, false)).filter
  simp only [beq_iff_eq]
  exact Computes.arg.snd.fst.eq (computesAction hs hp).fst.up

private theorem last_eq (l : List ℕ) : l.getLast? =
    if l.length = 0 then none else some (l.getD l.tail.length 0) := by
  rw [List.getLast?_eq_getElem?, List.length_tail]
  split
  · rename_i h
    simp [List.length_eq_zero_iff.mp h]
  · have h : l.length - 1 < l.length := by omega
    rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]

private theorem testsAgree {r : A → Links} {s t : A → Schedule} {p q x y : A → ℕ}
    (hr : Computes r) (hs : Computes s) (ht : Computes t) (hp : Computes p) (hq : Computes q)
    (hx : Computes x) (hy : Computes y) :
    Tests fun a => Agree (r a) (s a) (t a) (p a) (q a) (x a) (y a) := by
  let u a := writes (s a) (p a) (x a)
  let v a := writes (t a) (q a) (y a)
  have he (a : A) : Agree (r a) (s a) (t a) (p a) (q a) (x a) (y a) ↔
      ((u a).length = 0 ∧ (v a).length = 0 ∧ x a = y a) ∨
      (¬ (u a).length = 0) ∧ (¬ (v a).length = 0) ∧
        ∃ z ∈ r a, z.1 = (u a).getD (u a).tail.length 0 ∧ z.2 = (v a).getD (v a).tail.length 0 := by
    unfold Agree
    rw [last_eq, last_eq]
    unfold u v
    by_cases hu : (writes (s a) (p a) (x a)).length = 0 <;>
      by_cases hv : (writes (t a) (q a) (y a)).length = 0 <;>
      simp only [hu, hv, ↓reduceIte, not_true_eq_false, not_false_eq_true, true_and,
        false_and, or_false, false_or]
    constructor
    · exact fun h => ⟨_, h, rfl, rfl⟩
    · rintro ⟨⟨i, j⟩, h, hi, hj⟩
      dsimp only at hi hj
      rwa [← hi, ← hj]
  simp only [he]
  have hu := computesWrites hs hp hx
  have hv := computesWrites ht hq hy
  have h₁ := hu.len.eq (.const 0)
  have h₂ := hv.len.eq (.const 0)
  exact (h₁.and (h₂.and (hx.eq hy))).or (h₁.not.and (h₂.not.and (hr.ex
    ((Computes.arg.snd.fst.eq (hu.getD hu.tail.len 0).up).and
      (Computes.arg.snd.snd.eq (hv.getD hv.tail.len 0).up)))))

private theorem testsClosed {r : A → Links} {s t : A → Schedule} (hr : Computes r)
    (hs : Computes s) (ht : Computes t) : Tests fun a => Closed (r a) (s a) (t a) := by
  unfold Closed
  refine hr.all ?_
  have hp : Computes fun z : A × ℕ × ℕ => z.2.1 := Computes.arg.snd.fst
  have hq : Computes fun z : A × ℕ × ℕ => z.2.2 := Computes.arg.snd.snd
  have h := computesAction hs.up hp
  have k := computesAction ht.up hq
  refine (hp.lt hs.len.up).and ((hq.lt ht.len.up).and (h.snd.snd.bit.and (k.snd.snd.bit.and
    ((h.fst.eq k.fst).and (((computesRank hs.up hp).eq (computesRank ht.up hq)).and ?_)))))
  apply Computes.align (computesReads hs.up hp) (computesReads ht.up hq)
  exact testsAgree hr.up.up hs.up.up ht.up.up Computes.arg.snd.fst Computes.arg.snd.snd
    (computesAction hs.up.up Computes.arg.snd.fst).snd.fst
    (computesAction ht.up.up Computes.arg.snd.snd).snd.fst

private theorem testsCovers {r : A → Links} {s t u : A → Schedule} (hr : Computes r)
    (hs : Computes s) (ht : Computes t) (hu : Computes u) :
    Tests fun a => Covers (r a) (s a) (t a) (u a) := by
  unfold Covers
  apply hu.all
  exact testsAgree hr.up hs.up ht.up hs.len.up ht.len.up Computes.arg.snd.snd.fst
    Computes.arg.snd.snd.fst

/-! ### Transaction order and the complete check -/

private abbrev Instance := StrictSerializabilityInstance
private abbrev Cert := List ℕ × Links

private def Ordered (S : StepSchedule) (π : List ℕ) : Prop :=
  ∀ i ∈ List.range π.length, ∀ j ∈ List.range π.length,
    AllBefore S (π.getD i 0) (π.getD j 0) → i < j

private def Pass (a : Instance) (c : Cert) : Prop :=
  (∀ s ∈ a.2, s.1 < a.1 ∧ s.2.1.Nodup) ∧
  c.1.Nodup ∧ c.1.length = a.1 ∧
  (∀ t ∈ c.1, t < a.1 ∧ ∃ s ∈ a.2, s.1 = t) ∧ Ordered a.2 c.1 ∧
  Matches c.2 (flatten a.2) (serial (flatten a.2) c.1)

private theorem pass_sound {a : Instance} {c : Cert} (h : Pass a c) :
    WellFormed a ∧ StrictSerializabilityFeasible a := by
  obtain ⟨hs, hd, hl, ht, ho, hm⟩ := h
  have hp : c.1.Perm (List.range a.1) :=
    (List.subperm_of_subset hd (fun t h => List.mem_range.mpr (ht t h).1)).perm_of_length_le
      (by simp [hl])
  have mem (t : ℕ) (h : t < a.1) : t ∈ c.1 := hp.mem_iff.mpr (List.mem_range.mpr h)
  refine ⟨⟨hs, fun t h => (ht t (mem t h)).2⟩, c.1, hp, matches_sound hm, ?_⟩
  intro t h u k hb
  have hi := List.idxOf_lt_length_iff.mpr (mem t h)
  have hj := List.idxOf_lt_length_iff.mpr (mem u k)
  apply ho _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj)
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
    List.getElem_idxOf hi, List.getElem_idxOf hj]

private theorem pass_complete {a : Instance} (hw : WellFormed a)
    (hf : StrictSerializabilityFeasible a) :
    ∃ π, π.Perm (List.range a.1) ∧
      Pass a (π, links (flatten a.2) (serial (flatten a.2) π)) := by
  obtain ⟨π, hp, he, ho⟩ := hf
  have hd := hp.nodup_iff.mpr List.nodup_range
  have bound (t : ℕ) (h : t ∈ π) := List.mem_range.mp (hp.mem_iff.mp h)
  refine ⟨π, hp, hw.1, hd, by simpa using hp.length_eq,
    fun t h => ⟨bound t h, hw.2 t (bound t h)⟩, ?_, matches_complete he⟩
  have hi (i : ℕ) (h : i < π.length) : π.idxOf π[i] = i := by
    have h' := List.idxOf_lt_length_iff.mpr (List.getElem_mem h)
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp hd
      (a₁ := ⟨_, h'⟩) (a₂ := ⟨i, h⟩) (List.getElem_idxOf h'))
  intro i h j k hb
  have h₁ := List.mem_range.mp h
  have h₂ := List.mem_range.mp k
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hb
  simpa only [hi i h₁, hi j h₂] using
    ho _ (bound _ (List.getElem_mem h₁)) _ (bound _ (List.getElem_mem h₂)) hb

private theorem testsBefore {s : A → StepSchedule} {t u : A → ℕ} (hs : Computes s)
    (ht : Computes t) (hu : Computes u) : Tests fun a => AllBefore (s a) (t a) (u a) := by
  let d : ℕ × List ℕ × Bool := (0, [], false)
  have he (a : A) : AllBefore (s a) (t a) (u a) ↔
      ∀ p ∈ List.range (s a).length, ∀ q ∈ List.range (s a).length,
        ((s a).getD p d).1 = t a → ((s a).getD q d).1 = u a → p < q := by
    simp only [List.mem_range]
    constructor
    · intro h p hp q hq
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
      exact h ⟨p, hp⟩ ⟨q, hq⟩
    · intro h p q
      have e := h p p.isLt q q.isLt
      rw [List.getD_eq_getElem _ _ p.isLt, List.getD_eq_getElem _ _ q.isLt] at e
      exact e
  simp only [he]
  refine hs.indices.all (hs.indices.up.all ?_)
  exact ((hs.up.up.getD Computes.arg.fst.snd d).fst.eq ht.up.up).imp
    (((hs.up.up.getD Computes.arg.snd d).fst.eq hu.up.up).imp
      (Computes.arg.fst.snd.lt Computes.arg.snd))

private theorem testsOrdered {s : A → StepSchedule} {l : A → List ℕ} (hs : Computes s)
    (hl : Computes l) : Tests fun a => Ordered (s a) (l a) := by
  unfold Ordered
  refine hl.indices.all (hl.indices.up.all ?_)
  exact (testsBefore hs.up.up (hl.up.up.getD Computes.arg.fst.snd 0)
    (hl.up.up.getD Computes.arg.snd 0)).imp (Computes.arg.fst.snd.lt Computes.arg.snd)

private theorem computesFlatten {s : A → StepSchedule} (hs : Computes s) :
    Computes fun a => flatten (s a) := by
  unfold flatten
  refine hs.flatMap ?_
  refine Computes.map Computes.arg.snd.snd.fst ?_
  exact Computes.arg.fst.snd.fst.pair (Computes.arg.snd.pair Computes.arg.fst.snd.snd.snd)

private theorem computesSerial {s : A → Schedule} {l : A → List ℕ} (hs : Computes s)
    (hl : Computes l) : Computes fun a => serial (s a) (l a) := by
  unfold serial
  refine hl.flatMap ?_
  apply hs.up.filter
  simp only [beq_iff_eq]
  exact Computes.arg.snd.fst.eq Computes.arg.fst.snd

private theorem testsPass : Tests fun z : Instance × Cert => Pass z.1 z.2 := by
  have hi : Computes fun z : Instance × Cert => z := Computes.arg
  have n := hi.fst.fst
  have s := hi.fst.snd
  have l := hi.snd.fst
  have r := hi.snd.snd
  have f := computesFlatten s
  have t := computesSerial f l
  unfold Pass Matches
  refine Tests.and (s.all ?_) (l.nodup.and ((l.len.eq n).and (Tests.and (l.all ?_)
    ((testsOrdered s l).and ((testsClosed r f t).and
      ((testsCovers r f t f).and (testsCovers r f t t)))))))
  · exact (Computes.arg.snd.fst.lt n.up).and Computes.arg.snd.snd.fst.nodup
  · exact (Computes.arg.snd.lt n.up).and
      (s.up.ex (Computes.arg.snd.fst.eq Computes.arg.fst.snd))

/-! ### Certificate size and raw verifier -/

private theorem flatten_length {x : Word} {a : Instance} (h : bitDecode x = some a) :
    (flatten a.2).length ≤ x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts h
  have hs := sum_le_of_decode (fun s : ℕ × List ℕ × Bool => s.2.1.length)
    (fun _ _ e => decoded_middle_list_length_le e) hr
  simp only [flatten, List.length_flatMap, List.length_map, List.length_append]
  exact hs.trans (Nat.le_add_left _ _)

private theorem serial_length (S : Schedule) (π : List ℕ) :
    (serial S π).length ≤ π.length * S.length := by
  unfold serial
  induction π with
  | nil => simp
  | cons t π ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    exact Nat.add_le_add ih (List.length_filter_le _ _)

private noncomputable def certBound : Polynomial ℕ :=
  open Polynomial in 2 * (X * (2 * X + 1)) + 1 + (X * (X * X)) * (6 * (X + X * X) + 3)

private theorem cert_length {x : Word} {a : Instance} (hx : bitDecode x = some a)
    (hw : WellFormed a) {π : List ℕ} (hp : π.Perm (List.range a.1)) :
    (bitEncode (π, links (flatten a.2) (serial (flatten a.2) π))).length ≤
      certBound.eval x.length := by
  have hsub : List.range a.1 ⊆ a.2.map Prod.fst := by
    intro t h
    obtain ⟨s, hs, ht⟩ := hw.2 t (List.mem_range.mp h)
    exact List.mem_map.mpr ⟨s, hs, ht⟩
  have hn : a.1 ≤ x.length := by
    have hh := (List.subperm_of_subset List.nodup_range hsub).length_le
    rw [List.length_range, List.length_map] at hh
    exact hh.trans (decoded_snd_list_length_le hx)
  have hl : π.length ≤ x.length := hp.length_eq.le.trans (by simpa using hn)
  have hπ := bounded_nat_list_encode_length_le π x.length hl fun _ h =>
    (List.mem_range.mp (hp.mem_iff.mp h)).trans_le hn
  let S := flatten a.2
  let T := serial S π
  have hs : S.length ≤ x.length := flatten_length hx
  have ht : T.length ≤ x.length * x.length := (serial_length _ _).trans (Nat.mul_le_mul hl hs)
  have hr : (links S T).length ≤ x.length * (x.length * x.length) := by
    unfold links
    apply (List.length_filter_le _ _).trans
    simpa only [List.length_product, List.length_range] using Nat.mul_le_mul hs ht
  have he := GraphColoring.Verification.witness_length_le (links S T)
    (x.length + x.length * x.length) (by
      rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj, _⟩ := (links_iff _ _ _ _).mp hij
      dsimp only
      omega)
  change (delimit (bitEncode π) ++ bitEncode (links S T)).length ≤ _
  simp only [List.length_append, length_delimit, certBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Nat.add_le_add (by omega) (he.trans (Nat.mul_le_mul_right _ hr))

private theorem verifier : ∃ v : Word × Word → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ a : Instance, ∃ c : Cert,
      bitDecode x = some a ∧ bitDecode w = some c ∧ Pass a c := by
  obtain ⟨g, hg, he⟩ := testsPass
  have ha : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_bool)))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  let v (z : Word × Word) := (bitDecode (α := Instance) z.1).isSome &&
    (bitDecode (α := Cert) z.2).isSome && g (delimit z.1 ++ z.2)
  refine ⟨v, ?_, fun x w => ?_⟩
  · have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have h₁ := polyFirstFrame.comp hu
    have h₂ := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and (ha _ h₁) (hc _ h₂)) ((polyPack h₁ h₂).comp hg)
    refine polyFromRaw h ?_
    rintro ⟨x, w⟩
    have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [v, enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode]
  · cases hx : bitDecode (α := Instance) x with
    | none => simp [v, hx]
    | some a =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [v, hw]
      | some c => simp [v, hx, hw, he _ _ (decodePair hx hw)]

/-- **STRICT SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem strictSerializability_mem_NP :
    strictSerializabilityDec ∈ Cslib.Complexity.NP := by
  obtain ⟨v, hv, h⟩ := verifier
  refine ⟨certBound, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [strictSerializabilityDec, hx, h]
  | some a =>
    simp only [strictSerializabilityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨π, hp, hc⟩ := pass_complete hw hf
      exact ⟨_, cert_length hx hw hp, (h _ _).mpr ⟨a, _, hx, bitDecode_bitEncode _, hc⟩⟩
    · rintro ⟨w, _, e⟩
      obtain ⟨a', c, ha, _, hc⟩ := (h x w).mp e
      rw [hx] at ha
      cases ha
      exact pass_sound hc

end MetaMathlibExt.Complexity.NPComplete.StrictSerializability
