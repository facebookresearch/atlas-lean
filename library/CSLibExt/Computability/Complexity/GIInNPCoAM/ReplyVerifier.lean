/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.GIInNPCoAM.Replies
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import Mathlib.Data.List.Enum
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.PolyTime.Combinators

/-!
# Polynomial cost of verifying a reply

The checker verifies both active-label lists and the trial index. Unequal counts require an
empty list of tables; equal counts require four valid tables and a hash hit in the selected trial.
`reply_bound` bounds the encoded reply in both cases.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal

namespace ReplyOps
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Types admitting polynomial-time parsing and normalization of their canonical encoding. -/
class GoodCode (A : Type) [BitstringEncoding A] : Prop where
  /-- Successful parses can be canonically re-encoded in polynomial time. -/
  canon : PolyCanonical A
  /-- Recognizing the domain of the decoder is polynomial-time. -/
  dec : PolyDecodable A

/-- Binary naturals have a polynomial-time normalization and parsing test. -/
instance natCode : GoodCode ℕ := ⟨polyCanonical_nat, polyDecodable_nat⟩
/-- A Boolean parses precisely as a singleton bit string. -/
instance boolCode : GoodCode Bool := ⟨polyCanonical_bool, polyDecodable_bool⟩
/-- Framing preserves efficient parsing and normalization for pairs. -/
instance prodCode {A B : Type} [BitstringEncoding A] [BitstringEncoding B] [GoodCode A]
    [GoodCode B] :
    GoodCode (A × B) := ⟨polyCanonical_prod GoodCode.canon GoodCode.canon,
        polyDecodable_prod GoodCode.dec GoodCode.dec⟩
/-- Framing preserves efficient parsing and normalization for lists. -/
instance listCode {A : Type} [BitstringEncoding A] [GoodCode A] : GoodCode (List A) :=
  ⟨polyCanonical_list GoodCode.canon, polyDecodable_list GoodCode.dec⟩

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private theorem raw_of_time [Inhabited A] [GoodCode A] {f : A → B} (h : IsPolyTime f) : PolyRaw f :=
    by
  let g := fun s => (bitDecode (α := A) s).elim default id
  have hg : IsPolyTime g := PolyRaw.decodeElim GoodCode.canon GoodCode.dec PolyRaw.id default
  exact PolyRaw.of_decoder hg (fun a => by simp [g]) h

private theorem rf {f : A → B × C} (hf : PolyRaw f) : PolyRaw (fun a => (f a).1) :=
    hf.comp PolyRaw.fst
private theorem rs {f : A → B × C} (hf : PolyRaw f) : PolyRaw (fun a => (f a).2) :=
    hf.comp PolyRaw.snd
private theorem add {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a + g a :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw
private theorem mul {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => f a * g a :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw
private theorem len {l : A → List B} (h : PolyRaw l) : PolyRaw fun a => (l a).length :=
    h.comp PolyRaw.length
private theorem getB {l : A → List Bool} {i : A → ℕ} (hl : PolyRaw l) (hi : PolyRaw i) :
    PolyRaw fun a => (l a).getD (i a) false := by
  refine ((hl.pair hi).comp (PolyRaw.dropTakeOne.comp (raw_of_time (PolyTime.headD false)))).congr
      ?_
  intro a
  cases h : (l a)[i a]? <;> simp [List.getD_eq_getElem?_getD, List.take_one, h]

open Classical in
/-- Polynomial-time evaluation of a predicate on canonically encoded data. -/
abbrev Test (P : A → Prop) := PolyRaw (fun a => decide (P a))

private theorem test_of {P : A → Prop} {f : A → Bool} (hf : PolyRaw f) (h : ∀ a, f a = true ↔ P a) :
    Test P := by
  classical
  exact hf.congr fun a => Bool.eq_iff_iff.mpr ((h a).trans (iff_of_eq decide_eq_true_eq).symm)
private theorem tall {l : A → List B} {P : A → B → Prop} (hl : PolyRaw l) (h : Test fun p :
    A × B => P p.1 p.2) :
    Test fun a => ∀ b ∈ l a, P a b := by
  classical
  let andAll := fun z : List Bool => z.foldl (· && ·) true
  have andSpec (bs : List Bool) (b : Bool) : bs.foldl (· && ·) b = (b && bs.all id) := by
    induction bs generalizing b with
    | nil => simp
    | cons a bs ih => simp [ih, Bool.and_assoc]
  have ha : PolyRaw andAll := by
    have t := PolyTime.foldl (fun p :
        Bool × Bool => p.1 && p.2) PolyTime.band 0 (fun a b => by simp [PolyTime.len_bool])
    refine raw_of_time (PolyTime.of_eq ((PolyTime.pair PolyTime.polyId (PolyTime.const true)).comp
        t) ?_)
    intro z
    change z.foldl (fun s a => a && s) true = z.foldl (· && ·) true
    simp only [Bool.and_comm]
  apply test_of ((PolyRaw.listMap (f := fun a b => decide (P a b)) hl h).comp ha)
  intro a
  simp [andAll, andSpec, List.all_eq_true]

private theorem tand {P Q : A → Prop} (h : Test P) (k : Test Q) : Test fun a => P a ∧ Q a := by
  classical
  exact test_of (PolyRaw.boolOp Bool.and h k) (fun a => by simp)
private theorem tnot {P : A → Prop} (h : Test P) : Test fun a => ¬ P a := by
  classical
  exact test_of (PolyRaw.boolOp (fun b _ => !b) h (PolyRaw.const false)) (fun a => by simp)
private theorem tex {l : A → List B} {P : A → B → Prop} (hl : PolyRaw l) (h : Test fun p :
    A × B => P p.1 p.2) :
    Test fun a => ∃ b ∈ l a, P a b := by
  simpa only [not_forall, exists_prop, not_not] using tnot (tall (P :=
      fun a b => ¬P a b) hl (tnot h))
private theorem timp {P Q : A → Prop} (h : Test P) (k : Test Q) : Test fun a => P a → Q a := by
  simpa only [not_and, not_not] using tnot (tand h (tnot k))
private theorem tiff {P Q : A → Prop} (h : Test P) (k : Test Q) : Test fun a => P a ↔ Q a := by
  simpa only [iff_iff_implies_and_implies] using tand (timp h k) (timp k h)
private theorem eqN {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a = g a :=
  test_of ((hf.pair hg).comp PolyRaw.natEq) (fun _ => by simp)
private theorem ltN {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : Test fun a => f a < g a :=
  test_of ((hf.pair hg).comp PolyRaw.natLt) (fun _ => by simp)
private theorem memN {l : A → List ℕ} {u : A → ℕ} (hl : PolyRaw l) (hu : PolyRaw u) :
    Test fun a => u a ∈ l a := by
  simpa only [exists_eq_right] using tex (P :=
      fun a b => b = u a) hl (eqN PolyRaw.snd (PolyRaw.fst.comp hu))
private theorem arc {l : A → Edges} {u v : A → ℕ} (hl : PolyRaw l) (hu : PolyRaw u) (hv :
    PolyRaw v) :
    Test fun a => (u a, v a) ∈ l a := by
  have he := tex (P := fun a p => p.1 = u a ∧ p.2 = v a) hl
    (tand (eqN (rf PolyRaw.snd) (PolyRaw.fst.comp hu)) (eqN (rs PolyRaw.snd) (PolyRaw.fst.comp hv)))
  simpa only [Prod.exists, exists_and_left, exists_eq_right, exists_eq_left, and_assoc,
      and_left_comm, and_comm] using he
private theorem nodup {l : A → List ℕ} (hl : PolyRaw l) : Test fun a => (l a).Nodup := by
  classical
  have t := tall (l := fun a => (l a).zipIdx) (P :=
      fun a p => ∀ q ∈ (l a).zipIdx, p.1 = q.1 → p.2 = q.2)
    (hl.comp PolyRaw.zipIdx) (tall (l := fun p : A × (ℕ × ℕ) => (l p.1).zipIdx) (P :=
        fun p q => p.2.1 = q.1 → p.2.2 = q.2) ((PolyRaw.fst.comp hl).comp PolyRaw.zipIdx)
      (timp (eqN (rf (rs PolyRaw.fst)) (rf PolyRaw.snd)) (eqN (rs (rs PolyRaw.fst)) (rs
          PolyRaw.snd))))
  apply t.congr
  intro a
  apply congrArg (fun p : Prop => decide p)
  apply propext
  simp only [List.forall_mem_zipIdx', List.nodup_iff_injective_getElem, Function.Injective,
      Fin.ext_iff, Fin.forall_iff]

end ReplyOps


namespace ReplyOps
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private theorem prodSize (l : List ℕ) (a : ℕ) :
    (l.foldl (· * ·) a).size ≤ a.size + (bitEncode l).length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have h := ih (a * b)
    have hab : (a * b).size ≤ a.size + b.size := Nat.size_le.mpr (by
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b))
    rw [List.foldl_cons, PolyTime.len_cons, BinaryNatEncoding.length_bitEncode]
    omega

private theorem factorialLen : PolyRaw (fun l : List ℕ => l.length.factorial) := by
  have hprod := PolyRaw.foldl (f := fun p :
      ℕ × ℕ => p.1 * p.2) BinaryNatArith.natMul_raw Polynomial.X
    (fun c l => by simp only [Polynomial.eval_X, PolyTime.len_pair,
        BinaryNatEncoding.length_bitEncode];
                   have h := prodSize l c; omega)
  have hr := PolyRaw.listMap (f := fun (_ : List ℕ) (i :
      ℕ) => i + 1) PolyRaw.rangeLength (PolyRaw.snd.comp PolyRaw.succ)
  apply (((PolyRaw.const 1).pair hr).comp hprod).congr
  intro l
  suffices ∀ n : ℕ, ((List.range n).map (fun i => i + 1)).foldl (· * ·) 1 = n.factorial from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, Nat.factorial_succ, Nat.mul_comm]

private theorem clog_size (k : ℕ) (h : 0 < k) : Nat.clog 2 k = (k-1).size := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have ht := Nat.lt_size_self (k-1)
    omega
  · apply Nat.size_le.mpr
    have ht := Nat.le_pow_clog (by decide : 1 < 2) k
    omega

private theorem rawWidth : PolyRaw (fun a : ℕ => outputWidth a) := by
  have h₂ : PolyRaw (fun a : ℕ => 2 * a) := mul (PolyRaw.const 2) PolyRaw.id
  have h₄ : PolyRaw (fun a : ℕ => (2 * a)^4) :=
    (mul (mul h₂ h₂) (mul h₂ h₂)).congr (fun a => by ring)
  have hp := ((mul (PolyRaw.const 2) h₄).pair (PolyRaw.const 1)).comp BinaryNatArith.natSub_raw
  have hs : PolyRaw (fun n : ℕ => n.size) :=
    ((PolyRaw.of_nat PolyTime.natBits).comp PolyRaw.length).congr (fun n =>
        BinaryNatEncoding.length_encodeNat n)
  apply (hp.comp hs).congr
  intro a
  by_cases ha : a = 0
  · subst a; rfl
  · exact (clog_size _ (by positivity)).symm

private theorem rawDomain : PolyRaw Domain := by
  unfold Domain
  exact add (mul (PolyRaw.const 4) (mul (PolyRaw.const 2) (mul PolyRaw.id PolyRaw.id)))
      (PolyRaw.const 1)

private theorem widthRange : PolyRaw (fun l :
    List ℕ => List.range (outputWidth l.length.factorial)) := by
  apply PolyRaw.range (factorialLen.comp rawWidth) (5 + 4 * Polynomial.X * Polynomial.X)
  intro l
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  have h := PolyRaw.length_le_encode_list l
  exact (width_bound l.length).trans (by nlinarith [Nat.mul_self_le_mul_self h])

private theorem domainRange : PolyRaw (fun l : List ℕ => List.range (Domain l.length)) := by
  apply PolyRaw.range (PolyRaw.length.comp rawDomain) (8 * Polynomial.X * Polynomial.X + 1)
  intro l
  simp only [Domain, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
  have h := PolyRaw.length_le_encode_list l
  nlinarith [Nat.mul_self_le_mul_self h]

variable {A : Type} [BitstringEncoding A]

private theorem rawRows {r : A → List Bool} {j : A → ℕ} {v : A → List ℕ} (hr : PolyRaw r) (hj :
    PolyRaw j) (hv : PolyRaw v) :
    PolyRaw (fun a => readRows (r a) (j a) (Domain (v a).length) (outputWidth (v
        a).length.factorial)) := by
  unfold readRows rowOffset
  have hd := (len hv).comp rawDomain
  have hw := (hv.comp factorialLen).comp rawWidth
  have hoff := mul (add (add (mul hw hd) hw) hw) hj
  apply PolyRaw.listMap (hv.comp widthRange)
  apply PolyRaw.pair
  · apply PolyRaw.listMap (PolyRaw.fst.comp (hv.comp domainRange))
    exact getB (PolyRaw.fst.comp (PolyRaw.fst.comp hr))
      (add (add PolyRaw.snd (mul (PolyRaw.fst.comp (PolyRaw.fst.comp hd)) (rs PolyRaw.fst)))
        (PolyRaw.fst.comp (PolyRaw.fst.comp hoff)))
  · apply PolyRaw.pair
    · exact getB (PolyRaw.fst.comp hr)
        (add (add (PolyRaw.fst.comp (mul hw hd)) PolyRaw.snd) (PolyRaw.fst.comp hoff))
    · exact getB (PolyRaw.fst.comp hr)
        (add (add (PolyRaw.fst.comp (add (mul hw hd) hw)) PolyRaw.snd) (PolyRaw.fst.comp hoff))

end ReplyOps


namespace ReplyOps
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
variable {A : Type} [BitstringEncoding A]

private theorem bool_of_test {P : A → Prop} {f : A → Bool} (hp : Test P) (h :
    ∀ a, f a = true ↔ P a) : PolyRaw f := by
  classical
  exact hp.congr fun a => Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (h a).symm)

private theorem rawEnds {n : A → ℕ} {es : A → Edges} (hn : PolyRaw n) (he : PolyRaw es) :
    PolyRaw fun a => ends (n a) (es a) := by
  have ok : Test fun p : A × (ℕ × ℕ) => p.2.1 < n p.1 ∧ p.2.2 < n p.1 :=
    tand (ltN (rf PolyRaw.snd) (PolyRaw.fst.comp hn)) (ltN (rs PolyRaw.snd) (PolyRaw.fst.comp hn))
  let f := fun (a : A) (p : ℕ × ℕ) => if p.1 < n a ∧ p.2 < n a then [p.1, p.2] else []
  have hf : PolyRaw (fun p : A × (ℕ × ℕ) => f p.1 p.2) :=
    (PolyRaw.ite ok (PolyRaw.cons (rf PolyRaw.snd) (PolyRaw.singleton (rs PolyRaw.snd)))
        PolyRaw.nil).congr
      fun p => by by_cases h : p.2.1 < n p.1 ∧ p.2.2 < n p.1 <;> simp [f, h]
  apply (PolyRaw.listFlatMap he hf).congr
  intro a
  unfold ends
  induction es a with
  | nil => rfl
  | cons p ps ih => by_cases h : p.1 < n a ∧ p.2 < n a <;> simp [f, h, ih]

private theorem namesTest {n : A → ℕ} {es : A → Edges} {v : A → List ℕ}
    (hn : PolyRaw n) (he : PolyRaw es) (hv : PolyRaw v) :
        Test (fun a => Names (n a) (es a) (v a)) := by
  unfold Names
  have hx := rawEnds hn he
  exact tand (nodup hv) (tand (tall hv (memN (PolyRaw.fst.comp hx) PolyRaw.snd))
    (tall hx (memN (PolyRaw.fst.comp hv) PolyRaw.snd)))

private theorem blockTest {n : A → ℕ} {es t : A → Edges} (hn : PolyRaw n) (he : PolyRaw es) (ht :
    PolyRaw t) :
    Test fun a => blockOK (n a) (es a) (t a) := by
  unfold blockOK
  refine tand (namesTest hn he (PolyRaw.listMap ht (rf PolyRaw.snd))) (tand
    (namesTest hn he (PolyRaw.listMap ht (rs PolyRaw.snd))) (tall ht (tall (PolyRaw.fst.comp ht)
        ?_)))
  exact tiff (arc (PolyRaw.fst.comp (PolyRaw.fst.comp he)) (rf (rs PolyRaw.fst)) (rf PolyRaw.snd))
    (arc (PolyRaw.fst.comp (PolyRaw.fst.comp he)) (rs (rs PolyRaw.fst)) (rs PolyRaw.snd))

private theorem rawBlockWord {es t : A → Edges} (he : PolyRaw es) (ht : PolyRaw t) :
    PolyRaw fun a => blockWord (es a) (t a) := by
  unfold blockWord
  apply PolyRaw.append <;> apply PolyRaw.listFlatMap ht <;> apply PolyRaw.listMap (PolyRaw.fst.comp
      ht)
  · exact bool_of_test (arc (PolyRaw.fst.comp (PolyRaw.fst.comp he)) (rf (rs PolyRaw.fst)) (rf
      PolyRaw.snd))
      (fun _ => by simp)
  · exact (PolyRaw.pair (rs (rs PolyRaw.fst)) (rf PolyRaw.snd)).comp PolyRaw.natEq

private theorem rawSide {es fs : A → Edges} {b : A → Bool} (he : PolyRaw es) (hf : PolyRaw fs) (hb :
    PolyRaw b) :
    PolyRaw fun a => side (es a) (fs a) (b a) := PolyRaw.ite hb hf he

private theorem rawWord {es fs : A → Edges} {cs : A → List Component} (he : PolyRaw es) (hf :
    PolyRaw fs) (hc : PolyRaw cs) :
    PolyRaw fun a => tupleWord (es a) (fs a) (cs a) := PolyRaw.cons (PolyRaw.const false)
    (PolyRaw.listFlatMap hc (rawBlockWord (rawSide (PolyRaw.fst.comp he) (PolyRaw.fst.comp hf) (rf
        PolyRaw.snd)) (rs PolyRaw.snd)))

private theorem goodTest {n : A → ℕ} {es fs : A → Edges} {cs : A → List Component}
    (hn : PolyRaw n) (he : PolyRaw es) (hf : PolyRaw fs) (hc : PolyRaw cs) :
        Test fun a => goodComponents (n a) (es a) (fs a) (cs a) := by
  unfold goodComponents
  exact tand (eqN (len hc) (PolyRaw.const 4)) (tall hc (blockTest (PolyRaw.fst.comp hn)
    (rawSide (PolyRaw.fst.comp he) (PolyRaw.fst.comp hf) (rf PolyRaw.snd)) (rs PolyRaw.snd)))

private theorem tbranch {P Q R : A → Prop} [DecidablePred P] (hp : Test P) (hq : Test Q) (hr :
    Test R) :
    Test fun a => if P a then Q a else R a := by
  classical
  exact test_of (PolyRaw.ite hp hq hr) (fun a => by by_cases h : P a <;> simp [h])

/-- The decoded graph instance, public bit string and Merlin reply. -/
abbrev Input := Instance × List Bool × Reply

/-- The entire typed reply predicate is checkable in polynomial time. -/
theorem replyTest : Test (fun a : Input => replyOK a.1 a.2.1 a.2.2) := by
  have i := PolyRaw.fst (α := Instance) (β := List Bool × Reply)
  have r := rf (PolyRaw.snd (α := Instance) (β := List Bool × Reply))
  have c := rs (PolyRaw.snd (α := Instance) (β := List Bool × Reply))
  have n := rf i
  have es := rf (rs i)
  have fs := rs (rs i)
  have vs := rf c
  have ws := rf (rs c)
  have j := rf (rs (rs c))
  have cs := rs (rs (rs c))
  have hc := ((rawRows r j vs).pair (rawWord es fs cs)).comp (raw_of_time polyCheckAffine)
  have he : Test (fun a : Input => a.2.2.2.2.2 = []) := by
    simpa only [List.length_eq_zero_iff] using eqN (len cs) (PolyRaw.const 0)
  unfold replyOK
  exact tand (namesTest n es vs) (tand (namesTest n fs ws) (tand (ltN j (PolyRaw.const 8))
    (tbranch (eqN (len vs) (len ws)) (tand (goodTest n es fs cs) (test_of hc (fun _ =>
        Iff.rfl))) he)))

end ReplyOps


open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph (length_encode_list_le
    size_decodeNat_le)

private theorem name_lt {n : ℕ} {es : Edges} {l : List ℕ} (h : Names n es l) {u : ℕ} (hu : u ∈ l) :
    u < n := by
  obtain ⟨e, he⟩ := names_present h
  rw [← he] at hu
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  exact (e i).val.isLt

/-- The polynomial bound on the bit length of Merlin’s reply. -/
noncomputable def replyPoly : Polynomial ℕ := Polynomial.C 1000 * (Polynomial.X + 1) ^ 2

/-- Every valid typed reply fits the fixed quadratic bound on its encoded length. -/
theorem reply_bound {x r : List Bool} {i : Instance} {c : Reply}
    (hx : bitDecode x = some i) (h : replyOK i r c) :
        (bitEncode c).length ≤ replyPoly.eval x.length := by
  obtain ⟨n, es, fs⟩ := i
  obtain ⟨vs, ws, j, cs⟩ := c
  obtain ⟨hnv, hnw, hj, hc⟩ := h
  dsimp only at hnv hnw hj hc
  have hcs : cs.length ≤ 4 ∧ ∀ b ∈ cs, blockOK n (side es fs b.1) b.2 := by
    split at hc
    · exact ⟨hc.1.1.le, hc.1.2⟩
    · simp [hc]
  obtain ⟨N, z, hz, hN, hz'⟩ := decoded_pair_parts hx
  have bits : n.size ≤ x.length + 1 := by
    have he := size_decodeNat_le N
    rw [Option.some.inj hN] at he
    rw [hz, List.length_append, length_delimit]; omega
  have eLen : es.length ≤ x.length := decoded_middle_list_length_le hx
  have fLen : fs.length ≤ x.length := by
    have b := decoded_snd_list_length_le hz'
    rw [hz, List.length_append]; omega
  let t := x.length
  have nameLen {g : Edges} {l : List ℕ} (hg : g.length ≤ t) (hn : Names n g l) : l.length ≤ 2 * t :=
    (names_length hn).le.trans ((active_card_le n g).trans (Nat.mul_le_mul_left _ hg))
  have nameBits {g : Edges} {l : List ℕ} (hg : g.length ≤ t) (hn : Names n g l) :
      (bitEncode l).length ≤ (2 * t) * (2 * (t + 1) + 1) :=
    (list_nat_encode_length_le l (t + 1) (fun _ hu =>
        (Nat.size_le_size (name_lt hn hu).le).trans bits)).trans
      (Nat.mul_le_mul_right _ (nameLen hg hn))
  have vBits := nameBits eLen hnv
  have wBits := nameBits fLen hnw
  let blockCap := 3 + 2 * t * (2 * (3 * (t + 1) + 1) + 1)
  have bb (b : Component) (hb : b ∈ cs) : (bitEncode b).length ≤ blockCap := by
    obtain ⟨flag, tab⟩ := b
    obtain ⟨ha, hb', -⟩ := hcs.2 (flag, tab) hb
    have sideLen : (side es fs flag).length ≤ t := by cases flag <;> first | exact eLen | exact fLen
    have tabLen : tab.length ≤ 2 * t := by simpa using nameLen sideLen ha
    have bytes := length_encode_list_le (3 * (t + 1) + 1) tab (fun p hp => by
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have u := (Nat.size_le_size (name_lt ha (List.mem_map_of_mem (f :=
          Prod.fst) hp)).le).trans bits
      have v := (Nat.size_le_size (name_lt hb' (List.mem_map_of_mem (f :=
          Prod.snd) hp)).le).trans bits
      dsimp only [t]; omega)
    have tb := bytes.trans (Nat.mul_le_mul_right _ tabLen)
    rw [PolyTime.len_pair, PolyTime.len_bool]; dsimp [blockCap]; omega
  have csBits := (length_encode_list_le blockCap cs bb).trans (Nat.mul_le_mul_right _ hcs.1)
  have jBits : j.size ≤ 3 := Nat.size_le.mpr hj
  simp only [PolyTime.len_pair, BinaryNatEncoding.length_bitEncode, replyPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
  dsimp only [blockCap, t] at vBits wBits csBits
  nlinarith

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal
