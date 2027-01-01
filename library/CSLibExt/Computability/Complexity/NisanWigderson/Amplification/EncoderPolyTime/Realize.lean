/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Loop

/-!
# Polynomial-time realizers on raw bit strings

A *realizer* of a map $f : \alpha \to \beta$ between types with explicit bit-string codes is a
polynomial-time map $F$ on raw bit strings with $F(\mathrm{code}(a)) = \mathrm{code}(f(a))$. Natural
numbers are coded in unary, Booleans as one bit, pairs as the self-delimiting code of the first
component followed by the code of the second, bit strings by themselves, and lists of numbers as
the concatenation of the self-delimiting codes of their entries. Since numbers are unary, every
number that a polynomial-time computation handles has polynomial size, and arithmetic reduces to
counting.

This file proves that realizable maps are closed under composition, pairing, projections,
constants and case distinction, that the unary successor, predecessor and zero test are realizable,
and the main tool: a bounded loop. If the initial state, the number of rounds and the round map are
realizable, and every round lengthens the code of the state by at most a realizable allowance, then
running the rounds is realizable. The loop machine checks the allowance at every round and stops
growing on any input that breaks it, which keeps it polynomial-time on every raw input.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§1.5,
  Definition 1.20)][arora2007complexity]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification.PolyKit

open MetaMathlibExt MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.NisanWigderson.SeedList (polyId polyLenLe polyIteP)

set_option autoImplicit false

/-- **Bit-string codes.** A code of a type $\alpha$: a map from $\alpha$ to bit strings. -/
class Enc (α : Type) where
  /-- The code of an element. -/
  enc : α → List Bool

export Enc (enc)

/-- **Unary numbers.** A natural number $n$ is coded by $n$ true bits. -/
instance instEncNat : Enc ℕ := ⟨fun n => List.replicate n true⟩

/-- **Booleans.** A Boolean is coded by itself as a one-bit string. -/
instance instEncBool : Enc Bool := ⟨fun b => [b]⟩

/-- **Pairs.** A pair is coded by the self-delimiting code of its first component followed by the
code of its second component. -/
instance instEncProd {α β : Type} [Enc α] [Enc β] : Enc (α × β) :=
  ⟨fun x => delimit (enc x.1) ++ enc x.2⟩

/-- **Bit strings.** A bit string is coded by itself. -/
instance instEncListBool : Enc (List Bool) := ⟨id⟩

/-- **Lists of numbers.** A list of numbers is coded by the concatenation of the self-delimiting
unary codes of its entries. -/
instance instEncListNat : Enc (List ℕ) := ⟨fun l => (l.map fun x => delimit (enc x)).flatten⟩

/-- **Code of a number.** The code of $n$ is $n$ true bits. -/
@[simp] theorem enc_nat (n : ℕ) : enc n = List.replicate n true := rfl

/-- **Code of a Boolean.** The code of $b$ is the one-bit string $[b]$. -/
@[simp] theorem enc_bool (b : Bool) : enc b = [b] := rfl

/-- **Code of a pair.** The code of a pair is the self-delimiting code of its first component
followed by the code of its second. -/
@[simp] theorem enc_prod {α β : Type} [Enc α] [Enc β] (x : α × β) :
    enc x = delimit (enc x.1) ++ enc x.2 := rfl

/-- **Code of a bit string.** A bit string is its own code. -/
@[simp] theorem enc_bits (l : List Bool) : enc l = l := rfl

/-- **Code of the empty list.** The empty list of numbers has the empty code. -/
@[simp] theorem enc_listNat_nil : enc ([] : List ℕ) = [] := rfl

/-- **Code of a cons.** The code of $x :: l$ is the self-delimiting code of $x$ followed by the code
of $l$. -/
@[simp] theorem enc_listNat_cons (x : ℕ) (l : List ℕ) :
    enc (x :: l) = delimit (enc x) ++ enc l := rfl

/-- **Length of the code of a number.** The code of $n$ has length $n$. -/
theorem length_enc_nat (n : ℕ) : (enc n).length = n := by simp

/-- **Length of the code of a pair.** The code of $(x_1, x_2)$ has length
$2|\mathrm{code}(x_1)| + 1 + |\mathrm{code}(x_2)|$. -/
theorem length_enc_prod {α β : Type} [Enc α] [Enc β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := by
  simp [length_delimit]

/-- **Realizable maps.** A map $f : \alpha \to \beta$ is realizable when some polynomial-time map
$F$ on bit strings sends the code of every $a$ to the code of $f(a)$. -/
def Re {α β : Type} [Enc α] [Enc β] (f : α → β) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ a, F (enc a) = enc (f a)

variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

/-- **Realizers from raw maps.** A polynomial-time map $F$ on bit strings with
$F(\mathrm{code}(a)) = \mathrm{code}(f(a))$ for all $a$ realizes $f$. -/
theorem Re.of_raw {f : α → β} {F : List Bool → List Bool} (hF : IsPolyTime F)
    (h : ∀ a, F (enc a) = enc (f a)) : Re f := ⟨F, hF, h⟩

/-- **A realizable map on bit strings is polynomial-time.** -/
theorem Re.isPolyTime {f : List Bool → List Bool} (hf : Re f) : IsPolyTime f := by
  obtain ⟨F, hF, e⟩ := hf
  have : F = f := funext e
  exact this ▸ hF

/-- **The identity is realizable.** -/
theorem Re.id : Re (fun a : α => a) := ⟨_root_.id, polyId, fun _ => rfl⟩

/-- **Realizable maps compose.** If $f$ and $g$ are realizable, so is $a \mapsto g(f(a))$. -/
theorem Re.comp {f : α → β} {g : β → γ} (hg : Re g) (hf : Re f) : Re (fun a => g (f a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨G ∘ F, hF.comp hG, fun a => by simp [eF, eG]⟩

/-- **Constants are realizable.** -/
theorem Re.const (b : β) : Re (fun _ : α => b) := ⟨fun _ => enc b, polyConst _, fun _ => rfl⟩

/-- **Pairing is realizable.** If $f$ and $g$ are realizable, so is $a \mapsto (f(a), g(a))$. -/
theorem Re.pair {f : α → β} {g : α → γ} (hf : Re f) (hg : Re g) : Re (fun a => (f a, g a)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  exact ⟨fun s => delimit (F s) ++ G s, polyPack hF hG, fun a => by simp [eF, eG]⟩

/-- **The first projection is realizable.** -/
theorem Re.fst' : Re (fun p : β × γ => p.1) :=
  ⟨firstFrame, polyFirstFrame, fun p => by simp⟩

/-- **The second projection is realizable.** -/
theorem Re.snd' : Re (fun p : β × γ => p.2) :=
  ⟨afterFrame, polyAfterFrame, fun p => by simp⟩

/-- **First components are realizable.** If $f$ is realizable, so is $a \mapsto f(a)_1$. -/
theorem Re.fst {f : α → β × γ} (hf : Re f) : Re (fun a => (f a).1) := Re.fst'.comp hf

/-- **Second components are realizable.** If $f$ is realizable, so is $a \mapsto f(a)_2$. -/
theorem Re.snd {f : α → β × γ} (hf : Re f) : Re (fun a => (f a).2) := Re.snd'.comp hf

/-- **Case distinction is realizable.** If the test $b$ and the maps $f$, $g$ are realizable, so is
$a \mapsto$ (if $b(a)$ then $f(a)$ else $g(a)$). -/
theorem Re.ite {b : α → Bool} {f g : α → β} (hb : Re b) (hf : Re f) (hg : Re g) :
    Re (fun a => if b a then f a else g a) := by
  obtain ⟨B, hB, eB⟩ := hb
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨fun s => if (B s).headD false then F s else G s, polyIte (polyHead hB) hF hG, ?_⟩
  intro a
  simp only [eB, enc_bool, List.headD_cons, eF, eG]
  cases b a <;> rfl

/-- **The successor is realizable.** -/
theorem Re.succ' : Re (fun n : ℕ => n + 1) := by
  refine ⟨fun s => _root_.id s ++ (fun _ => [true]) s, polyAppend polyId (polyConst _), ?_⟩
  intro n
  simp [List.replicate_succ']

/-- **The predecessor is realizable.** The map $n \mapsto n - 1$ (truncated at $0$) is realizable.
-/
theorem Re.pred' : Re (fun n : ℕ => n - 1) :=
  ⟨List.tail, polyTail, fun n => by simp [List.tail_replicate]⟩

/-- **The zero test is realizable.** -/
theorem Re.isZero' : Re (fun n : ℕ => decide (n = 0)) := by
  refine ⟨(fun b => [b]) ∘ List.isEmpty, polyIsEmpty.comp isPolyTime_singleton, ?_⟩
  intro n
  cases n <;> simp [List.replicate_succ]

/-- **Successors of realizable numbers.** If $f$ is realizable, so is $a \mapsto f(a) + 1$. -/
theorem Re.succ {f : α → ℕ} (hf : Re f) : Re (fun a => f a + 1) := Re.succ'.comp hf

/-- **Predecessors of realizable numbers.** If $f$ is realizable, so is $a \mapsto f(a) - 1$. -/
theorem Re.pred {f : α → ℕ} (hf : Re f) : Re (fun a => f a - 1) := Re.pred'.comp hf

/-- **Zero tests of realizable numbers.** If $f$ is realizable, so is the test $f(a) = 0$. -/
theorem Re.isZero {f : α → ℕ} (hf : Re f) : Re (fun a => decide (f a = 0)) := Re.isZero'.comp hf

/-- **Negation is realizable.** If $b$ is realizable, so is $a \mapsto \lnot b(a)$. -/
theorem Re.not {b : α → Bool} (hb : Re b) : Re (fun a => !b a) := by
  have := Re.ite hb (Re.const (α := α) false) (Re.const true)
  refine (funext fun a => ?_ : (fun a => if b a then false else true) = fun a => !b a) ▸ this
  cases b a <;> rfl

/-- **Conjunction is realizable.** If $b$ and $c$ are realizable, so is $a \mapsto b(a) \land c(a)$.
-/
theorem Re.and {b c : α → Bool} (hb : Re b) (hc : Re c) : Re (fun a => b a && c a) := by
  have := Re.ite hb hc (Re.const false)
  refine (funext fun a => ?_ : (fun a => if b a then c a else false) = fun a => b a && c a) ▸ this
  cases b a <;> rfl

/-- **Disjunction is realizable.** If $b$ and $c$ are realizable, so is $a \mapsto b(a) \lor c(a)$.
-/
theorem Re.or {b c : α → Bool} (hb : Re b) (hc : Re c) : Re (fun a => b a || c a) := by
  have := Re.ite hb (Re.const true) hc
  refine (funext fun a => ?_ : (fun a => if b a then true else c a) = fun a => b a || c a) ▸ this
  cases b a <;> rfl

/-- **Exclusive or is realizable.** If $b$ and $c$ are realizable, so is
$a \mapsto b(a) \oplus c(a)$. -/
theorem Re.xor {b c : α → Bool} (hb : Re b) (hc : Re c) : Re (fun a => Bool.xor (b a) (c a)) := by
  have := Re.ite hb (Re.not hc) hc
  refine (funext fun a => ?_ : (fun a => if b a then !c a else c a) =
    fun a => Bool.xor (b a) (c a)) ▸ this
  cases b a <;> cases c a <;> rfl

/-- **Realizability is extensional.** A map equal at every point to a realizable map is realizable.
-/
theorem Re.congr {f g : α → β} (hf : Re f) (h : ∀ a, f a = g a) : Re g :=
  (funext h : f = g) ▸ hf

/-! ### The bounded loop -/

section loop

variable (Fs : List Bool → List Bool)

-- One round on the part after the allowance: the counter, the environment and the state.
private def innerR (r : List Bool) : List Bool :=
  if (firstFrame r).isEmpty then r
  else delimit (firstFrame r).tail ++ (delimit (firstFrame (afterFrame r)) ++ Fs (afterFrame r))

-- One round with the allowance check.
private def clampR (s : List Bool) : List Bool :=
  if (innerR Fs (afterFrame s)).length ≤ (afterFrame s ++ firstFrame s).length then
    delimit (firstFrame s) ++ innerR Fs (afterFrame s)
  else s

variable {Fs}

private theorem polyInnerR (hs : IsPolyTime Fs) : IsPolyTime (innerR Fs) :=
  polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail)
      (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp hs)))

private theorem polyClampR (hs : IsPolyTime Fs) : IsPolyTime (clampR Fs) :=
  polyIteP (polyLenLe (polyAfterFrame.comp (polyInnerR hs))
      (polyAppend polyAfterFrame polyFirstFrame))
    (polyPack polyFirstFrame (polyAfterFrame.comp (polyInnerR hs))) polyId

private theorem firstFrame_clampR (s : List Bool) : firstFrame (clampR Fs s) = firstFrame s := by
  unfold clampR
  split <;> simp

private theorem length_clampR (s : List Bool) :
    (clampR Fs s).length ≤ s.length + (firstFrame s).length + 1 := by
  unfold clampR
  split
  · rename_i h
    simp only [List.length_append] at h
    have := length_frames s
    simp only [List.length_append, length_delimit]
    omega
  · omega

private theorem iter_clampR (s : List Bool) (i : ℕ) :
    firstFrame ((clampR Fs)^[i] s) = firstFrame s ∧
      ((clampR Fs)^[i] s).length ≤ s.length + i * ((firstFrame s).length + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [firstFrame_clampR, ih.1], ?_⟩
    have := length_clampR (Fs := Fs) ((clampR Fs)^[i] s)
    rw [ih.1] at this
    have := ih.2
    rw [Nat.succ_mul]
    omega

private theorem polyIterClampR (hs : IsPolyTime Fs) :
    IsPolyTime (fun s => (clampR Fs)^[(bitEncode s).length + 1] s) := by
  refine IsPolyTime.iterate_of_length_bound (polyClampR hs)
    (Polynomial.X + Polynomial.C 3 * (Polynomial.X + 1) ^ 2) ?_
  intro s i hi
  rw [length_bitEncode_bits] at hi ⊢
  rw [length_bitEncode_bits]
  have h1 := (iter_clampR (Fs := Fs) s i).2
  have h2 : (firstFrame s).length ≤ s.length := by have := length_frames s; omega
  have h3 : i * ((firstFrame s).length + 1) ≤ (3 * s.length + 1) * (s.length + 1) :=
    Nat.mul_le_mul hi (by omega)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one]
  nlinarith

end loop

/-- **Bounded loops are realizable.** Let the number of rounds $N$, an allowance $A$, the initial
state and the round map be realizable, the round map reading the input together with the current
state. If for every input $a$ and every $i < N(a)$ the code of the state after $i + 1$ rounds is
longer than the code of the state after $i$ rounds by at most $A(a)$, then the map sending $a$ to
the state after $N(a)$ rounds is realizable. -/
theorem Re.loop (N A : α → ℕ) (init : α → σ) (step : α → σ → σ) (hN : Re N) (hA : Re A)
    (hinit : Re init) (hstep : Re (fun p : α × σ => step p.1 p.2))
    (hgrow : ∀ a, ∀ i < N a, (enc ((step a)^[i + 1] (init a))).length ≤
      (enc ((step a)^[i] (init a))).length + A a) :
    Re (fun a => (step a)^[N a] (init a)) := by
  obtain ⟨FN, hFN, eN⟩ := hN
  obtain ⟨FA, hFA, eA⟩ := hA
  obtain ⟨Fi, hFi, ei⟩ := hinit
  obtain ⟨Fs, hFs, es⟩ := hstep
  let initR : List Bool → List Bool := fun e => delimit (FA e) ++ (delimit (FN e) ++
    (delimit (_root_.id e) ++ Fi e))
  have hInit : IsPolyTime initR := polyPack hFA (polyPack hFN (polyPack polyId hFi))
  let outR : List Bool → List Bool := fun s => afterFrame (afterFrame (afterFrame s))
  have hOut : IsPolyTime outR := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  refine ⟨outR ∘ (fun s => (clampR Fs)^[(bitEncode s).length + 1] s) ∘ initR,
    (hInit.comp (polyIterClampR hFs)).comp hOut, ?_⟩
  intro a
  -- The legitimate states.
  let st : ℕ → List Bool := fun j => delimit (enc (A a)) ++ (delimit (enc (N a - j)) ++
    (delimit (enc a) ++ enc ((step a)^[j] (init a))))
  have hst : ∀ j < N a, clampR Fs (st j) = st (j + 1) := by
    intro j hj
    have hin : innerR Fs (afterFrame (st j)) = delimit (enc (N a - (j + 1))) ++
        (delimit (enc a) ++ enc ((step a)^[j + 1] (init a))) := by
      have e1 : enc (N a - j) = true :: enc (N a - (j + 1)) := by
        simp only [enc_nat]
        rw [show N a - j = (N a - (j + 1)) + 1 by omega, List.replicate_succ]
      have hx : Fs (delimit (enc a) ++ enc ((step a)^[j] (init a))) =
          enc ((step a)^[j + 1] (init a)) := by
        rw [Function.iterate_succ_apply']
        exact es (a, _)
      simp only [st, afterFrame_delimit, innerR, e1, firstFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.tail_cons, hx]
    unfold clampR
    rw [hin]
    have hg := hgrow a j hj
    have hcond : (delimit (enc (N a - (j + 1))) ++
        (delimit (enc a) ++ enc ((step a)^[j + 1] (init a)))).length ≤
        (afterFrame (st j) ++ firstFrame (st j)).length := by
      simp only [st, afterFrame_delimit, firstFrame_delimit, List.length_append, length_delimit,
        enc_nat, List.length_replicate]
      omega
    rw [ite_eq_left hcond, show firstFrame (st j) = enc (A a) from firstFrame_delimit _ _]
  have hstN : clampR Fs (st (N a)) = st (N a) := by
    have hin : innerR Fs (afterFrame (st (N a))) = afterFrame (st (N a)) := by
      simp [st, innerR]
    unfold clampR
    rw [hin, ite_eq_left (by simp)]
    simp [st]
  have hiter : ∀ j, (clampR Fs)^[j] (st 0) = st (min j (N a)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hj : j < N a
      · rw [hst _ (by omega)]
        congr 1
        omega
      · rw [show min j (N a) = N a by omega, hstN]
        congr 1
        omega
  have h0 : initR (enc a) = st 0 := by
    simp [initR, st, eA, eN, ei]
  simp only [Function.comp_apply]
  rw [h0, hiter]
  have hlen : N a ≤ (bitEncode (st 0)).length + 1 := by
    rw [length_bitEncode_bits]
    simp [st, length_delimit]
    omega
  rw [Nat.min_eq_right hlen]
  simp [outR, st]

end Cslib.Complexity.NisanWigderson.Amplification.PolyKit
