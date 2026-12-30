/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import Mathlib.Tactic

/-!
# Certificates for nested votes

An advice string describes a test, and a witness can make the test accept. Soundness
holds for *every* witness. Completeness only requires one short witness. We use this
asymmetry when concatenating witnesses: a ballot that cannot pass gets an empty string.
-/

@[expose] public section

namespace Cslib.Complexity.AndCompression

open MetaMathlibExt MetaMathlibExt.BitstringEncoding PolynomialEncoding FrameLoop Finset
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)

/-- The strings used for the advice and witness tapes. -/
abbrev Tape := List Bool

variable {A B X W : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding W]

/-- For a type `A` with a bitstring encoding, a default value and polynomial-time decoding,
`decodeD` runs in raw polynomial time by `PolyRaw.of_bits` and `PolyDecode.isPolyTime_decodeD`. -/
theorem raw_decodeD (A : Type) [BitstringEncoding A] [Inhabited A] [PolyDecode A] :
    PolyRaw (decodeD (α := A)) :=
  PolyRaw.of_bits PolyDecode.isPolyTime_decodeD

/-- Counting the `true` entries of a Boolean list takes raw polynomial time. -/
theorem raw_count : PolyRaw (fun l : Tape => l.count true) := by
  have h := PolyRaw.listFlatMap (h := fun l : Tape => l)
    (f := fun _ b => if b then [true] else []) PolyRaw.id
    (PolyRaw.snd.ite (PolyRaw.const [true]) PolyRaw.nil)
  refine (h.comp PolyRaw.length).congr fun l => ?_
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih]

/-- Zipping two arrays of the same length preserves their index order. -/
theorem zip_words {U V : Type} {k : ℕ} (a : Fin k → U) (b : Fin k → V) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn fun i => (a i, b i) := by
  apply List.ext_getElem <;> simp

/-- If each of the `k` entries of an array over a type with a bitstring encoding uses at
most `n` bits, its list encoding uses at most `k * (2 * n + 1)` bits by `length_encode_list_le`. -/
theorem array_bound {k n : ℕ} (a : Fin k → A) (ha : ∀ i, (bitEncode (a i)).length ≤ n) :
    (bitEncode (List.ofFn a)).length ≤ k * (2 * n + 1) := by
  simpa using length_encode_list_le (List.ofFn a) n (by simpa [List.mem_ofFn] using ha)

/-- A uniform, polynomial-time checker on input, advice and witness. -/
structure Check (A : Type) [BitstringEncoding A] where
  run : A × Tape × Tape → Bool
  raw : PolyRaw run

namespace Check

/-- For a checker `V` on a type `A` with a bitstring encoding and a map `e : X → A`, there
exists an advice tape of length at most `q` common to all `x : X`. With that advice on input
`e x`, if `P x` holds there exists an accepting witness of length at most `q`, and acceptance
with any witness, regardless of length, implies `P x`. -/
def Handles (V : Check A) (q : ℕ) (e : X → A) (P : X → Prop) : Prop :=
  ∃ a : Tape, a.length ≤ q ∧ ∀ x, (P x → ∃ w : Tape, w.length ≤ q ∧ V.run (e x, a, w)) ∧
    ∀ w, V.run (e x, a, w) → P x

/-- An upper bound for either tape after wrapping one level around a check with bound `q`.
`u` bounds field sizes and the number of checks at this level. -/
def cost {R : Type} [Semiring R] (u q : R) := 16 * (u + 1) * (q + 1)

/-- Replacing the certified predicate by a pointwise equivalent one. -/
theorem Handles.congr {V : Check A} {q : ℕ} {e : X → A} {P Q : X → Prop}
    (h : V.Handles q e P) (he : ∀ x, P x ↔ Q x) : V.Handles q e Q := by
  rwa [← funext (fun x => propext (he x))]

/-- A checker with no further obligations. -/
def doneCheck (A : Type) [BitstringEncoding A] : Check A := ⟨fun _ => true, PolyRaw.const true⟩

/-- The final check accepts every input with empty advice and witness. -/
theorem done_handles (e : X → A) : (doneCheck A).Handles 0 e (fun _ => True) := by
  exact ⟨[], le_rfl, fun _ => ⟨fun _ => ⟨[], le_rfl, rfl⟩, fun _ _ => trivial⟩⟩

/-- Given an encoded input type `A`, inhabited advice and witness types `B` and `W` with
polynomial-time decoding, a raw polynomial-time test `ok` on `A × B × W` and a checker `V`
on `A × W`, read the advice and witness as fields paired with tapes. Accept exactly when the
input and fields pass `ok` and `V` accepts the input and witness field with the remaining tapes. -/
def guess [Inhabited B] [PolyDecode B] [Inhabited W] [PolyDecode W]
    (V : Check (A × W)) {ok : A × B × W → Bool} (hok : PolyRaw ok) : Check A where
  run p :=
    let a := decodeD (α := B × Tape) p.2.1
    let w := decodeD (α := W × Tape) p.2.2
    ok (p.1, a.1, w.1) && V.run ((p.1, w.1), a.2, w.2)
  raw := by
    have ha : PolyRaw (fun p : A × Tape × Tape => decodeD (α := B × Tape) p.2.1) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp (raw_decodeD _)
    have hw : PolyRaw (fun p : A × Tape × Tape => decodeD (α := W × Tape) p.2.2) :=
      (PolyRaw.snd.comp PolyRaw.snd).comp (raw_decodeD _)
    exact PolyRaw.boolOp (· && ·)
      ((PolyRaw.fst.pair ((ha.comp PolyRaw.fst).pair (hw.comp PolyRaw.fst))).comp hok)
      (((PolyRaw.fst.pair (hw.comp PolyRaw.fst)).pair
        ((ha.comp PolyRaw.snd).pair (hw.comp PolyRaw.snd))).comp V.raw)

private theorem field_bound {u q : ℕ} {a : A} {s : Tape} (ha : (bitEncode a).length ≤ u)
    (hs : s.length ≤ q) : (bitEncode (a, s)).length ≤ cost u q := by
  rw [PolyRaw.encode_pair, List.length_append, length_delimit, length_bitEncode_bits]
  unfold cost
  nlinarith

/-- Let `A` have a bitstring encoding and let `B` and `W` be inhabited types with polynomial-time
decoding. Let `ok` on `A × B × W` run in raw polynomial time. Suppose `V` handles `Q (x, y)` on
inputs `(e x, c y)` with bound `q`. Fix `b : B` such that `b` and every `c y` each encode in at
most `u` bits. If for every `x, w`, `ok (e x, b, w)` holds exactly when there exists `y` with
`w = c y` and `P x y`, then the guessing checker handles `∃ y, P x y ∧ Q (x, y)` on inputs
`e x` with bound `cost u q`. -/
theorem guess_handles [Inhabited B] [PolyDecode B] [Inhabited W] [PolyDecode W]
    {V : Check (A × W)} {ok : A × B × W → Bool} (hok : PolyRaw ok)
    {Y : Type} {q u : ℕ} {e : X → A} (c : Y → W) {P : X → Y → Prop} {Q : X × Y → Prop}
    (h : V.Handles q (fun p : X × Y => (e p.1, c p.2)) Q)
    (b : B) (hb : (bitEncode b).length ≤ u) (hc : ∀ y, (bitEncode (c y)).length ≤ u)
    (hs : ∀ x w, ok (e x, b, w) ↔ ∃ y, w = c y ∧ P x y) :
    (V.guess hok).Handles (cost u q) e (fun x => ∃ y, P x y ∧ Q (x,y)) := by
  obtain ⟨a, ha, hv⟩ := h
  refine ⟨bitEncode (b, a), field_bound hb ha, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hq⟩
    obtain ⟨w, hw, he⟩ := (hv (x,y)).1 hq
    refine ⟨bitEncode (c y, w), field_bound (hc y) hw, ?_⟩
    simp only [guess, decodeD_bitEncode, Bool.and_eq_true]
    exact ⟨(hs x _).mpr ⟨y, rfl, hy⟩, he⟩
  · intro w hw
    simp only [guess, decodeD_bitEncode, Bool.and_eq_true] at hw
    obtain ⟨y, he, hy⟩ := (hs x _).mp hw.1
    exact ⟨y, hy, (hv (x,y)).2 _ (by simpa only [he] using hw.2)⟩

/-- Count the witnesses in order. The advice supplies both the threshold and one
subtest per position, so a witness cannot repeat a successful ballot. -/
def batch (V : Check A) : Check A where
  run p :=
    let a := decodeD (α := ℕ × List Tape) p.2.1
    let w := decodeD (α := List Tape) p.2.2
    decide (w.length = a.2.length) &&
      decide (a.1 ≤ ((a.2.zip w).map fun z => V.run (p.1, z)).count true)
  raw := by
    have ha : PolyRaw (fun p : A × Tape × Tape => decodeD (α := ℕ × List Tape) p.2.1) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp (raw_decodeD _)
    have hw : PolyRaw (fun p : A × Tape × Tape => decodeD (α := List Tape) p.2.2) :=
      (PolyRaw.snd.comp PolyRaw.snd).comp (raw_decodeD _)
    have hl := ha.comp PolyRaw.snd
    have hz := (hl.pair hw).comp PolyRaw.zip
    have hm := PolyRaw.listMap (f := fun p z => V.run (p.1, z)) hz
      (((PolyRaw.fst.comp PolyRaw.fst).pair PolyRaw.snd).comp V.raw)
    have hle : PolyRaw (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := BinaryNatArith.natLe_raw
    exact PolyRaw.boolOp (· && ·)
      (((hw.comp PolyRaw.length).pair (hl.comp PolyRaw.length)).comp PolyRaw.natEq)
      (((ha.comp PolyRaw.fst).pair (hm.comp raw_count)).comp hle)

private theorem batch_iff {k : ℕ} (V : Check A) (x : A) (r : ℕ) (a : Fin k → Tape) (w : Tape) :
    V.batch.run (x, bitEncode (r, List.ofFn a), w) ↔
      ∃ v : Fin k → Tape, decodeD (α := List Tape) w = List.ofFn v ∧
        r ≤ #{i | V.run (x, a i, v i) = true} := by
  simp only [batch, decodeD_bitEncode, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn]
  have aux (l : List Tape) (hl : l.length = k) : ∃ v : Fin k → Tape, l = List.ofFn v := by
    subst k
    exact ⟨l.get, (List.ofFn_get l).symm⟩
  constructor
  · rintro ⟨hl, hc⟩
    obtain ⟨v, hv⟩ := aux _ hl
    rw [hv, zip_words, List.map_ofFn, Karp.KGVerify.count_ofFn] at hc
    exact ⟨v, hv, hc⟩
  · rintro ⟨v, hv, hc⟩
    rw [hv, List.length_ofFn, zip_words, List.map_ofFn, Karp.KGVerify.count_ofFn]
    exact ⟨rfl, hc⟩

open Classical in
/-- For `k ≤ u` and `r ≤ u`, if the same checker handles each of `k` predicates with
encoding `e` and bound `q`, its batch checker handles the predicate that at least `r` hold
with bound `cost u q`. Advice and witnesses may vary independently across the subtests. -/
theorem batch_handles {V : Check A} {q u k r : ℕ} {e : X → A} {P : Fin k → X → Prop}
    (hk : k ≤ u) (hr : r ≤ u) (h : ∀ i, V.Handles q e (P i)) :
    V.batch.Handles (cost u q) e (fun x => r ≤ #{i | P i x}) := by
  unfold Handles at h
  choose a ha hv using h
  have hb (v : Fin k → Tape) (hl : ∀ i, (v i).length ≤ q) :
      (bitEncode (List.ofFn v)).length ≤ u * (2 * (3 * q) + 1) := by
    refine le_trans (array_bound _ ?_) (Nat.mul_le_mul_right _ hk)
    intro i
    rw [length_bitEncode_bits]
    exact Nat.mul_le_mul_left _ (hl i)
  refine ⟨bitEncode (r, List.ofFn a), ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [PolyRaw.encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have hs : r.size ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold cost
    nlinarith [hb a ha]
  · intro hx
    have hw (i) : ∃ w : Tape, w.length ≤ q ∧ (P i x → V.run (e x, a i, w)) := by
      by_cases hix : P i x
      · obtain ⟨w, hlen, hrun⟩ := (hv i x).1 hix
        exact ⟨w, hlen, fun _ => hrun⟩
      · exact ⟨[], Nat.zero_le _, fun hi => False.elim (hix hi)⟩
    choose w hl hw using hw
    refine ⟨bitEncode (List.ofFn w), ?_, (batch_iff V _ _ _ _).mpr
      ⟨w, decodeD_bitEncode _, hx.trans (card_le_card ?_)⟩⟩
    · unfold cost
      nlinarith [hb w hl]
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _, hw i (mem_filter.mp hi).2⟩
  · intro w hw
    obtain ⟨v, _, hc⟩ := (batch_iff V _ _ _ _).mp hw
    exact hc.trans (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _, (hv i x).2 (v i) (mem_filter.mp hi).2⟩)

end Check

end Cslib.Complexity.AndCompression
