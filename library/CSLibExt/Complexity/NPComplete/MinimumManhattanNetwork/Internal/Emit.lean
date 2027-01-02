/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.NPComplete.CubicTile.Counts
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.LayoutPlan
import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.CookLevin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import MathlibExt.Combinatorics.InfiniteWord.GeneralizedThueMorseSequence
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Writing the instance in polynomial time

The map that sends the encoding of a well-formed MONOTONE 3-SAT instance to the encoding of the
instance built from it (`Layout.build`), and every other bit string to the encoding of an instance
without terminals (`noInstance`), is computable in polynomial time (`Layout.isPolyTime_emitBuild`).
-/

/-!
## Sums of polynomial-time unary counts

`PolyCount` says that a natural number depending on a bit string can be written in unary in
polynomial time. Such numbers are closed under sums over a range (`Count.sum`); the other operations
used here are those of `PolynomialEncoding.Range` and `CubicTile.Counts`. A function of a bit string
`x` and an index `i` is presented on the single bit string made of a self-delimiting frame with `i`
payload bits (`2 i + 1` bits with the framing) followed by `x`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
  Cslib.Complexity.PolynomialEncoding.StreamScan

namespace Count

theorem flatMap_replicate (f : ℕ → ℕ) (l : ℕ) :
    ((List.range l).flatMap fun i => List.replicate (f i) false) =
      List.replicate ((List.range l).map f).sum false := by
  induction l with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.map_append, List.sum_append,
      List.replicate_add]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]

-- The sum of polynomial-time unary counts over a range, by `polyFlatMapRange` on their unary forms.
theorem sum {n : List Bool → ℕ} {f : List Bool → ℕ → ℕ} (hn : PolyCount n)
    (hf : PolyCount fun s => f (afterFrame s) (firstFrame s).length) :
    PolyCount fun x => ((List.range (n x)).map (f x)).sum := by
  exact PolyTime.of_eq
    (polyFlatMapRange (f := fun x i => List.replicate (f x i) false) hn hf)
    fun x => flatMap_replicate (f x) (n x)

end Count

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Reading a MONOTONE 3-SAT instance

The number `m` of clauses is read off the encoding of a MONOTONE 3-SAT instance as a polynomial-time
unary count (`rawM`). So is the line of a literal position `p` (`rawLit`), for `p < 3 m` and an
instance whose clauses all have three literals (`rawLit_eq`). A polynomial-time test (`rawValid`)
recognises the encodings of well-formed instances.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
  Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ### Recognising well-formed instances -/

/-- The MINIMUM MANHATTAN NETWORK instance with no terminals and the bound `0`, which is not well
formed. -/
@[expose] public def noInstance : MinimumManhattanNetworkInstance := ([], 0)

-- The test for well-formed instances.
def wellFormedTest (i : MonotoneThreeSatInstance) : Bool :=
  i.2.all fun c => (decide (c.length = 3) && c.all fun l => decide (l.1 < i.1)) &&
    ((c.all fun l => l.2) || c.all fun l => !l.2)

theorem wellFormedTest_eq_true {i : MonotoneThreeSatInstance} :
    wellFormedTest i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp only [wellFormedTest, MonotoneThreeSat.WellFormed, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

-- The test for encodings of well-formed instances.
def rawValid (x : List Bool) : Bool :=
  (bitDecode (α := MonotoneThreeSatInstance) x).elim false wellFormedTest

theorem polyRawValid : IsPolyTime rawValid := by
  have h : PolyRaw wellFormedTest := by unfold wellFormedTest; fun_prop
  exact PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))) h false

/-! ### The number of clauses -/

-- The number of clauses, read off a bit string that encodes an instance (`rawM_eq`).
def rawM (x : List Bool) : ℕ :=
  ((List.range x.length).map fun i => if frameLt (bitEncode i) (afterFrame x) then 1 else 0).sum

theorem polyRawM : PolyCount rawM :=
  Count.sum (f := fun x i => if frameLt (bitEncode i) (afterFrame x) then 1 else 0)
    (PolyCount.length PolyTime.polyId)
    (PolyCount.ite (polyFrameLt (PolyCount.length polyFirstFrame).binary
      (polyAfterFrame.comp polyAfterFrame))
      (PolyCount.const 1) (PolyCount.const 0))

theorem sum_lt (k l : ℕ) :
    ((List.range l).map fun i => if decide (i < k) then 1 else 0).sum = min l k := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [decide_eq_true_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem rawM_eq {x : List Bool} {i : MonotoneThreeSatInstance} (h : bitDecode x = some i) :
    rawM x = i.2.length := by
  obtain ⟨n, φ⟩ := i
  obtain ⟨-, hφ⟩ := decode_pair_fields h
  have h₁ := decoded_list_length_le hφ
  have h₂ := length_afterFrame_le x
  simp only [rawM, frameLt_decode hφ, BinaryNatEncoding.bitEncode_nat, decode_encodeNat, sum_lt]
  omega

/-! ### The lines of the literal positions -/

-- The encoding of the literal at a position, for a bit string that encodes an instance with three
-- literals in every clause (`rawLiteral_eq`).
def rawLiteral (x : List Bool) (p : ℕ) : List Bool :=
  frameAt (bitEncode (p % 3)) (frameAt (bitEncode (p / 3)) (afterFrame x))

-- Whether two positions have the same variable.
def rawSame (x : List Bool) (p q : ℕ) : Bool :=
  decide (decodeNat (firstFrame (rawLiteral x q)) = decodeNat (firstFrame (rawLiteral x p)))

-- The number of positions up to `q` that have the variable of `p`.
def rawUpTo (x : List Bool) (p q : ℕ) : ℕ :=
  ((List.range (q + 1)).map fun r => if rawSame x p r then 1 else 0).sum

-- The first position that has the variable of `p`, for a position `p`: the number of positions
-- before which, themselves included, this variable does not occur.
def rawFirst (x : List Bool) (p : ℕ) : ℕ :=
  ((List.range (3 * rawM x)).map fun q => if decide (rawUpTo x p q = 0) then 1 else 0).sum

-- The line of a position (`rawLit_eq`).
def rawLit (x : List Bool) (p : ℕ) : ℕ :=
  2 * rawFirst x p + if (afterFrame (rawLiteral x p)).headD false then 0 else 1

section Poly

variable {g : List Bool → List Bool} {p q : List Bool → ℕ}

theorem polyRawLiteral (hg : IsPolyTime g) (hp : PolyCount p) :
    IsPolyTime fun s => rawLiteral (g s) (p s) :=
  polyFrameAt (hp.mod (PolyCount.const 3)).binary
    (polyFrameAt (hp.div (PolyCount.const 3)).binary (hg.comp polyAfterFrame))

theorem polyRawSame (hg : IsPolyTime g) (hp : PolyCount p) (hq : PolyCount q) :
    IsPolyTime fun s => rawSame (g s) (p s) (q s) :=
  polyNatEq ((polyRawLiteral hg hq).comp polyFirstFrame)
    ((polyRawLiteral hg hp).comp polyFirstFrame)

theorem polyRawUpTo (hg : IsPolyTime g) (hp : PolyCount p) (hq : PolyCount q) :
    PolyCount fun s => rawUpTo (g s) (p s) (q s) :=
  Count.sum (f := fun s r => if rawSame (g s) (p s) r then 1 else 0) (hq.add (PolyCount.const 1))
    (PolyCount.ite (polyRawSame (polyAfterFrame.comp hg) (PolyCount.precomp hp polyAfterFrame)
      (PolyCount.length polyFirstFrame))
      (PolyCount.const 1) (PolyCount.const 0))

theorem polyRawFirst (hg : IsPolyTime g) (hp : PolyCount p) :
    PolyCount fun s => rawFirst (g s) (p s) :=
  Count.sum (f := fun s q => if decide (rawUpTo (g s) (p s) q = 0) then 1 else 0)
    ((PolyCount.const 3).mul (PolyCount.precomp polyRawM hg))
    (PolyCount.ite ((polyRawUpTo (polyAfterFrame.comp hg) (PolyCount.precomp hp polyAfterFrame)
      (PolyCount.length polyFirstFrame)).eq (PolyCount.const 0)) (PolyCount.const 1)
      (PolyCount.const 0))

theorem polyRawLit (hg : IsPolyTime g) (hp : PolyCount p) :
    PolyCount fun s => rawLit (g s) (p s) :=
  ((PolyCount.const 2).mul (polyRawFirst hg hp)).add
    (PolyCount.ite (polyHead ((polyRawLiteral hg hp).comp polyAfterFrame)) (PolyCount.const 0)
      (PolyCount.const 1))

end Poly

theorem rawLiteral_eq {x : List Bool} {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (h : bitDecode x = some ((n, φ) : MonotoneThreeSatInstance)) (hw : ∀ c ∈ φ, c.length = 3)
    {p : ℕ} (hp : p < 3 * φ.length) :
    decodeNat (firstFrame (rawLiteral x p)) = (Layout.literalAt φ p).1 ∧
      afterFrame (rawLiteral x p) = [(Layout.literalAt φ p).2] := by
  obtain ⟨-, hφ⟩ := decode_pair_fields h
  have hj : p / 3 < φ.length := by omega
  have hk : p % 3 < φ[p / 3].length := by rw [hw _ (List.getElem_mem hj)]; omega
  have e : Layout.literalAt φ p = φ[p / 3][p % 3] := by
    have h₀ := Layout.getElem?_flatten_of_three hw (j := p / 3) (k := p % 3) (by omega)
    rw [show 3 * (p / 3) + p % 3 = p by omega, List.getElem?_eq_getElem hj, Option.bind_some,
      List.getElem?_eq_getElem hk] at h₀
    rw [Layout.literalAt, List.getD_eq_getElem?_getD, h₀, Option.getD_some]
  have h₁ := frameAt_decode hφ (j := bitEncode (p / 3))
    (by rw [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]; exact hj)
  simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at h₁
  have h₂ := frameAt_decode h₁ (j := bitEncode (p % 3))
    (by rw [BinaryNatEncoding.bitEncode_nat, decode_encodeNat]; exact hk)
  simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at h₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  rw [e]
  unfold rawLiteral
  rw [BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
  exact ⟨Option.some.inj h₃, bool_eq_of_decode h₄⟩

theorem sum_eq_zero_iff (P : ℕ → Bool) (l : ℕ) :
    ((List.range l).map fun r => if P r then 1 else 0).sum = 0 ↔ ∀ r < l, P r = false := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.add_eq_zero_iff, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    constructor
    · rintro ⟨h₁, h₂⟩ r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · exact h₁ r hr
      · cases hP : P r with
        | false => rfl
        | true => simp [hP] at h₂
    · exact fun h => ⟨fun r hr => h r (Nat.lt_succ_of_lt hr), by simp [h l (Nat.lt_succ_self l)]⟩

theorem rawLit_eq {x : List Bool} {n : ℕ} {φ : Cslib.Logic.LegacyPL.CNF}
    (h : bitDecode x = some ((n, φ) : MonotoneThreeSatInstance)) (hw : ∀ c ∈ φ, c.length = 3)
    {p : ℕ} (hp : p < 3 * φ.length) : rawLit x p = Layout.litOf φ p := by
  have hlen := GeneralizedThueMorse.length_flatten_eq φ 3 hw
  obtain ⟨e₁, e₂⟩ := rawLiteral_eq h hw hp
  have hfirst : rawFirst x p =
      φ.flatten.findIdx fun l => decide (l.1 = (Layout.literalAt φ p).1) := by
    set k := φ.flatten.findIdx fun l => decide (l.1 = (Layout.literalAt φ p).1) with hk
    have hkl := (Layout.findIdx_spec (φ := φ) (p := p) (by omega)).1
    rw [← hk] at hkl
    have same : ∀ {r}, r < 3 * φ.length → rawSame x p r =
        decide ((Layout.literalAt φ r).1 = (Layout.literalAt φ p).1) := by
      intro r hr
      rw [rawSame, e₁, (rawLiteral_eq h hw hr).1]
    unfold rawFirst
    rw [show rawM x = φ.length from rawM_eq h]
    have key : ∀ q ∈ List.range (3 * φ.length),
        (if decide (rawUpTo x p q = 0) then 1 else 0) = if decide (q < k) then 1 else 0 := by
      intro q hq
      rw [List.mem_range] at hq
      congr 2
      rw [decide_eq_decide, rawUpTo, sum_eq_zero_iff]
      constructor
      · intro hz
        by_contra hge
        have := hz k (by omega)
        rw [same (by omega), (Layout.findIdx_spec (φ := φ) (p := p) (by omega)).2] at this
        simp at this
      · intro hlt r hr
        rw [same (by omega), Layout.literalAt_eq_getElem (φ := φ) (p := r) (by omega)]
        exact List.not_of_lt_findIdx (show r < k by omega)
    rw [List.map_congr_left key, sum_lt]
    omega
  rw [rawLit, hfirst, e₂]
  rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal

/-!
## Emitting the layout in polynomial time

The coordinates and the measures of every gadget of the layout are polynomial-time unary counts of
the encoding of the formula (`PolyAddr`). So the terminals can be listed and the bound computed in
polynomial time, and the instance built from a well-formed MONOTONE 3-SAT instance is emitted in
polynomial time (`isPolyTime_emitBuild`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout

open MetaMathlibExt BitstringEncoding ComplexityTheory Gadget
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
  Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.MonotoneThreeSat

/-! ### Lists of points and of segments -/

-- A point whose coordinates are `a - b` and `c - d` for polynomial-time unary counts `a`, `b`, `c`,
-- `d` is emitted in polynomial time.
theorem isPolyTime_emitPoint {a b c d : List Bool → ℕ} (ha : PolyCount a) (hb : PolyCount b)
    (hc : PolyCount c) (hd : PolyCount d) :
    IsPolyTime fun x => bitEncode (((a x, b x), (c x, d x)) : (ℕ × ℕ) × (ℕ × ℕ)) :=
  PolyTime.of_eq (polyPack (polyPack ha.binary hb.binary) (polyPack hc.binary hd.binary))
    fun _ => rfl

-- The terminal at a point.
def terminalOf (q : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) := ((q.1, 0), (q.2, 0))

-- The list of terminals at the points of a list is emitted in polynomial time.
def PolyPoints (L : List Bool → List (ℕ × ℕ)) : Prop :=
  IsPolyTime fun s => bitEncode ((L s).map terminalOf)

namespace PolyPoints

theorem nil : PolyPoints fun _ => [] := PolyTime.const _

theorem cons {a b : List Bool → ℕ} {L : List Bool → List (ℕ × ℕ)} (ha : PolyCount a)
    (hb : PolyCount b) (hL : PolyPoints L) : PolyPoints fun s => (a s, b s) :: L s :=
  PolyTime.of_eq (polyAppend (IsPolyTime.comp (isPolyTime_emitPoint ha (PolyCount.const 0) hb
    (PolyCount.const 0)) polyDelimit) hL) fun _ => rfl

theorem append {L M : List Bool → List (ℕ × ℕ)} (hL : PolyPoints L) (hM : PolyPoints M) :
    PolyPoints fun s => L s ++ M s :=
  PolyTime.of_eq (polyAppend hL hM) fun s => by
    rw [List.map_append, PolyTime.bitEncode_append]

theorem range {n : List Bool → ℕ} (hn : PolyCount n) {L : List Bool → ℕ → List (ℕ × ℕ)}
    (hL : PolyPoints fun s => L (afterFrame s) (firstFrame s).length) :
    PolyPoints fun s => (List.range (n s)).flatMap (L s) :=
  PolyTime.of_eq (Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun x i => bitEncode ((L x i).map terminalOf)) hn hL) fun s => by
      rw [List.map_flatMap, PolyRaw.encode_flatMap]

end PolyPoints

-- The ends of the segments of a list are emitted, and their total length is a unary count, in
-- polynomial time.
def PolySegs (T : List Bool → List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  PolyPoints (fun s => (T s).flatMap fun t => [t.1, t.2]) ∧
    PolyCount fun s => ((T s).map segLen).sum

namespace PolySegs

theorem nil : PolySegs fun _ => [] := ⟨PolyPoints.nil, PolyCount.const 0⟩

theorem cons {a b c d : List Bool → ℕ} {T : List Bool → List ((ℕ × ℕ) × (ℕ × ℕ))}
    (ha : PolyCount a) (hb : PolyCount b) (hc : PolyCount c) (hd : PolyCount d)
    (hT : PolySegs T) : PolySegs fun s => ((a s, b s), (c s, d s)) :: T s :=
  ⟨.cons ha hb (.cons hc hd hT.1), ((PolyCount.sub hc ha).add (PolyCount.sub hd hb)).add hT.2⟩

theorem append {T U : List Bool → List ((ℕ × ℕ) × (ℕ × ℕ))} (hT : PolySegs T) (hU : PolySegs U) :
    PolySegs fun s => T s ++ U s := by
  refine ⟨?_, ?_⟩
  · simpa only [List.flatMap_append] using hT.1.append hU.1
  · simpa only [List.map_append, List.sum_append] using hT.2.add hU.2

theorem range {n : List Bool → ℕ} (hn : PolyCount n)
    {T : List Bool → ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hT : PolySegs fun s => T (afterFrame s) (firstFrame s).length) :
    PolySegs fun s => (List.range (n s)).flatMap (T s) := by
  refine ⟨?_, ?_⟩
  · simpa only [List.flatMap_assoc] using
      PolyPoints.range (L := fun s i => (T s i).flatMap fun t => [t.1, t.2]) hn hT.1
  · simpa only [sum_map_flatMap] using
      Count.sum (f := fun s i => ((T s i).map segLen).sum) hn hT.2

end PolySegs

/-! ### The gadgets -/

theorem before_eq_sum (lit : ℕ → ℕ) (t : ℕ) : ∀ p, before lit t p =
    ((List.range p).map fun q => if decide (lit q = t) then 1 else 0).sum
  | 0 => rfl
  | p + 1 => by
    rw [before_succ, before_eq_sum lit t p, List.range_succ, List.map_append, List.sum_append]
    simp

variable {g : List Bool → List Bool}

theorem polyM (hg : IsPolyTime g) : PolyCount fun s => rawM (g s) := PolyCount.precomp polyRawM hg

theorem polyScale (hg : IsPolyTime g) : PolyCount fun s => scale (rawM (g s)) :=
  ((PolyCount.const 5120).mul (polyM hg)).add (PolyCount.const 1)

theorem polySlab (hg : IsPolyTime g) : PolyCount fun s => slab (rawM (g s)) :=
  ((PolyCount.const 126).mul (polyM hg)).add (PolyCount.const 200)

theorem polyBefore (hg : IsPolyTime g) {t p : List Bool → ℕ} (ht : PolyCount t)
    (hp : PolyCount p) : PolyCount fun s => before (rawLit (g s)) (t s) (p s) := by
  have h := Count.sum (f := fun s q => if decide (rawLit (g s) q = t s) then 1 else 0) hp
    (PolyCount.ite ((polyRawLit (polyAfterFrame.comp hg) (PolyCount.length polyFirstFrame)).eq
      (PolyCount.precomp ht polyAfterFrame))
      (PolyCount.const 1) (PolyCount.const 0))
  simpa only [← before_eq_sum] using h

theorem polyClauseX (hg : IsPolyTime g) {j : List Bool → ℕ} (hj : PolyCount j) :
    PolyCount fun s => clauseX (rawM (g s)) (j s) :=
  ((PolyCount.const 100).add ((polySlab hg).mul ((PolyCount.const 6).mul (polyM hg)))).add
    ((PolyCount.const 600).mul hj)

theorem polyClauseY (hg : IsPolyTime g) {j : List Bool → ℕ} (hj : PolyCount j) :
    PolyCount fun s => clauseY (rawM (g s)) (j s) :=
  ((PolyCount.const 200).add ((PolyCount.const 600).mul (polyM hg))).add
    ((PolyCount.const 800).mul (PolyCount.sub (PolyCount.sub (polyM hg) (PolyCount.const 1)) hj))

theorem iteDec {P : List Bool → Prop} [∀ s, Decidable (P s)] {n k : List Bool → ℕ}
    (h : IsPolyTime fun s => decide (P s)) (hn : PolyCount n) (hk : PolyCount k) :
    PolyCount fun s => if P s then n s else k s := by
  simpa only [decide_eq_true_eq] using PolyCount.ite h hn hk

-- A gadget whose coordinates and shape are computed in polynomial time.
structure PolyAddr (g : List Bool → List Bool) (α : List Bool → Addr) : Prop where
  x : PolyCount fun s => X (rawM (g s)) (rawLit (g s)) (α s)
  y : PolyCount fun s => Y (rawM (g s)) (α s)
  num : ∀ N : Shape → ℕ, PolyCount fun s => N (shape (α s))
  test : ∀ b : Shape → Bool, IsPolyTime fun s => b (shape (α s))

section Addr

variable (hg : IsPolyTime g) {i : List Bool → ℕ} (hi : PolyCount i)

include hg hi

theorem polyDum : PolyAddr g fun s => .dum (i s) where
  x := (PolyCount.const 100).add ((polySlab hg).mul hi)
  y := ((PolyCount.const 200).add ((PolyCount.const 1400).mul (polyM hg))).add
    ((PolyCount.const 200).mul hi)
  num N := PolyCount.const (N dummy)
  test b := PolyTime.const (b dummy)

theorem polySpl : PolyAddr g fun s => .spl (i s) where
  x := ((PolyCount.const 130).add ((polySlab hg).mul (polyRawLit hg hi))).add
    ((PolyCount.const 42).mul (polyBefore hg (polyRawLit hg hi) hi))
  y := (polyClauseY hg (hi.div (PolyCount.const 3))).add
    (iteDec ((hi.mod (PolyCount.const 3)).eq (PolyCount.const 0)) (PolyCount.const 600)
      (iteDec ((hi.mod (PolyCount.const 3)).eq (PolyCount.const 1)) (PolyCount.const 400)
        (PolyCount.const 0)))
  num N := PolyCount.const (N splitter)
  test b := PolyTime.const (b splitter)

theorem polyBot : PolyAddr g fun s => .bot (i s) := by
  have he : IsPolyTime fun s => decide (i s % 2 = 0) :=
    (hi.mod (PolyCount.const 2)).eq (PolyCount.const 0)
  have hh := (PolyCount.const 200).mul (hi.div (PolyCount.const 2))
  refine ⟨((PolyCount.const 130).add ((polySlab hg).mul hi)).add
    ((PolyCount.const 42).mul (polyBefore hg hi ((PolyCount.const 3).mul (polyM hg)))),
    iteDec he ((PolyCount.const 200).add hh) ((PolyCount.const 140).add hh), fun N => ?_,
    fun b => ?_⟩
  · have h := iteDec he (PolyCount.const (N turnB)) (PolyCount.const (N negator))
    simpa only [shape, apply_ite N] using h
  · refine PolyTime.of_eq (PolyTime.ite he (PolyTime.const (b turnB))
      (PolyTime.const (b negator))) fun s => ?_
    by_cases h : i s % 2 = 0 <;> simp [shape, h]

theorem polyTrn : PolyAddr g fun s => .trn (i s) where
  x := (polyClauseX hg hi).add (PolyCount.const 160)
  y := (polyClauseY hg hi).add (PolyCount.const 560)
  num N := PolyCount.const (N turnA)
  test b := PolyTime.const (b turnA)

theorem polyAdb : PolyAddr g fun s => .adb (i s) where
  x := polyClauseX hg hi
  y := (polyClauseY hg hi).add (PolyCount.const 368)
  num N := PolyCount.const (N adaptorB)
  test b := PolyTime.const (b adaptorB)

theorem polyCls : PolyAddr g fun s => .cls (i s) where
  x := (polyClauseX hg hi).add (PolyCount.const 200)
  y := (polyClauseY hg hi).add (PolyCount.const 328)
  num N := PolyCount.const (N clause)
  test b := PolyTime.const (b clause)

theorem polyAda : PolyAddr g fun s => .ada (i s) where
  x := (polyClauseX hg hi).add (PolyCount.const 260)
  y := (polyClauseY hg hi).add (PolyCount.const 200)
  num N := PolyCount.const (N adaptorA)
  test b := PolyTime.const (b adaptorA)

theorem polyNeg : PolyAddr g fun s => .neg (i s) where
  x := (polyClauseX hg hi).add (PolyCount.const 292)
  y := PolyCount.sub (polyClauseY hg hi) (PolyCount.const 60)
  num N := PolyCount.const (N negator)
  test b := PolyTime.const (b negator)

end Addr

/-! ### Points and segments of one gadget -/

section One

variable (hg : IsPolyTime g) {α : List Bool → Addr} (hα : PolyAddr g α)

include hg hα

theorem polyAddrPoints : PolyPoints fun s => addrPoints (rawM (g s)) (rawLit (g s)) (α s) := by
  have hx := (polyScale hg).mul hα.x
  have hy := (polyScale hg).mul hα.y
  have hN := fun N => (polyScale hg).mul (hα.num N)
  have one := PolyCount.const 1
  exact .cons hx hy (.cons (hx.add (hN fun s => s.W)) (hy.add (hN fun s => s.H))
    (.cons (PolyCount.sub (hx.add (hN fun s => s.g₁.1)) one) ((hy.add (hN fun s => s.g₁.2)).add one)
    (.cons ((hx.add (hN fun s => s.g₂.1)).add one) (PolyCount.sub (hy.add (hN fun s => s.g₂.2)) one)
    (.cons (hx.add (hN fun s => s.g₁.1)) (hy.add (hN fun s => s.g₁.2))
    (.cons (hx.add (hN fun s => s.g₂.1)) (hy.add (hN fun s => s.g₂.2)) .nil)))))

omit hα in
theorem polyBoxW : PolyCount fun s => scale (rawM (g s)) * boxW (rawM (g s)) :=
  (polyScale hg).mul (((PolyCount.const 200).add
    ((polySlab hg).mul ((PolyCount.const 6).mul (polyM hg)))).add
      ((PolyCount.const 600).mul (polyM hg)))

omit hα in
theorem polyBoxH : PolyCount fun s => scale (rawM (g s)) * boxH (rawM (g s)) :=
  (polyScale hg).mul ((PolyCount.const 300).add ((PolyCount.const 2600).mul (polyM hg)))

theorem polyAddrSegs : PolySegs fun s => addrSegs (rawM (g s)) (rawLit (g s)) (α s) := by
  have hx := (polyScale hg).mul hα.x
  have hy := (polyScale hg).mul hα.y
  have hN := fun N => (polyScale hg).mul (hα.num N)
  have hW := polyBoxW hg
  have hH := polyBoxH hg
  have one := PolyCount.const 1
  have zero := PolyCount.const 0
  have x₁ := hx.add (hN fun s => s.W)
  have y₁ := hy.add (hN fun s => s.H)
  have w₁x := PolyCount.sub (hx.add (hN fun s => s.g₁.1)) one
  have w₁y := (hy.add (hN fun s => s.g₁.2)).add one
  have w₂x := (hx.add (hN fun s => s.g₂.1)).add one
  have w₂y := PolyCount.sub (hy.add (hN fun s => s.g₂.2)) one
  exact .cons zero hy (PolyCount.ite (hα.test fun s => has s .bottom) hx hW) hy
    (.cons (PolyCount.ite (hα.test fun s => has s .top) x₁ zero) y₁ hW y₁
    (.cons zero w₁y w₁x w₁y (.cons w₂x w₂y hW w₂y
    (.cons hx zero hx (PolyCount.ite (hα.test fun s => has s .left) hy hH)
    (.cons x₁ (PolyCount.ite (hα.test fun s => has s .right) y₁ zero) x₁ hH
    (.cons w₁x w₁y w₁x hH (.cons w₂x zero w₂x w₂y .nil)))))))

theorem polyAddrPos : PolyCount fun s => addrPos (rawM (g s)) (rawLit (g s)) (α s) :=
  ((PolyCount.ite (hα.test fun s => has s .right)
    ((polyScale hg).mul (hα.y.add (hα.num fun s => s.H))) (PolyCount.const 0)).add
    (PolyCount.ite (hα.test fun s => has s .top)
      ((polyScale hg).mul (hα.x.add (hα.num fun s => s.W))) (PolyCount.const 0))).add
    ((polyScale hg).mul (hα.num netCost))

theorem polyAddrNeg : PolyCount fun s => addrNeg (rawM (g s)) (rawLit (g s)) (α s) :=
  (PolyCount.ite (hα.test fun s => has s .left) ((polyScale hg).mul hα.y) (PolyCount.const 0)).add
    (PolyCount.ite (hα.test fun s => has s .bottom) ((polyScale hg).mul hα.x) (PolyCount.const 0))

end One

/-! ### All gadgets -/

theorem flatMap_addrs {β : Type} (m : ℕ) (F : Addr → List β) : (addrs m).flatMap F =
    (List.range (6 * m)).flatMap (fun i => F (.dum i)) ++
    (List.range (3 * m)).flatMap (fun i => F (.spl i)) ++
    (List.range (6 * m)).flatMap (fun i => F (.bot i)) ++
    (List.range m).flatMap (fun i => F (.trn i)) ++ (List.range m).flatMap (fun i => F (.adb i)) ++
    (List.range m).flatMap (fun i => F (.cls i)) ++ (List.range m).flatMap (fun i => F (.ada i)) ++
    (List.range m).flatMap (fun i => F (.neg i)) := by
  simp only [addrs, List.flatMap_append, List.flatMap_map]

theorem sum_map_addrs (m : ℕ) (F : Addr → ℕ) : ((addrs m).map F).sum =
    ((List.range (6 * m)).map (fun i => F (.dum i))).sum +
    ((List.range (3 * m)).map (fun i => F (.spl i))).sum +
    ((List.range (6 * m)).map (fun i => F (.bot i))).sum +
    ((List.range m).map (fun i => F (.trn i))).sum +
    ((List.range m).map (fun i => F (.adb i))).sum +
    ((List.range m).map (fun i => F (.cls i))).sum +
    ((List.range m).map (fun i => F (.ada i))).sum +
    ((List.range m).map (fun i => F (.neg i))).sum := by
  simp only [addrs, List.map_append, List.sum_append, List.map_map, Function.comp_def]

section All

variable (hg : IsPolyTime g)

include hg

theorem polyPointsAddrs {F : List Bool → Addr → List (ℕ × ℕ)}
    (hF : ∀ {α}, PolyAddr (fun s => g (afterFrame s)) α →
      PolyPoints fun s => F (afterFrame s) (α s)) :
    PolyPoints fun s => (addrs (rawM (g s))).flatMap (F s) := by
  have hg' : IsPolyTime fun s => g (afterFrame s) := polyAfterFrame.comp hg
  have hi := PolyCount.length polyFirstFrame
  have hm := polyM hg
  have h6 := (PolyCount.const 6).mul hm
  have h3 := (PolyCount.const 3).mul hm
  simp only [flatMap_addrs]
  exact (((((((PolyPoints.range h6 (hF (polyDum hg' hi))).append
    (PolyPoints.range h3 (hF (polySpl hg' hi)))).append
    (PolyPoints.range h6 (hF (polyBot hg' hi)))).append
    (PolyPoints.range hm (hF (polyTrn hg' hi)))).append
    (PolyPoints.range hm (hF (polyAdb hg' hi)))).append
    (PolyPoints.range hm (hF (polyCls hg' hi)))).append
    (PolyPoints.range hm (hF (polyAda hg' hi)))).append
    (PolyPoints.range hm (hF (polyNeg hg' hi)))

theorem polySegsAddrs {F : List Bool → Addr → List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hF : ∀ {α}, PolyAddr (fun s => g (afterFrame s)) α →
      PolySegs fun s => F (afterFrame s) (α s)) :
    PolySegs fun s => (addrs (rawM (g s))).flatMap (F s) := by
  have hg' : IsPolyTime fun s => g (afterFrame s) := polyAfterFrame.comp hg
  have hi := PolyCount.length polyFirstFrame
  have hm := polyM hg
  have h6 := (PolyCount.const 6).mul hm
  have h3 := (PolyCount.const 3).mul hm
  simp only [flatMap_addrs]
  exact (((((((PolySegs.range h6 (hF (polyDum hg' hi))).append
    (PolySegs.range h3 (hF (polySpl hg' hi)))).append
    (PolySegs.range h6 (hF (polyBot hg' hi)))).append
    (PolySegs.range hm (hF (polyTrn hg' hi)))).append
    (PolySegs.range hm (hF (polyAdb hg' hi)))).append
    (PolySegs.range hm (hF (polyCls hg' hi)))).append
    (PolySegs.range hm (hF (polyAda hg' hi)))).append
    (PolySegs.range hm (hF (polyNeg hg' hi)))

theorem polySumAddrs {F : List Bool → Addr → ℕ}
    (hF : ∀ {α}, PolyAddr (fun s => g (afterFrame s)) α →
      PolyCount fun s => F (afterFrame s) (α s)) :
    PolyCount fun s => ((addrs (rawM (g s))).map (F s)).sum := by
  have hg' : IsPolyTime fun s => g (afterFrame s) := polyAfterFrame.comp hg
  have hi := PolyCount.length polyFirstFrame
  have hm := polyM hg
  have h6 := (PolyCount.const 6).mul hm
  have h3 := (PolyCount.const 3).mul hm
  simp only [sum_map_addrs]
  exact (((((((Count.sum h6 (hF (polyDum hg' hi))).add
    (Count.sum h3 (hF (polySpl hg' hi)))).add
    (Count.sum h6 (hF (polyBot hg' hi)))).add
    (Count.sum hm (hF (polyTrn hg' hi)))).add
    (Count.sum hm (hF (polyAdb hg' hi)))).add
    (Count.sum hm (hF (polyCls hg' hi)))).add
    (Count.sum hm (hF (polyAda hg' hi)))).add
    (Count.sum hm (hF (polyNeg hg' hi)))

theorem polyAllForced : PolySegs fun s => allForced (rawM (g s)) (rawLit (g s)) := by
  have hW := polyBoxW hg
  have hH := polyBoxH hg
  have zero := PolyCount.const 0
  have hF : PolySegs fun s => frameSegs (scale (rawM (g s)) * boxW (rawM (g s)))
      (scale (rawM (g s)) * boxH (rawM (g s))) :=
    .cons zero zero hW zero (.cons zero hH hW hH (.cons zero zero zero hH
      (.cons hW zero hW hH .nil)))
  exact hF.append (polySegsAddrs hg fun hα => polyAddrSegs (polyAfterFrame.comp hg) hα)

theorem polyTerminals : PolyPoints fun s => terminals (rawM (g s)) (rawLit (g s)) :=
  (polyPointsAddrs hg fun hα => polyAddrPoints (polyAfterFrame.comp hg) hα).append
    (polyAllForced hg).1

theorem polyBound : PolyCount fun s => bound (rawM (g s)) (rawLit (g s)) :=
  PolyCount.sub (((polyAllForced hg).2.add
    (polySumAddrs hg fun hα => polyAddrPos (polyAfterFrame.comp hg) hα)).add
      ((PolyCount.const 5120).mul (polyM hg)))
    (polySumAddrs hg fun hα => polyAddrNeg (polyAfterFrame.comp hg) hα)

end All

/-! ### The layout depends only on the lines of the literal positions -/

section Congr

variable {m : ℕ} {lit lit' : ℕ → ℕ} (h : ∀ p < 3 * m, lit p = lit' p)

theorem before_congr {t : ℕ} : ∀ {p : ℕ}, (∀ q < p, lit q = lit' q) →
    before lit t p = before lit' t p
  | 0, _ => rfl
  | p + 1, h => by
    rw [before_succ, before_succ, before_congr fun q hq => h q (by omega), h p (by omega)]

include h

theorem X_congr {α : Addr} (hα : Valid m α) : X m lit α = X m lit' α := by
  cases α with
  | spl p =>
    have hp : p < 3 * m := hα
    simp only [X]
    rw [h p hp, before_congr fun q hq => h q (by omega)]
  | bot t => simp only [X]; rw [before_congr h]
  | _ => rfl

theorem terminals_congr : terminals m lit = terminals m lit' := by
  have h₁ : (addrs m).flatMap (addrPoints m lit) = (addrs m).flatMap (addrPoints m lit') :=
    List.flatMap_congr fun α hα => by
      rw [addrPoints, addrPoints, X_congr h (mem_addrs.mp hα)]
  have h₂ : (addrs m).flatMap (addrSegs m lit) = (addrs m).flatMap (addrSegs m lit') :=
    List.flatMap_congr fun α hα => by
      rw [addrSegs, addrSegs, X_congr h (mem_addrs.mp hα)]
  rw [terminals, terminals, allForced, allForced, h₁, h₂]

theorem bound_congr : bound m lit = bound m lit' := by
  have h₁ : (addrs m).map (addrPos m lit) = (addrs m).map (addrPos m lit') :=
    List.map_congr_left fun α hα => by rw [addrPos, addrPos, X_congr h (mem_addrs.mp hα)]
  have h₂ : (addrs m).flatMap (addrSegs m lit) = (addrs m).flatMap (addrSegs m lit') :=
    List.flatMap_congr fun α hα => by
      rw [addrSegs, addrSegs, X_congr h (mem_addrs.mp hα)]
  have h₃ : (addrs m).map (addrNeg m lit) = (addrs m).map (addrNeg m lit') :=
    List.map_congr_left fun α hα => by rw [addrNeg, addrNeg, X_congr h (mem_addrs.mp hα)]
  rw [bound, bound, allForced, allForced, h₁, h₂, h₃]

end Congr

/-! ### The emitter -/

open Classical in
/-- The map that sends the encoding of a well-formed MONOTONE 3-SAT instance to the encoding of the
instance built from it, and every other bit string to the encoding of `noInstance`, is computable in
polynomial time. -/
public theorem isPolyTime_emitBuild : IsPolyTime fun x : List Bool =>
    match bitDecode (α := MonotoneThreeSatInstance) x with
    | some i =>
      if MonotoneThreeSat.WellFormed i then bitEncode (build i) else bitEncode noInstance
    | none => bitEncode noInstance := by
  have hid : IsPolyTime fun x : List Bool => x := PolyTime.polyId
  have hb := polyAppend (IsPolyTime.comp (polyTerminals hid) polyDelimit) (polyBound hid).binary
  refine PolyTime.of_eq (polyIte polyRawValid hb (PolyTime.const (bitEncode noInstance)))
    fun x => ?_
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [rawValid, hx]
  | some i =>
    have hv : rawValid x = wellFormedTest i := by rw [rawValid, hx, Option.elim_some]
    dsimp only
    rw [hv]
    by_cases hw : MonotoneThreeSat.WellFormed i
    · rw [ite_eq_left (wellFormedTest_eq_true.mpr hw), ite_eq_left hw]
      obtain ⟨n, φ⟩ := i
      have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (hw c hc).1
      have hm : rawM x = φ.length := rawM_eq hx
      have hl : ∀ p < 3 * φ.length, rawLit x p = litOf φ p := fun p hp => rawLit_eq hx h3 hp
      simp only [Function.comp_apply]
      rw [hm, terminals_congr hl, bound_congr hl]
      rfl
    · rw [ite_eq_right fun h => hw (wellFormedTest_eq_true.mp h), ite_eq_right hw]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Layout
