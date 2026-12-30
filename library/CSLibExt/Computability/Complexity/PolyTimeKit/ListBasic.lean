/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The polynomial-time kit: basic list operations

Closure lemmas for `MetaMathlibExt.ComplexityTheory.IsPolyTime` of the basic operations on lists:
`List.isEmpty`, `List.tail`, `List.headD`, `List.length` and `List.replicate` with a polynomially
bounded count. It also proves that comparing the encoding length of one value with a polynomial
in the encoding length of another is polynomial-time (`polyEncodingLengthLe`), the guard that
bounded loops use.

The canonical encoding of a list concatenates the self-delimiting forms of the encodings of its
elements, so the encoding of a nonempty list is the encoding of the pair of its head and its tail,
and `List.tail` drops the first frame.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polySize polyLengthLe)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem isEmpty_delimit_append (p r : List Bool) : (delimit p ++ r).isEmpty = false := by
  cases p <;> rfl

/-- **Testing for the empty list is polynomial-time.** If $f : \alpha \to \mathrm{List}\ \beta$ is
polynomial-time computable, then so is the test whether $f(a)$ is empty. -/
theorem polyListIsEmpty {f : α → List β} (hf : IsPolyTime f) :
    IsPolyTime fun a => (f a).isEmpty :=
  IsPolyTime.comp (g := fun l : List β => l.isEmpty) hf (polyFromRaw polyIsEmpty fun l => by
    cases l with
    | nil => rfl
    | cons b l => rw [DenseSAT.Converter.bitEncode_cons, isEmpty_delimit_append]; rfl)

/-- **The tail is polynomial-time.** If $f : \alpha \to \mathrm{List}\ \beta$ is polynomial-time
computable, then so is $a \mapsto \mathrm{tail}(f(a))$. -/
theorem polyListTail {f : α → List β} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).tail :=
  IsPolyTime.comp (g := List.tail) hf (polyEncoded polyAfterFrame fun l => by
    cases l with
    | nil => rfl
    | cons b l => simp [DenseSAT.Converter.bitEncode_cons])

/-- **The head with a default is polynomial-time.** If $f : \alpha \to \mathrm{List}\ \beta$ is
polynomial-time computable and $d \in \beta$, then the map sending $a$ to the first element of
$f(a)$, and to $d$ when $f(a)$ is empty, is polynomial-time. -/
theorem polyListHeadD {f : α → List β} (hf : IsPolyTime f) (d : β) :
    IsPolyTime fun a => (f a).headD d :=
  IsPolyTime.comp (g := fun l : List β => l.headD d) hf
    (polyEncoded (polyIte polyIsEmpty (polyConst (bitEncode d)) polyFirstFrame) fun l => by
      cases l with
      | nil => rfl
      | cons b l =>
        simp only [DenseSAT.Converter.bitEncode_cons, isEmpty_delimit_append, firstFrame_delimit]
        rfl)

private theorem bitEncode_list_frames (l : List β) :
    bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl

/-- **The length is polynomial-time.** If $f : \alpha \to \mathrm{List}\ \beta$ is polynomial-time
computable, then so is $a \mapsto |f(a)|$, with the length in binary. -/
theorem polyListLength {f : α → List β} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).length :=
  IsPolyTime.comp (g := List.length) hf (polyEncoded (polyUnaryFrameCount.comp polyLengthBinary)
    fun l => by
      simp only [Function.comp_apply, List.length_replicate, bitEncode_list_frames,
        frameCount_frames, List.length_map]
      rfl)

/-! ### Comparing encoding lengths -/

/-- **Comparing an encoding length with a polynomial bound is polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type, let $x : \alpha \to \beta$ and $y : \alpha \to \gamma$ be
polynomial-time computable, and let $p$ be a polynomial with natural coefficients. Then the test
whether $|e(x(a))| \le p(|e(y(a))|)$ is polynomial-time computable, where $e$ denotes the
canonical bitstring encodings and $|w|$ the length of a bit string $w$. -/
theorem polyEncodingLengthLe [Decodable α] {x : α → β} {y : α → γ} (hx : IsPolyTime x)
    (hy : IsPolyTime y) (p : Polynomial ℕ) :
    IsPolyTime fun a => decide ((bitEncode (x a)).length ≤ p.eval (bitEncode (y a)).length) := by
  obtain ⟨X, hX, hXe⟩ := exists_raw hx
  obtain ⟨Y, hY, hYe⟩ := exists_raw hy
  have h := (polyPair (hY.comp (polySize p)) hX).comp polyLengthLe
  refine polyFromRaw h fun a => ?_
  simp [hXe, hYe]

/-! ### Replicate -/

private theorem flatMap_range_lt_all (D : List Bool) (n : ℕ) :
    (List.range n).flatMap (fun i => if i < n then D else []) =
      (List.replicate n D).flatten := by
  have h : ∀ m ≤ n, (List.range m).flatMap (fun i => if i < n then D else []) =
      (List.replicate m D).flatten := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.replicate_succ',
        List.flatten_append]
      simp [show m < n by omega]
  exact h n le_rfl

private theorem flatMap_range_lt (D : List Bool) (n P : ℕ) (hn : n ≤ P) :
    (List.range P).flatMap (fun i => if i < n then D else []) = (List.replicate n D).flatten := by
  induction P with
  | zero => obtain rfl : n = 0 := by omega
            rfl
  | succ P ih =>
    rcases Nat.lt_or_ge P n with h | h
    · obtain rfl : n = P + 1 := by omega
      exact flatMap_range_lt_all D (P + 1)
    · rw [List.range_succ, List.flatMap_append, ih h]
      simp [show ¬ P < n by omega]

/-- **Replicating a polynomially bounded number of times is polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type, let $n : \alpha \to \mathbb{N}$ and $x : \alpha \to \beta$ be
polynomial-time computable, and let $p$ be a polynomial with natural coefficients such that
$n(a) \le p(|e(a)|)$ for every $a$, where $e$ is the canonical encoding of $\alpha$. Then the map
sending $a$ to the list of $n(a)$ copies of $x(a)$ is polynomial-time computable. -/
theorem polyListReplicate [Decodable α] {n : α → ℕ} {x : α → β} (hn : IsPolyTime n)
    (hx : IsPolyTime x) (p : Polynomial ℕ) (hb : ∀ a, n a ≤ p.eval (bitEncode a).length) :
    IsPolyTime fun a => List.replicate (n a) (x a) := by
  obtain ⟨N, hN, hNe⟩ := exists_raw hn
  obtain ⟨X, hX, hXe⟩ := exists_raw hx
  -- The body reads a unary index `u` and a context `delimit (N s) ++ X s`.
  have hbody : IsPolyTime fun s : List Bool =>
      if decide (decodeNat (encodeNat (firstFrame s).length) <
        decodeNat (firstFrame (afterFrame s))) then delimit (afterFrame (afterFrame s))
      else [] :=
    polyIte (polyNatLt (polyFirstFrame.comp polyLengthBinary)
      (polyAfterFrame.comp polyFirstFrame))
      ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit) (polyConst [])
  have h := polyTabulate (f := fun u c => if decide (decodeNat (encodeNat u.length) <
      decodeNat (firstFrame c)) then delimit (afterFrame c) else []) (polySize p)
    (polyPack hN hX) hbody
  refine polyEncoded h fun a => ?_
  simp only [List.length_replicate, firstFrame_delimit, afterFrame_delimit, hNe, hXe,
    decode_encodeNat, BinaryNatEncoding.bitEncode_nat]
  have he : bitEncode (List.replicate (n a) (x a)) =
      (List.replicate (n a) (delimit (bitEncode (x a)))).flatten := by
    rw [bitEncode_list_frames]
    simp
  rw [he, ← flatMap_range_lt _ _ _ (hb a)]
  simp

end Cslib.Complexity.PolyTimeKit
