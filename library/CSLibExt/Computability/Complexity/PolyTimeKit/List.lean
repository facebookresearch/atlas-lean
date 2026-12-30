/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
import CSLibExt.Computability.Complexity.PolyTimeKit.Loop
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# The polynomial-time kit: list operations

Closure lemmas for `MetaMathlibExt.ComplexityTheory.IsPolyTime` of the list operations
`List.getD`, `++`, `List.range` with a polynomially bounded length, `(List.range n).map`,
`List.map` and `List.all`. The higher-order operations take a context `c : α → γ` and a body `g`
on pairs, as in `fun a => (l a).map fun b => g (c a, b)`, so that the body may read the input.

Two lemmas work on raw bit strings. `polyListGetD` reads a frame of the list encoding at a binary
index (`Cslib.Complexity.PolynomialEncoding.FrameLoop.frameAt`), and `polyListRangeMap`
concatenates the encodings of the values of the body at the indices below a polynomial bound
(`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyTabulate`). `List.map` is
`(List.range l.length).map` of `List.getD`, and `List.all` is a bounded left fold with `&&`
(`Cslib.Complexity.PolyTimeKit.polyFoldl`).

Polynomial time is in the sense of Turing machines; see M. Sipser, *Introduction to the Theory of
Computation*, 3rd ed., Cengage, 2013, §7.2.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

variable {α β β' γ δ : Type} [BitstringEncoding α] [BitstringEncoding β]
  [BitstringEncoding β'] [BitstringEncoding γ] [BitstringEncoding δ]

/-! ### Encodings of pairs and lists -/

private theorem bitEncode_pair' (x : β) (y : γ) :
    bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl

private theorem bitEncode_frames' (l : List β) :
    bitEncode l = ((l.map bitEncode).map delimit).flatten := rfl

private theorem bitEncode_flatMap' (l : List β) :
    bitEncode l = l.flatMap fun b => delimit (bitEncode b) := by
  change ((l.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem bitEncode_append' (l m : List β) :
    bitEncode (l ++ m) = bitEncode l ++ bitEncode m := by
  simp only [bitEncode_frames', List.map_append, List.flatten_append]

-- On the canonical encoding of a list, `frameAt` and `frameLt` read the encodings of the elements.
private theorem frameAt_bitEncode (l : List β) (j : ℕ) :
    frameAt (encodeNat j) (bitEncode l) = (l.map bitEncode).getD j [] := by
  simp only [bitEncode_frames', frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem frameLt_bitEncode (l : List β) (j : ℕ) :
    frameLt (encodeNat j) (bitEncode l) = decide (j < l.length) := by
  simp only [bitEncode_frames', frameLt, undelimitBlocks_flatten_delimit, decode_encodeNat,
    List.length_map]

/-! ### List identities -/

private theorem flatMap_range_ite (D : ℕ → List Bool) (n : ℕ) : ∀ P : ℕ,
    (List.range P).flatMap (fun i => if i < n then D i else []) =
      (List.range (min P n)).flatMap D
  | 0 => by simp
  | P + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_ite D n P]
    rcases Nat.lt_or_ge P n with h | h
    · have e1 : min (P + 1) n = P + 1 := by omega
      have e2 : min P n = P := by omega
      rw [e1, e2, List.range_succ, List.flatMap_append]
      simp [h]
    · have e : min (P + 1) n = min P n := by omega
      rw [e]
      simp [show ¬ P < n by omega]

private theorem flatMap_range_ite_of_le (D : ℕ → List Bool) {n P : ℕ} (h : n ≤ P) :
    (List.range P).flatMap (fun i => if i < n then D i else []) = (List.range n).flatMap D := by
  rw [flatMap_range_ite, min_eq_right h]

private theorem map_eq_range_map {X Y Z : Type} (l : List X) (c : Y) (g : Y × X → Z) (d : X) :
    l.map (fun b => g (c, b)) = (List.range l.length).map fun i => g (c, l.getD i d) := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map] at h1
    simp [List.getElem?_eq_getElem h1]

private theorem foldl_and_all {X : Type} (f : X → Bool) (l : List X) (acc : Bool) :
    l.foldl (fun acc b => acc && f b) acc = (acc && l.all f) := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => simp [ih, Bool.and_assoc]

/-! ### Indexing and ranges -/

/-- **Indexing with a default is polynomial-time.** Let $\alpha$ be a polynomial-time decodable
type. If $l : \alpha \to \mathrm{List}\ \beta$, $i : \alpha \to \mathbb{N}$ and
$d : \alpha \to \beta$ are polynomial-time computable, then so is the map sending $a$ to the
element of $l(a)$ at index $i(a)$ (counted from $0$), and to $d(a)$ when $i(a) \ge |l(a)|$. -/
theorem polyListGetD [Decodable α] {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : IsPolyTime l) (hi : IsPolyTime i) (hd : IsPolyTime d) :
    IsPolyTime fun a => (l a).getD (i a) (d a) :=
  IsPolyTime.comp (g := fun p : List β × ℕ × β => p.1.getD p.2.1 p.2.2)
    (polyProd hl (polyProd hi hd))
    (polyEncoded (polyIte (polyFrameLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyFrameAt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)) fun p => by
      obtain ⟨L, j, x⟩ := p
      simp only [Function.comp_apply, bitEncode_pair', firstFrame_delimit, afterFrame_delimit,
        BinaryNatEncoding.bitEncode_nat, frameLt_bitEncode, frameAt_bitEncode]
      by_cases h : j < L.length
      · simp [h]
      · simp [h])

/-- **Mapping over a polynomially bounded range is polynomial-time.** Let $\alpha$ and $\gamma$ be
polynomial-time decodable types, let $n : \alpha \to \mathbb{N}$, $c : \alpha \to \gamma$ and
$g : \gamma \times \mathbb{N} \to \beta$ be polynomial-time computable, and let $p$ be a
polynomial with natural coefficients such that $n(a) \le p(|e(a)|)$ for every $a$, where $e$ is
the canonical encoding of $\alpha$. Then the map sending $a$ to the list
$(g(c(a), 0), \dots, g(c(a), n(a) - 1))$ is polynomial-time computable. -/
theorem polyListRangeMap [Decodable α] [Decodable γ] {n : α → ℕ} {c : α → γ}
    {g : γ × ℕ → β} (hn : IsPolyTime n) (hc : IsPolyTime c) (hg : IsPolyTime g)
    (p : Polynomial ℕ) (hb : ∀ a, n a ≤ p.eval (bitEncode a).length) :
    IsPolyTime fun a => (List.range (n a)).map fun i => g (c a, i) := by
  obtain ⟨N, hN, hNe⟩ := exists_raw hn
  obtain ⟨C, hC, hCe⟩ := exists_raw hc
  obtain ⟨G, hG, hGe⟩ := exists_raw hg
  have hG' (x : γ) (i : ℕ) : G (delimit (bitEncode x) ++ encodeNat i) = bitEncode (g (x, i)) :=
    hGe (x, i)
  -- The body reads a unary index `u` and a context `delimit (N s) ++ C s`.
  have hbody : IsPolyTime fun s : List Bool =>
      if decide (decodeNat (encodeNat (firstFrame s).length) <
        decodeNat (firstFrame (afterFrame s))) then
        delimit (G (delimit (afterFrame (afterFrame s)) ++ encodeNat (firstFrame s).length))
      else [] :=
    polyIte (polyNatLt (polyFirstFrame.comp polyLengthBinary)
      (polyAfterFrame.comp polyFirstFrame))
      ((polyPack (polyAfterFrame.comp polyAfterFrame)
        (polyFirstFrame.comp polyLengthBinary)).comp (hG.comp polyDelimit)) (polyConst [])
  have h := polyTabulate (f := fun u ctx => if decide (decodeNat (encodeNat u.length) <
      decodeNat (firstFrame ctx)) then
        delimit (G (delimit (afterFrame ctx) ++ encodeNat u.length)) else [])
    (polySize p) (polyPack hN hC) hbody
  refine polyEncoded h fun a => ?_
  simp only [List.length_replicate, firstFrame_delimit, afterFrame_delimit, hNe, hCe,
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat, hG', decide_eq_true_eq]
  rw [flatMap_range_ite_of_le _ (hb a), bitEncode_flatMap', List.flatMap_map]

/-- **A polynomially bounded range is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type, let $n : \alpha \to \mathbb{N}$ be polynomial-time computable, and let $p$ be a
polynomial with natural coefficients such that $n(a) \le p(|e(a)|)$ for every $a$, where $e$ is
the canonical encoding of $\alpha$. Then the map sending $a$ to the list
$(0, 1, \dots, n(a) - 1)$ is polynomial-time computable. -/
theorem polyListRange [Decodable α] {n : α → ℕ} (hn : IsPolyTime n) (p : Polynomial ℕ)
    (hb : ∀ a, n a ≤ p.eval (bitEncode a).length) : IsPolyTime fun a => List.range (n a) := by
  have h := polyListRangeMap (c := n) (g := fun q : ℕ × ℕ => q.2) hn hn (polySnd isPolyTime_id) p hb
  convert h using 2 with a
  simp

/-! ### Maps, zips and concatenation -/

/-- **Mapping over a list is polynomial-time.** Let $\alpha$, $\beta$ and $\gamma$ be
polynomial-time decodable types. If $c : \alpha \to \gamma$, $l : \alpha \to \mathrm{List}\ \beta$
and $g : \gamma \times \beta \to \delta$ are polynomial-time computable, then so is the map
sending $a$ to the list $(g(c(a), b_1), \dots, g(c(a), b_k))$, where
$l(a) = (b_1, \dots, b_k)$. -/
theorem polyListMap [Decodable α] [Decodable β] [Decodable γ] {c : α → γ} {l : α → List β}
    {g : γ × β → δ} (hc : IsPolyTime c) (hl : IsPolyTime l) (hg : IsPolyTime g) :
    IsPolyTime fun a => (l a).map fun b => g (c a, b) := by
  obtain ⟨d⟩ := Decodable.nonempty (α := β)
  obtain ⟨q, hq⟩ := polyLengthBound hl
  have hg' : IsPolyTime fun t : (γ × List β) × ℕ => g (t.1.1, t.1.2.getD t.2 d) :=
    IsPolyTime.comp (polyProd (polyFst (polyFst isPolyTime_id))
      (polyListGetD (polySnd (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
        (isPolyTime_const d))) hg
  have h := polyListRangeMap (n := fun a => (l a).length) (c := fun a => (c a, l a))
    (g := fun t : (γ × List β) × ℕ => g (t.1.1, t.1.2.getD t.2 d)) (polyListLength hl)
    (polyProd hc hl) hg' q (fun a => (length_le_length_bitEncode _).trans (hq a))
  convert h using 2 with a
  exact map_eq_range_map (l a) (c a) g d

/-- **Concatenation is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If $l, m
: \alpha \to \mathrm{List}\ \beta$ are polynomial-time computable, then so is the map sending $a$ to
the concatenation of $l(a)$ and $m(a)$. -/
theorem polyListAppend [Decodable α] {l m : α → List β} (hl : IsPolyTime l)
    (hm : IsPolyTime m) : IsPolyTime fun a => l a ++ m a :=
  IsPolyTime.comp (g := fun p : List β × List β => p.1 ++ p.2) (polyProd hl hm)
    (polyEncoded (polyAppend polyFirstFrame polyAfterFrame) fun p => by
      obtain ⟨L, M⟩ := p
      simp only [bitEncode_pair', firstFrame_delimit, afterFrame_delimit, bitEncode_append'])

/-- **Testing every element of a list is polynomial-time.** Let $\alpha$, $\beta$ and $\gamma$ be
polynomial-time decodable types. If $c : \alpha \to \gamma$, $l : \alpha \to \mathrm{List}\ \beta$
and $g : \gamma \times \beta \to \mathrm{Bool}$ are polynomial-time computable, then so is the
test whether $g(c(a), b)$ holds for every element $b$ of $l(a)$. -/
theorem polyListAll [Decodable α] [Decodable β] [Decodable γ] {c : α → γ} {l : α → List β}
    {g : γ × β → Bool} (hc : IsPolyTime c) (hl : IsPolyTime l) (hg : IsPolyTime g) :
    IsPolyTime fun a => (l a).all fun b => g (c a, b) := by
  have hf : IsPolyTime fun t : γ × Bool × β => t.2.1 && g (t.1, t.2.2) :=
    polyAnd (polyFst (polySnd isPolyTime_id))
      (IsPolyTime.comp (polyProd (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id))) hg)
  have h := polyFoldl (c := c) (l := l) (init := fun _ => true)
    (f := fun t : γ × Bool × β => t.2.1 && g (t.1, t.2.2)) hc hl (isPolyTime_const true) hf 1
    (fun a j _ => by simp)
  convert h using 2 with a
  exact ((foldl_and_all (fun b => g (c a, b)) (l a) true).trans (Bool.true_and _)).symm

end Cslib.Complexity.PolyTimeKit
