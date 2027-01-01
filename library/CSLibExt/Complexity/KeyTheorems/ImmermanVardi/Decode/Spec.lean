/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic

/-!
# Immerman-Vardi: the decoding of an ordered graph, step by step

The canonical bitstring decoding of a pair `(n, t)` of a natural number and a list of booleans,
spelled out in the form in which a stack machine computes it.

* `bitDecode_pair`: the input splits off one self-delimited block, read as `n` by Mathlib's
  binary decoding `Computability.decodeNat`, and the rest must parse as an edge table
  (`parseTab`), a concatenation of triples `(true, b, false)`.
* `decodeNat_of_reverse`: `decodeNat` evaluated most significant bit first (`horner`), so that
  a machine holding the block reversed on a stack can evaluate it one bit at a time. Every list
  decodes, including those with trailing zeros, which decode as if a final one followed them.
* `layoutOf`: the unary layout of the decoded graph, the function the machine computes, defined
  here so that the machine files can state what they compute; `layoutOf_of_some` and its two
  siblings give its value in terms of the two parsing steps.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder

open MetaMathlibExt.BitstringEncoding Computability

/-! ### The edge table -/

/-- **Parsing an edge table.** A list of booleans parses as the edge table
$(t_1, \dots, t_m)$ when it is the concatenation of the triples
$(\mathrm{true}, t_i, \mathrm{false})$ for $i = 1, \dots, m$; every other list fails to parse. -/
def parseTab : List Bool → Option (List Bool)
  | [] => some []
  | true :: b :: false :: r => (parseTab r).map (b :: ·)
  | _ => none

private theorem bitDecode_bool_nil : bitDecode (α := Bool) [] = none := rfl

private theorem bitDecode_bool_single (b : Bool) : bitDecode (α := Bool) [b] = some b := rfl

private theorem bitDecode_bool_long (b c : Bool) (p : List Bool) :
    bitDecode (α := Bool) (b :: c :: p) = none := rfl

private theorem bind_undelimitBlocksAux (fuel : ℕ) : ∀ l : List Bool, l.length ≤ fuel →
    (undelimitBlocksAux fuel l).bind (·.mapM (bitDecode (α := Bool))) = parseTab l := by
  induction fuel with
  | zero =>
    intro l hl
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
    rfl
  | succ fuel ih =>
    intro l hl
    match l with
    | [] => rfl
    | false :: r =>
      simp only [undelimitBlocksAux, undelimit, Option.bind_some]
      cases undelimitBlocksAux fuel r <;> simp [bitDecode_bool_nil, parseTab]
    | [true] => rfl
    | [true, b] => rfl
    | true :: b :: false :: r =>
      have h := ih r (by simp only [List.length_cons] at hl; omega)
      simp only [undelimitBlocksAux, undelimit, Option.map_some, Option.bind_some, parseTab]
      rw [← h]
      cases undelimitBlocksAux fuel r with
      | none => rfl
      | some bs =>
        simp only [Option.map_some, Option.bind_some, List.mapM_cons, bitDecode_bool_single]
        cases List.mapM (bitDecode (α := Bool)) bs <;> rfl
    | true :: b :: true :: [] => rfl
    | true :: b :: true :: c :: r =>
      simp only [undelimitBlocksAux, undelimit, parseTab]
      cases undelimit r with
      | none => rfl
      | some p =>
        simp only [Option.map_some, Option.bind_some]
        cases undelimitBlocksAux fuel p.2 <;> simp [bitDecode_bool_long]

private theorem bitDecode_list (l : List Bool) : bitDecode (α := List Bool) l = parseTab l :=
  bind_undelimitBlocksAux l.length l le_rfl

private theorem bitDecode_nat (l : List Bool) : bitDecode (α := ℕ) l = some (decodeNat l) := rfl

private theorem bitDecode_pair (x : List Bool) :
    bitDecode (α := ℕ × List Bool) x =
      (undelimit x).bind fun p => (parseTab p.2).map fun t => (decodeNat p.1, t) := by
  unfold bitDecode instProd
  rcases hu : undelimit x with _ | ⟨block, rest⟩
  · simp only [hu, Option.bind_none]
  · simp only [hu, Option.bind_some, bitDecode_nat, bitDecode_list]
    rcases parseTab rest with _ | t <;> rfl

theorem undelimit_length : ∀ {x b rest : List Bool}, undelimit x = some (b, rest) →
    x.length = 2 * b.length + 1 + rest.length
  | false :: r, b, rest, h => by
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_cons, List.length_nil]
      omega
  | true :: c :: input, b, rest, h => by
      simp only [undelimit, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨b', r', h', rfl, rfl⟩ := h
      have := undelimit_length h'
      simp only [List.length_cons]
      omega
  | [], _, _, h => by simp [undelimit] at h
  | [true], _, _, h => by simp [undelimit] at h

theorem parseTab_length : ∀ {r t : List Bool}, parseTab r = some t → r.length = 3 * t.length
  | [], t, h => by simp only [parseTab, Option.some.injEq] at h; subst h; rfl
  | true :: b :: false :: r, t, h => by
      simp only [parseTab, Option.map_eq_some_iff] at h
      obtain ⟨t', h', rfl⟩ := h
      have := parseTab_length h'
      simp only [List.length_cons]
      omega
  | false :: _, _, h => by simp [parseTab] at h
  | [true], _, h => by simp [parseTab] at h
  | [true, _], _, h => by simp [parseTab] at h
  | true :: _ :: true :: _, _, h => by simp [parseTab] at h

/-! ### The number block, most significant bit first -/

/-- **Horner evaluation of binary digits.** For a natural number $v$ and bits
$b_1, \dots, b_k$, read most significant first, the Horner value is defined by
$h(v, ()) = v$ and $h(v, (b_1, \dots, b_k)) = h(2v + b_1, (b_2, \dots, b_k))$, so that
$h(v, (b_1, \dots, b_k)) = 2^k v + \sum_{i=1}^{k} b_i 2^{k-i}$. -/
def horner : ℕ → List Bool → ℕ
  | v, [] => v
  | v, b :: r => horner (2 * v + b.toNat) r

private theorem horner_append (v : ℕ) (r : List Bool) (b : Bool) :
    horner v (r ++ [b]) = 2 * horner v r + b.toNat := by
  induction r generalizing v with
  | nil => rfl
  | cons c r ih => exact ih _

theorem le_horner (v : ℕ) (r : List Bool) : v ≤ horner v r := by
  induction r generalizing v with
  | nil => exact le_rfl
  | cons c r ih => exact le_trans (by omega) (ih _)

/-- **Dropping a leading one.** For a list of bits $(b_1, \dots, b_k)$, the list
$(b_2, \dots, b_k)$ when $b_1$ is true, and the list itself otherwise (in particular when it is
empty). -/
private def dropTrue : List Bool → List Bool
  | true :: r => r
  | r => r

private theorem dropTrue_append {r : List Bool} (hr : r ≠ []) (b : Bool) :
    dropTrue (r ++ [b]) = dropTrue r ++ [b] := by
  match r with
  | [] => exact absurd rfl hr
  | true :: s => rfl
  | false :: s => rfl

private theorem decodePosNum_eq : ∀ l : List Bool,
    (decodePosNum l : ℕ) = horner 1 (dropTrue l.reverse)
  | [] => by simp [decodePosNum, dropTrue, horner]
  | false :: l => by
      have ih := decodePosNum_eq l
      rw [decodePosNum, PosNum.cast_bit0, ih, List.reverse_cons]
      by_cases hl : l.reverse = []
      · rw [hl]; rw [List.reverse_eq_nil_iff] at hl; subst hl; rfl
      · rw [dropTrue_append hl, horner_append, Bool.toNat_false]
        omega
  | true :: l => by
      by_cases hl : l = []
      · subst hl; simp [decodePosNum, dropTrue, horner]
      · have ih := decodePosNum_eq l
        have hl' : l.reverse ≠ [] := by simpa using hl
        rw [decodePosNum, ite_eq_right hl, PosNum.cast_bit1, ih, List.reverse_cons,
          dropTrue_append hl', horner_append, Bool.toNat_true]
        omega

private theorem decodeNat_eq (l : List Bool) :
    decodeNat l = if l = [] then 0 else horner 1 (dropTrue l.reverse) := by
  unfold decodeNat decodeNum
  by_cases hl : l = []
  · subst hl; simp
  · simp [hl, decodePosNum_eq]

theorem decodeNat_nil : decodeNat [] = 0 := rfl

theorem decodeNat_of_reverse {l s : List Bool} {c : Bool} (h : l.reverse = c :: s) :
    decodeNat l = horner (if c then 1 else 2) s := by
  have hl : l ≠ [] := by rintro rfl; simp at h
  rw [decodeNat_eq, ite_eq_right hl, h]
  cases c <;> rfl

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.LayoutDecoder

/-! ### The layout -/

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.BitstringEncoding

/-- **Unary layout of a decoded ordered graph.** For a bitstring $x$ that decodes, under the
canonical bitstring encoding of pairs of a natural number and a list of booleans, to $(n, t)$
with $t$ of length exactly $n^2$, the unary layout of $x$ is $1^n\,0\,t$; for every other $x$ it
is the empty bitstring. -/
def layoutOf (x : List Bool) : List Bool :=
  match bitDecode (α := ℕ × List Bool) x with
  | some (n, t) => if t.length = n * n then layout n t else []
  | none => []

namespace LayoutDecoder

open Computability

theorem layoutOf_of_undelimit_none {x : List Bool} (h : undelimit x = none) :
    layoutOf x = [] := by
  simp [layoutOf, bitDecode_pair, h]

theorem layoutOf_of_parseTab_none {x b rest : List Bool} (h : undelimit x = some (b, rest))
    (h' : parseTab rest = none) : layoutOf x = [] := by
  simp [layoutOf, bitDecode_pair, h, h']

theorem layoutOf_of_some {x b rest t : List Bool} (h : undelimit x = some (b, rest))
    (h' : parseTab rest = some t) :
    layoutOf x = if t.length = decodeNat b * decodeNat b then layout (decodeNat b) t else [] := by
  simp [layoutOf, bitDecode_pair, h, h']

end LayoutDecoder

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
