/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.ImmermanVardi.Basic
public import CSLibExt.Computability.Complexity.PairEncodingConverter

/-!
# Immerman-Vardi arithmetic: the bits of the machine input

The machine input of an ordered graph with `n` vertices is the triple encoding (each bit `b`
becomes `1 b 0`) of the canonical encoding, which is the self-delimiting binary expansion of `n`
followed by the triple encoding of the edge table. This file computes its length and describes
its bits counted from the end.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

open MetaMathlibExt.BitstringEncoding

private theorem inputWord_eq (G : OrderedGraph) :
    inputWord G = (encodedGraph G).flatMap fun b => [true, b, false] :=
  Cslib.Complexity.DenseSAT.Converter.bitEncode_list (encodedGraph G)

private theorem encodedGraph_eq_append (G : OrderedGraph) :
    encodedGraph G = delimit (Computability.encodeNat G.1) ++
      (canonTable G).flatMap fun b => [true, b, false] :=
  congrArg (delimit (Computability.encodeNat G.1) ++ ·)
    (Cslib.Complexity.DenseSAT.Converter.bitEncode_list (canonTable G))

private theorem length_canonTable (G : OrderedGraph) : (canonTable G).length = G.1 * G.1 := by
  simp [canonTable]

private theorem length_flatMap_triple (x y : Bool) (l : List Bool) :
    (l.flatMap fun b => [x, b, y]).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    ring

theorem length_encodedGraph (G : OrderedGraph) :
    (encodedGraph G).length = 2 * G.1.size + 1 + 3 * (G.1 * G.1) := by
  rw [encodedGraph_eq_append, List.length_append, length_delimit, length_flatMap_triple,
    length_canonTable, MetaMathlibExt.BinaryNatEncoding.length_encodeNat]

private theorem reverse_flatMap_triple (x y : Bool) (l : List Bool) :
    (l.flatMap fun b => [x, b, y]).reverse = l.reverse.flatMap fun b => [y, b, x] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem reverse_flatMap_pair (x : Bool) (l : List Bool) :
    (l.flatMap fun b => [x, b]).reverse = l.reverse.flatMap fun b => [b, x] := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem getElem?_flatMap_triple (x y : Bool) (l : List Bool) (q : ℕ) :
    (l.flatMap fun b => [x, b, y])[3 * q]? = l[q]?.map (fun _ => x) ∧
    (l.flatMap fun b => [x, b, y])[3 * q + 1]? = l[q]? ∧
    (l.flatMap fun b => [x, b, y])[3 * q + 2]? = l[q]?.map (fun _ => y) := by
  induction l generalizing q with
  | nil => simp
  | cons b l ih =>
    cases q with
    | zero => simp [List.flatMap_cons]
    | succ q =>
      obtain ⟨h0, h1, h2⟩ := ih q
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (q + 1) = 3 * q + 1 + 1 + 1 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem?_cons_succ] using h0
      · rw [show 3 * (q + 1) + 1 = 3 * q + 1 + 1 + 1 + 1 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem?_cons_succ] using h1
      · rw [show 3 * (q + 1) + 2 = 3 * q + 2 + 1 + 1 + 1 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem?_cons_succ] using h2

private theorem getElem?_flatMap_pair (y : Bool) (l : List Bool) (q : ℕ) :
    (l.flatMap fun b => [b, y])[2 * q]? = l[q]? ∧
    (l.flatMap fun b => [b, y])[2 * q + 1]? = l[q]?.map (fun _ => y) := by
  induction l generalizing q with
  | nil => simp
  | cons b l ih =>
    cases q with
    | zero => simp [List.flatMap_cons]
    | succ q =>
      obtain ⟨h0, h1⟩ := ih q
      refine ⟨?_, ?_⟩
      · rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem?_cons_succ] using h0
      · rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring]
        simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem?_cons_succ] using h1

-- Reading a triple encoding `x b y` from position `3 q + j`.
private theorem getElem?_flatMap_triple_eq_some (x y : Bool) (l : List Bool) (r : ℕ) (c : Bool) :
    (l.flatMap fun b => [x, b, y])[r]? = some c ↔
      ∃ q, ∃ e : Bool, l[q]? = some e ∧
        ((r = 3 * q ∧ c = x) ∨ (r = 3 * q + 1 ∧ c = e) ∨ (r = 3 * q + 2 ∧ c = y)) := by
  obtain ⟨h0, h1, h2⟩ := getElem?_flatMap_triple x y l (r / 3)
  constructor
  · intro h
    have hr := Nat.div_add_mod r 3
    rcases (by omega : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2) with hm | hm | hm
    · have h' : l[r / 3]?.map (fun _ => x) = some c := by
        rw [← h0, ← h]
        congr 1
        omega
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact ⟨r / 3, e, he, Or.inl ⟨by omega, rfl⟩⟩
    · have h' : l[r / 3]? = some c := by
        rw [← h1, ← h]
        congr 1
        omega
      exact ⟨r / 3, c, h', Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    · have h' : l[r / 3]?.map (fun _ => y) = some c := by
        rw [← h2, ← h]
        congr 1
        omega
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h'
      exact ⟨r / 3, e, he, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
  · rintro ⟨q, e, hq, (⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩)⟩
    · simp [(getElem?_flatMap_triple x y l q).1, hq, hc]
    · simp [(getElem?_flatMap_triple x y l q).2.1, hq, hc]
    · simp [(getElem?_flatMap_triple x y l q).2.2, hq, hc]

private theorem getD_encodePosNum (p : PosNum) (i : ℕ) :
    (Computability.encodePosNum p).getD i false = (p : ℕ).testBit i := by
  induction p generalizing i with
  | one => cases i <;> simp [Computability.encodePosNum, Nat.testBit_succ, PosNum.cast_one']
  | bit0 p ih =>
    cases i with
    | zero =>
      change false = ((PosNum.bit0 p : PosNum) : ℕ).testBit 0
      rw [PosNum.cast_bit0, Nat.testBit_zero]
      exact (decide_eq_false (by omega)).symm
    | succ i =>
      simp only [Computability.encodePosNum, List.getD_cons_succ, ih, PosNum.cast_bit0,
        Nat.testBit_succ]
      congr 1
      omega
  | bit1 p ih =>
    cases i with
    | zero =>
      change true = ((PosNum.bit1 p : PosNum) : ℕ).testBit 0
      rw [PosNum.cast_bit1, Nat.testBit_zero]
      exact (decide_eq_true (by omega)).symm
    | succ i =>
      simp only [Computability.encodePosNum, List.getD_cons_succ, ih, PosNum.cast_bit1,
        Nat.testBit_succ]
      congr 1
      omega

private theorem getD_encodeNat (n i : ℕ) :
    (Computability.encodeNat n).getD i false = n.testBit i := by
  unfold Computability.encodeNat
  conv_rhs => rw [← Num.to_of_nat n]
  cases (n : Num) with
  | zero => simp [Computability.encodeNum]
  | pos p => simpa [Computability.encodeNum] using getD_encodePosNum p i

-- The self-delimiting binary expansion of `n`, read from its end.
theorem reverse_delimit_encodeNat_getElem? (n q : ℕ) (c : Bool) :
    (delimit (Computability.encodeNat n)).reverse[q]? = some c ↔
      (q = 0 ∧ c = false) ∨ ∃ u < n.size,
        (q = 2 * u + 1 ∧ c = n.testBit (n.size - 1 - u)) ∨ (q = 2 * u + 2 ∧ c = true) := by
  have hlen : (Computability.encodeNat n).length = n.size :=
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat n
  rw [Cslib.Complexity.DenseSAT.Converter.delimit_eq, List.reverse_append, reverse_flatMap_pair]
  have hrev : ∀ u, (Computability.encodeNat n).reverse[u]? =
      if u < n.size then some (n.testBit (n.size - 1 - u)) else none := by
    intro u
    split_ifs with hu
    · rw [List.getElem?_reverse (by omega), hlen, List.getElem?_eq_getElem (by omega),
        ← getD_encodeNat n, List.getD_eq_getElem _ _ (by omega)]
    · exact List.getElem?_eq_none (by rw [List.length_reverse]; omega)
  cases q with
  | zero => simp
  | succ q =>
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_succ]
    rcases Nat.even_or_odd' q with ⟨u, rfl | rfl⟩
    · rw [(getElem?_flatMap_pair true (Computability.encodeNat n).reverse u).1, hrev]
      split_ifs with hu
      · simp only [Option.some.injEq, false_and, false_or]
        constructor
        · rintro rfl
          exact ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨u', hu', ⟨h1, rfl⟩ | ⟨h1, -⟩⟩
          · obtain rfl : u = u' := by omega
            rfl
          · omega
      · simp only [false_and, false_or, false_iff, not_exists]
        rintro u' ⟨hu', ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> omega
    · rw [(getElem?_flatMap_pair true (Computability.encodeNat n).reverse u).2, hrev]
      split_ifs with hu
      · simp only [Option.map_some, Option.some.injEq, false_and, false_or]
        constructor
        · rintro rfl
          exact ⟨u, hu, Or.inr ⟨by omega, rfl⟩⟩
        · rintro ⟨u', hu', ⟨h1, -⟩ | ⟨h1, rfl⟩⟩
          · omega
          · rfl
      · simp only [Option.map_none, reduceCtorEq, false_and, false_or, false_iff,
          not_exists]
        rintro u' ⟨hu', ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> omega

private theorem getElem?_canonTable (G : OrderedGraph) (m : ℕ) :
    (canonTable G)[m]? = if m < G.1 * G.1 then some (G.2.getD m false) else none := by
  unfold canonTable
  split_ifs with h <;> simp [h]

private theorem reverse_canonTable_getElem? (G : OrderedGraph) (p : ℕ) (e : Bool) :
    (canonTable G).reverse[p]? = some e ↔
      p < G.1 * G.1 ∧ G.2.getD (G.1 * G.1 - 1 - p) false = e := by
  by_cases hp : p < G.1 * G.1
  · rw [List.getElem?_reverse (by rwa [length_canonTable]), length_canonTable,
      getElem?_canonTable]
    simp [hp, show G.1 * G.1 - 1 - p < G.1 * G.1 by omega]
  · rw [List.getElem?_eq_none (by rw [List.length_reverse, length_canonTable]; omega)]
    simp [hp]

-- The canonical encoding read from its end: the reversed edge table, then the binary
-- expansion of the number of vertices.
theorem encodedGraph_reverse_getElem? (G : OrderedGraph) (q : ℕ) (c : Bool) :
    (encodedGraph G).reverse[q]? = some c ↔
      (∃ p < G.1 * G.1, (q = 3 * p ∧ c = false) ∨
        (q = 3 * p + 1 ∧ c = G.2.getD (G.1 * G.1 - 1 - p) false) ∨
        (q = 3 * p + 2 ∧ c = true)) ∨
      ∃ q', q = 3 * (G.1 * G.1) + q' ∧
        (delimit (Computability.encodeNat G.1)).reverse[q']? = some c := by
  rw [encodedGraph_eq_append, List.reverse_append, reverse_flatMap_triple]
  have hlen : ((canonTable G).reverse.flatMap fun b => [false, b, true]).length =
      3 * (G.1 * G.1) := by
    rw [length_flatMap_triple, List.length_reverse, length_canonTable]
  by_cases hq : q < 3 * (G.1 * G.1)
  · rw [List.getElem?_append_left (by rw [hlen]; exact hq), getElem?_flatMap_triple_eq_some]
    simp only [reverse_canonTable_getElem?]
    constructor
    · rintro ⟨p, e, ⟨hp, rfl⟩, h⟩
      exact Or.inl ⟨p, hp, h⟩
    · rintro (⟨p, hp, h⟩ | ⟨q', rfl, -⟩)
      · exact ⟨p, _, ⟨hp, rfl⟩, h⟩
      · omega
  · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
    constructor
    · intro h
      exact Or.inr ⟨q - 3 * (G.1 * G.1), by omega, h⟩
    · rintro (⟨p, hp, h⟩ | ⟨q', rfl, h⟩)
      · exfalso
        rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      · simpa using h

theorem inputWord_reverse_getElem?_iff (G : OrderedGraph) (r : ℕ) (b : Bool) :
    (inputWord G).reverse[r]? = some b ↔ ∃ q, ∃ e : Bool,
      (encodedGraph G).reverse[q]? = some e ∧
        ((r = 3 * q ∧ b = false) ∨ (r = 3 * q + 1 ∧ b = e) ∨ (r = 3 * q + 2 ∧ b = true)) := by
  rw [inputWord_eq, reverse_flatMap_triple, getElem?_flatMap_triple_eq_some]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

/-! ### The frozen length of the machine input -/

namespace MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi

open MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi.Arith

theorem length_inputWord (G : OrderedGraph) :
    (inputWord G).length = 3 * (2 * G.1.size + 1 + 3 * (G.1 * G.1)) := by
  rw [inputWord_eq, length_flatMap_triple, length_encodedGraph]

end MetaMathlibExt.Complexity.KeyTheorems.ImmermanVardi
