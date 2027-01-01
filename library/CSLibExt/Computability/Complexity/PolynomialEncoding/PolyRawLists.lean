/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Raw polynomial-time operations on lists and binary numbers
-/
module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal

/-!
# Raw polynomial-time operations on lists and binary numbers

Reversal, tail, sum and first position of a value for lists; the pairing `Nat.pair` and binary
digits for natural numbers. Each is a raw polynomial-time map
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`). The module also records bounds on the lengths of
the encodings of pairs and lists.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.PolyRaw

open MetaMathlibExt ComplexityTheory BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-! ### Encoding lengths -/

/-- **An entry of a list has an encoding no longer than that of the list.** -/
theorem length_encode_mem_le {l : List β} {x : β} (h : x ∈ l) :
    (bitEncode x).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [encode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- **A list whose entries have encodings of length at most `B`** has an encoding of length at most
`(2 B + 1)` times its length. -/
theorem length_encode_list_le (l : List β) (B : ℕ) (h : ∀ x ∈ l, (bitEncode x).length ≤ B) :
    (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encode_nil]
  | cons x l ih =>
    rw [encode_cons, List.length_append, length_delimit, List.length_cons, Nat.add_mul,
      Nat.one_mul]
    have h₁ := h x (by simp)
    have h₂ := ih fun y hy => h y (by simp [hy])
    omega

/-- **The encodings of the prefixes of a list are no longer than its encoding.** -/
theorem length_encode_take (l : List β) (j : ℕ) :
    (bitEncode (l.take j)).length ≤ (bitEncode l).length := by
  conv_rhs => rw [← List.take_append_drop j l, encode_append, List.length_append]
  omega

/-- **The length of the encoding of a pair.** -/
theorem length_encode_prod (p : β × γ) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  rw [encode_prod, List.length_append, length_delimit]

/-- **The first component of a pair has an encoding no longer than that of the pair.** -/
theorem length_encode_fst_le (p : β × γ) : (bitEncode p.1).length ≤ (bitEncode p).length := by
  rw [length_encode_prod]; omega

/-- **The second component of a pair has an encoding no longer than that of the pair.** -/
theorem length_encode_snd_le (p : β × γ) : (bitEncode p.2).length ≤ (bitEncode p).length := by
  rw [length_encode_prod]; omega

/-- **An entry looked up in a list** has an encoding no longer than those of the list and of the
default together. -/
theorem length_encode_getD_le (l : List β) (i : ℕ) (d : β) :
    (bitEncode (l.getD i d)).length ≤ (bitEncode l).length + (bitEncode d).length := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have := length_encode_mem_le (List.getElem_mem hi)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

/-- **The encodings of natural numbers have monotone lengths.** -/
theorem length_encode_nat_mono {a b : ℕ} (h : a ≤ b) :
    (bitEncode a).length ≤ (bitEncode b).length := by
  simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  exact Nat.size_le_size h

/-- **The encoding of a sum** is at most one bit longer than those of the two summands together. -/
theorem length_encode_add_le (a b : ℕ) :
    (bitEncode (a + b)).length ≤ (bitEncode a).length + (bitEncode b).length + 1 := by
  simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  rw [Nat.size_le]
  have h₁ := Nat.lt_size_self a
  have h₂ := Nat.lt_size_self b
  have h₃ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  omega

/-! ### Lists -/

/-- **Emptiness of a list is raw polynomial-time.** -/
theorem isNil {l : α → List β} (hl : PolyRaw l) : PolyRaw (fun a => (l a).isEmpty) :=
  (eqNat (comp hl length) (const 0)).congr fun a => by
    rcases l a with _ | ⟨x, m⟩ <;> simp

/-- **Reversal is raw polynomial-time.** -/
theorem reverse : PolyRaw (fun l : List β => l.reverse) := by
  refine (foldl_delimit (c := fun _ : List β => ([] : List β)) (l := fun l => l)
    (f := fun p => p.2.2 :: p.2.1) (const []) PolyRaw.id (cons (comp snd snd) (comp snd fst))
    fun _ s x => ?_).congr fun l => List.foldl_flip_cons_eq_append'.trans (List.append_nil _)
  change (bitEncode (x :: s)).length ≤ _
  rw [encode_cons, List.length_append, length_delimit]
  omega

omit [BitstringEncoding β] in
private theorem tail_eq_flatMap (l : List β) :
    l.tail = l.zipIdx.flatMap fun p => if p.2 = 0 then [] else [p.1] := by
  rcases l with _ | ⟨x, rest⟩
  · rfl
  · simp only [List.tail_cons, List.zipIdx_cons, List.flatMap_cons, zero_add, ↓reduceIte,
      List.nil_append]
    have : ∀ (m : List β) (n : ℕ), 0 < n →
        (m.zipIdx n).flatMap (fun p => if p.2 = 0 then [] else [p.1]) = m := by
      intro m
      induction m with
      | nil => intro n _; rfl
      | cons y m ih =>
        intro n hn
        simp only [List.zipIdx_cons, List.flatMap_cons, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte,
          List.singleton_append, ih (n + 1) (by omega)]
    exact (this rest 1 (by omega)).symm

/-- **The tail of a list is raw polynomial-time.** -/
theorem tail : PolyRaw (fun l : List β => l.tail) := by
  have hf : PolyRaw (fun p : List β × (β × ℕ) => if p.2.2 = 0 then ([] : List β) else [p.2.1]) :=
    (ite (eqNat (comp snd snd) (const 0)) nil (singleton (comp snd fst))).congr fun p => by simp
  exact (listFlatMapIdx (h := fun l : List β => l)
    (f := fun _ p => if p.2 = 0 then ([] : List β) else [p.1]) PolyRaw.id hf).congr
      fun l => (tail_eq_flatMap l).symm

/-- **Summation is raw polynomial-time.** The map sending a list of natural numbers to its sum is
raw polynomial-time. -/
theorem sum : PolyRaw (fun l : List ℕ => l.sum) := by
  refine (foldl_delimit (c := fun _ : List ℕ => 0) (l := fun l => l) (f := fun p => p.2.1 + p.2.2)
    (const 0) PolyRaw.id (natAdd (comp snd fst) (comp snd snd)) fun _ s x => ?_).congr
      fun l => List.sum_eq_foldl_nat.symm
  have := length_encode_add_le s x
  simp only
  omega

private theorem idxOf_eq (a : ℕ) : ∀ (L : List ℕ) (n : ℕ),
    ((L.zipIdx n).flatMap (fun p => if p.1 = a then [p.2] else []) ++ [n + L.length]).getD 0 0 =
      n + L.idxOf a := by
  intro L
  induction L with
  | nil => intro n; simp
  | cons b L ih =>
    intro n
    simp only [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
    by_cases h : b = a
    · subst h
      simp
    · have := ih (n + 1)
      simp only [h, ↓reduceIte, List.nil_append]
      rw [show n + (L.length + 1) = n + 1 + L.length by omega, this,
        List.idxOf_cons_ne _ h]
      omega

/-- **The first position of a value in a list is raw polynomial-time.** The map sending `(L, a)` to
the least `i` with `L_i = a`, or to the length of `L` when `a` does not occur in it, is raw
polynomial-time. -/
theorem idxOf : PolyRaw (fun p : List ℕ × ℕ => p.1.idxOf p.2) := by
  have hf : PolyRaw (fun q : (List ℕ × ℕ) × (ℕ × ℕ) =>
      if q.2.1 = q.1.2 then [q.2.2] else ([] : List ℕ)) :=
    (ite (eqNat (comp snd fst) (comp fst snd)) (singleton (comp snd snd)) nil).congr
      fun p => by simp
  have h := append (listFlatMapIdx (h := fun p : List ℕ × ℕ => p.1)
    (f := fun p xi => if xi.1 = p.2 then [xi.2] else ([] : List ℕ)) fst hf)
    (singleton (comp fst length))
  refine (comp (pair h (const 0)) (getD 0)).congr fun p => ?_
  have := idxOf_eq p.2 p.1 0
  simpa using this

/-! ### Binary numbers -/

/-- **Pairing of natural numbers is raw polynomial-time**, for raw polynomial-time components. -/
theorem natPair {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => Nat.pair (f a) (g a)) :=
  (ite (lt hf hg) (natAdd (natMul hg hg) hf)
    (natAdd (natAdd (natMul hf hf) hf) hg)).congr fun a => by
    simp [Nat.pair]

private theorem testBit_bitsVal : ∀ (l : List Bool) (j : ℕ),
    (MetaMathlibExt.TM2Recursive.bitsVal l).testBit j = l.getD j false
  | [], j => by simp [MetaMathlibExt.TM2Recursive.bitsVal_nil]
  | b :: l, j => by
    have e : MetaMathlibExt.TM2Recursive.bitsVal (b :: l) =
        Nat.bit b (MetaMathlibExt.TM2Recursive.bitsVal l) := by
      rw [MetaMathlibExt.TM2Recursive.bitsVal_cons, Nat.bit_val]; omega
    rw [e]
    rcases j with _ | j
    · rw [Nat.testBit_bit_zero]; rfl
    · rw [Nat.testBit_bit_succ, testBit_bitsVal l j]; rfl

/-- **Binary digits are raw polynomial-time.** The map sending `(n, j)` to the digit `j` of `n` in
base two is raw polynomial-time. -/
theorem testBit : PolyRaw (fun p : ℕ × ℕ => p.1.testBit p.2) := by
  have hb : PolyRaw (fun n : ℕ => bitEncode n) :=
    ⟨fun x => bitEncode x, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun _ => rfl⟩
  refine (comp (pair (comp fst hb) snd) (getD false)).congr fun p => ?_
  rw [encode_nat, ← testBit_bitsVal, MetaMathlibExt.TM2Recursive.bitsVal_encodeNat]

end Cslib.Complexity.PolynomialEncoding.PolyRaw
