/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Computability.NFA
public import MathlibExt.Data.Nat.BitEncodingLaws

/-!
# Fixed-width binary arithmetic on regular languages

Read the bits from right to left, starting with carry $b$. On input bit $d$, split
`a * d + carry` into a low output bit and a new carry. The carry stays at most `max a b`.
An NFA for the output guesses the input letters and runs the input DFA alongside the carry
machine. Reversing before and after the transduction gives big-endian words again.
-/

@[expose] public section

namespace Cslib.Automata.MealyMachine

variable {Q S I O : Type*} (M : MealyMachine Q I O) (D : DFA I S)

private def imageNFA : NFA O (Q × S) where
  start := {(M.start, D.start)}
  accept := {p | p.2 ∈ D.accept}
  step p y := ⋃ x, ⋃ (_ : (M.step p.1 x).2 = y), {((M.step p.1 x).1, D.step p.2 x)}

private theorem mem_imageNFA_acceptsFrom (q : Q) (s : S) (ys : List O) :
    ys ∈ (imageNFA M D).acceptsFrom {(q, s)} ↔
      ∃ xs, D.evalFrom s xs ∈ D.accept ∧ M.runOut q xs = ys := by
  induction ys generalizing q s with
  | nil =>
    rw [NFA.nil_mem_acceptsFrom]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    constructor
    · exact fun h => ⟨[], h, rfl⟩
    · rintro ⟨_ | ⟨x, xs⟩, h, he⟩
      · exact h
      · simp [runOut_cons] at he
  | cons y ys ih =>
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
    change ys ∈ (imageNFA M D).acceptsFrom
      (⋃ x, ⋃ (_ : (M.step q x).2 = y), {((M.step q x).1, D.step s x)}) ↔ _
    simp only [NFA.acceptsFrom_iUnion]
    refine (Set.mem_iUnion₂ (x := ys) (s := fun x (_ : (M.step q x).2 = y) =>
      (imageNFA M D).acceptsFrom {((M.step q x).1, D.step s x)})).trans ?_
    constructor
    · rintro ⟨x, rfl, hxs⟩
      obtain ⟨xs, h, rfl⟩ := (ih _ _).1 hxs
      exact ⟨x :: xs, h, M.runOut_cons q x xs⟩
    · rintro ⟨_ | ⟨x, xs⟩, h, he⟩
      · contradiction
      · rw [runOut_cons, List.cons.injEq] at he
        exact ⟨x, he.1, (ih _ _).2 ⟨xs, h, he.2⟩⟩

-- Image recognition specialized to letter-to-letter machines; used only by the carry construction.
private theorem isRegular_carry_transduction [Finite Q] {L : Language I} (hL : L.IsRegular) :
    Language.IsRegular (M.transduce '' L) := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨S, _, D, rfl⟩ := hL
  refine Language.isRegular_iff.2 ⟨_, inferInstance, (imageNFA M D).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext ys
  exact mem_imageNFA_acceptsFrom M D M.start D.start ys

end Cslib.Automata.MealyMachine

namespace Cslib.Language

open Automata

/-- **Finite carry machine for affine binary arithmetic.** Starting with carry $b$,
read bits least significant first. For each bit $d$ and carry $q$, emit the low bit of
$ad+q$ and retain its quotient by two in the state set $0,\ldots,\max(a,b)$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a–c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity under truncated increment, doubling and tripling. The finite carry machine for
arbitrary natural coefficients is defined here. -/
def affineCarryMachine (a b : ℕ) : MealyMachine (Fin (max a b + 1)) Bool Bool where
  start := ⟨b, by omega⟩
  step q d :=
    let t := a * d.toNat + q.val
    (⟨t / 2, by dsimp [t]; cases d <;> simp <;> omega⟩, t.testBit 0)

/-- **Fixed-width affine binary map.** On a big-endian word of length $k$ and value $n$,
compute the $k$-bit encoding of $an+b$, discarding overflow. Leading zeros count toward
$k$, and the empty word maps to itself.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a–c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The three fixed-width
operations are specified in the exercise. The general affine map with overflow discarded is
defined here. -/
def affineBits (a b : ℕ) (w : List Bool) : List Bool :=
  ((affineCarryMachine a b).transduce w.reverse).reverse

private theorem carryRun (a b : ℕ) (q : Fin (max a b + 1)) (xs : List Bool) :
    ((affineCarryMachine a b).runOut q xs).reverse =
      Nat.toBitsBE xs.length (a * Nat.ofBitsBE xs.reverse + q.val) := by
  induction xs generalizing q with
  | nil => rfl
  | cons d xs ih =>
    rw [MealyMachine.runOut_cons, List.reverse_cons, ih, List.length_cons, List.reverse_cons,
      Nat.ofBitsBE_append, Nat.toBitsBE_add]
    have hd : Nat.ofBitsBE [d] = d.toNat := by cases d <;> rfl
    let t := a * d.toNat + q.val
    have hn : a * (Nat.ofBitsBE xs.reverse * 2 ^ [d].length + Nat.ofBitsBE [d]) + q.val =
        a * Nat.ofBitsBE xs.reverse * 2 + t := by
      rw [hd]
      simp only [t, List.length_singleton, pow_one, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
    rw [hn]
    change Nat.toBitsBE _ (a * Nat.ofBitsBE xs.reverse + t / 2) ++ [t.testBit 0] =
      Nat.toBitsBE _ ((a * Nat.ofBitsBE xs.reverse * 2 + t) >>> 1) ++
        [(a * Nat.ofBitsBE xs.reverse * 2 + t).testBit 0]
    rw [Nat.shiftRight_eq_div_pow]
    congr 2
    · rw [pow_one, Nat.mul_comm _ 2, Nat.mul_add_div (by decide : 0 < 2)]
    · simp [Nat.testBit_zero, Nat.add_mod]

/-- **Arithmetic semantics of the carry machine.** For all natural coefficients and every
big-endian input word, the output is the affine value encoded at the original width.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a–c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise specifies
the three special fixed-width operations and asks for regularity. The semantics for all natural
coefficients is proved here. -/
theorem affineBits_eq_toBitsBE (a b : ℕ) (w : List Bool) :
    affineBits a b w = Nat.toBitsBE w.length (a * Nat.ofBitsBE w + b) := by
  have h := carryRun a b (affineCarryMachine a b).start w.reverse
  rw [List.length_reverse, List.reverse_reverse] at h
  exact h

/-- **Value of the fixed-width affine image.** Decoding the output gives the affine value
modulo $2^k$, where $k$ is the input length, including modulus one for the empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a–c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise specifies
truncation in those three special cases. The modular value formula for the general affine map,
including width zero, is proved here. -/
theorem ofBitsBE_affineBits (a b : ℕ) (w : List Bool) :
    Nat.ofBitsBE (affineBits a b w) = (a * Nat.ofBitsBE w + b) % 2 ^ w.length := by
  rw [affineBits_eq_toBitsBE, Nat.ofBitsBE_toBitsBE]

/-- **Fixed-width affine images preserve regularity.** For natural $a$ and $b$, replacing every
word of a regular binary language by the big-endian encoding of $an+b$ at the input's
width gives a regular language. Here $n$ is the input value; leading zeros are allowed.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a–c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks about
the images under increment, doubling and tripling. Regularity for all natural affine coefficients
is proved here. -/
theorem IsRegular.affineBits_image {L : Language Bool} (hL : L.IsRegular) (a b : ℕ) :
    Language.IsRegular (affineBits a b '' L) := by
  have h := ((affineCarryMachine a b).isRegular_carry_transduction hL.reverse).reverse
  suffices heq : (affineBits a b '' L : Language Bool) =
      (Language.reverse ((affineCarryMachine a b).transduce '' L.reverse)) by rwa [heq]
  ext y
  change (∃ x ∈ L, affineBits a b x = y) ↔
    ∃ z, z.reverse ∈ L ∧ (affineCarryMachine a b).transduce z = y.reverse
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.reverse, by simpa, by simp [affineBits]⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z.reverse, hz, by simp [affineBits, he]⟩

/-- **Fixed-width increment preserves regularity.** Increment every word of a regular binary
language by one, reading it big-endian and retaining exactly its original number of bits.
The resulting language is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(a), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the fixed-width increment image of a regular binary language. The closure proof is
supplied here. -/
theorem IsRegular.incrementBits_image {L : Language Bool} (hL : L.IsRegular) :
    Language.IsRegular (affineBits 1 1 '' L) :=
  IsRegular.affineBits_image hL 1 1

/-- **Fixed-width doubling preserves regularity.** Double every word of a regular binary language,
reading it big-endian and retaining exactly its original number of bits. The resulting language
is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(b), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the fixed-width doubling image of a regular binary language. The closure proof is
supplied here. -/
theorem IsRegular.doubleBits_image {L : Language Bool} (hL : L.IsRegular) :
    Language.IsRegular (affineBits 2 0 '' L) :=
  IsRegular.affineBits_image hL 2 0

/-- **Fixed-width tripling preserves regularity.** Triple every word of a regular binary language,
reading it big-endian and retaining exactly its original number of bits. The resulting language
is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 8(c), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the fixed-width tripling image of a regular binary language. The closure proof is
supplied here. -/
theorem IsRegular.tripleBits_image {L : Language Bool} (hL : L.IsRegular) :
    Language.IsRegular (affineBits 3 0 '' L) :=
  IsRegular.affineBits_image hL 3 0

end Cslib.Language
