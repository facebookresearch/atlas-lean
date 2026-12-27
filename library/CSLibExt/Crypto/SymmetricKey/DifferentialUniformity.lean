/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.LawfulXor.Basic

/-!
# Differential uniformity of a binary map

The difference distribution table of a map $S : \mathbb{F}_2^n \to \mathbb{F}_2^m$ records, for
an input difference $a$ and an output difference $b$, the number $d_S(a, b)$ of inputs $x$ with
$S(x + a) + S(x) = b$. Its **differential uniformity** is the largest of those counts once the
row $a = 0$ is deleted,

$$
\delta(S) = \max\{d_S(a, b) : a \in \mathbb{F}_2^n \setminus \{0\},\ b \in \mathbb{F}_2^m\},
$$

a count, not a probability: no output difference is excluded, $b = 0$ included. For $m = n$ the
map is **almost perfect nonlinear** when $\delta(S) = 2$, which is the least value the counts
allow, and an **APN permutation** when it is in addition bijective, a condition the predicate
itself does not carry.

The counts here are the unnormalized form of
`Cslib.Crypto.SymmetricKey.differentialTransitionProb`, which divides them by $2^n$;
`differentialTransitionProb_eq_differentialCount_div` records that.

For $n = 0$ there is no nonzero input difference, the maximum is over the empty set, and
`Finset.sup` gives $0$; every statement below that needs the maximum to be attained assumes
$1 \le n$.

## Main definitions

* `differentialCount`: the entry $d_S(a, b)$ of the difference distribution table;
* `differentialUniformity`: the maximum $\delta(S)$ over nonzero input differences;
* `IsAPN`: $\delta(S) = 2$;
* `IsAPNPermutation`: `IsAPN` together with bijectivity.

## References

* Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge University
  Press, 2021, §§3.4 and 11.3,
  <https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf>: differential
  uniformity and almost perfect nonlinear functions.
* Kaisa Nyberg, *Differentially uniform mappings for cryptography*, Advances in Cryptology —
  EUROCRYPT '93, LNCS 765, 55–64, <https://doi.org/10.1007/3-540-48285-7_6>: the notion of a
  differentially $\delta$-uniform mapping.
-/

@[expose] public section

namespace Cslib.Crypto.SymmetricKey

variable {n m : ℕ}

/-- **An entry of the difference distribution table.** The number of inputs $x$ with
$S(x) + S(x + a) = b$, the additions being those of $\mathbb{F}_2^n$ and $\mathbb{F}_2^m$, that
is the bitwise exclusive or. It is the count that
`Cslib.Crypto.SymmetricKey.differentialTransitionProb` divides by $2^n$.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge
University Press, 2021, §3.4, the difference distribution table. -/
def differentialCount (S : BitVec n → BitVec m) (a : BitVec n) (b : BitVec m) : ℕ :=
  (Finset.univ.filter fun x => S x ^^^ S (x ^^^ a) = b).card

/-- **The table entry is the transition probability times $2^n$.** -/
theorem differentialTransitionProb_eq_differentialCount_div (S : BitVec n → BitVec m)
    (a : BitVec n) (b : BitVec m) :
    differentialTransitionProb S a b = (differentialCount S a b : ℚ) / (2 : ℚ) ^ n := rfl

/-- **Differential uniformity.** The largest entry of the difference distribution table over
the nonzero input differences, every output difference included. For $n = 0$ the maximum is
over the empty set and this is $0$.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge
University Press, 2021, §3.4; Kaisa Nyberg, *Differentially uniform mappings for cryptography*,
EUROCRYPT '93. -/
def differentialUniformity (S : BitVec n → BitVec m) : ℕ :=
  (Finset.univ.erase (0 : BitVec n)).sup fun a =>
    (Finset.univ : Finset (BitVec m)).sup fun b => differentialCount S a b

/-- **Almost perfect nonlinear.** A map of equal input and output width is almost perfect
nonlinear when its differential uniformity is $2$. Bijectivity is not part of the predicate.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge
University Press, 2021, §11.3. -/
def IsAPN (S : BitVec n → BitVec n) : Prop := differentialUniformity S = 2

/-- **An APN permutation.** An almost perfect nonlinear map that is in addition bijective.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge
University Press, 2021, §11.3. -/
def IsAPNPermutation (S : BitVec n → BitVec n) : Prop := IsAPN S ∧ Function.Bijective S

/-- **Every table entry off the zero row is at most the differential uniformity.** -/
theorem differentialCount_le_differentialUniformity (S : BitVec n → BitVec m)
    {a : BitVec n} (ha : a ≠ 0) (b : BitVec m) :
    differentialCount S a b ≤ differentialUniformity S :=
  le_trans (Finset.le_sup (f := fun b => differentialCount S a b) (Finset.mem_univ b))
    (Finset.le_sup (f := fun a => (Finset.univ : Finset (BitVec m)).sup
      fun b => differentialCount S a b) (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩))

/-- **The differential uniformity is attained** when there is a nonzero input difference. -/
theorem exists_differentialCount_eq_differentialUniformity (S : BitVec n → BitVec m)
    (hn : 1 ≤ n) :
    ∃ a : BitVec n, ∃ b : BitVec m, a ≠ 0 ∧
      differentialCount S a b = differentialUniformity S := by
  have h1 : (1 : BitVec n) ≠ 0 := by
    have h : (1 : BitVec n).toNat = 1 := by
      simpa using Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    intro hz
    rw [hz] at h
    simp at h
  have hne : (Finset.univ.erase (0 : BitVec n)).Nonempty :=
    ⟨1, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup _ hne
    (fun a => (Finset.univ : Finset (BitVec m)).sup fun b => differentialCount S a b)
  obtain ⟨b, _, hsup'⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (BitVec m))
    Finset.univ_nonempty (fun b => differentialCount S a b)
  exact ⟨a, b, (Finset.mem_erase.mp ha).1, by rw [differentialUniformity, hsup, hsup']⟩

/-- **The differential uniformity is even** when there is a nonzero input difference: every
entry off the zero row is, because $x \mapsto x + a$ pairs the inputs that realize it.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, Cambridge
University Press, 2021, §3.4, the parity of the table entries. -/
theorem even_differentialUniformity (S : BitVec n → BitVec m) (hn : 1 ≤ n) :
    Even (differentialUniformity S) := by
  obtain ⟨a, b, ha, hab⟩ := exists_differentialCount_eq_differentialUniformity S hn
  exact hab ▸ even_differentialTransition_count S ha b

/-- **The identity has the largest possible differential uniformity.** For the identity on
$\mathbb{F}_2^n$ with $1 \le n$, $\delta(S) = 2^n$: the difference of the outputs is the
difference of the inputs, so the row of $a$ has the single entry $2^n$ at $b = a$. This is the
normalization check that $\delta$ is a count and not a probability. -/
theorem differentialUniformity_id (hn : 1 ≤ n) :
    differentialUniformity (fun x : BitVec n => x) = 2 ^ n := by
  have hcount : ∀ (a b : BitVec n),
      differentialCount (fun x : BitVec n => x) a b = if b = a then 2 ^ n else 0 := by
    intro a b
    have hcard : Fintype.card (BitVec n) = 2 ^ n := by
      rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]
    by_cases hb : b = a
    · subst hb
      simp only [differentialCount]
      rw [Finset.filter_true_of_mem (fun x _ => by rw [xor_cancel_left])]
      simp [hcard]
    · have : (if b = a then 2 ^ n else 0) = 0 := by simp [hb]
      rw [this, differentialCount]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ => ?_)
      rw [xor_cancel_left]
      exact fun h => hb h.symm
  refine le_antisymm (Finset.sup_le fun a _ => Finset.sup_le fun b _ => ?_) ?_
  · rw [hcount]
    split <;> simp
  · have h1 : (1 : BitVec n) ≠ 0 := by
      have : (1 : BitVec n).toNat = 1 := by
        simpa using Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      intro h
      rw [h] at this
      simp at this
    have := differentialCount_le_differentialUniformity
      (S := fun x : BitVec n => x) h1 (1 : BitVec n)
    rw [hcount] at this
    simpa using this

end Cslib.Crypto.SymmetricKey
