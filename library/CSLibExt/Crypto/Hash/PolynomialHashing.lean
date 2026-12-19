/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Hash.BoundedUniversalHashing
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial universal hashing

Boneh and Shoup's polynomial hash `H_poly` hashes a message `(a₁, …, a_v)` of field elements
with a key `k` to `k ^ v + a₁ * k ^ (v - 1) + ⋯ + a_v`, the value at `k` of the monic
polynomial with coefficients `1, a₁, …, a_v`. Over a finite field `F`, two distinct messages of
length at most `ℓ` give polynomials whose difference is nonzero and of degree at most `ℓ`. That
difference has at most `ℓ` roots, so the two hashes agree for at most `ℓ` keys: on messages of
length at most `ℓ` the hash is `ℓ / |F|`-bounded universal. For `F = ZMod p` this is Boneh and
Shoup's Lemma 7.2.

The leading term `k ^ v` keeps messages of different lengths apart: Horner evaluation started
from `0` instead of `1` hashes the empty message and the message `(0)` to `0` under every key.

## Main declarations

* `polyHash`: the polynomial hash, by Horner's rule from `1`; `polyHash_eq_pow_add_sum` is the
  closed form, equation (7.3).
* `hornerPoly`: the monic polynomial of a message, whose value at the key is the hash
  (`eval_hornerPoly`); over a field its degree is the length of the message and it determines
  the message (`natDegree_hornerPoly`, `hornerPoly_injective`).
* `eval_isBoundedUniversal`: over a finite field, evaluation at a uniform point is
  `d / |F|`-bounded universal on polynomials of degree at most `d` (root counting).
* `polyHash_isBoundedUniversal`: over a finite field `F`, the polynomial hash on messages of
  length at most `ℓ` is `ℓ / |F|`-bounded universal.
* `polyHash_isBoundedUniversal_zmod`: the case `F = ZMod p` for a prime `p`, Lemma 7.2.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 7.2.1: equation (7.3), Lemma 7.2 and Remark 7.1.
-/

@[expose] public section

namespace Cslib.Crypto.PolynomialHashing

open Cslib.Crypto.BoundedUniversalHashing

/-- **Polynomial hash.** For a key `k` and a message `m = (a₁, …, a_v)` over a commutative ring,
`polyHash k m` is Boneh and Shoup's `H_poly(k, m)`, computed by Horner's rule: start from `1`
and replace `t` by `t * k + aᵢ` for `i = 1, …, v`. The empty message hashes to `1`, and in
general the value is `k ^ v + a₁ * k ^ (v - 1) + ⋯ + a_v` (`polyHash_eq_pow_add_sum`). -/
def polyHash {F : Type*} [CommRing F] (k : F) (m : List F) : F :=
  m.foldl (fun t a => t * k + a) 1

/-- Horner fold from any start, in closed form. -/
private theorem foldl_aux {F : Type*} [CommRing F] (k : F) (t : F)
    (m : List F) :
    List.foldl (fun t a => t * k + a) t m =
      t * k ^ m.length + ∑ i : Fin m.length, m[i] * k ^ (m.length - 1 - i) := by
  induction m generalizing t with
  | nil =>
    simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    rw [Fin.sum_univ_succ]
    have h0 : (a :: rest)[(0 : Fin (rest.length + 1))] = a := by simp
    have hexp0 : rest.length + 1 - 1 - ((0 : Fin (rest.length + 1)).val : ℕ) =
        rest.length := by simp
    have hsum : (∑ i : Fin rest.length,
          (a :: rest)[i.succ] * k ^ (rest.length + 1 - 1 - (i.succ.val : ℕ))) =
        ∑ i : Fin rest.length, rest[i] * k ^ (rest.length - 1 - (i.val : ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hget : (a :: rest)[i.succ] = rest[i] := by simp
      have hexp : rest.length + 1 - 1 - (i.succ.val : ℕ) =
          rest.length - 1 - (i.val : ℕ) := by
        rw [Fin.val_succ]
        omega
      rw [hget, hexp]
    rw [h0, hexp0, hsum, pow_succ]
    ring

open Polynomial in
/-- **Horner polynomial of a message.** For a message `m = (a₁, …, a_v)` over a commutative
ring, the polynomial `X ^ v + a₁ * X ^ (v - 1) + ⋯ + a_v`, built by Horner's rule from `1`.
Its value at a key `k` is `polyHash k m` (`eval_hornerPoly`). -/
noncomputable def hornerPoly {F : Type*} [CommRing F] (m : List F) :
    Polynomial F :=
  m.foldl (fun p a => p * X + C a) 1

open Polynomial in
/-- Appending a symbol multiplies by `X` and adds the symbol. -/
private theorem hornerPoly_append_singleton {F : Type*} [CommRing F] (m : List F)
    (a : F) :
    hornerPoly (m ++ [a]) = hornerPoly m * X + C a := by
  simp [hornerPoly, List.foldl_append]

open Polynomial in
/-- The Horner polynomial of a message, evaluated at a key `k`, is the polynomial hash of
the message under `k`. -/
theorem eval_hornerPoly {F : Type*} [CommRing F] (k : F) (m : List F) :
    (hornerPoly m).eval k = polyHash k m := by
  have hgen : ∀ (p : Polynomial F) (l : List F),
      (l.foldl (fun p a => p * X + C a) p).eval k =
        l.foldl (fun t a => t * k + a) (p.eval k) := by
    intro p l
    induction l generalizing p with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [eval_add, eval_mul, eval_X, eval_C]
  simpa [hornerPoly, polyHash] using hgen 1 m

open Polynomial in
/-- `hornerPoly m` is monic of degree `m.length`. -/
private theorem hornerPoly_monic_and_natDegree {F : Type*} [Field F] (m : List F) :
    (hornerPoly m).Monic ∧ (hornerPoly m).natDegree = m.length := by
  induction m using List.reverseRecOn with
  | nil =>
    constructor
    · simp [hornerPoly]
    · simp [hornerPoly]
  | append_singleton l a ih =>
    obtain ⟨hm, hd⟩ := ih
    have hne : hornerPoly l ≠ 0 := hm.ne_zero
    have hXne : (X : Polynomial F) ≠ 0 := X_ne_zero
    have hmul_monic : (hornerPoly l * X).Monic := hm.mul monic_X
    have hdeg_mul : (hornerPoly l * X).natDegree = l.length + 1 := by
      rw [natDegree_mul hne hXne, hd, natDegree_X]
    have hlt : (C a).natDegree < (hornerPoly l * X).natDegree := by
      rw [natDegree_C, hdeg_mul]
      omega
    have hmonic : (hornerPoly l * X + C a).Monic :=
      hmul_monic.add_of_left (degree_lt_degree hlt)
    have hdeg : (hornerPoly l * X + C a).natDegree = l.length + 1 := by
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdeg_mul]
    rw [hornerPoly_append_singleton]
    constructor
    · exact hmonic
    · rw [hdeg, List.length_append, List.length_singleton]

/-- Over a field, the Horner polynomial of a message is monic. -/
theorem monic_hornerPoly {F : Type*} [Field F] (m : List F) : (hornerPoly m).Monic :=
  (hornerPoly_monic_and_natDegree m).1

/-- Over a field, the Horner polynomial of a message of length `v` has degree `v`. -/
theorem natDegree_hornerPoly {F : Type*} [Field F] (m : List F) :
    (hornerPoly m).natDegree = m.length :=
  (hornerPoly_monic_and_natDegree m).2

open Polynomial in
/-- Over a field, distinct messages have distinct Horner polynomials. -/
theorem hornerPoly_injective {F : Type*} [Field F] :
    Function.Injective (@hornerPoly F _) := by
  have aux : ∀ (m1 m2 : List F), hornerPoly m1 = hornerPoly m2 → m1 = m2 := by
    intro m1
    induction m1 using List.reverseRecOn with
    | nil =>
      intro m2 h
      have hdeg : m2.length = 0 := by
        have h1 : (hornerPoly m2).natDegree = (1 : Polynomial F).natDegree := by
          rw [← h]
          simp [hornerPoly]
        rw [natDegree_hornerPoly, natDegree_one] at h1
        exact h1
      have hm2 : m2 = [] := List.length_eq_zero_iff.mp hdeg
      simp [hm2]
    | append_singleton l1 a ih =>
      intro m2 h
      have hdeg1 : (hornerPoly (l1 ++ [a])).natDegree = l1.length + 1 := by
        rw [natDegree_hornerPoly, List.length_append, List.length_singleton]
      have hne2 : m2 ≠ [] := by
        intro hnil
        rw [hnil] at h
        have hdeg : (hornerPoly ([] : List F)).natDegree = l1.length + 1 := by
          rw [← h, hdeg1]
        simp [hornerPoly] at hdeg
      rcases List.eq_nil_or_concat' m2 with rfl | ⟨l2, b, rfl⟩
      · exact absurd rfl hne2
      · have heq : hornerPoly l1 * X + C a = hornerPoly l2 * X + C b := by
          rw [← hornerPoly_append_singleton, ← hornerPoly_append_singleton]
          exact h
        have hab : a = b := by
          have h0 := congrArg (fun p => Polynomial.eval 0 p) heq
          simpa [eval_add, eval_mul] using h0
        have hX : hornerPoly l1 * X = hornerPoly l2 * X := by
          have hCb : C a = C b := by rw [hab]
          rw [hCb] at heq
          exact add_right_cancel heq
        have hE12 : hornerPoly l1 = hornerPoly l2 :=
          mul_right_cancel₀ X_ne_zero hX
        have hl : l1 = l2 := ih l2 hE12
        simp [hl, hab]
  exact aux

/-- **Closed form of the polynomial hash** (Boneh and Shoup, equation (7.3)). For a key `k` and a
message `m` of length `v`, `polyHash k m = k ^ v + ∑ m[i] * k ^ (v - 1 - i)`, the sum over the
positions `i = 0, …, v - 1`; the first entry carries `k ^ (v - 1)` and the last carries `1`. -/
theorem polyHash_eq_pow_add_sum {F : Type*} [CommRing F] (k : F) (m : List F) :
    polyHash k m = k ^ m.length + ∑ i : Fin m.length, m[i] * k ^ (m.length - 1 - i) := by
  simpa [polyHash, one_mul] using foldl_aux k 1 m

/-- **Root counting as bounded universality.** Over a finite field `F`, evaluation at a uniformly
random point is `d / |F|`-bounded universal on polynomials of degree at most `d`: two distinct
such polynomials agree only at roots of their difference, a nonzero polynomial of degree at most
`d`, which has at most `d` roots. -/
theorem eval_isBoundedUniversal {F : Type*} [Field F] [Fintype F] (d : ℕ) :
    IsBoundedUniversal (fun (k : F) (f : {f : Polynomial F // f.natDegree ≤ d}) => f.1.eval k)
      ((d : ℝ) / Fintype.card F) := by
  classical
  have : Nonempty F := ⟨0⟩
  refine ⟨inferInstance, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    fun x y hxy => ?_⟩
  obtain ⟨f, hf⟩ := x
  obtain ⟨g, hg⟩ := y
  have hfg : f ≠ g := fun h => hxy (Subtype.ext h)
  unfold collisionProbability
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (Finset.univ.filter fun k : F => f.eval k = g.eval k).card ≤ d := by
    have hsub : f - g ≠ 0 := sub_ne_zero.mpr hfg
    have hdeg : (f - g).natDegree ≤ d := by
      calc (f - g).natDegree ≤ max f.natDegree g.natDegree :=
            Polynomial.natDegree_sub_le f g
        _ ≤ d := max_le hf hg
    have hsubset : (Finset.univ.filter fun k : F => f.eval k = g.eval k).val ⊆
        (f - g).roots := by
      intro k hk
      simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
        at hk
      rw [Polynomial.mem_roots hsub, Polynomial.IsRoot.def]
      rw [Polynomial.eval_sub, sub_eq_zero]
      exact hk
    calc (Finset.univ.filter fun k : F => f.eval k = g.eval k).card
        ≤ (f - g).natDegree :=
          Polynomial.card_le_degree_of_subset_roots hsubset
      _ ≤ d := hdeg
  have hcast : (((Finset.univ.filter fun k : F => f.eval k = g.eval k).card : ℕ) : ℝ)
      ≤ (d : ℝ) :=
    Nat.cast_le.mpr hle
  exact div_le_div_of_nonneg_right hcast (le_of_lt hcard_pos)

/-- **Polynomial hashing is bounded universal.** Over a finite field `F`, the polynomial hash on
messages of length at most `ℓ` is `ℓ / |F|`-bounded universal: under a uniformly random key in
`F`, two distinct messages of length at most `ℓ` have equal hashes with probability at most
`ℓ / |F|`. -/
theorem polyHash_isBoundedUniversal {F : Type*} [Field F] [Fintype F] (ℓ : ℕ) :
    IsBoundedUniversal (fun (k : F) (m : {m : List F // m.length ≤ ℓ}) => polyHash k m.1)
      ((ℓ : ℝ) / Fintype.card F) := by
  classical
  have : Nonempty F := ⟨0⟩
  refine ⟨inferInstance, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    fun x y hxy => ?_⟩
  obtain ⟨m1, hm1⟩ := x
  obtain ⟨m2, hm2⟩ := y
  have hne : m1 ≠ m2 := fun h => hxy (Subtype.ext h)
  have hp1 : (hornerPoly m1).natDegree ≤ ℓ := by rw [natDegree_hornerPoly]; exact hm1
  have hp2 : (hornerPoly m2).natDegree ≤ ℓ := by rw [natDegree_hornerPoly]; exact hm2
  have hpne : hornerPoly m1 ≠ hornerPoly m2 := fun h => hne (hornerPoly_injective h)
  have heval := eval_isBoundedUniversal (F := F) ℓ
  unfold IsBoundedUniversal at heval
  obtain ⟨-, -, hbound⟩ := heval
  have hxy' : (⟨hornerPoly m1, hp1⟩ : {f : Polynomial F // f.natDegree ≤ ℓ}) ≠
      ⟨hornerPoly m2, hp2⟩ :=
    fun h => hpne (congrArg Subtype.val h)
  have hle := hbound _ _ hxy'
  unfold collisionProbability at hle ⊢
  have hfilter : (Finset.univ.filter fun k : F => polyHash k m1 = polyHash k m2) =
      Finset.univ.filter fun k : F => (hornerPoly m1).eval k = (hornerPoly m2).eval k := by
    simp only [← eval_hornerPoly]
  rw [hfilter]
  exact hle

/-- **Polynomial hashing modulo a prime** (Boneh and Shoup, Lemma 7.2). For a prime `p` and a
length bound `ℓ`, the polynomial hash with keys and digests in `ZMod p`, on messages of at most
`ℓ` elements of `ZMod p`, is `ℓ / p`-bounded universal, an `(ℓ / p)`-UHF. -/
theorem polyHash_isBoundedUniversal_zmod (p ℓ : ℕ) [Fact p.Prime] :
    IsBoundedUniversal
      (fun (k : ZMod p) (m : {m : List (ZMod p) // m.length ≤ ℓ}) => polyHash k m.1)
      ((ℓ : ℝ) / p) := by
  have h := polyHash_isBoundedUniversal (F := ZMod p) ℓ
  rwa [ZMod.card] at h

end Cslib.Crypto.PolynomialHashing
