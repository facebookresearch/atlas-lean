/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The subfields of a field with `p ^ n` elements

Every subfield of a field `F` with `p ^ n` elements has `p ^ d` elements for a positive divisor `d`
of `n`, since `F` is a vector space over it. For each positive divisor `d` of `n`, the Galois field
with `p ^ d` elements embeds in `F` (`FiniteField.nonempty_algHom_iff_finrank_dvd`), and a subfield
with `p ^ d` elements is the set of roots of `X ^ p ^ d - X`, which has at most `p ^ d` elements.

Source: Keith Conrad, *Finite fields*, expository notes, Theorem 2.8.
-/

namespace MetaMathlibExt

open Polynomial

/-- A field with `p ^ n` elements, `n ≠ 0`, has characteristic `p`. -/
private theorem charP_of_card_eq_prime_pow {p n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0)
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = p ^ n) : CharP F p := by
  obtain ⟨k, hq, hk⟩ := FiniteField.card F (ringChar F)
  have hdvd : p ∣ ringChar F := by
    have : p ∣ ringChar F ^ (k : ℕ) := by rw [← hk, hF]; exact dvd_pow_self p hn
    exact hp.out.dvd_of_dvd_pow this
  have heq : p = ringChar F := (Nat.prime_dvd_prime_iff_eq hp.out hq).mp hdvd
  rw [heq]
  exact ringChar.charP F

/-- The fixed points of `x ↦ x ^ q`, for `q > 1`, are at most `q` in number. -/
private theorem ncard_setOf_pow_eq_self_le {F : Type*} [Field F] (q : ℕ) (hq : 1 < q) :
    {x : F | x ^ q = x}.ncard ≤ q := by
  classical
  have hne : (X ^ q - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hS : {x : F | x ^ q = x} = ↑((X ^ q - X : F[X]).roots.toFinset) := by
    ext x
    simp [mem_roots hne, sub_eq_zero]
  rw [hS, Set.ncard_coe_finset]
  calc _ ≤ (X ^ q - X : F[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ q - X : F[X]).natDegree := card_roots' _
    _ = q := natDegree_X_pow_sub_X hq

@[expose] public section

/-- **The subfields of $\mathbb F_{p^n}$ correspond to the divisors of $n$.** Let $p$ be a prime,
$n \ge 1$ an integer and $F$ a field with $p^n$ elements. Every subfield of $F$ has $p^d$ elements
for some positive divisor $d$ of $n$, and for each positive divisor $d$ of $n$ the field $F$ has
exactly one subfield with $p^d$ elements.

Source: Keith Conrad, *Finite fields*, expository notes,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf>, Theorem 2.8, p. 5. -/
public theorem subfield_card_eq_prime_pow_dvd_and_existsUnique (p n : ℕ) [Fact p.Prime]
    (hn : 1 ≤ n) (F : Type*) [Field F] [Finite F] (hF' : Nat.card F = p ^ n) :
    (∀ K : Subfield F, ∃ d, 0 < d ∧ d ∣ n ∧ Nat.card K = p ^ d) ∧
      ∀ d, 0 < d → d ∣ n → ∃! K : Subfield F, Nat.card K = p ^ d := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = p ^ n := by rw [Fintype.card_eq_nat_card, hF']
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_card_eq_prime_pow (by omega) hF
  refine ⟨fun K => ?_, fun d hd0 hdn => ?_⟩
  · have : Fintype K := Fintype.ofFinite K
    have : CharP K p := (RingHom.charP_iff_charP (algebraMap K F) p).mpr inferInstance
    obtain ⟨d, -, hd⟩ := FiniteField.card K p
    have hcard := Module.card_eq_pow_finrank (K := K) (V := F)
    rw [hF, hd, ← pow_mul] at hcard
    have hn' : n = d * Module.finrank K F := Nat.pow_right_injective hp.two_le hcard
    exact ⟨d, d.pos, ⟨_, hn'⟩, by rw [Nat.card_eq_fintype_card, hd]⟩
  · have hd0' : d ≠ 0 := by omega
    have hq : 1 < p ^ d := Nat.one_lt_pow hd0' hp.one_lt
    have key : ∀ K : Subfield F, Nat.card K = p ^ d → (K : Set F) = {x | x ^ p ^ d = x} := by
      intro K hK
      have : Fintype K := Fintype.ofFinite K
      have hsub : (K : Set F) ⊆ {x | x ^ p ^ d = x} := by
        intro x hx
        have h := FiniteField.pow_card (⟨x, hx⟩ : K)
        rw [Fintype.card_eq_nat_card, hK] at h
        simpa using congrArg Subtype.val h
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
      calc {x : F | x ^ p ^ d = x}.ncard ≤ p ^ d := ncard_setOf_pow_eq_self_le _ hq
        _ = (K : Set F).ncard := by rw [← Nat.card_coe_set_eq]; exact hK.symm
    let _ : Algebra (ZMod p) F := ZMod.algebra F p
    have hfin : Module.finrank (ZMod p) F = n := by
      have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
      rw [hF, ZMod.card] at hcard
      exact (Nat.pow_right_injective hp.two_le hcard).symm
    obtain ⟨φ⟩ := (FiniteField.nonempty_algHom_iff_finrank_dvd (F := ZMod p)
      (K := GaloisField p d) (L := F)).mpr (by rw [GaloisField.finrank p hd0', hfin]; exact hdn)
    let f : GaloisField p d →+* F := φ.toRingHom
    have hK0 : Nat.card f.fieldRange = p ^ d := by
      change Nat.card ((f.fieldRange : Set F)) = p ^ d
      rw [RingHom.coe_fieldRange, Nat.card_range_of_injective f.injective,
        GaloisField.card p d hd0']
    exact ⟨f.fieldRange, hK0, fun K hK =>
      SetLike.coe_injective ((key K hK).trans (key _ hK0).symm)⟩

end

end MetaMathlibExt
