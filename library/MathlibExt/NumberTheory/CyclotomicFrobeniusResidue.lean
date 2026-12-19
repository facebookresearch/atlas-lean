/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Frobenius

/-!
# Rational residues of powers in a prime cyclotomic integer ring

## References

* T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
  Exercise 5.3, p. 107, and Solution 5.3, p. 167.
-/

namespace MetaMathlibExt
open Polynomial NumberField
open scoped NumberField

private lemma eval_pow (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (z : R) (hz : z ^ p = 1)
    (f : ℤ[X]) : (p:R) ∣ (aeval z f)^p - (f.eval 1:ℤ) := by
  let I := Ideal.span {(p : R)}; let S := R ⧸ I; let π := Ideal.Quotient.mk I
  apply Ideal.mem_span_singleton.mp; apply Ideal.Quotient.eq.mp
  change π ((aeval z f)^p) = π ((f.eval 1:ℤ):R)
  cases subsingleton_or_nontrivial S with
  | inl hs => exact Subsingleton.elim _ _
  | inr hn =>
    have h0 : (p:S) = 0 := by
      rw [← map_natCast π]; exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
        (Ideal.subset_span (by simp))
    let : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h0
    let F := (frobenius S p).comp π
    have hζ : F z = 1 := by change (π z)^p = 1; rw [← map_pow,hz,map_one]
    have HE := f.hom_eval₂ (algebraMap ℤ R) F z
    rw [hζ,RingHom.ext_int (F.comp (algebraMap ℤ R)) (Int.castRingHom S)] at HE
    change F (aeval z f) = _; rw [aeval_def,HE]
    rw [map_intCast]
    have ht := eval₂_at_apply (p := f) (Int.castRingHom S) (1:ℤ)
    rw [map_one] at ht
    exact ht

/-- **Integer residue of a prime power in a cyclotomic integer ring.**
Let $p$ be prime and $K$ the $p$-th cyclotomic extension of $\mathbb Q$. For every element
$a$ of the ring of integers of $K$, some rational integer $k$ satisfies $p\mid a^p-k$ in
that ring. Equivalently, modulo the ideal $(p)$ every $p$-th power has an integer representative.

Source: T. Weston, [*Algebraic Number Theory*](https://sites.google.com/view/taweston/home),
Exercise 5.3, p. 107, and Solution 5.3, p. 167. -/
public theorem cyclotomic_pth_power_integer_residue {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K] (a : 𝓞 K) :
    ∃ k : ℤ, (p : 𝓞 K) ∣ a^p - (k : 𝓞 K) := by
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have h : a ∈ Algebra.adjoin ℤ {hζ.toInteger} := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨f,rfl⟩ := h
  exact ⟨f.eval 1,eval_pow p _ hζ.toInteger_isPrimitiveRoot.pow_eq_one f⟩

end MetaMathlibExt
