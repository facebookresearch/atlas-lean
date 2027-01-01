/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Frobenius

/-!
# Frobenius and convolution powers in finite projective coordinates

Let `R` be a commutative ring of prime characteristic `p`, `A` a commutative, cocommutative
`R`-bialgebra with a finite dual frame, and `B` a commutative `R`-algebra. For an `R`-linear
map `x : A →ₗ[R] B`, applying the frame transpose to the pointwise `p`-th power of `x` gives
its convolution `p`-th power. For a ring map `j : A →+* B` over Frobenius on `R`, the reverse
order gives `j` precomposed with the convolution `p`-th power of the identity of `A`.
-/

public section

open WithConv

namespace MathlibExt.CartierFV

/-- The convolution power of a linear map in characteristic `p`, evaluated in a dual frame. -/
theorem convPow_frame {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Bialgebra R A] [Coalgebra.IsCocomm R A] [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP R p]
    {k : ℕ} (e : Fin k → A) (φ : Fin k → A →ₗ[R] R) (he : ∀ a, ∑ i, φ i a • e i = a)
    (g : A →ₗ[R] B) (a : A) :
    (toConv g ^ p).ofConv a = ∑ i, (toConv (φ i) ^ p).ofConv a • g (e i) ^ p := by
  let E := WithConv (A →ₗ[R] B)
  let u := (Algebra.ofId R B).convPostcomp (C := A)
  have hg : toConv g = ∑ i, g (e i) • u (toConv (φ i)) := by
    apply WithConv.ext
    ext x
    rw [ofConv_sum, LinearMap.sum_apply]
    change g x = ∑ i, g (e i) * algebraMap R B (φ i x)
    calc
      g x = ∑ i, φ i x • g (e i) := by simpa only [map_sum, map_smul] using congrArg g (he x).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have hp : (∑ i, g (e i) • u (toConv (φ i))) ^ p =
      ∑ i, g (e i) ^ p • u (toConv (φ i) ^ p) := by
    rcases subsingleton_or_nontrivial E with ht | ht
    · exact ht.elim _ _
    · have hchar : CharP E p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
        rw [← map_natCast (algebraMap R E), CharP.cast_eq_zero R p, map_zero])
      rw [sum_pow_char]
      simp only [smul_pow, map_pow]
  rw [hg, hp, ofConv_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change g (e i) ^ p * algebraMap R B _ = _
  rw [Algebra.smul_def, mul_comm]

/-- The linear map obtained by evaluating the convolution powers of the frame functionals. -/
noncomputable def transposePow {R A B : Type*} [CommRing R] [CommRing A] [AddCommGroup B]
    [Bialgebra R A] [Module R B] (p : ℕ) {k : ℕ} (e : Fin k → A) (φ : Fin k → A →ₗ[R] R)
    (j : A → B) : A →ₗ[R] B := ∑ i, ((toConv (φ i) ^ p).ofConv).smulRight (j (e i))

private theorem transposePow_apply {R A B : Type*} [CommRing R] [CommRing A] [AddCommGroup B]
    [Bialgebra R A] [Module R B] (p : ℕ) {k : ℕ} (e : Fin k → A) (φ : Fin k → A →ₗ[R] R)
    (j : A → B) (a : A) : transposePow p e φ j a = ∑ i, (toConv (φ i) ^ p).ofConv a • j (e i) :=
  LinearMap.sum_apply _ _ _

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A]
    [Coalgebra.IsCocomm R A] [Algebra R B] (p : ℕ) [Fact p.Prime] [CharP R p]
    {k : ℕ} (e : Fin k → A) (φ : Fin k → A →ₗ[R] R) (he : ∀ a, ∑ i, φ i a • e i = a)

include he

/-- Applying the frame transpose after taking pointwise powers gives convolution power. -/
theorem transposePow_after_frobenius (x : A →ₗ[R] B) (a : A) :
    transposePow p e φ (fun z => x z ^ p) a = (toConv x ^ p).ofConv a :=
  (transposePow_apply ..).trans (convPow_frame p e φ he x a).symm

/-- On a Frobenius-semilinear ring point, taking powers after the frame transpose
agrees with precomposition by the convolution power of the identity. -/
theorem frobenius_after_transposePow (j : A →+* B)
    (hj : ∀ r : R, j (algebraMap R A r) = algebraMap R B (r ^ p)) (a : A) :
    transposePow p e φ j a ^ p = j ((toConv (LinearMap.id : A →ₗ[R] A) ^ p).ofConv a) := by
  rcases subsingleton_or_nontrivial B with ht | ht
  · exact ht.elim _ _
  · have hchar : CharP B p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      rw [← map_natCast (algebraMap R B), CharP.cast_eq_zero R p, map_zero])
    rw [transposePow_apply, sum_pow_char, convPow_frame p e φ he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_pow, hj, map_pow, map_pow]
    rfl

end MathlibExt.CartierFV
