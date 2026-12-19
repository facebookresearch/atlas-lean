/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.DirichletCharacter.KroneckerJacobiOdd
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ideals in the quadratic field of radicand −6

## References

* W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
  14 November 2012, Example 7.3.4, p. 85.
-/

namespace NumberField

open Module Ideal MetaMathlibExt
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma squarefree_negSix : Squarefree (-6 : ℤ) := Int.squarefree_natAbs.mp <|
  (Nat.squarefree_mul (by decide : (2 : ℕ).Coprime 3)).mpr
    ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private lemma coords_negSix (hK : finrank ℚ K = 2) {w : 𝓞 K} (hw : w ^ 2 = -6)
    (x : 𝓞 K) : ∃ a b : ℤ, x = a + b * w := by
  have hs : (w : K) ^ 2 = ((-6 : ℤ) : K) := by
    change (algebraMap (𝓞 K) K) w ^ 2 = _
    simpa only [map_pow, map_neg, map_ofNat, Int.cast_neg, Int.cast_ofNat] using
      congrArg (algebraMap (𝓞 K) K) hw
  obtain ⟨a, b, he⟩ := (mem_integralClosure_iff_of_sq_eq hK (θ := (w : K)) hs
    squarefree_negSix (by decide) (x : K)).mp x.2
  refine ⟨a, b, Subtype.ext ?_⟩
  change (algebraMap (𝓞 K) K) x = (algebraMap (𝓞 K) K) ((a : 𝓞 K) + (b : 𝓞 K) * w)
  rw [map_add, map_mul, map_intCast, map_intCast]
  change (x : K) = a + b * (w : K)
  simpa using he

private lemma norm_negSix (hK : finrank ℚ K = 2) {w : 𝓞 K} (hw : w ^ 2 = -6)
    (a b : ℤ) : Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a^2 + 6*b^2 := by
  have hgen : Algebra.adjoin ℤ {w} = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u, v, rfl⟩ := coords_negSix hK hw x
    exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ u)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ v) (Algebra.self_mem_adjoin_singleton ℤ w))
  let pb := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (R := ℤ) w) hgen
  have hd : pb.dim = 2 := by rw [← pb.finrank, RingOfIntegers.rank, hK]
  let B := pb.basis.reindex (finCongr hd)
  have h0 : B 0 = 1 := by simp [B, Basis.reindex_apply, PowerBasis.coe_basis]
  have h1 : B 1 = w := by
    change (pb.basis.reindex (finCongr hd)) 1 = w
    rw [Basis.reindex_apply, PowerBasis.coe_basis]
    change pb.gen ^ 1 = w
    simp [pb]
  let x := (a : 𝓞 K) + b * w
  have e0 : x * B 0 = a • B 0 + b • B 1 := by simp [x, h0, h1, zsmul_eq_mul]
  have e1 : x * B 1 = (-6*b) • B 0 + a • B 1 := by
    simp [x, h0, h1, zsmul_eq_mul]; linear_combination (b : 𝓞 K) * hw
  change Algebra.norm ℤ x = _
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, e0, e1, map_add, map_smul, B.repr_self]
  simp; ring

private lemma nonprincipal_norm_two_three (hK : finrank ℚ K = 2) {w : 𝓞 K} (hw : w ^ 2 = -6)
    {P : Ideal (𝓞 K)} (hn : P.absNorm = 2 ∨ P.absNorm = 3) : ¬ P.IsPrincipal := by
  intro h
  let x := Submodule.IsPrincipal.generator P
  have hx : Ideal.span {x} = P := P.span_singleton_generator
  obtain ⟨a, b, hab⟩ := coords_negSix hK hw x
  rw [← hx, absNorm_span_singleton, hab, norm_negSix hK hw] at hn
  have hab0 : 0 ≤ a^2 + 6*b^2 := by positivity
  have ha : a^2 + 6*b^2 = 2 ∨ a^2 + 6*b^2 = 3 := by omega
  have hb : b = 0 := by
    by_contra h'
    have : 0 < b^2 := sq_pos_of_ne_zero h'
    rcases ha with hh | hh <;> nlinarith [sq_nonneg a]
  rw [hb] at ha
  have hsmall : a^2 ≤ 3 := by rcases ha with hh | hh <;> nlinarith
  have ha₁ : -1 ≤ a := by
    by_contra! h
    have : 0 ≤ (-a-2)*(-a+2) := mul_nonneg (by omega) (by omega)
    nlinarith
  have ha₂ : a ≤ 1 := by
    by_contra! h
    have : 0 ≤ (a-2)*(a+2) := mul_nonneg (by omega) (by omega)
    nlinarith
  interval_cases a <;> norm_num at ha

/-- **Nonprincipal ramified primes in $\mathbb Q(\sqrt{-6})$.** The ideals $(2)$ and $(3)$
in the ring of integers are squares of nonprincipal prime ideals of absolute norms $2$ and $3$,
respectively.

Source: W. Stein, [*Algebraic Number Theory, a Computational Approach*](https://wstein.org/books/ant/ant.pdf),
14 November 2012, Example 7.3.4, p. 85. -/
public theorem nonprincipal_primes_sqrt_negSix (hK : finrank ℚ K = 2) {θ : K} (hs : θ ^ 2 = -6) :
    ∀ p : ℕ, p = 2 ∨ p = 3 → ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.absNorm = p ∧
      Ideal.span {(p : 𝓞 K)} = P ^ 2 ∧ ¬ P.IsPrincipal := by
  have hs' : θ ^ 2 = ((-6 : ℤ) : K) := by simpa using hs
  have hw : θ ∈ integralClosure ℤ K := (mem_integralClosure_iff_of_sq_eq hK hs' squarefree_negSix
    (by decide) _).mpr ⟨0, 1, by norm_num⟩
  let w : 𝓞 K := ⟨θ, hw⟩
  have hsq : w^2 = -6 := Subtype.ext hs
  have hd := discr_eq_of_sq_eq hK hs' squarefree_negSix (by decide)
  norm_num at hd
  rintro p hp
  have hprime : p.Prime := hp.elim (fun h => h ▸ Nat.prime_two) (fun h => h ▸ Nat.prime_three)
  have hsym : kroneckerSym (discr K) p = 0 := by
    rw [hd]; rcases hp with rfl | rfl
    · rw [kroneckerSym_two]; rfl
    · rw [kroneckerSym_eq_jacobiSym_of_odd _ _ (by decide)]; norm_num
  obtain ⟨P, hP, hspan, hN⟩ := (primeDecomposition_kroneckerSym_discr hK hprime).1 hsym
  exact ⟨P, hP, hN, hspan, nonprincipal_norm_two_three hK hsq (hN ▸ hp)⟩

end NumberField
