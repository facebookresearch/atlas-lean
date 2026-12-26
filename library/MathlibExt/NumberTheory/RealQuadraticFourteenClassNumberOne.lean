/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# Class number one for the real quadratic field of radicand fourteen

## References
* Robert B. Ash, [*A Course in Algebraic Number Theory*, Chapter 5](https://web.archive.org/web/20210715201415id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter5.pdf),
  §5.3, problem 6, p. 7 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 6.
-/

namespace MetaMathlibExt
open NumberField NumberField.InfinitePlace Ideal

private lemma small {k : ℕ} (hk : k ≤ 1) :
    (4 / Real.pi) ^ k * ((2 : ℝ) / 4 * Real.sqrt 56) < 5 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 56)
  have hs' : Real.sqrt 56 < 15/2 := by nlinarith [Real.sqrt_nonneg (56:ℝ)]
  have hp : 4 / Real.pi < 4 / 3 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
  interval_cases k
  · simp; linarith
  · rw [pow_one]; nlinarith [mul_le_mul_of_nonneg_right hp.le (Real.sqrt_nonneg 56)]

/-- **The real quadratic field of radicand fourteen has class number one.**
Let $K=\mathbb Q(\sqrt{14})$, equivalently a degree-two number field containing a square
root of $14$. The ideal class group of its full ring of integers has exactly one element.

Source: R. B. Ash, [*A Course in Algebraic Number Theory*, Chapter 5](https://web.archive.org/web/20210715201415id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter5.pdf),
§5.3, problem 6, p. 7 and [worked solution](https://web.archive.org/web/20210715201405id_/https://faculty.math.illinois.edu/~r-ash/Ant/AntSolutions.pdf), p. 6. -/
public theorem real_quadratic_fourteen_class_number_one (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (t : K) (ht : t ^ 2 = 14) : classNumber K = 1 := by
  classical
  have ht' : t^2 = ((14:ℤ):K) := by simpa using ht
  have sf : Squarefree (14:ℤ) := Int.squarefree_natCast.mpr (by decide +kernel : Squarefree (14:ℕ))
  have hd : discr K = 56 := by
    simpa using discr_eq_of_sq_eq hK ht' sf (by decide)
  let u : 𝓞 K := ⟨t, (mem_integralClosure_iff_of_sq_eq hK ht' sf (by decide) t).mpr
    ⟨0,1,by norm_num⟩⟩
  have hu : u^2=14 := RingOfIntegers.ext (show (u.val)^2 = 14 from ht)
  let A : Ideal (𝓞 K) := span {4+u}
  have unit : IsUnit (15+4*u) := by
    apply isUnit_iff_exists_inv.mpr; refine ⟨15-4*u,?_⟩; linear_combination -16*hu
  have fac : A^2 = span {(2 : 𝓞 K)} := by
    dsimp only [A]; rw [span_singleton_pow,show (4+u)^2=2*(15+4*u) by linear_combination hu]
    exact span_singleton_eq_span_singleton.mpr (associated_mul_unit_left _ _ unit)
  have hn : absNorm A = 2 := by
    have e := congrArg Ideal.absNorm fac
    rw [map_pow,show (2 : 𝓞 K) = ((2:ℕ):𝓞 K) by rfl,absNorm_span_natCast,
      RingOfIntegers.rank,hK] at e
    nlinarith
  have Am : A.IsMaximal := (isPrime_of_irreducible_absNorm
    (by rw [hn]; exact Nat.prime_two.prime.irreducible)).isMaximal (by
      intro H; rw [H,absNorm_bot] at hn; contradiction)
  have three := ((primeDecomposition_kroneckerSym_discr hK Nat.prime_three).2.2
    (by rw [hd]; decide +kernel)).1
  have tm := three.isMaximal (by simp)
  have k := card_add_two_mul_card_eq_rank K; rw [hK] at k
  have hk : nrComplexPlaces K ≤ 1 := by omega
  apply classNumber_eq_one_iff.mpr
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I P hN
  let J := I.val
  have H : (absNorm J : ℝ) < 5 := by
    rw [NumberField.minkowskiNormBound, hd, hK] at hN
    apply hN.trans_lt
    convert small hk using 1; norm_num
  have H' : absNorm J < 5 := by exact_mod_cast H
  have J0 : J ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  have h0 : absNorm J ≠ 0 := fun h ↦ J0 (absNorm_eq_zero_iff.mp h)
  have h1 : absNorm J ≠ 1 := fun h ↦ P.ne_top (absNorm_eq_one_iff.mp h)
  have mem := J.absNorm_mem
  have two (h : (2 : 𝓞 K) ∈ J) : J.IsPrincipal := by
    have le : A^2 ≤ J := fac ▸ (span_singleton_le_iff_mem J).mpr h
    have : J.IsPrime := P
    have e : A = J := Am.eq_of_le P.ne_top ((Ideal.IsPrime.pow_le_iff (by decide : 2 ≠ 0)).mp le)
    rw [←e]; exact ⟨4+u,rfl⟩
  rcases (show absNorm J=2 ∨ absNorm J=3 ∨ absNorm J=4 by omega) with h|h|h
  · apply two; simpa [h] using mem
  · have le : span {(3 : 𝓞 K)} ≤ J := (span_singleton_le_iff_mem J).mpr (by simpa [h] using mem)
    have eqJ : span {(3 : 𝓞 K)} = J := tm.eq_of_le P.ne_top le
    change J.IsPrincipal; rw [←eqJ]; exact ⟨3,rfl⟩
  · apply two; have h4 : (2:𝓞 K)*2 ∈ J := by norm_num [h] at mem ⊢; exact mem
    exact (P.mem_or_mem h4).elim id id

end MetaMathlibExt
