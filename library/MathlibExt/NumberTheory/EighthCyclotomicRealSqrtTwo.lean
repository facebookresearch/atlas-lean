/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic

/-!
# The real subfield of the eighth cyclotomic field

## References

* J. S. Milne, *Class Field Theory*, v4.03, V, Example 3.11.
-/

namespace IntermediateField
open Complex
open scoped IntermediateField

private lemma components {t : ℝ} {z : ℂ} (h : z ∈ ℚ⟮(t : ℂ), I⟯) :
    (z.re:ℂ) ∈ ℚ⟮(t:ℂ)⟯ ∧ (z.im:ℂ) ∈ ℚ⟮(t:ℂ)⟯ := by
  let R := ℚ⟮(t:ℂ)⟯
  induction h using adjoin_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact ⟨mem_adjoin_simple_self ℚ (t:ℂ),by simp⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx; simp
  | algebraMap x => change (((x:ℂ).re:ℂ) ∈ R ∧ ((x:ℂ).im:ℂ) ∈ R); simp
  | add x y _ _ ih jh =>
    simpa only [add_re,add_im,ofReal_add] using
      And.intro (R.add_mem ih.1 jh.1) (R.add_mem ih.2 jh.2)
  | mul x y _ _ ih jh =>
    simp only [mul_re,mul_im,ofReal_add,ofReal_sub,ofReal_mul]
    exact ⟨R.sub_mem (R.mul_mem ih.1 jh.1) (R.mul_mem ih.2 jh.2),
      R.add_mem (R.mul_mem ih.1 jh.2) (R.mul_mem ih.2 jh.1)⟩
  | inv x _ ih =>
    have H : (normSq x:ℂ) ∈ R := by
      rw [normSq_apply,ofReal_add,ofReal_mul,ofReal_mul]
      exact R.add_mem (R.mul_mem ih.1 ih.1) (R.mul_mem ih.2 ih.2)
    simp only [inv_re,inv_im,ofReal_div,ofReal_neg]
    exact ⟨R.div_mem ih.1 H,R.div_mem (R.neg_mem ih.2) H⟩

/-- **The maximal real subfield of the eighth cyclotomic field.**
For $s=\sqrt2>0$ and $\zeta=(1+i)/s$, the element $\zeta$ is a primitive eighth root of
unity, $\mathbb Q(\zeta)=\mathbb Q(s,i)$, and the intersection of $\mathbb Q(\zeta)$
with the real axis in $\mathbb C$ is exactly $\mathbb Q(s)$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, V, Example 3.11, p. 159. -/
public theorem eighth_cyclotomic_maximal_real_sqrt_two :
    let s : ℂ := (Real.sqrt 2 : ℝ)
    let ζ := (1 + I) / s
    IsPrimitiveRoot ζ 8 ∧ ℚ⟮ζ⟯ = ℚ⟮s,I⟯ ∧
      ℚ⟮ζ⟯ ⊓ Complex.ofRealHom.toRatAlgHom.fieldRange = ℚ⟮s⟯ := by
  intro s ζ
  have sq : s^2=2 := by dsimp [s]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have sn : s≠0 := by rintro e; rw [e] at sq; norm_num at sq
  have z2 : ζ^2=I := by dsimp [ζ]; field_simp; linear_combination I_sq-I*sq
  have z4 : ζ^4= -1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,z2,I_sq]
  have z8 : ζ^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,z4]; norm_num
  have prim : IsPrimitiveRoot ζ 8 := by
    refine ⟨z8,fun n hn => ?_⟩
    have dvd := orderOf_dvd_of_pow_eq_one z8
    have dn : ¬orderOf ζ ∣ 4 := by
      intro h; have H := orderOf_dvd_iff_pow_eq_one.mp h; rw [z4] at H; norm_num at H
    have d8 : orderOf ζ=8 := by
      obtain ⟨i,hi,eqn⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 3)).mp dvd
      interval_cases i <;> simp_all
    simpa only [←d8] using orderOf_dvd_of_pow_eq_one hn
  have hz : ζ ∈ ℚ⟮ζ⟯ := mem_adjoin_simple_self ℚ ζ
  have hI : I ∈ ℚ⟮ζ⟯ := z2 ▸ ℚ⟮ζ⟯.toSubalgebra.pow_mem hz 2
  have hs : s ∈ ℚ⟮ζ⟯ := by
    have zn : ζ≠0 := by intro e; rw [e] at z8; norm_num at z8
    have eqn : s = (1+I)/ζ := (eq_div_iff zn).mpr (by dsimp [ζ]; field_simp)
    rw [eqn]; exact ℚ⟮ζ⟯.div_mem (ℚ⟮ζ⟯.add_mem (one_mem _) hI) hz
  have eqK : ℚ⟮ζ⟯ = ℚ⟮s,I⟯ := by
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      exact ℚ⟮s,I⟯.div_mem (ℚ⟮s,I⟯.add_mem (one_mem _) (subset_adjoin ℚ _ (by simp)))
        (subset_adjoin ℚ _ (by simp))
    · apply adjoin_le_iff.mpr; rintro t (rfl|h)
      · exact hs
      · obtain rfl := Set.mem_singleton_iff.mp h; exact hI
  refine ⟨prim,eqK,le_antisymm ?_ (le_inf (adjoin_simple_le_iff.mpr hs)
    (adjoin_simple_le_iff.mpr ⟨Real.sqrt 2,rfl⟩))⟩
  rintro z ⟨hzK,⟨t,rfl⟩⟩; rw [eqK] at hzK; exact (components hzK).1

end IntermediateField
