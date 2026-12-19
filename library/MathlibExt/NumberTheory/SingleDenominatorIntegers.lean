/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# A single denominator for the ring of S-integers

The finite primes dividing the denominator must be precisely the allowed primes. To
detect an individual prime, take a generator of a principal positive power of that prime.

## References

* Brian Conrad, Math 248A, *The lattice of S-integers*, Lemma 1.1, p. 1,
  <https://math.stanford.edu/~conrad/248APage/handouts/Sintlattice.pdf>.
-/

namespace MathlibExt.NumberTheory

open NumberField IsDedekindDomain Ideal
open scoped nonZeroDivisors

private lemma supported {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Finite (ClassGroup R)] (v : HeightOneSpectrum R) :
    ∃ d : R, d ≠ 0 ∧ ∀ w : HeightOneSpectrum R, d ∈ w.asIdeal ↔ v=w := by
  let I : (Ideal R)⁰ := ⟨_,mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (ClassGroup.mk0 I))
  have hp : (v.asIdeal^n).IsPrincipal := (ClassGroup.mk0_eq_one_iff (pow_mem I.prop n)).mp
    (by rw [← map_pow] at he; exact he)
  obtain ⟨d,hd⟩ := hp
  change v.asIdeal^n=Ideal.span {d} at hd
  refine ⟨d,?_,fun w ↦ ?_⟩
  · intro h; rw [h,span_singleton_eq_bot.mpr rfl] at hd; exact pow_ne_zero _ v.ne_bot hd
  · rw [← span_singleton_le_iff_mem,← hd]; constructor
    · intro h; exact HeightOneSpectrum.ext ((v.isMaximal.eq_of_le w.isPrime.ne_top
        (IsPrime.le_of_pow_le h)))
    · rintro rfl; exact pow_le_self hn.ne'

/-- **A prescribed denominator gives the S-integers exactly when it has the right support.**
For a number field, write $S$ for the finite places at which denominators are allowed.
The ring of $S$-integers inside the field is the localization at the powers of a given
nonzero algebraic integer $a$ if and only if the primes dividing $(a)$ are exactly $S$.

Source: Brian Conrad, Math 248A, *The lattice of S-integers*, Lemma 1.1, p. 1,
<https://math.stanford.edu/~conrad/248APage/handouts/Sintlattice.pdf>. -/
public theorem single_denominator_integers (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : 𝓞 K) (ha : a ≠ 0) :
    IsLocalization.Away a ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), a ∈ v.asIdeal ↔ v ∈ S := by
  classical
  let U := (S : Set (HeightOneSpectrum (𝓞 K))).integer K
  let T := Localization.submonoid (S : Set (HeightOneSpectrum (𝓞 K)))
  have legal (d : 𝓞 K) : d ∈ T ↔ (∀ w ∉ S, d ∉ w.asIdeal) ∧ d ≠ 0 := by
    simp only [T,Localization.mem_submonoid_iff,mem_nonZeroDivisors_iff_ne_zero,Finset.mem_coe]
  constructor
  · intro h; let : IsLocalization.Away a U := h
    obtain ⟨s,hs,c,hc⟩ := (IsLocalization.algebraMap_isUnit_iff T (S := U)).mp
      (IsLocalization.Away.algebraMap_isUnit a (S := U))
    intro v; constructor
    · intro hv; by_contra h; exact (legal s |>.mp hs).1 v h (hc ▸ v.asIdeal.mul_mem_right c hv)
    · intro hv; obtain ⟨d,hd,hw⟩ := supported v
      have ok : d ∈ T := (legal d).mpr ⟨fun w hn h ↦ hn ((hw w).mp h ▸ hv),hd⟩
      obtain ⟨_,⟨n,rfl⟩,c,e⟩ :=
        (IsLocalization.algebraMap_isUnit_iff (Submonoid.powers a) (S := U)).mp
        (IsLocalization.map_units U (⟨d,ok⟩ : T))
      apply v.isPrime.mem_of_pow_mem n
      change a^n=d*c at e; rw [e]; exact v.asIdeal.mul_mem_right c ((hw v).mpr rfl)
  · intro support
    have ok : a ∈ T := (legal a).mpr ⟨fun w hn h ↦ hn ((support w).mp h),ha⟩
    apply IsLocalization.Away.mk
    · exact IsLocalization.map_units U (⟨a,ok⟩ : T)
    · intro x; obtain ⟨⟨b,s⟩,e⟩ := IsLocalization.surj T x
      have hr : a ∈ (Ideal.span {s.val}).radical := by
        rw [radical_eq_sInf,Submodule.mem_sInf]; intro J hJ
        obtain ⟨le,hp⟩ := hJ
        have sm : s.val ∈ J := (span_singleton_le_iff_mem J).mp le
        have nb : J ≠ ⊥ := fun h ↦ (legal _ |>.mp s.prop).2 (by simpa [h] using sm)
        let w : HeightOneSpectrum (𝓞 K) := ⟨J,hp,nb⟩
        exact (support w).mpr (by by_contra h; exact (legal _ |>.mp s.prop).1 w h sm)
      obtain ⟨n,hm⟩ := hr
      obtain ⟨c,ep⟩ := Ideal.mem_span_singleton.mp hm
      refine ⟨n,b*c,?_⟩
      rw [← map_pow,ep,map_mul,← mul_assoc,e,map_mul]
    · intro x y h; have eq := congrArg Subtype.val h
      have E : x=y := Subtype.ext eq
      exact ⟨0,by rw [E]⟩

end MathlibExt.NumberTheory
