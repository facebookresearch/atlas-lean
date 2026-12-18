/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Irreducibility bounds the length of a principal ideal factorization

A nonempty proper subproduct of the prime ideals cannot be principal: its complementary
factor would then also be principal and the element would factor into two nonunits.
The successive prefix classes before the last factor must therefore be distinct.

## References

* A. Granville, *The Fundamental Theorem of Arithmetic*, §4.3, p. 19,
  <https://dms.umontreal.ca/~andrew/PDF/Fundamental.pdf>.
-/

namespace NumberField

open Finset
open scoped nonZeroDivisors

private lemma nonprincipal_subproduct {R : Type*} [CommRing R] [IsDedekindDomain R]
    {a : R} (ha : Irreducible a) (I J : (Ideal R)⁰) (hi : I.val ≠ ⊤) (hj : J.val ≠ ⊤)
    (hIJ : I.val * J.val = Ideal.span {a}) : ClassGroup.mk0 I ≠ 1 := by
  intro h
  have hp : ClassGroup.mk0 (I*J) = 1 := (ClassGroup.mk0_eq_one_iff (I*J).property).mpr (by
    change (I.val * J.val).IsPrincipal; rw [hIJ]; infer_instance)
  rw [map_mul,h,one_mul] at hp
  obtain ⟨b,hb⟩ := (ClassGroup.mk0_eq_one_iff I.property).mp h
  obtain ⟨c,hc⟩ := (ClassGroup.mk0_eq_one_iff J.property).mp hp
  rw [hb,hc,Ideal.span_singleton_mul_span_singleton] at hIJ
  have hirr : Irreducible (b*c) :=
    (Ideal.span_singleton_eq_span_singleton.mp hIJ).symm.irreducible ha
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact hi (hb.trans (Ideal.span_singleton_eq_top.mpr hu))
  · exact hj (hc.trans (Ideal.span_singleton_eq_top.mpr hu))

/-- **Class-number bound on prime-ideal factors of an irreducible element.**
Let $K$ be a number field with ring of integers $O$ and class number $h$. If the principal
ideal of an irreducible $a\in O$ is a product of $n$ nonzero prime ideals of $O$, with
repetitions counted, then $n\le h$.

Source: A. Granville, *The Fundamental Theorem of Arithmetic*, §4.3, paragraph on Davenport,
p. 19, <https://dms.umontreal.ca/~andrew/PDF/Fundamental.pdf>. The explicit bound by $h$
is derived here from the minimal product characterization via distinct prefix classes. -/
public theorem irreducible_ideal_length_le_classNumber {K : Type*} [Field K] [NumberField K]
    {a : 𝓞 K} (ha : Irreducible a) {n : ℕ} (P : Fin n → Ideal (𝓞 K))
    (hne : ∀ i, P i ≠ ⊥) (hp : ∀ i, (P i).IsPrime) (hprod : ∏ i, P i = Ideal.span {a}) :
    n ≤ classNumber K := by
  classical
  let Q (i) : (Ideal (𝓞 K))⁰ := ⟨P i, mem_nonZeroDivisors_of_ne_zero (hne i)⟩
  let A (s : Finset (Fin n)) := ∏ i ∈ s, Q i
  have val (s) : (A s).val = ∏ i ∈ s, P i := by
    exact map_prod (nonZeroDivisors (Ideal (𝓞 K))).subtype Q s
  have proper (s) (hs : s.Nonempty) : (A s).val ≠ ⊤ := by
    obtain ⟨i,hi⟩ := hs; apply ne_top_of_le_ne_top (hp i).ne_top
    rw [val]; exact Ideal.prod_le_inf.trans (Finset.inf_le hi)
  let F (i : Fin n) := ClassGroup.mk0 (A (Finset.Iio i))
  have different (i j : Fin n) (hlt : i < j) : F i ≠ F j := by
    intro he
    let s := Finset.Iio j \ Finset.Iio i
    have hs : s.Nonempty := ⟨i,by simp [s,hlt]⟩
    have hsc : sᶜ.Nonempty := ⟨j,by simp [s]⟩
    have hjoin : (A s).val * (A sᶜ).val = Ideal.span {a} := by
      rw [val,val,Finset.prod_mul_prod_compl,hprod]
    have hnon := nonprincipal_subproduct ha (A s) (A sᶜ) (proper _ hs) (proper _ hsc) hjoin
    apply hnon
    have hsub : Finset.Iio i ⊆ Finset.Iio j := fun _ hx ↦ mem_Iio.mpr ((mem_Iio.mp hx).trans hlt)
    have hh : A s * A (Finset.Iio i) = A (Finset.Iio j) := Finset.prod_sdiff hsub
    have := congrArg ClassGroup.mk0 hh
    rw [map_mul, show ClassGroup.mk0 (A (Finset.Iio i)) = ClassGroup.mk0 (A (Finset.Iio j)) from he,
      mul_eq_right] at this
    exact this
  have inj : Function.Injective F := by
    intro i j h; rcases lt_trichotomy i j with hl | he | hg
    · exact (different _ _ hl h).elim
    · exact he
    · exact (different _ _ hg h.symm).elim
  simpa [classNumber] using Fintype.card_le_of_injective F inj

end NumberField
