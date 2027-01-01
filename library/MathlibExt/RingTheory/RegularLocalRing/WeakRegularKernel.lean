/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.RegularLocalRing.IsDomain
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Kernels of surjections between regular local rings

The kernel of a surjective homomorphism between commutative regular local rings is generated
by a finite weakly regular sequence in the source. If the kernel is nonzero, it contains an
element outside the square of the maximal ideal; quotienting by it lowers the embedding dimension
by one.
-/

public section

open IsLocalRing RingTheory.Sequence
open scoped Pointwise nonZeroDivisors

namespace IsRegularLocalRing

universe u v

private theorem exists_parameter_in_kernel {R S : Type*} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] (f : R →+* S) (hf : Function.Surjective f)
    (hne : RingHom.ker f ≠ ⊥) : ∃ x ∈ RingHom.ker f, x ∉ (maximalIdeal R) ^ 2 := by
  let alg : Algebra R S := f.toAlgebra
  let localMap : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective f hf
  let dom : IsDomain R := IsRegularLocalRing.isDomain R
  by_contra! h
  have hzero : (Submodule.comap (maximalIdeal R).subtype (RingHom.ker f)).map
      (toCotangentSpace R) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨a, ha, rfl⟩
    exact ((maximalIdeal R).toCotangent_eq_zero a).mpr (h a ha)
  have hdim := spanFinrank_maximalIdeal_add_finrank_eq_of_surjective (R := R) (S := S) hf
  change (maximalIdeal S).spanFinrank + Module.finrank (ResidueField R)
    ((Submodule.comap (maximalIdeal R).subtype (RingHom.ker f)).map
      (toCotangentSpace R)) = _ at hdim
  rw [hzero, finrank_bot, add_zero] at hdim
  obtain ⟨r, hr, hr₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hd := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hr₀) hr
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), hdim] at hd
  have hbad : (maximalIdeal R).spanFinrank + 1 ≤ (maximalIdeal R).spanFinrank := by
    exact_mod_cast hd
  omega

/-- The kernel of a surjection between regular local rings has a finite weakly regular
sequence of generators. -/
theorem exists_weaklyRegular_ofList_ker {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsRegularLocalRing S] (f : R →+* S) (hf : Function.Surjective f) :
    ∃ rs : List R, RingHom.ker f = Ideal.ofList rs ∧ IsWeaklyRegular R rs := by
  generalize hd : (maximalIdeal R).spanFinrank = d
  induction d using Nat.strong_induction_on generalizing R with
  | ind d ih =>
    by_cases hker : RingHom.ker f = ⊥
    · exact ⟨[], hker.trans Ideal.ofList_nil.symm, IsWeaklyRegular.nil R R⟩
    obtain ⟨x, hxf, hx₂⟩ := exists_parameter_in_kernel f hf hker
    have hx : x ∈ maximalIdeal R := le_maximalIdeal (RingHom.ker_ne_top f) hxf
    have hx₀ : x ≠ 0 := fun e ↦ hx₂ (e ▸ Ideal.zero_mem _)
    let dom : IsDomain R := IsRegularLocalRing.isDomain R
    have hmin (p : Ideal R) (hp : p ∈ minimalPrimes R) : x ∉ p := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hp
      simpa [hp] using hx₀
    let I := Ideal.span {x}
    let q := Ideal.Quotient.mk I
    have hIf : I ≤ RingHom.ker f := (RingHom.ker f).span_singleton_le_iff_mem.mpr hxf
    have hI : I ≠ ⊤ := ne_top_of_le_ne_top (RingHom.ker_ne_top f) hIf
    have nontriv : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    have loc : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    obtain ⟨hreg, hrank⟩ := quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem
      R hx hx₂ hmin
    let g := Ideal.Quotient.lift I f hIf
    have hg : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective I hIf hf
    have hlt : (maximalIdeal (R ⧸ I)).spanFinrank < d := by
      change (maximalIdeal (R ⧸ I)).spanFinrank + 1 = (maximalIdeal R).spanFinrank at hrank
      omega
    obtain ⟨rs, hs, hregSeq⟩ := ih _ hlt g hg rfl
    obtain ⟨ls, rfl⟩ := List.map_surjective_iff.mpr (Ideal.Quotient.mk_surjective (I := I)) rs
    refine ⟨x :: ls, ?_, (isWeaklyRegular_cons_iff R x ls).mpr ⟨.of_ne_zero hx₀, ?_⟩⟩
    · have hcomp : RingHom.ker f = (RingHom.ker g).comap q := by ext; rfl
      rw [hcomp, hs, ← Ideal.map_ofList, Ideal.comap_map_of_surjective' q
        Ideal.Quotient.mk_surjective, Ideal.ofList_cons, sup_comm, Ideal.mk_ker]
    · let e := (QuotSMulTop.equivQuotTensor x R).trans (TensorProduct.rid R (R ⧸ I))
      apply (e.isWeaklyRegular_congr ls).mpr
      exact (isWeaklyRegular_map_algebraMap_iff (R ⧸ I) (R ⧸ I) ls).mp hregSeq

end IsRegularLocalRing
